module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

import PaperLib.AlgebraicGeometry.Cover.Refinement
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Data.Nat.Prime.Int
import TauCeti.AlgebraicGeometry.BaseChangeSection

/-!
# Open, Locally Split, Dense Open, and Almost Global Sections of Scheme Morphisms

For a morphism of schemes `f : X ⟶ S` and `U : S.Opens`, an open section of `f` on `U` is a
morphism `s : U.toScheme ⟶ X` satisfying `s ≫ f = U.ι`. Varying the domain and patching
requirements on `U` yields `HasGlobalSection`, `IsLocallySplit`, `HasAlmostGlobalSection`, and
`HasDenseOpenSection`. Under standard Lean axioms, this module develops open-section calculus
(restriction, pushforward, canonical bijection with global sections of `f ∣_ U`, base-change
stability including `IsLocallySplit`, irreducible/cofinite criteria, four-way collapse over
one-point/field bases, and the finite-cover biconditional on compact bases), Zariski and separated
generic-stalk gluing on integral bases, canonical affine `Spec` retraction bijections into `R` and
`Localization.Away`, and arithmetic separation witnesses showing that every implication in the
hierarchy is strict.

## Main definitions

- `PaperLib.AlgebraicGeometry.Morphisms.IsSectionOn`,
  `PaperLib.AlgebraicGeometry.Morphisms.HasSectionOn`,
  `PaperLib.AlgebraicGeometry.Morphisms.HasGlobalSection`,
  `PaperLib.AlgebraicGeometry.Morphisms.HasDenseOpenSection`,
  `PaperLib.AlgebraicGeometry.Morphisms.HasAlmostGlobalSection`,
  `PaperLib.AlgebraicGeometry.Morphisms.IsLocallySplit`: open, global, dense-open, almost-global,
  and Zariski-locally split section predicates on `f : X ⟶ S`.
- `PaperLib.AlgebraicGeometry.Morphisms.sectionOnEquivMorphismRestrict`: canonical bijection
  between open sections of `f` on `U` and global sections of `f ∣_ U`.
- `PaperLib.AlgebraicGeometry.Morphisms.glueSections`: Zariski gluing of pairwise compatible open
  morphisms into a global morphism `S ⟶ X`.
- `PaperLib.AlgebraicGeometry.Morphisms.globalSectionSpecAlgebraMapEquivAlgHom`,
  `PaperLib.AlgebraicGeometry.Morphisms.sectionOnBasicOpenSpecAlgebraMapEquivAlgHom`: canonical
  affine `Spec` retraction bijections into `R`-algebra homomorphisms into `R` and
  `Localization.Away r`.

## Main results

- `PaperLib.AlgebraicGeometry.Morphisms.hasSectionOn_iff_hasGlobalSection_morphismRestrict`,
  `PaperLib.AlgebraicGeometry.Morphisms.hasSectionOn_iff_isSplitEpi_morphismRestrict`,
  `PaperLib.AlgebraicGeometry.Morphisms.HasSectionOn.pullback_fst`,
  `PaperLib.AlgebraicGeometry.Morphisms.HasGlobalSection.pullback_fst`,
  `PaperLib.AlgebraicGeometry.Morphisms.IsLocallySplit.pullback_fst`: global-section and
  split-epimorphism characterizations and base-change stability.
- `PaperLib.AlgebraicGeometry.Morphisms.hasDenseOpenSection_iff_exists_nonempty`,
  `PaperLib.AlgebraicGeometry.Morphisms.hasAlmostGlobalSection_iff_exists_compl_finite`,
  `PaperLib.AlgebraicGeometry.Morphisms.isLocallySplit_iff_hasGlobalSection_of_subsingleton`,
  `PaperLib.AlgebraicGeometry.Morphisms.tfae_solvability_of_subsingleton`,
  `PaperLib.AlgebraicGeometry.Morphisms.isLocallySplit_iff_hasGlobalSection_Spec_field`,
  `PaperLib.AlgebraicGeometry.Morphisms.tfae_solvability_Spec_field`,
  `PaperLib.AlgebraicGeometry.Morphisms.isLocallySplit_iff_exists_finset_iSup_eq_top`: topological
  reductions over irreducible, subsingleton, field, and compact bases.
- `PaperLib.AlgebraicGeometry.Morphisms.existsUnique_section_of_iSup_eq_top`,
  `PaperLib.AlgebraicGeometry.Morphisms.fromSpecStalk_genericPoint_glueSections`,
  `PaperLib.AlgebraicGeometry.Morphisms.existsUnique_section_restrict_and_fromSpecStalk_eq`,
  `PaperLib.AlgebraicGeometry.Morphisms.existsUnique_section_of_fromSpecStalkOfMem_eq`: Zariski and
  separated generic-stalk gluing on integral bases.
- `PaperLib.AlgebraicGeometry.Morphisms.hasGlobalSection_Spec_algebraMap_iff`,
  `PaperLib.AlgebraicGeometry.Morphisms.hasSectionOn_basicOpen_Spec_algebraMap_iff`: affine `Spec`
  section existence criteria.
- `PaperLib.AlgebraicGeometry.Morphisms.hasAlmostGlobalSection_Spec_algebraMap_int_away_two`,
  `PaperLib.AlgebraicGeometry.Morphisms.not_isLocallySplit_Spec_algebraMap_int_away_two`,
  `PaperLib.AlgebraicGeometry.Morphisms.isLocallySplit_Spec_algebraMap_int_away_two_prod_three`,
  `not_hasGlobalSection_Spec_algebraMap_int_away_two_prod_three`,
  `PaperLib.AlgebraicGeometry.Morphisms.hasDenseOpenSection_Spec_algebraMap_polynomial_int_away_X`,
  `not_hasAlmostGlobalSection_Spec_algebraMap_polynomial_int_away_X`,
  `PaperLib.AlgebraicGeometry.Morphisms.not_hasDenseOpenSection_Spec_algebraMap_int_zmod_two`:
  arithmetic separation witnesses across the solvability hierarchy.

## References

- [R. Hartshorne, *Algebraic Geometry*][har77], Graduate Texts in Mathematics 52, Springer, 1977,
  doi:10.1007/978-1-4757-3849-0.
- [D. Eisenbud and J. Harris, *The Geometry of Schemes*][eisenbud_harris_2000], Graduate Texts in
  Mathematics 197, Springer, 2000, doi:10.1007/b97680.
- [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971], Grundlehren der mathematischen Wissenschaften 166, Springer, 1971,
  ISBN 978-3-540-05113-8.
- [S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*][bosch_lutkebohmert_raynaud_1990],
  Springer, 1990, doi:10.1007/978-3-642-51438-8.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.Morphisms

universe u

section OpensTopology

/-- On an infinite scheme `S`, any open `U : S.Opens` with finite complement is nonempty. -/
lemma nonempty_of_compl_finite {S : Scheme.{u}} [Infinite S] {U : S.Opens}
    (hU : (U : Set S)ᶜ.Finite) : Nonempty U := by
  by_contra hne
  have hempty : (U : Set S) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp fun h ↦ hne (nonempty_subtype.mpr h)
  exact Set.infinite_univ (by simpa [hempty] using hU)

/-- On an infinite irreducible scheme `S`, any open `U` with finite complement is dense. -/
lemma dense_of_compl_finite {S : Scheme.{u}} [IrreducibleSpace S] [Infinite S] {U : S.Opens}
    (hU : (U : Set S)ᶜ.Finite) : Dense (U : Set S) :=
  U.isOpen.dense (nonempty_subtype.mp (nonempty_of_compl_finite hU))

/-- On a nonempty subsingleton scheme `S`, `U : S.Opens` is dense if and only if `U = ⊤`. -/
lemma dense_iff_eq_top_of_subsingleton {S : Scheme.{u}} [Subsingleton S] [Nonempty S]
    (U : S.Opens) : Dense (U : Set S) ↔ U = ⊤ := by
  refine ⟨fun hU ↦ ?_, fun h ↦ h ▸ dense_univ⟩
  obtain ⟨x₀, hx₀⟩ := hU.nonempty
  ext x; simpa [Subsingleton.elim x x₀] using hx₀

/-- On `Spec K` for a field `K`, an open subset `U` is dense if and only if `U = ⊤`. -/
lemma dense_iff_eq_top_Spec_field {K : Type u} [Field K] (U : (Spec (.of K)).Opens) :
    Dense (U : Set (Spec (.of K))) ↔ U = ⊤ := dense_iff_eq_top_of_subsingleton U

end OpensTopology

section SectionCalculus

variable {X Y S T : Scheme.{u}}

/-- `s : U.toScheme ⟶ X` is a section of `f : X ⟶ S` on `U : S.Opens` if `s ≫ f = U.ι`. -/
def IsSectionOn (f : X ⟶ S) (U : S.Opens) (s : U.toScheme ⟶ X) : Prop := s ≫ f = U.ι

/-- Definitional equality unfolding `IsSectionOn`. -/
lemma isSectionOn_def (f : X ⟶ S) (U : S.Opens) (s : U.toScheme ⟶ X) :
    IsSectionOn f U s = (s ≫ f = U.ι) := by rfl

/-- Logical characterization of `IsSectionOn` by `s ≫ f = U.ι`. -/
@[simp, grind =]
lemma isSectionOn_iff (f : X ⟶ S) (U : S.Opens) (s : U.toScheme ⟶ X) :
    IsSectionOn f U s ↔ s ≫ f = U.ι := by rfl

/-- An open section `s` of `f` on `U` satisfies `s ≫ f = U.ι`. -/
@[reassoc]
lemma IsSectionOn.comp_eq {f : X ⟶ S} {U : S.Opens} {s : U.toScheme ⟶ X}
    (hs : IsSectionOn f U s) : s ≫ f = U.ι := by exact hs

/-- Pointwise evaluation identity `f (s y) = U.ι y` for an open section `s` of `f` on `U`. -/
lemma IsSectionOn.apply_eq {f : X ⟶ S} {U : S.Opens} {s : U.toScheme ⟶ X}
    (hs : IsSectionOn f U s) (y : U.toScheme) : f (s y) = U.ι y := by
  rw [← Scheme.Hom.comp_apply, hs.comp_eq]

/-- The set-theoretic range of an open section `s` of `f` on `U` lies inside `f ⁻¹' U`. -/
lemma IsSectionOn.range_subset {f : X ⟶ S} {U : S.Opens} {s : U.toScheme ⟶ X}
    (hs : IsSectionOn f U s) : Set.range s ⊆ f ⁻¹' (U : Set S) := by
  rintro x ⟨y, rfl⟩; change f (s y) ∈ (U : Set S); rw [hs.apply_eq]; exact y.2

/-- Restricting an open section `s` on `U` along `V ≤ U` yields an open section on `V`. -/
lemma IsSectionOn.mono {f : X ⟶ S} {V U : S.Opens} (hVU : V ≤ U) {s : U.toScheme ⟶ X}
    (hs : IsSectionOn f U s) : IsSectionOn f V (S.homOfLE hVU ≫ s) := by
  rw [isSectionOn_iff, Category.assoc, hs.comp_eq, Scheme.homOfLE_ι]

/-- Postcomposing an open section `s` of `f : X ⟶ S` with `h : X ⟶ Y` (`h ≫ g = f`) yields an open
section of `g : Y ⟶ S` on `U`. -/
lemma IsSectionOn.comp_over {f : X ⟶ S} {g : Y ⟶ S} {h : X ⟶ Y} {U : S.Opens}
    {s : U.toScheme ⟶ X} (hh : h ≫ g = f) (hs : IsSectionOn f U s) :
    IsSectionOn g U (s ≫ h) := by rw [isSectionOn_iff, Category.assoc, hh, hs.comp_eq]

/-- `f : X ⟶ S` admits a section on `U : S.Opens` if `∃ s, IsSectionOn f U s`. -/
def HasSectionOn (f : X ⟶ S) (U : S.Opens) : Prop := ∃ s : U.toScheme ⟶ X, IsSectionOn f U s

/-- Definitional equality unfolding `HasSectionOn`. -/
lemma hasSectionOn_def (f : X ⟶ S) (U : S.Opens) :
    HasSectionOn f U = ∃ s : U.toScheme ⟶ X, IsSectionOn f U s := by rfl

/-- Logical characterization of `HasSectionOn`. -/
@[grind =]
lemma hasSectionOn_iff (f : X ⟶ S) (U : S.Opens) :
    HasSectionOn f U ↔ ∃ s : U.toScheme ⟶ X, s ≫ f = U.ι := by rfl

/-- Antitonicity of `HasSectionOn` with respect to open inclusions `V ≤ U`. -/
lemma HasSectionOn.mono {f : X ⟶ S} {V U : S.Opens} (hVU : V ≤ U) (hf : HasSectionOn f U) :
    HasSectionOn f V := let ⟨s, hs⟩ := hf; ⟨S.homOfLE hVU ≫ s, hs.mono hVU⟩

/-- Every scheme morphism `f : X ⟶ S` admits a section over the empty open `⊥ : S.Opens`. -/
lemma hasSectionOn_bot (f : X ⟶ S) : HasSectionOn f ⊥ := by
  have : IsEmpty (⊥ : S.Opens).toScheme := by
    rw [← not_nonempty_iff, Scheme.Opens.nonempty_iff]; simp
  exact ⟨isInitialOfIsEmpty.to X, isInitialOfIsEmpty.hom_ext _ _⟩

/-- Pushforward of `HasSectionOn` along `h : X ⟶ Y` (`h ≫ g = f`). -/
lemma HasSectionOn.comp_over {f : X ⟶ S} {g : Y ⟶ S} {h : X ⟶ Y} {U : S.Opens}
    (hh : h ≫ g = f) (hf : HasSectionOn f U) : HasSectionOn g U :=
  let ⟨s, hs⟩ := hf; ⟨s ≫ h, hs.comp_over hh⟩

/-- If `f ≫ g` has a section on `U`, then `g` has a section on `U`. -/
lemma HasSectionOn.of_comp {f : X ⟶ Y} {g : Y ⟶ S} {U : S.Opens}
    (h : HasSectionOn (f ≫ g) U) : HasSectionOn g U := h.comp_over rfl

/-- Canonical bijection between open sections of `f : X ⟶ S` on `U : S.Opens` and global sections
of the restricted morphism `f ∣_ U : (f ⁻¹ᵁ U).toScheme ⟶ U.toScheme`. -/
noncomputable def sectionOnEquivMorphismRestrict (f : X ⟶ S) (U : S.Opens) :
    {s : U.toScheme ⟶ X // IsSectionOn f U s} ≃
      {σ : U.toScheme ⟶ (f ⁻¹ᵁ U).toScheme // σ ≫ (f ∣_ U) = 𝟙 U.toScheme} where
  toFun s := ⟨(isPullback_morphismRestrict f U).lift (𝟙 U.toScheme) s.1 (by simp [s.2.comp_eq]),
    (isPullback_morphismRestrict f U).lift_fst _ _ _⟩
  invFun σ := ⟨σ.1 ≫ (f ⁻¹ᵁ U).ι, by
    rw [isSectionOn_iff, Category.assoc, ← morphismRestrict_ι, ← Category.assoc, σ.2,
      Category.id_comp]⟩
  left_inv s := Subtype.ext ((isPullback_morphismRestrict f U).lift_snd _ _ _)
  right_inv σ := Subtype.ext <| by
    rw [← cancel_mono (f ⁻¹ᵁ U).ι, (isPullback_morphismRestrict f U).lift_snd]

/-- Explicit pullback-lift formula for `sectionOnEquivMorphismRestrict`. -/
lemma sectionOnEquivMorphismRestrict_def (f : X ⟶ S) (U : S.Opens)
    (s : {s : U.toScheme ⟶ X // IsSectionOn f U s}) :
    (sectionOnEquivMorphismRestrict f U s).1 =
      (isPullback_morphismRestrict f U).lift (𝟙 U.toScheme) s.1 (by simp [s.2.comp_eq]) := by rfl

/-- The inverse of `sectionOnEquivMorphismRestrict` postcomposes with `(f ⁻¹ᵁ U).ι`. -/
@[simp]
theorem coe_sectionOnEquivMorphismRestrict_symm_apply (f : X ⟶ S) (U : S.Opens)
    (σ : {σ : U.toScheme ⟶ (f ⁻¹ᵁ U).toScheme // σ ≫ (f ∣_ U) = 𝟙 U.toScheme}) :
    ((sectionOnEquivMorphismRestrict f U).symm σ).1 = σ.1 ≫ (f ⁻¹ᵁ U).ι := by rfl

/-- Postcomposing `sectionOnEquivMorphismRestrict f U s` with `(f ⁻¹ᵁ U).ι` recovers `s`. -/
@[reassoc (attr := simp)]
theorem sectionOnEquivMorphismRestrict_apply_comp_ι (f : X ⟶ S) (U : S.Opens)
    (s : {s : U.toScheme ⟶ X // IsSectionOn f U s}) :
    (sectionOnEquivMorphismRestrict f U s).1 ≫ (f ⁻¹ᵁ U).ι = s.1 := by
  exact (isPullback_morphismRestrict f U).lift_snd _ _ _

/-- `f : X ⟶ S` admits a section on `U : S.Opens` iff `f ∣_ U` is a split epimorphism. -/
lemma hasSectionOn_iff_isSplitEpi_morphismRestrict (f : X ⟶ S) (U : S.Opens) :
    HasSectionOn f U ↔ IsSplitEpi (f ∣_ U) :=
  ⟨fun ⟨s, hs⟩ ↦ let σ := sectionOnEquivMorphismRestrict f U ⟨s, hs⟩; ⟨⟨⟨σ.1, σ.2⟩⟩⟩,
   fun ⟨⟨σ, hσ⟩⟩ ↦ let s := (sectionOnEquivMorphismRestrict f U).symm ⟨σ, hσ⟩; ⟨s.1, s.2⟩⟩

/-- Base-change stability of open sections along any `p : T ⟶ S`. -/
lemma HasSectionOn.pullback_fst {f : X ⟶ S} {U : S.Opens} (hf : HasSectionOn f U) (p : T ⟶ S) :
    HasSectionOn (pullback.fst p f) (p ⁻¹ᵁ U) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨pullback.lift (p ⁻¹ᵁ U).ι ((p ∣_ U) ≫ s) ?_, pullback.lift_fst _ _ _⟩
  rw [Category.assoc, hs.comp_eq, morphismRestrict_ι]

/-- A scheme morphism `f : X ⟶ S` has a global section if `∃ s : S ⟶ X, s ≫ f = 𝟙 S`. -/
def HasGlobalSection (f : X ⟶ S) : Prop := ∃ s : S ⟶ X, s ≫ f = 𝟙 S

/-- Definitional equality unfolding `HasGlobalSection`. -/
lemma hasGlobalSection_def (f : X ⟶ S) : HasGlobalSection f = ∃ s : S ⟶ X, s ≫ f = 𝟙 S := by rfl

/-- Logical characterization of `HasGlobalSection`. -/
@[grind =]
lemma hasGlobalSection_iff (f : X ⟶ S) : HasGlobalSection f ↔ ∃ s : S ⟶ X, s ≫ f = 𝟙 S := by rfl

/-- A scheme morphism `f : X ⟶ S` has a global section if and only if it is a split epimorphism. -/
lemma hasGlobalSection_iff_isSplitEpi (f : X ⟶ S) : HasGlobalSection f ↔ IsSplitEpi f :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨⟨⟨s, hs⟩⟩⟩, fun ⟨⟨s, hs⟩⟩ ↦ ⟨s, hs⟩⟩

/-- `f : X ⟶ S` admits a section on `U : S.Opens` iff `f ∣_ U` admits a global section. -/
theorem hasSectionOn_iff_hasGlobalSection_morphismRestrict (f : X ⟶ S) (U : S.Opens) :
    HasSectionOn f U ↔ HasGlobalSection (f ∣_ U) :=
  nonempty_subtype.symm.trans <|
    (sectionOnEquivMorphismRestrict f U).nonempty_congr.trans nonempty_subtype

/-- A morphism `f : X ⟶ S` has a global section if and only if it has a section on `⊤`. -/
lemma hasGlobalSection_iff_hasSectionOn_top (f : X ⟶ S) :
    HasGlobalSection f ↔ HasSectionOn f ⊤ :=
  ⟨fun ⟨s, hs⟩ ↦
    ⟨(⊤ : S.Opens).ι ≫ s, by rw [isSectionOn_iff, Category.assoc, hs, Category.comp_id]⟩,
   fun ⟨s, hs⟩ ↦ ⟨S.topIso.inv ≫ s, by rw [Category.assoc, hs.comp_eq, Scheme.toIso_inv_ι]⟩⟩

/-- A global section of `f : X ⟶ S` restricts to an open section on every `U : S.Opens`. -/
lemma HasGlobalSection.hasSectionOn {f : X ⟶ S} (hf : HasGlobalSection f) (U : S.Opens) :
    HasSectionOn f U := ((hasGlobalSection_iff_hasSectionOn_top f).mp hf).mono le_top

/-- Pushforward of `HasGlobalSection` along `h : X ⟶ Y` (`h ≫ g = f`). -/
lemma HasGlobalSection.comp_over {f : X ⟶ S} {g : Y ⟶ S} {h : X ⟶ Y}
    (hh : h ≫ g = f) (hf : HasGlobalSection f) : HasGlobalSection g :=
  let ⟨s, hs⟩ := hf; ⟨s ≫ h, by rw [Category.assoc, hh, hs]⟩

/-- If `f ≫ g` has a global section, then `g` has a global section. -/
lemma HasGlobalSection.of_comp {f : X ⟶ Y} {g : Y ⟶ S} (h : HasGlobalSection (f ≫ g)) :
    HasGlobalSection g := h.comp_over rfl

/-- Base-change stability of global sections along any `p : T ⟶ S`. -/
lemma HasGlobalSection.pullback_fst {f : X ⟶ S} (hf : HasGlobalSection f) (p : T ⟶ S) :
    HasGlobalSection (pullback.fst p f) :=
  let ⟨s, hs⟩ := hf
  ⟨TauCeti.AlgebraicGeometry.baseChangeSection f s hs (Over.mk p),
    TauCeti.AlgebraicGeometry.baseChangeSection_fst f s hs (Over.mk p)⟩

/-- `f : X ⟶ S` has a dense open section if it has a section on a dense `U : S.Opens`. -/
def HasDenseOpenSection (f : X ⟶ S) : Prop :=
  ∃ U : S.Opens, Dense (U : Set S) ∧ HasSectionOn f U

/-- Definitional equality unfolding `HasDenseOpenSection`. -/
lemma hasDenseOpenSection_def (f : X ⟶ S) :
    HasDenseOpenSection f = ∃ U : S.Opens, Dense (U : Set S) ∧ HasSectionOn f U := by rfl

/-- Logical characterization of `HasDenseOpenSection`. -/
@[grind =]
lemma hasDenseOpenSection_iff (f : X ⟶ S) :
    HasDenseOpenSection f ↔ ∃ U : S.Opens, Dense (U : Set S) ∧ HasSectionOn f U := by rfl

/-- Every morphism with a global section has a dense open section. -/
lemma HasGlobalSection.hasDenseOpenSection {f : X ⟶ S} (hf : HasGlobalSection f) :
    HasDenseOpenSection f := ⟨⊤, dense_univ, hf.hasSectionOn ⊤⟩

/-- Pushforward of `HasDenseOpenSection` along `h : X ⟶ Y` (`h ≫ g = f`). -/
lemma HasDenseOpenSection.comp_over {f : X ⟶ S} {g : Y ⟶ S} {h : X ⟶ Y}
    (hh : h ≫ g = f) (hf : HasDenseOpenSection f) : HasDenseOpenSection g :=
  let ⟨U, hUd, hUs⟩ := hf; ⟨U, hUd, hUs.comp_over hh⟩

/-- If `f ≫ g` has a dense open section, then `g` has a dense open section. -/
lemma HasDenseOpenSection.of_comp {f : X ⟶ Y} {g : Y ⟶ S} (h : HasDenseOpenSection (f ≫ g)) :
    HasDenseOpenSection g := h.comp_over rfl

/-- Over irreducible `S`, `f` has a dense open section iff it has a section on a nonempty open. -/
lemma hasDenseOpenSection_iff_exists_nonempty [IrreducibleSpace S] (f : X ⟶ S) :
    HasDenseOpenSection f ↔ ∃ U : S.Opens, Nonempty U ∧ HasSectionOn f U :=
  ⟨fun ⟨U, hUd, hUs⟩ ↦ ⟨U, nonempty_subtype.mpr hUd.nonempty, hUs⟩,
   fun ⟨U, hUne, hUs⟩ ↦ ⟨U, U.isOpen.dense (nonempty_subtype.mp hUne), hUs⟩⟩

/-- A morphism `f : X ⟶ S` has an almost global section if it admits a section over a dense open
`U : S.Opens` whose complement `(U : Set S)ᶜ` is finite. -/
def HasAlmostGlobalSection (f : X ⟶ S) : Prop :=
  ∃ U : S.Opens, Dense (U : Set S) ∧ (U : Set S)ᶜ.Finite ∧ HasSectionOn f U

/-- Definitional equality unfolding `HasAlmostGlobalSection`. -/
lemma hasAlmostGlobalSection_def (f : X ⟶ S) :
    HasAlmostGlobalSection f =
      ∃ U : S.Opens, Dense (U : Set S) ∧ (U : Set S)ᶜ.Finite ∧ HasSectionOn f U := by rfl

/-- Logical characterization of `HasAlmostGlobalSection`. -/
@[grind =]
lemma hasAlmostGlobalSection_iff (f : X ⟶ S) :
    HasAlmostGlobalSection f ↔
      ∃ U : S.Opens, Dense (U : Set S) ∧ (U : Set S)ᶜ.Finite ∧ HasSectionOn f U := by rfl

/-- Every morphism with a global section has an almost global section. -/
lemma HasGlobalSection.hasAlmostGlobalSection {f : X ⟶ S} (hf : HasGlobalSection f) :
    HasAlmostGlobalSection f := ⟨⊤, dense_univ, by simp, hf.hasSectionOn ⊤⟩

/-- Every morphism with an almost global section has a dense open section. -/
lemma HasAlmostGlobalSection.hasDenseOpenSection {f : X ⟶ S} (hf : HasAlmostGlobalSection f) :
    HasDenseOpenSection f := let ⟨U, hUd, _, hUs⟩ := hf; ⟨U, hUd, hUs⟩

/-- Pushforward of `HasAlmostGlobalSection` along `h : X ⟶ Y` (`h ≫ g = f`). -/
lemma HasAlmostGlobalSection.comp_over {f : X ⟶ S} {g : Y ⟶ S} {h : X ⟶ Y}
    (hh : h ≫ g = f) (hf : HasAlmostGlobalSection f) : HasAlmostGlobalSection g :=
  let ⟨U, hUd, hUf, hUs⟩ := hf; ⟨U, hUd, hUf, hUs.comp_over hh⟩

/-- If `f ≫ g` has an almost global section, then `g` has an almost global section. -/
lemma HasAlmostGlobalSection.of_comp {f : X ⟶ Y} {g : Y ⟶ S}
    (h : HasAlmostGlobalSection (f ≫ g)) : HasAlmostGlobalSection g := h.comp_over rfl

/-- Over an infinite irreducible scheme `S`, `f : X ⟶ S` has an almost global section iff it admits
a section on an open `U : S.Opens` with finite complement. -/
lemma hasAlmostGlobalSection_iff_exists_compl_finite [IrreducibleSpace S] [Infinite S]
    (f : X ⟶ S) :
    HasAlmostGlobalSection f ↔ ∃ U : S.Opens, (U : Set S)ᶜ.Finite ∧ HasSectionOn f U :=
  ⟨fun ⟨U, _, hUf, hUs⟩ ↦ ⟨U, hUf, hUs⟩,
   fun ⟨U, hUf, hUs⟩ ↦ ⟨U, dense_of_compl_finite hUf, hUf, hUs⟩⟩

/-- On a nonempty subsingleton `S`, `HasDenseOpenSection` is equivalent to `HasGlobalSection`. -/
lemma hasDenseOpenSection_iff_hasGlobalSection_of_subsingleton [Subsingleton S] [Nonempty S]
    (f : X ⟶ S) : HasDenseOpenSection f ↔ HasGlobalSection f := by
  refine ⟨fun ⟨U, hUd, hUs⟩ ↦ ?_, HasGlobalSection.hasDenseOpenSection⟩
  rw [dense_iff_eq_top_of_subsingleton] at hUd; subst hUd
  exact (hasGlobalSection_iff_hasSectionOn_top f).mpr hUs

/-- On a nonempty subsingleton `S`, `HasAlmostGlobalSection` is equivalent to `HasGlobalSection`. -/
lemma hasAlmostGlobalSection_iff_hasGlobalSection_of_subsingleton [Subsingleton S] [Nonempty S]
    (f : X ⟶ S) : HasAlmostGlobalSection f ↔ HasGlobalSection f :=
  ⟨fun h ↦ (hasDenseOpenSection_iff_hasGlobalSection_of_subsingleton f).mp h.hasDenseOpenSection,
    HasGlobalSection.hasAlmostGlobalSection⟩

/-- Over `Spec K` for a field `K`, `HasDenseOpenSection` is equivalent to `HasGlobalSection`. -/
lemma hasDenseOpenSection_iff_hasGlobalSection_Spec_field {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) : HasDenseOpenSection f ↔ HasGlobalSection f :=
  hasDenseOpenSection_iff_hasGlobalSection_of_subsingleton f

/-- Over `Spec K` for a field `K`, `HasAlmostGlobalSection` is equivalent to `HasGlobalSection`. -/
lemma hasAlmostGlobalSection_iff_hasGlobalSection_Spec_field {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) : HasAlmostGlobalSection f ↔ HasGlobalSection f :=
  hasAlmostGlobalSection_iff_hasGlobalSection_of_subsingleton f

/-- A morphism `f : X ⟶ S` is Zariski locally split if every `x : S` admits an open neighborhood
`U : S.Opens` over which `f` has a section. -/
def IsLocallySplit (f : X ⟶ S) : Prop := ∀ x : S, ∃ U : S.Opens, x ∈ U ∧ HasSectionOn f U

/-- Definitional equality unfolding `IsLocallySplit`. -/
lemma isLocallySplit_def (f : X ⟶ S) :
    IsLocallySplit f = ∀ x : S, ∃ U : S.Opens, x ∈ U ∧ HasSectionOn f U := by rfl

/-- Logical characterization of `IsLocallySplit`. -/
@[grind =]
lemma isLocallySplit_iff (f : X ⟶ S) :
    IsLocallySplit f ↔ ∀ x : S, ∃ U : S.Opens, x ∈ U ∧ HasSectionOn f U := by rfl

/-- Every morphism with a global section is Zariski locally split. -/
lemma HasGlobalSection.isLocallySplit {f : X ⟶ S} (hf : HasGlobalSection f) :
    IsLocallySplit f := fun x ↦ ⟨⊤, Set.mem_univ x, hf.hasSectionOn ⊤⟩

/-- Pushforward of `IsLocallySplit` along `h : X ⟶ Y` (`h ≫ g = f`). -/
lemma IsLocallySplit.comp_over {f : X ⟶ S} {g : Y ⟶ S} {h : X ⟶ Y}
    (hh : h ≫ g = f) (hf : IsLocallySplit f) : IsLocallySplit g := fun x ↦
  let ⟨U, hxU, hUs⟩ := hf x; ⟨U, hxU, hUs.comp_over hh⟩

/-- If `f ≫ g` is Zariski locally split, then `g` is Zariski locally split. -/
lemma IsLocallySplit.of_comp {f : X ⟶ Y} {g : Y ⟶ S} (h : IsLocallySplit (f ≫ g)) :
    IsLocallySplit g := h.comp_over rfl

/-- Base-change stability of Zariski local splitting along any `p : T ⟶ S`. -/
theorem IsLocallySplit.pullback_fst {f : X ⟶ S} (hf : IsLocallySplit f) (p : T ⟶ S) :
    IsLocallySplit (pullback.fst p f) := fun t ↦
  let ⟨U, hpt, hU⟩ := hf (p t); ⟨p ⁻¹ᵁ U, hpt, hU.pullback_fst p⟩

/-- On a nonempty subsingleton `S`, `IsLocallySplit` is equivalent to `HasGlobalSection`. -/
theorem isLocallySplit_iff_hasGlobalSection_of_subsingleton [Subsingleton S] [Nonempty S]
    (f : X ⟶ S) : IsLocallySplit f ↔ HasGlobalSection f := by
  refine ⟨fun h ↦ ?_, HasGlobalSection.isLocallySplit⟩
  obtain ⟨x₀⟩ := ‹Nonempty S›
  obtain ⟨U, hx₀, hUs⟩ := h x₀
  have hU : U = ⊤ := by ext x; simpa [Subsingleton.elim x x₀] using hx₀
  exact (hasGlobalSection_iff_hasSectionOn_top f).mpr (hU ▸ hUs)

/-- Over a nonempty subsingleton scheme `S`, global, Zariski-local, almost-global, and dense-open
solvability of `f : X ⟶ S` are all equivalent. -/
theorem tfae_solvability_of_subsingleton [Subsingleton S] [Nonempty S] (f : X ⟶ S) :
    List.TFAE
      [HasGlobalSection f, IsLocallySplit f, HasAlmostGlobalSection f, HasDenseOpenSection f] := by
  tfae_have 1 ↔ 2 := (isLocallySplit_iff_hasGlobalSection_of_subsingleton f).symm
  tfae_have 1 ↔ 3 := (hasAlmostGlobalSection_iff_hasGlobalSection_of_subsingleton f).symm
  tfae_have 1 ↔ 4 := (hasDenseOpenSection_iff_hasGlobalSection_of_subsingleton f).symm
  tfae_finish

/-- Over `Spec K` for a field `K`, `IsLocallySplit` is equivalent to `HasGlobalSection`. -/
theorem isLocallySplit_iff_hasGlobalSection_Spec_field {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) : IsLocallySplit f ↔ HasGlobalSection f :=
  isLocallySplit_iff_hasGlobalSection_of_subsingleton f

/-- Over `Spec K` for a field `K`, global, Zariski-local, almost-global, and dense-open solvability
of `f : X ⟶ Spec (.of K)` are all equivalent. -/
theorem tfae_solvability_Spec_field {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) :
    List.TFAE
      [HasGlobalSection f, IsLocallySplit f, HasAlmostGlobalSection f, HasDenseOpenSection f] :=
  tfae_solvability_of_subsingleton f

/-- On a compact base `S`, a Zariski locally split morphism `f : X ⟶ S` admits a finite open cover
`c : Finset S.Opens` (`⨆ U ∈ c, U = ⊤`) with a section of `f` on each `U ∈ c`. -/
lemma IsLocallySplit.exists_finset_iSup_eq_top [CompactSpace S] {f : X ⟶ S}
    (hf : IsLocallySplit f) :
    ∃ c : Finset S.Opens, ⨆ U ∈ c, U = ⊤ ∧ ∀ U ∈ c, HasSectionOn f U := by
  classical
  choose U hxU hPU using hf
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : S ↦ (U x : Set S))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨t.image U, eq_top_iff.mpr fun x _ ↦ ?_, fun V hV ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨U y, TopologicalSpace.Opens.mem_iSup.mpr ⟨Finset.mem_image_of_mem U hy, hxy⟩⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hV; exact hPU x

/-- If `S` admits a finite open cover `c : Finset S.Opens` (`⨆ U ∈ c, U = ⊤`) with a section of
`f : X ⟶ S` on each `U ∈ c`, then `f` is Zariski locally split. -/
theorem isLocallySplit_of_exists_finset_iSup_eq_top {f : X ⟶ S}
    (h : ∃ c : Finset S.Opens, ⨆ U ∈ c, U = ⊤ ∧ ∀ U ∈ c, HasSectionOn f U) :
    IsLocallySplit f := fun x ↦ by
  obtain ⟨c, htop, hc⟩ := h
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp (htop.symm ▸ trivial : x ∈ ⨆ U ∈ c, U)
  obtain ⟨hUc, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp hxU
  exact ⟨U, hxU, hc U hUc⟩

/-- On a compact base `S`, `f : X ⟶ S` is Zariski locally split iff `S` admits a finite open cover
`c : Finset S.Opens` (`⨆ U ∈ c, U = ⊤`) with a section of `f` on each `U ∈ c`. -/
theorem isLocallySplit_iff_exists_finset_iSup_eq_top [CompactSpace S] (f : X ⟶ S) :
    IsLocallySplit f ↔ ∃ c : Finset S.Opens, ⨆ U ∈ c, U = ⊤ ∧ ∀ U ∈ c, HasSectionOn f U :=
  ⟨IsLocallySplit.exists_finset_iSup_eq_top, isLocallySplit_of_exists_finset_iSup_eq_top⟩

end SectionCalculus

section Gluing

variable {ι : Type*} {X S : Scheme.{u}}

private noncomputable abbrev openCoverOfSupEqTop (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤) :
    S.OpenCover where
  I₀ := ι; X i := U i; f i := (U i).ι; mem₀ := (S.openCoverOfIsOpenCover U hU).mem₀

private lemma pullback_compat_of_inf_compat (U : ι → S.Opens) (s : ∀ i, (U i).toScheme ⟶ X)
    (hcompat : ∀ i j, S.homOfLE inf_le_left ≫ s i = S.homOfLE inf_le_right ≫ s j) (i j : ι) :
    pullback.fst (U i).ι (U j).ι ≫ s i = pullback.snd (U i).ι (U j).ι ≫ s j := by
  rw [← cancel_epi (isPullback_opens_inf (U i) (U j)).isoPullback.hom,
    IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
  exact hcompat i j

/-- Glues a family of morphisms `s : ∀ i, (U i).toScheme ⟶ X` over an open cover `⨆ i, U i = ⊤`
of `S` that agree on pairwise intersections `U i ⊓ U j` into a global morphism `S ⟶ X`. -/
noncomputable def glueSections (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i, (U i).toScheme ⟶ X)
    (hcompat : ∀ i j, S.homOfLE inf_le_left ≫ s i = S.homOfLE inf_le_right ≫ s j) : S ⟶ X :=
  (openCoverOfSupEqTop U hU).glueMorphisms s (pullback_compat_of_inf_compat U s hcompat)

/-- Definitional equality unfolding `glueSections`. -/
lemma glueSections_def (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i, (U i).toScheme ⟶ X)
    (hcompat : ∀ i j, S.homOfLE inf_le_left ≫ s i = S.homOfLE inf_le_right ≫ s j) :
    glueSections U hU s hcompat =
      (S.openCoverOfIsOpenCover U hU).glueMorphisms s (fun i j ↦ by
        dsimp [Scheme.openCoverOfIsOpenCover]
        rw [← cancel_epi (isPullback_opens_inf (U i) (U j)).isoPullback.hom,
          IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
        exact hcompat i j) := by rfl

/-- Restricting `glueSections U hU s hcompat` to any member `U i` of the cover recovers `s i`. -/
@[reassoc (attr := simp)]
lemma ι_glueSections (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤) (s : ∀ i, (U i).toScheme ⟶ X)
    (hcompat : ∀ i j, S.homOfLE inf_le_left ≫ s i = S.homOfLE inf_le_right ≫ s j) (i : ι) :
    (U i).ι ≫ glueSections U hU s hcompat = s i :=
  (openCoverOfSupEqTop U hU).ι_glueMorphisms s (pullback_compat_of_inf_compat U s hcompat) i

/-- Uniqueness of the glued morphism: any `g : S ⟶ X` restricting to `s i` on each `U i` equals
`glueSections U hU s hcompat`. -/
lemma glueSections_unique (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤) (s : ∀ i, (U i).toScheme ⟶ X)
    (hcompat : ∀ i j, S.homOfLE inf_le_left ≫ s i = S.homOfLE inf_le_right ≫ s j)
    {g : S ⟶ X} (hg : ∀ i, (U i).ι ≫ g = s i) : g = glueSections U hU s hcompat :=
  (openCoverOfSupEqTop U hU).hom_ext _ _ fun i ↦ (hg i).trans (ι_glueSections U hU s hcompat i).symm

/-- When each `s i` is a section of `f` on `U i`, `glueSections` is a global section of `f`. -/
@[reassoc]
lemma glueSections_comp_eq_id (f : X ⟶ S) (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i, (U i).toScheme ⟶ X) (hs : ∀ i, IsSectionOn f (U i) (s i))
    (hcompat : ∀ i j, S.homOfLE inf_le_left ≫ s i = S.homOfLE inf_le_right ≫ s j) :
    glueSections U hU s hcompat ≫ f = 𝟙 S :=
  (openCoverOfSupEqTop U hU).hom_ext _ _ fun i ↦ by
    change (U i).ι ≫ glueSections U hU s hcompat ≫ f = (U i).ι ≫ 𝟙 S
    rw [ι_glueSections_assoc, (hs i).comp_eq, Category.comp_id]

/-- Compatible open sections `s i` of `f : X ⟶ S` over `⨆ i, U i = ⊤` glue to a unique global
morphism `g : S ⟶ X` restricting to each `s i`, and `g ≫ f = 𝟙 S`. -/
theorem existsUnique_section_of_iSup_eq_top (f : X ⟶ S) (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i, (U i).toScheme ⟶ X) (hs : ∀ i, IsSectionOn f (U i) (s i))
    (hcompat : ∀ i j, S.homOfLE inf_le_left ≫ s i = S.homOfLE inf_le_right ≫ s j) :
    ∃! g : S ⟶ X, (∀ i, (U i).ι ≫ g = s i) ∧ g ≫ f = 𝟙 S :=
  ⟨glueSections U hU s hcompat,
    ⟨ι_glueSections U hU s hcompat, glueSections_comp_eq_id f U hU s hs hcompat⟩,
    fun _ hg ↦ glueSections_unique U hU s hcompat hg.1⟩

/-- Pairwise compatible open sections of `f : X ⟶ S` over `⨆ i, U i = ⊤` yield a global section. -/
theorem hasGlobalSection_of_iSup_eq_top (f : X ⟶ S) (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i, (U i).toScheme ⟶ X) (hs : ∀ i, IsSectionOn f (U i) (s i))
    (hcompat : ∀ i j, S.homOfLE inf_le_left ≫ s i = S.homOfLE inf_le_right ≫ s j) :
    HasGlobalSection f :=
  ⟨glueSections U hU s hcompat, glueSections_comp_eq_id f U hU s hs hcompat⟩

private lemma isDominant_fromSpecStalk_genericPoint [IrreducibleSpace S] :
    IsDominant (S.fromSpecStalk (genericPoint S)) := by
  constructor
  rw [denseRange_iff_closure_range, Scheme.range_fromSpecStalk, Set.eq_univ_iff_forall]
  intro y
  have hmem : genericPoint S ∈ {z : S | z ⤳ genericPoint S} := specializes_rfl
  have hcl := closure_mono (Set.singleton_subset_iff.mpr hmem)
  rw [(genericPoint_spec S).def] at hcl; exact hcl (Set.mem_univ y)

private lemma isDominant_fromSpecStalkOfMem_genericPoint [IsIntegral S] (V : S.Opens) [Nonempty V]
    (hη : genericPoint S ∈ V) : IsDominant (V.fromSpecStalkOfMem (genericPoint S) hη) := by
  constructor
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]; intro y
  obtain ⟨z, hz⟩ : genericPoint S ∈ Set.range (S.fromSpecStalk (genericPoint S)) := by
    rw [Scheme.range_fromSpecStalk]; exact specializes_rfl
  have hgen : genericPoint V.toScheme ∈ Set.range (V.fromSpecStalkOfMem (genericPoint S) hη) :=
    ⟨z, V.ι.isOpenEmbedding.injective <| by
      rw [← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι, hz,
        genericPoint_eq_of_isOpenImmersion V.ι]⟩
  have hcl := closure_mono (Set.singleton_subset_iff.mpr hgen)
  rw [(genericPoint_spec V.toScheme).def] at hcl; exact hcl (Set.mem_univ y)

/-- Over an integral scheme `S`, open sections `s i` of a separated morphism `f : X ⟶ S` inducing
the same generic-stalk morphism `φ` whenever `genericPoint S ∈ U i` agree on all `U i ⊓ U j`. -/
lemma IsSectionOn.homOfLE_comp_eq_of_fromSpecStalkOfMem_eq [IsIntegral S] {f : X ⟶ S}
    [IsSeparated f] {U : ι → S.Opens} {s : ∀ i, (U i).toScheme ⟶ X}
    (hs : ∀ i, IsSectionOn f (U i) (s i)) {φ : Spec (S.presheaf.stalk (genericPoint S)) ⟶ X}
    (hφ : ∀ (i : ι) (hη : genericPoint S ∈ U i),
      (U i).fromSpecStalkOfMem (genericPoint S) hη ≫ s i = φ) (i j : ι) :
    S.homOfLE inf_le_left ≫ s i = S.homOfLE inf_le_right ≫ s j := by
  let V : S.Opens := U i ⊓ U j
  by_cases hV : Nonempty V
  · have hηV : genericPoint S ∈ V :=
      ((genericPoint_spec S).mem_open_set_iff V.isOpen).mpr (by simpa using hV)
    have : IsDominant (V.fromSpecStalkOfMem (genericPoint S) hηV) :=
      isDominant_fromSpecStalkOfMem_genericPoint V hηV
    have hli : V.fromSpecStalkOfMem (genericPoint S) hηV ≫ S.homOfLE inf_le_left =
        (U i).fromSpecStalkOfMem (genericPoint S) hηV.1 := by
      rw [← cancel_mono (U i).ι, Category.assoc, Scheme.homOfLE_ι,
        Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι]
    have hlj : V.fromSpecStalkOfMem (genericPoint S) hηV ≫ S.homOfLE inf_le_right =
        (U j).fromSpecStalkOfMem (genericPoint S) hηV.2 := by
      rw [← cancel_mono (U j).ι, Category.assoc, Scheme.homOfLE_ι,
        Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι]
    refine ext_of_isDominant_of_isSeparated f ?_
      (V.fromSpecStalkOfMem (genericPoint S) hηV) ?_
    · rw [Category.assoc, (hs i).comp_eq, Scheme.homOfLE_ι, Category.assoc, (hs j).comp_eq,
        Scheme.homOfLE_ι]
    · rw [← Category.assoc, hli, hφ i hηV.1, ← Category.assoc, hlj, hφ j hηV.2]
  · exact Scheme.hom_ext_of_forall _ _ fun x ↦ False.elim (hV ⟨x⟩)

/-- Over an integral scheme `S`, two global sections of a separated morphism `f : X ⟶ S` are equal
as soon as they agree at `genericPoint S`. -/
theorem section_eq_of_fromSpecStalk_genericPoint_eq [IsIntegral S] {f : X ⟶ S} [IsSeparated f]
    {g₁ g₂ : S ⟶ X} (hg₁ : g₁ ≫ f = 𝟙 S) (hg₂ : g₂ ≫ f = 𝟙 S)
    (hgen : S.fromSpecStalk (genericPoint S) ≫ g₁ = S.fromSpecStalk (genericPoint S) ≫ g₂) :
    g₁ = g₂ :=
  have : IsDominant (S.fromSpecStalk (genericPoint S)) := isDominant_fromSpecStalk_genericPoint
  ext_of_isDominant_of_isSeparated f (hg₁.trans hg₂.symm) (S.fromSpecStalk (genericPoint S)) hgen

/-- Over an integral scheme `S`, when open sections `s i` of a separated morphism `f : X ⟶ S` over
`⨆ i, U i = ⊤` induce a common generic-stalk morphism `φ`, the glued section induces `φ`. -/
@[reassoc]
theorem fromSpecStalk_genericPoint_glueSections [IsIntegral S] {f : X ⟶ S} [IsSeparated f]
    (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤) (s : ∀ i, (U i).toScheme ⟶ X)
    (hs : ∀ i, IsSectionOn f (U i) (s i)) (φ : Spec (S.presheaf.stalk (genericPoint S)) ⟶ X)
    (hφ : ∀ (i : ι) (hη : genericPoint S ∈ U i),
      (U i).fromSpecStalkOfMem (genericPoint S) hη ≫ s i = φ) :
    S.fromSpecStalk (genericPoint S) ≫
      glueSections U hU s (IsSectionOn.homOfLE_comp_eq_of_fromSpecStalkOfMem_eq hs hφ) = φ := by
  obtain ⟨i₀, hη₀⟩ :=
    TopologicalSpace.Opens.mem_iSup.mp (hU.symm ▸ trivial : genericPoint S ∈ ⨆ i, U i)
  rw [← (U i₀).fromSpecStalkOfMem_ι (genericPoint S) hη₀, Category.assoc,
    ι_glueSections, hφ i₀ hη₀]

/-- **Separated generic gluing with open restrictions**: over an integral scheme `S`, open sections
`s i` of a separated morphism `f : X ⟶ S` over `⨆ i, U i = ⊤` agreeing with `φ` at `genericPoint S`
glue to a unique `g : S ⟶ X` restricting to each `s i`, splitting `f`, and inducing `φ`. -/
theorem existsUnique_section_restrict_and_fromSpecStalk_eq [IsIntegral S] (f : X ⟶ S)
    [IsSeparated f] (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤) (s : ∀ i, (U i).toScheme ⟶ X)
    (hs : ∀ i, IsSectionOn f (U i) (s i)) (φ : Spec (S.presheaf.stalk (genericPoint S)) ⟶ X)
    (hφ : ∀ (i : ι) (hη : genericPoint S ∈ U i),
      (U i).fromSpecStalkOfMem (genericPoint S) hη ≫ s i = φ) :
    ∃! g : S ⟶ X,
      (∀ i, (U i).ι ≫ g = s i) ∧ g ≫ f = 𝟙 S ∧ S.fromSpecStalk (genericPoint S) ≫ g = φ :=
  let hcompat := IsSectionOn.homOfLE_comp_eq_of_fromSpecStalkOfMem_eq hs hφ
  ⟨glueSections U hU s hcompat,
    ⟨ι_glueSections U hU s hcompat, glueSections_comp_eq_id f U hU s hs hcompat,
      fromSpecStalk_genericPoint_glueSections U hU s hs φ hφ⟩,
    fun _ hg ↦ glueSections_unique U hU s hcompat hg.1⟩

/-- **Separated generic gluing**: over an integral scheme `S`, open sections `s i` of a separated
morphism `f : X ⟶ S` over `⨆ i, U i = ⊤` agreeing with `φ` at `genericPoint S` yield a unique
global section `g : S ⟶ X` with `g ≫ f = 𝟙 S` and `S.fromSpecStalk (genericPoint S) ≫ g = φ`. -/
theorem existsUnique_section_of_fromSpecStalkOfMem_eq [IsIntegral S] (f : X ⟶ S) [IsSeparated f]
    (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤) (s : ∀ i, (U i).toScheme ⟶ X)
    (hs : ∀ i, IsSectionOn f (U i) (s i)) (φ : Spec (S.presheaf.stalk (genericPoint S)) ⟶ X)
    (hφ : ∀ (i : ι) (hη : genericPoint S ∈ U i),
      (U i).fromSpecStalkOfMem (genericPoint S) hη ≫ s i = φ) :
    ∃! g : S ⟶ X, g ≫ f = 𝟙 S ∧ S.fromSpecStalk (genericPoint S) ≫ g = φ :=
  let hcompat := IsSectionOn.homOfLE_comp_eq_of_fromSpecStalkOfMem_eq hs hφ
  let hgf := glueSections_comp_eq_id f U hU s hs hcompat
  let hgφ := fromSpecStalk_genericPoint_glueSections U hU s hs φ hφ
  ⟨glueSections U hU s hcompat, ⟨hgf, hgφ⟩, fun _ ⟨hg'f, hg'φ⟩ ↦
    section_eq_of_fromSpecStalk_genericPoint_eq hg'f hgf (hg'φ.trans hgφ.symm)⟩

/-- Under the hypotheses of `existsUnique_section_of_fromSpecStalkOfMem_eq`, `f` splits. -/
theorem hasGlobalSection_of_fromSpecStalkOfMem_eq [IsIntegral S] (f : X ⟶ S) [IsSeparated f]
    (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤) (s : ∀ i, (U i).toScheme ⟶ X)
    (hs : ∀ i, IsSectionOn f (U i) (s i)) (φ : Spec (S.presheaf.stalk (genericPoint S)) ⟶ X)
    (hφ : ∀ (i : ι) (hη : genericPoint S ∈ U i),
      (U i).fromSpecStalkOfMem (genericPoint S) hη ≫ s i = φ) : HasGlobalSection f :=
  let ⟨g, ⟨hgf, _⟩, _⟩ := existsUnique_section_of_fromSpecStalkOfMem_eq f U hU s hs φ hφ; ⟨g, hgf⟩

end Gluing

section AffineDictionary

/-- Canonical bijection between global sections of
`Spec.algebraMap R A : Spec (.of A) ⟶ Spec (.of R)` and `R`-algebra retractions `A →ₐ[R] R`. -/
noncomputable def globalSectionSpecAlgebraMapEquivAlgHom (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] :
    {s : Spec (.of R) ⟶ Spec (.of A) // s ≫ Spec.algebraMap R A = 𝟙 (Spec (.of R))} ≃
      (A →ₐ[R] R) :=
  (Equiv.subtypeEquivRight fun s ↦ by
    rw [Scheme.Hom.isOver_iff, specOverSpec_over, specOverSpec_over]; simp).trans
    TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom

/-- Explicit formula for `globalSectionSpecAlgebraMapEquivAlgHom` via `specOverHomEquivAlgHom`. -/
lemma globalSectionSpecAlgebraMapEquivAlgHom_def (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A]
    (s : {s : Spec (.of R) ⟶ Spec (.of A) // s ≫ Spec.algebraMap R A = 𝟙 (Spec (.of R))}) :
    globalSectionSpecAlgebraMapEquivAlgHom R A s =
      TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom
        ⟨s.1, by
          rw [Scheme.Hom.isOver_iff, specOverSpec_over, specOverSpec_over]
          simpa using s.2⟩ := by rfl

/-- The inverse of `globalSectionSpecAlgebraMapEquivAlgHom` applies `Spec.map`. -/
@[simp]
theorem coe_globalSectionSpecAlgebraMapEquivAlgHom_symm_apply {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] (φ : A →ₐ[R] R) :
    ((globalSectionSpecAlgebraMapEquivAlgHom R A).symm φ).1 =
      Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  exact TauCeti.AlgebraicGeometry.coe_specOverHomEquivAlgHom_symm_apply φ

/-- Applying `Spec.map` to `globalSectionSpecAlgebraMapEquivAlgHom R A s` recovers `s`. -/
@[simp]
theorem spec_map_globalSectionSpecAlgebraMapEquivAlgHom {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A]
    (s : {s : Spec (.of R) ⟶ Spec (.of A) // s ≫ Spec.algebraMap R A = 𝟙 (Spec (.of R))}) :
    Spec.map (CommRingCat.ofHom (globalSectionSpecAlgebraMapEquivAlgHom R A s : A →+* R)) =
      s.1 := by
  rw [← AlgHom.toRingHom_eq_coe, ← coe_globalSectionSpecAlgebraMapEquivAlgHom_symm_apply,
    Equiv.symm_apply_apply]

/-- `Spec.algebraMap R A` admits a global section iff `Nonempty (A →ₐ[R] R)`. -/
theorem hasGlobalSection_Spec_algebraMap_iff {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] : HasGlobalSection (Spec.algebraMap R A) ↔ Nonempty (A →ₐ[R] R) :=
  nonempty_subtype.symm.trans (globalSectionSpecAlgebraMapEquivAlgHom R A).nonempty_congr

/-- Canonical bijection between open sections of `Spec.algebraMap R A` over the basic open
`PrimeSpectrum.basicOpen r` and `R`-algebra homomorphisms `A →ₐ[R] Localization.Away r`. -/
noncomputable def sectionOnBasicOpenSpecAlgebraMapEquivAlgHom {R : Type u} (A : Type u)
    [CommRing R] [CommRing A] [Algebra R A] (r : R) :
    {s : @Scheme.Opens.toScheme (Spec (.of R)) (PrimeSpectrum.basicOpen r) ⟶ Spec (.of A) //
      IsSectionOn (Spec.algebraMap R A) (PrimeSpectrum.basicOpen r) s} ≃
      (A →ₐ[R] Localization.Away r) :=
  let U : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen r
  let e : U.toScheme ≅ Spec (.of (Localization.Away r)) := basicOpenIsoSpecAway (R := .of R) r
  ({ toFun s := ⟨e.inv ≫ s.1, by
      rw [Scheme.Hom.isOver_iff, specOverSpec_over, specOverSpec_over, Category.assoc,
        s.2.comp_eq, ← basicOpenIsoSpecAway_hom_SpecMap (R := .of R) r, Iso.inv_hom_id_assoc]⟩
     invFun s' := ⟨e.hom ≫ s'.1, by
      have hOver := s'.2
      rw [Scheme.Hom.isOver_iff, specOverSpec_over, specOverSpec_over] at hOver
      rw [isSectionOn_iff, Category.assoc, hOver]
      exact basicOpenIsoSpecAway_hom_SpecMap (R := .of R) r⟩
     left_inv s := Subtype.ext (e.hom_inv_id_assoc s.1)
     right_inv s' := Subtype.ext (e.inv_hom_id_assoc s'.1) } :
    {s : U.toScheme ⟶ Spec (.of A) // IsSectionOn (Spec.algebraMap R A) U s} ≃
      {s' : Spec (.of (Localization.Away r)) ⟶ Spec (.of A) // s'.IsOver (Spec (.of R))}).trans
    TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom

/-- Explicit formula for `sectionOnBasicOpenSpecAlgebraMapEquivAlgHom`. -/
lemma sectionOnBasicOpenSpecAlgebraMapEquivAlgHom_def {R : Type u} (A : Type u) [CommRing R]
    [CommRing A] [Algebra R A] (r : R)
    (s : {s : @Scheme.Opens.toScheme (Spec (.of R)) (PrimeSpectrum.basicOpen r) ⟶ Spec (.of A) //
      IsSectionOn (Spec.algebraMap R A) (PrimeSpectrum.basicOpen r) s}) :
    sectionOnBasicOpenSpecAlgebraMapEquivAlgHom A r s =
      TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom
        ⟨(basicOpenIsoSpecAway (R := .of R) r).inv ≫ s.1, by
          rw [Scheme.Hom.isOver_iff, specOverSpec_over, specOverSpec_over, Category.assoc,
            s.2.comp_eq, ← basicOpenIsoSpecAway_hom_SpecMap (R := .of R) r,
            Iso.inv_hom_id_assoc]⟩ := by rfl

/-- The inverse of `sectionOnBasicOpenSpecAlgebraMapEquivAlgHom` precomposes `Spec.map φ` with
`(basicOpenIsoSpecAway r).hom`. -/
@[simp]
theorem coe_sectionOnBasicOpenSpecAlgebraMapEquivAlgHom_symm_apply {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] (r : R) (φ : A →ₐ[R] Localization.Away r) :
    ((sectionOnBasicOpenSpecAlgebraMapEquivAlgHom A r).symm φ).1 =
      (basicOpenIsoSpecAway (R := .of R) r).hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  change (basicOpenIsoSpecAway (R := .of R) r).hom ≫
    (TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom.symm φ).1 =
      (basicOpenIsoSpecAway (R := .of R) r).hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
  rw [TauCeti.AlgebraicGeometry.coe_specOverHomEquivAlgHom_symm_apply, AlgHom.toRingHom_eq_coe]

/-- Applying `Spec.map` to `sectionOnBasicOpenSpecAlgebraMapEquivAlgHom A r s` recovers
`(basicOpenIsoSpecAway r).inv ≫ s`. -/
@[simp]
theorem spec_map_sectionOnBasicOpenSpecAlgebraMapEquivAlgHom {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] (r : R)
    (s : {s : @Scheme.Opens.toScheme (Spec (.of R)) (PrimeSpectrum.basicOpen r) ⟶ Spec (.of A) //
      IsSectionOn (Spec.algebraMap R A) (PrimeSpectrum.basicOpen r) s}) :
    Spec.map (CommRingCat.ofHom
      (sectionOnBasicOpenSpecAlgebraMapEquivAlgHom A r s : A →+* Localization.Away r)) =
      (basicOpenIsoSpecAway (R := .of R) r).inv ≫ s.1 := by
  rw [sectionOnBasicOpenSpecAlgebraMapEquivAlgHom_def,
    TauCeti.AlgebraicGeometry.spec_map_specOverHomEquivAlgHom]

/-- `Spec.algebraMap R A` admits a section on `PrimeSpectrum.basicOpen r` iff
`Nonempty (A →ₐ[R] Localization.Away r)`. -/
theorem hasSectionOn_basicOpen_Spec_algebraMap_iff {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (r : R) :
    HasSectionOn (Spec.algebraMap R A) (PrimeSpectrum.basicOpen r) ↔
      Nonempty (A →ₐ[R] Localization.Away r) :=
  nonempty_subtype.symm.trans (sectionOnBasicOpenSpecAlgebraMapEquivAlgHom A r).nonempty_congr

/-- The identity `R`-algebra morphism `Spec.algebraMap R R` always admits a global section. -/
theorem hasGlobalSection_Spec_algebraMap_self (R : Type u) [CommRing R] :
    HasGlobalSection (Spec.algebraMap R R) :=
  (hasGlobalSection_Spec_algebraMap_iff (R := R) (A := R)).mpr ⟨AlgHom.id R R⟩

end AffineDictionary

section HierarchySeparations

private lemma prime_int_two : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two

private abbrev basicOpenSpec {R : Type u} [CommRing R] (r : R) : (Spec (.of R)).Opens :=
  PrimeSpectrum.basicOpen r

private lemma dense_basicOpen_of_ne_zero (R : Type u) [CommRing R] [IsDomain R] (r : R)
    (hr : r ≠ 0) : Dense (basicOpenSpec r : Set (Spec (.of R))) :=
  (basicOpenSpec r).isOpen.dense
    ⟨(⊥ : PrimeSpectrum R), by change r ∉ (⊥ : Ideal R); simpa using hr⟩

private lemma compl_basicOpen_finite_of_prime_int {p : ℤ} (hp : Prime p) :
    (basicOpenSpec p : Set (Spec (.of ℤ)))ᶜ.Finite := by
  refine Set.Subsingleton.finite fun x hx y hy ↦ PrimeSpectrum.ext ?_
  have hmax : (Ideal.span {p}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have h1 : Ideal.span {p} = x.asIdeal :=
    hmax.eq_of_le x.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem x.asIdeal).mpr (not_not.mp hx))
  have h2 : Ideal.span {p} = y.asIdeal :=
    hmax.eq_of_le y.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem y.asIdeal).mpr (not_not.mp hy))
  exact h1.symm.trans h2

/-- The affine line `Spec (ℤ[X])` over `ℤ` is nontrivial. -/
theorem nontrivial_Spec_polynomial_int : Nontrivial (Spec (.of (Polynomial ℤ))) :=
  Scheme.nontrivial_spec_polynomial ℤ

/-- `Spec (ℤ[1/2]) ⟶ Spec ℤ` admits an almost global section over `D(2) = Spec ℤ \ {(2)}`. -/
theorem hasAlmostGlobalSection_Spec_algebraMap_int_away_two :
    HasAlmostGlobalSection (Spec.algebraMap ℤ (Localization.Away (2 : ℤ))) :=
  ⟨PrimeSpectrum.basicOpen (2 : ℤ), dense_basicOpen_of_ne_zero ℤ 2 (by decide),
    compl_basicOpen_finite_of_prime_int prime_int_two,
    (hasSectionOn_basicOpen_Spec_algebraMap_iff (2 : ℤ)).mpr
      ⟨AlgHom.id ℤ (Localization.Away (2 : ℤ))⟩⟩

/-- `Spec (ℤ[1/2]) ⟶ Spec ℤ` admits no global section. -/
theorem not_hasGlobalSection_Spec_algebraMap_int_away_two :
    ¬ HasGlobalSection (Spec.algebraMap ℤ (Localization.Away (2 : ℤ))) := by
  rw [hasGlobalSection_Spec_algebraMap_iff]; rintro ⟨φ⟩
  have hmul : (2 : Localization.Away (2 : ℤ)) *
      IsLocalization.Away.invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ) = 1 := by
    simpa using IsLocalization.Away.mul_invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ)
  have happ := congrArg φ hmul
  rw [map_mul, map_ofNat, map_one] at happ; omega

/-- `Spec (ℤ[1/2]) ⟶ Spec ℤ` is not Zariski locally split around `(2)`. -/
theorem not_isLocallySplit_Spec_algebraMap_int_away_two :
    ¬ IsLocallySplit (Spec.algebraMap ℤ (Localization.Away (2 : ℤ))) := by
  intro hloc
  let x₂ : Spec (.of ℤ) :=
    ⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime prime_int_two.ne_zero).mpr prime_int_two⟩
  obtain ⟨U, hx₂, s, hs⟩ := hloc x₂
  let y := s (⟨x₂, hx₂⟩ : U.toScheme)
  have hyx : Spec.algebraMap ℤ (Localization.Away (2 : ℤ)) y = x₂ := hs.apply_eq ⟨x₂, hx₂⟩
  have hmem : algebraMap ℤ (Localization.Away (2 : ℤ)) 2 ∈ y.asIdeal := by
    change (2 : ℤ) ∈ (Spec.algebraMap ℤ (Localization.Away (2 : ℤ)) y).asIdeal
    exact hyx ▸ Ideal.mem_span_singleton_self (2 : ℤ)
  exact y.isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem y.asIdeal hmem (IsLocalization.Away.algebraMap_isUnit (2 : ℤ)))

/-- `Spec (ℤ[1/2] × ℤ[1/3]) ⟶ Spec ℤ` is Zariski locally split over `D(2) ∪ D(3)`. -/
theorem isLocallySplit_Spec_algebraMap_int_away_two_prod_three :
    IsLocallySplit
      (Spec.algebraMap ℤ (Localization.Away (2 : ℤ) × Localization.Away (3 : ℤ))) := by
  intro x
  by_cases h2 : (2 : ℤ) ∉ x.asIdeal
  · exact ⟨PrimeSpectrum.basicOpen (2 : ℤ), h2,
      (hasSectionOn_basicOpen_Spec_algebraMap_iff (2 : ℤ)).mpr
        ⟨AlgHom.fst ℤ (Localization.Away (2 : ℤ)) (Localization.Away (3 : ℤ))⟩⟩
  · have h2mem : (2 : ℤ) ∈ x.asIdeal := not_not.mp h2
    have h3 : (3 : ℤ) ∉ x.asIdeal := fun h3mem ↦
      x.isPrime.ne_top (x.asIdeal.eq_top_iff_one.mpr (by simpa using x.asIdeal.sub_mem h3mem h2mem))
    exact ⟨PrimeSpectrum.basicOpen (3 : ℤ), h3,
      (hasSectionOn_basicOpen_Spec_algebraMap_iff (3 : ℤ)).mpr
        ⟨AlgHom.snd ℤ (Localization.Away (2 : ℤ)) (Localization.Away (3 : ℤ))⟩⟩

/-- `Spec (ℤ[1/2] × ℤ[1/3]) ⟶ Spec ℤ` admits an almost global section over `D(2)`. -/
theorem hasAlmostGlobalSection_Spec_algebraMap_int_away_two_prod_three :
    HasAlmostGlobalSection
      (Spec.algebraMap ℤ (Localization.Away (2 : ℤ) × Localization.Away (3 : ℤ))) :=
  ⟨PrimeSpectrum.basicOpen (2 : ℤ), dense_basicOpen_of_ne_zero ℤ 2 (by decide),
    compl_basicOpen_finite_of_prime_int prime_int_two,
    (hasSectionOn_basicOpen_Spec_algebraMap_iff (2 : ℤ)).mpr
      ⟨AlgHom.fst ℤ (Localization.Away (2 : ℤ)) (Localization.Away (3 : ℤ))⟩⟩

/-- `Spec (ℤ[1/2] × ℤ[1/3]) ⟶ Spec ℤ` admits no global section, separating `IsLocallySplit` and
`HasAlmostGlobalSection` jointly from `HasGlobalSection`. -/
theorem not_hasGlobalSection_Spec_algebraMap_int_away_two_prod_three :
    ¬ HasGlobalSection
      (Spec.algebraMap ℤ (Localization.Away (2 : ℤ) × Localization.Away (3 : ℤ))) := by
  rw [hasGlobalSection_Spec_algebraMap_iff]; rintro ⟨φ⟩
  let A₂ := Localization.Away (2 : ℤ); let A₃ := Localization.Away (3 : ℤ)
  let e : A₂ × A₃ := (1, 0)
  have he : e * e = e := by ext <;> simp [e]
  have hφe : φ e * (φ e - 1) = 0 := by
    calc φ e * (φ e - 1) = φ e * φ e - φ e := mul_sub_one (φ e) (φ e)
      _ = φ (e * e) - φ e := by rw [← map_mul]
      _ = 0 := by rw [he, sub_self]
  rcases mul_eq_zero.mp hφe with h0 | h1
  · let v : A₂ × A₃ := (0, IsLocalization.Away.invSelf (S := A₃) (3 : ℤ))
    have hv : (3 : A₂ × A₃) * v = 1 - e := by
      ext; · simp [v, e]
      · simpa [v, e] using IsLocalization.Away.mul_invSelf (S := A₃) (3 : ℤ)
    have happ := congrArg φ hv
    rw [map_mul, map_ofNat, map_sub, map_one, h0, sub_zero] at happ; omega
  · have hφ1 : φ e = 1 := sub_eq_zero.mp h1
    let u : A₂ × A₃ := (IsLocalization.Away.invSelf (S := A₂) (2 : ℤ), 0)
    have hu : (2 : A₂ × A₃) * u = e := by
      ext; · simpa [u, e] using IsLocalization.Away.mul_invSelf (S := A₂) (2 : ℤ)
      · simp [u, e]
    have happ := congrArg φ hu
    rw [map_mul, map_ofNat, hφ1] at happ; omega

/-- `Spec (ℤ[X][1/X]) ⟶ Spec (ℤ[X])` admits a dense open section over `D(X)`. -/
theorem hasDenseOpenSection_Spec_algebraMap_polynomial_int_away_X :
    HasDenseOpenSection
      (Spec.algebraMap (Polynomial ℤ) (Localization.Away (Polynomial.X : Polynomial ℤ))) :=
  ⟨PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℤ),
    dense_basicOpen_of_ne_zero (Polynomial ℤ) Polynomial.X Polynomial.X_ne_zero,
    (hasSectionOn_basicOpen_Spec_algebraMap_iff (Polynomial.X : Polynomial ℤ)).mpr
      ⟨AlgHom.id (Polynomial ℤ) (Localization.Away (Polynomial.X : Polynomial ℤ))⟩⟩

/-- `Spec (ℤ[X][1/X]) ⟶ Spec (ℤ[X])` admits no almost global section because its image misses the
infinitely many maximal ideals `(p, X)` for rational primes `p`. -/
theorem not_hasAlmostGlobalSection_Spec_algebraMap_polynomial_int_away_X :
    ¬ HasAlmostGlobalSection
      (Spec.algebraMap (Polynomial ℤ) (Localization.Away (Polynomial.X : Polynomial ℤ))) := by
  rintro ⟨U, -, hUfin, s, hs⟩
  let pt : Nat.Primes → Spec (.of (Polynomial ℤ)) := fun p ↦
    have hp : Prime (p.1 : ℤ) := Nat.prime_iff_prime_int.mp p.2
    ⟨Ideal.comap (Polynomial.evalRingHom 0) (Ideal.span {(p.1 : ℤ)}),
      ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).comap _⟩
  let fX := Spec.algebraMap (Polynomial ℤ) (Localization.Away (Polynomial.X : Polynomial ℤ))
  have hpt_compl : Set.range pt ⊆ (U : Set (Spec (.of (Polynomial ℤ))))ᶜ := by
    rintro x ⟨p, rfl⟩ hxU
    let y := s (⟨pt p, hxU⟩ : U.toScheme)
    have hyx : fX y = pt p := hs.apply_eq ⟨pt p, hxU⟩
    have hXmem : algebraMap (Polynomial ℤ)
        (Localization.Away (Polynomial.X : Polynomial ℤ)) Polynomial.X ∈ y.asIdeal := by
      change Polynomial.X ∈ (fX y).asIdeal; rw [hyx]
      change Polynomial.eval 0 (Polynomial.X : Polynomial ℤ) ∈ Ideal.span {(p.1 : ℤ)}; simp
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem y.asIdeal hXmem
      (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial ℤ)))
  have hinj : Function.Injective pt := fun p q hpq ↦ by
    have hmem : Polynomial.C (p.1 : ℤ) ∈ (pt p).asIdeal := by
      change Polynomial.eval 0 (Polynomial.C (p.1 : ℤ)) ∈ Ideal.span {(p.1 : ℤ)}; simp
    rw [hpq] at hmem
    have hdvdZ : (q.1 : ℤ) ∣ (p.1 : ℤ) := by simpa [pt, Ideal.mem_span_singleton] using hmem
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp (Int.ofNat_dvd.mp hdvdZ)).symm
  exact (Set.infinite_range_of_injective hinj) (hUfin.subset hpt_compl)

/-- The closed immersion `Spec (𝔽₂) ⟶ Spec ℤ` admits no dense open section. -/
theorem not_hasDenseOpenSection_Spec_algebraMap_int_zmod_two :
    ¬ HasDenseOpenSection (Spec.algebraMap ℤ (ZMod 2)) := by
  rintro ⟨U, hUd, s, hs⟩
  let V : (Spec (.of ℤ)).Opens := PrimeSpectrum.basicOpen (2 : ℤ)
  have hVne : (V : Set (Spec (.of ℤ))).Nonempty :=
    ⟨(⊥ : PrimeSpectrum ℤ), by change (2 : ℤ) ∉ (⊥ : Ideal ℤ); simp⟩
  obtain ⟨x, hxV, hxU⟩ := hUd.inter_open_nonempty (V : Set (Spec (.of ℤ))) V.isOpen hVne
  let y := s (⟨x, hxU⟩ : U.toScheme)
  have hyx : Spec.algebraMap ℤ (ZMod 2) y = x := hs.apply_eq ⟨x, hxU⟩
  have h2mem : (2 : ℤ) ∈ x.asIdeal := by
    rw [← hyx]; change algebraMap ℤ (ZMod 2) 2 ∈ y.asIdeal
    exact (by decide : algebraMap ℤ (ZMod 2) 2 = 0) ▸ y.asIdeal.zero_mem
  exact hxV h2mem

end HierarchySeparations

end PaperLib.AlgebraicGeometry.Morphisms
