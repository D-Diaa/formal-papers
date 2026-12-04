/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Morphisms.OpenSection
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Zariski-Locally Split Morphisms and Kernel-Pair Coequalizer Descent

Building on `PaperLib.AlgebraicGeometry.Morphisms.IsLocallySplit` from
`PaperLib.AlgebraicGeometry.Morphisms.OpenSection`, under standard Lean axioms this
module (in namespace `PaperLib.AlgebraicGeometry.Morphisms`) establishes the topological,
categorical, and descent properties of Zariski-locally split morphisms of schemes `p : Y ⟶ X`.

Every Zariski-locally split morphism is universally surjective, universally a topological quotient
map, a categorical epimorphism, and transmits reducedness to its target. Moreover, an arbitrary
morphism `g : Y ⟶ Z` coequalizes the kernel-pair projections
`pullback.fst p p, pullback.snd p p : pullback p p ⟶ Y` (`IsKernelPairInvariant p g`) if and only
if it factors uniquely as `p ≫ g' = g`, exhibiting `p` as the categorical coequalizer of its
kernel pair and hence as a regular and effective epimorphism in `Scheme`. Specializing `g = φ ≫ p₂`
yields functorial equivariant morphism and isomorphism descent, reduced-source fiber-constancy
criteria, and separation examples over `Spec (ℚ[X])` and `Spec ℤ`.

## Main definitions

* `PaperLib.AlgebraicGeometry.Morphisms.IsKernelPairInvariant`: kernel-pair invariance
  `pullback.fst p p ≫ g = pullback.snd p p ≫ g` of `g : Y ⟶ Z` along `p : Y ⟶ X`.
* `PaperLib.AlgebraicGeometry.Morphisms.openCoverOfIsLocallySplit`: canonical Zariski open cover
  of `X` indexed by points `x : X` over which `p : Y ⟶ X` admits local sections.
* `PaperLib.AlgebraicGeometry.Morphisms.descOfIsLocallySplit`: unique descent `X ⟶ Z` of a
  kernel-pair invariant morphism `g : Y ⟶ Z` along a Zariski-locally split morphism `p : Y ⟶ X`.
* `PaperLib.AlgebraicGeometry.Morphisms.isColimitCoforkOfIsLocallySplit`: colimit cofork
  structure witnessing that `p : Y ⟶ X` is the coequalizer of its kernel pair.
* `PaperLib.AlgebraicGeometry.Morphisms.descEquivariantOfIsLocallySplit` and
  `PaperLib.AlgebraicGeometry.Morphisms.isoEquivariantOfIsLocallySplit`: equivariant morphism and
  isomorphism descent along Zariski-locally split morphisms.

## Main results

* `PaperLib.AlgebraicGeometry.Morphisms.surjective_of_isLocallySplit`,
  `PaperLib.AlgebraicGeometry.Morphisms.universally_surjective_of_isLocallySplit`,
  `PaperLib.AlgebraicGeometry.Morphisms.isQuotientMap_of_isLocallySplit`,
  `PaperLib.AlgebraicGeometry.Morphisms.universally_isQuotientMap_of_isLocallySplit`,
  `PaperLib.AlgebraicGeometry.Morphisms.hom_ext_of_isLocallySplit`,
  `PaperLib.AlgebraicGeometry.Morphisms.epi_of_isLocallySplit`, and
  `PaperLib.AlgebraicGeometry.Morphisms.isReduced_target_of_isLocallySplit`: universal
  surjectivity, universal topological quotient-map property, epimorphism cancellation, and
  reducedness descent.
* `PaperLib.AlgebraicGeometry.Morphisms.comp_descOfIsLocallySplit`,
  `PaperLib.AlgebraicGeometry.Morphisms.existsUnique_comp_eq_of_isLocallySplit`,
  `PaperLib.AlgebraicGeometry.Morphisms.isRegularEpi_of_isLocallySplit`,
  `PaperLib.AlgebraicGeometry.Morphisms.effectiveEpi_of_isLocallySplit`, and
  `PaperLib.AlgebraicGeometry.Morphisms.coe_base_descOfIsLocallySplit_eq_quotientLift`:
  unique coequalizer descent into arbitrary target schemes `Z`, regular/effective epimorphism
  structure, and topological quotient-map compatibility.
* `PaperLib.AlgebraicGeometry.Morphisms.comp_descEquivariantOfIsLocallySplit`,
  `PaperLib.AlgebraicGeometry.Morphisms.descEquivariantOfIsLocallySplit_comp`,
  `PaperLib.AlgebraicGeometry.Morphisms.isIso_descEquivariantOfIsLocallySplit`,
  `PaperLib.AlgebraicGeometry.Morphisms.isKernelPairInvariant_of_fromSpecResidueField_eq`, and
  `PaperLib.AlgebraicGeometry.Morphisms.isKernelPairInvariant_of_apply_eq_of_isLocallySplit`:
  equivariant morphism and isomorphism descent and reduced-source fiber-constancy criteria.
* `PaperLib.AlgebraicGeometry.Morphisms.isLocallySplit_Spec_algebraMap_polynomial_rat`,
  `PaperLib.AlgebraicGeometry.Morphisms.isKernelPairInvariant_shiftBasePolyRatEnd`,
  `PaperLib.AlgebraicGeometry.Morphisms.not_isKernelPairInvariant_shearPolyRatEnd`,
  `PaperLib.AlgebraicGeometry.Morphisms.isRegularEpi_Spec_algebraMap_int_away_two_prod_three`,
  `PaperLib.AlgebraicGeometry.Morphisms.effectiveEpi_Spec_algebraMap_int_away_two_prod_three`, and
  `PaperLib.AlgebraicGeometry.Morphisms.not_isSplitEpi_Spec_algebraMap_int_away_two_prod_three`:
  explicit positive and negative separation examples over `Spec (ℚ[X])` and `Spec ℤ`.

## References

* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der mathematischen Wissenschaften 166, Ch. I,
  §3-5, ISBN 978-3-540-05113-8.
* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des schémas
  (SGA 4), Tome 1*][sga-4-tome-1] (1972), Lecture Notes in Mathematics 269, Exposé II,
  doi:10.1007/bfb0081551, Zbl 0234.00007.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, xvi+496,
  Ch. II, §3-4, ISBN 0-387-90244-9, MR463157.

## Tags

scheme morphism, locally split morphism, kernel pair, coequalizer, regular epimorphism,
effective epimorphism, Zariski descent
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.Morphisms

universe u

/-! ### Topological properties, epimorphisms, and reducedness descent -/

section TopologicalAndEpi

variable {Y X Z : Scheme.{u}}

/-- Every Zariski-locally split morphism of schemes `p : Y ⟶ X` is surjective on underlying
topological spaces. -/
theorem surjective_base_of_isLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) :
    Function.Surjective p := fun x ↦ by
  obtain ⟨U, hx, hU⟩ := (isLocallySplit_iff p).mp hp x
  obtain ⟨s, hs⟩ := (hasSectionOn_iff p U).mp hU
  have hs' : IsSectionOn p U s := (isSectionOn_iff p U s).mpr hs
  exact ⟨s (⟨x, hx⟩ : U.toScheme), hs'.apply_eq (⟨x, hx⟩ : U.toScheme)⟩

/-- Every Zariski-locally split morphism of schemes `p : Y ⟶ X` satisfies `Surjective p`. -/
theorem surjective_of_isLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) :
    Surjective p :=
  ⟨surjective_base_of_isLocallySplit hp⟩

/-- Every Zariski-locally split morphism of schemes `p : Y ⟶ X` is universally surjective. -/
theorem universally_surjective_of_isLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) :
    (topologically Function.Surjective).universally p := by
  rw [← surjective_eq_topologically]
  exact MorphismProperty.universally_mk' @Surjective p fun q ↦
    surjective_of_isLocallySplit (hp.pullback_fst q)

/-- Every Zariski-locally split morphism of schemes `p : Y ⟶ X` induces a topological quotient map
on underlying spaces. -/
theorem isQuotientMap_of_isLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) :
    Topology.IsQuotientMap p := by
  rw [Topology.isQuotientMap_iff]
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s ↦
    ⟨fun hs ↦ isOpen_iff_forall_mem_open.mpr fun x hxs ↦ ?_, fun hs ↦ hs.preimage p.continuous⟩,
    surjective_base_of_isLocallySplit hp⟩
  obtain ⟨U, hxU, hU⟩ := (isLocallySplit_iff p).mp hp x
  obtain ⟨t, ht⟩ := (hasSectionOn_iff p U).mp hU
  have ht' : IsSectionOn p U t := (isSectionOn_iff p U t).mpr ht
  refine ⟨U.ι '' (t ⁻¹' (p ⁻¹' s)), ?_,
    U.ι.isOpenEmbedding.isOpenMap _ (hs.preimage t.continuous),
    ⟨(⟨x, hxU⟩ : U.toScheme), by
      change p (t (⟨x, hxU⟩ : U.toScheme)) ∈ s
      rwa [ht'.apply_eq (⟨x, hxU⟩ : U.toScheme)], rfl⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [← ht'.apply_eq u]
  exact hu

/-- Every Zariski-locally split morphism of schemes `p : Y ⟶ X` is universally a topological
quotient map under arbitrary base change. -/
theorem universally_isQuotientMap_of_isLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) :
    (topologically Topology.IsQuotientMap).universally p := by
  have : (topologically Topology.IsQuotientMap).RespectsIso :=
    topologically_respectsIso _ (fun e ↦ e.isQuotientMap) (fun _ _ hf hg ↦ hg.comp hf)
  exact MorphismProperty.universally_mk' (topologically Topology.IsQuotientMap) p
    fun q ↦ isQuotientMap_of_isLocallySplit (hp.pullback_fst q)

/-- Right-cancellation of scheme morphisms along a Zariski-locally split morphism `p : Y ⟶ X`: if
`p ≫ f₁ = p ≫ f₂`, then `f₁ = f₂`. -/
theorem hom_ext_of_isLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) {f₁ f₂ : X ⟶ Z}
    (h : p ≫ f₁ = p ≫ f₂) : f₁ = f₂ := by
  refine Scheme.hom_ext_of_forall f₁ f₂ fun x ↦ ?_
  obtain ⟨U, hx, hU⟩ := (isLocallySplit_iff p).mp hp x
  obtain ⟨s, hs⟩ := (hasSectionOn_iff p U).mp hU
  refine ⟨U, hx, ?_⟩
  rw [← hs, Category.assoc, h, Category.assoc]

/-- Every Zariski-locally split morphism `p : Y ⟶ X` is an epimorphism in `Scheme`. -/
theorem epi_of_isLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) : Epi p :=
  ⟨fun _ _ h ↦ hom_ext_of_isLocallySplit hp h⟩

private lemma isReduced_stalk_of_section [IsReduced Y] {p : Y ⟶ X} {U : X.Opens}
    {s : U.toScheme ⟶ Y} (hs : s ≫ p = U.ι) (x : X) (hx : x ∈ U) :
    _root_.IsReduced (X.presheaf.stalk x) := by
  let u : U.toScheme := ⟨x, hx⟩
  have hsu : p (s u) = x := by
    rw [← Scheme.Hom.comp_apply, hs]
    rfl
  have hcomp := Scheme.Hom.stalkMap_congr_hom (s ≫ p) U.ι hs u
  rw [Scheme.Hom.stalkMap_comp] at hcomp
  let e := X.presheaf.stalkCongr (.of_eq (congr($hs u))) ≪≫ asIso (U.ι.stalkMap u)
  have hinv : p.stalkMap (s u) ≫ (s.stalkMap u ≫ e.inv) = 𝟙 _ := by
    rw [← Category.assoc, hcomp]
    exact e.hom_inv_id
  have hinj : Function.Injective (p.stalkMap (s u)).hom := fun a b hab ↦ by
    have h1 := congrArg (s.stalkMap u ≫ e.inv).hom hab
    change (p.stalkMap (s u) ≫ (s.stalkMap u ≫ e.inv)).hom a =
      (p.stalkMap (s u) ≫ (s.stalkMap u ≫ e.inv)).hom b at h1
    rwa [hinv] at h1
  have : _root_.IsReduced (X.presheaf.stalk (p (s u))) :=
    isReduced_of_injective (p.stalkMap (s u)).hom hinj
  exact isReduced_of_injective (X.presheaf.stalkCongr (.of_eq hsu.symm)).hom.hom
    (X.presheaf.stalkCongr (.of_eq hsu.symm)).commRingCatIsoToRingEquiv.injective

/-- If `Y` is a reduced scheme and `p : Y ⟶ X` is Zariski-locally split, then `X` is reduced. -/
theorem isReduced_target_of_isLocallySplit [IsReduced Y] {p : Y ⟶ X} (hp : IsLocallySplit p) :
    IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨U, hx, hU⟩ := (isLocallySplit_iff p).mp hp x
    obtain ⟨s, hs⟩ := (hasSectionOn_iff p U).mp hU
    exact isReduced_stalk_of_section hs x hx
  exact isReduced_of_isReduced_stalk X

/-- If `Y` is a reduced scheme and `p : Y ⟶ X` has a global section, then `X` is reduced. -/
theorem isReduced_target_of_hasGlobalSection [IsReduced Y] {p : Y ⟶ X}
    (hp : HasGlobalSection p) : IsReduced X :=
  isReduced_target_of_isLocallySplit hp.isLocallySplit

/-- If `Y` is a reduced scheme and `p : Y ⟶ X` admits a section on `U : X.Opens`, then
`U.toScheme` is reduced. -/
theorem isReduced_target_of_hasSectionOn [IsReduced Y] {p : Y ⟶ X} {U : X.Opens}
    (hp : HasSectionOn p U) : IsReduced U.toScheme :=
  isReduced_target_of_hasGlobalSection
    ((hasSectionOn_iff_hasGlobalSection_morphismRestrict p U).mp hp)

end TopologicalAndEpi

/-! ### Kernel-pair invariance and coequalizer descent -/

section KernelPairDescent

variable {Y X Z W : Scheme.{u}}

/-- A morphism `g : Y ⟶ Z` is kernel-pair invariant along `p : Y ⟶ X` if `g` coequalizes the two
projections `pullback.fst p p, pullback.snd p p : pullback p p ⟶ Y` of the kernel pair of `p`. -/
def IsKernelPairInvariant (p : Y ⟶ X) (g : Y ⟶ Z) : Prop :=
  pullback.fst p p ≫ g = pullback.snd p p ≫ g

/-- Logical characterization of `IsKernelPairInvariant` by `pullback.fst p p ≫ g =
pullback.snd p p ≫ g`. -/
@[grind =]
lemma isKernelPairInvariant_iff (p : Y ⟶ X) (g : Y ⟶ Z) :
    IsKernelPairInvariant p g ↔ pullback.fst p p ≫ g = pullback.snd p p ≫ g :=
  Iff.rfl

/-- If `g : Y ⟶ Z` is kernel-pair invariant along `p : Y ⟶ X`, then `g` coequalizes any two
`T`-valued points `a, b : T ⟶ Y` satisfying `a ≫ p = b ≫ p`. -/
theorem IsKernelPairInvariant.comp_eq {T : Scheme.{u}} {p : Y ⟶ X} {g : Y ⟶ Z}
    (hg : IsKernelPairInvariant p g) {a b : T ⟶ Y} (hab : a ≫ p = b ≫ p) :
    a ≫ g = b ≫ g := by
  have h := (isKernelPairInvariant_iff p g).mp hg
  rw [← pullback.lift_fst a b hab, Category.assoc, h, ← Category.assoc, pullback.lift_snd]

/-- Universal `T`-point characterization of `IsKernelPairInvariant`: `IsKernelPairInvariant p g`
holds iff `a ≫ g = b ≫ g` for all `T` and `a, b : T ⟶ Y` with `a ≫ p = b ≫ p`. -/
theorem isKernelPairInvariant_iff_forall_comp_eq (p : Y ⟶ X) (g : Y ⟶ Z) :
    IsKernelPairInvariant p g ↔
      ∀ ⦃T : Scheme.{u}⦄ (a b : T ⟶ Y), a ≫ p = b ≫ p → a ≫ g = b ≫ g :=
  ⟨fun hg _ _ _ hab ↦ hg.comp_eq hab,
    fun h ↦ (isKernelPairInvariant_iff p g).mpr
      (h (pullback.fst p p) (pullback.snd p p) pullback.condition)⟩

/-- Any morphism `g : Y ⟶ Z` factoring as `p ≫ g' = g` is kernel-pair invariant along `p`. -/
theorem isKernelPairInvariant_of_comp {p : Y ⟶ X} {g : Y ⟶ Z} {g' : X ⟶ Z} (h : p ≫ g' = g) :
    IsKernelPairInvariant p g := by
  rw [isKernelPairInvariant_iff, ← h, pullback.condition_assoc]

/-- Every morphism `p : Y ⟶ X` is kernel-pair invariant along itself. -/
@[simp]
theorem isKernelPairInvariant_self (p : Y ⟶ X) : IsKernelPairInvariant p p :=
  (isKernelPairInvariant_iff p p).mpr pullback.condition

/-- For any `g' : X ⟶ Z`, the composite `p ≫ g'` is kernel-pair invariant along `p`. -/
@[simp]
theorem isKernelPairInvariant_comp_right (p : Y ⟶ X) (g' : X ⟶ Z) :
    IsKernelPairInvariant p (p ≫ g') :=
  isKernelPairInvariant_of_comp rfl

/-- Postcomposing a kernel-pair invariant morphism `g : Y ⟶ Z` with `h : Z ⟶ W` preserves
kernel-pair invariance along `p : Y ⟶ X`. -/
theorem IsKernelPairInvariant.comp_right {p : Y ⟶ X} {g : Y ⟶ Z}
    (hg : IsKernelPairInvariant p g) (h : Z ⟶ W) :
    IsKernelPairInvariant p (g ≫ h) := by
  rw [isKernelPairInvariant_iff, ← Category.assoc, (isKernelPairInvariant_iff p g).mp hg,
    Category.assoc]

/-- Kernel-pair invariance of `g : Y ⟶ Z` along `p : Y ⟶ X` implies set-theoretic fiber-constancy
`p y₁ = p y₂ → g y₁ = g y₂` on underlying topological spaces. -/
theorem IsKernelPairInvariant.apply_eq {p : Y ⟶ X} {g : Y ⟶ Z}
    (hg : IsKernelPairInvariant p g) {y₁ y₂ : Y} (hy : p y₁ = p y₂) :
    g y₁ = g y₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback y₁ y₂ hy
  have h := (isKernelPairInvariant_iff p g).mp hg
  have hz : (pullback.fst p p ≫ g) z = (pullback.snd p p ≫ g) z := congr($h z)
  rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz₁, hz₂] at hz

private noncomputable def chosenOpen {p : Y ⟶ X} (hp : IsLocallySplit p) (x : X) : X.Opens :=
  ((isLocallySplit_iff p).mp hp x).choose

private lemma mem_chosenOpen {p : Y ⟶ X} (hp : IsLocallySplit p) (x : X) :
    x ∈ chosenOpen hp x :=
  ((isLocallySplit_iff p).mp hp x).choose_spec.1

private lemma iSup_chosenOpen_eq_top {p : Y ⟶ X} (hp : IsLocallySplit p) :
    ⨆ x : X, chosenOpen hp x = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem_chosenOpen hp x⟩

private noncomputable def chosenSection {p : Y ⟶ X} (hp : IsLocallySplit p) (x : X) :
    (chosenOpen hp x).toScheme ⟶ Y :=
  ((hasSectionOn_iff p (chosenOpen hp x)).mp
    ((isLocallySplit_iff p).mp hp x).choose_spec.2).choose

private lemma chosenSection_comp {p : Y ⟶ X} (hp : IsLocallySplit p) (x : X) :
    chosenSection hp x ≫ p = (chosenOpen hp x).ι :=
  ((hasSectionOn_iff p (chosenOpen hp x)).mp
    ((isLocallySplit_iff p).mp hp x).choose_spec.2).choose_spec

/-- Canonical Zariski open cover of `X` indexed by points `x : X` over which a Zariski-locally
split morphism `p : Y ⟶ X` admits chosen open sections. -/
noncomputable def openCoverOfIsLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) :
    X.OpenCover :=
  X.openCoverOfIsOpenCover (chosenOpen hp) (iSup_chosenOpen_eq_top hp)

/-- Descends a kernel-pair invariant morphism `g : Y ⟶ Z` along a Zariski-locally split morphism
`p : Y ⟶ X` to a morphism `X ⟶ Z` by Zariski gluing of `s_x ≫ g`. -/
noncomputable def descOfIsLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) {Z : Scheme.{u}}
    (g : Y ⟶ Z) (hg : IsKernelPairInvariant p g) : X ⟶ Z :=
  glueSections (chosenOpen hp) (iSup_chosenOpen_eq_top hp)
    (fun x ↦ chosenSection hp x ≫ g)
    (fun x₁ x₂ ↦ by
      rw [← Category.assoc, ← Category.assoc]
      refine hg.comp_eq ?_
      rw [Category.assoc, chosenSection_comp, Scheme.homOfLE_ι,
        Category.assoc, chosenSection_comp, Scheme.homOfLE_ι])

/-- Precomposing `descOfIsLocallySplit hp g hg` with `p : Y ⟶ X` recovers `g : Y ⟶ Z`. -/
@[reassoc (attr := simp)]
theorem comp_descOfIsLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) {Z : Scheme.{u}}
    (g : Y ⟶ Z) (hg : IsKernelPairInvariant p g) :
    p ≫ descOfIsLocallySplit hp g hg = g := by
  refine Scheme.hom_ext_of_forall _ _ fun y ↦ ?_
  let x : X := p y
  refine ⟨p ⁻¹ᵁ chosenOpen hp x, mem_chosenOpen hp x, ?_⟩
  calc (p ⁻¹ᵁ chosenOpen hp x).ι ≫ (p ≫ descOfIsLocallySplit hp g hg)
      = ((p ⁻¹ᵁ chosenOpen hp x).ι ≫ p) ≫ descOfIsLocallySplit hp g hg :=
        (Category.assoc _ _ _).symm
    _ = (p.resLE (chosenOpen hp x) (p ⁻¹ᵁ chosenOpen hp x) le_rfl ≫ (chosenOpen hp x).ι) ≫
        descOfIsLocallySplit hp g hg := by rw [Scheme.Hom.resLE_comp_ι]
    _ = (p.resLE (chosenOpen hp x) (p ⁻¹ᵁ chosenOpen hp x) le_rfl ≫ chosenSection hp x) ≫ g := by
        rw [Category.assoc, descOfIsLocallySplit, ι_glueSections, Category.assoc]
    _ = (p ⁻¹ᵁ chosenOpen hp x).ι ≫ g := by
        refine hg.comp_eq ?_
        rw [Category.assoc, chosenSection_comp, Scheme.Hom.resLE_comp_ι]

/-- On any open `U : X.Opens` equipped with a section `s` of `p`, restricting
`descOfIsLocallySplit hp g hg` to `U` yields `s ≫ g`. -/
@[reassoc]
theorem section_comp_descOfIsLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) {Z : Scheme.{u}}
    (g : Y ⟶ Z) (hg : IsKernelPairInvariant p g) {U : X.Opens} {s : U.toScheme ⟶ Y}
    (hs : IsSectionOn p U s) :
    U.ι ≫ descOfIsLocallySplit hp g hg = s ≫ g := by
  rw [← hs.comp_eq, Category.assoc, comp_descOfIsLocallySplit]

/-- Uniqueness of coequalizer descent along `p : Y ⟶ X`: any `g' : X ⟶ Z` satisfying
`p ≫ g' = g` equals `descOfIsLocallySplit hp g hg`. -/
theorem descOfIsLocallySplit_unique {p : Y ⟶ X} (hp : IsLocallySplit p) {Z : Scheme.{u}}
    (g : Y ⟶ Z) (hg : IsKernelPairInvariant p g) {g' : X ⟶ Z} (hg' : p ≫ g' = g) :
    g' = descOfIsLocallySplit hp g hg :=
  hom_ext_of_isLocallySplit hp (hg'.trans (comp_descOfIsLocallySplit hp g hg).symm)

/-- Descending `p ≫ g'` along a Zariski-locally split `p : Y ⟶ X` recovers `g'`. -/
@[simp]
theorem descOfIsLocallySplit_comp_self {p : Y ⟶ X} (hp : IsLocallySplit p) {Z : Scheme.{u}}
    (g' : X ⟶ Z) :
    descOfIsLocallySplit hp (p ≫ g') (isKernelPairInvariant_comp_right p g') = g' :=
  (descOfIsLocallySplit_unique hp (p ≫ g') _ rfl).symm

/-- Postcomposition naturality of `descOfIsLocallySplit` with `h : Z ⟶ W`. -/
@[reassoc]
theorem descOfIsLocallySplit_comp {p : Y ⟶ X} (hp : IsLocallySplit p) {Z W : Scheme.{u}}
    (g : Y ⟶ Z) (hg : IsKernelPairInvariant p g) (h : Z ⟶ W) :
    descOfIsLocallySplit hp (g ≫ h) (hg.comp_right h) =
      descOfIsLocallySplit hp g hg ≫ h :=
  (descOfIsLocallySplit_unique hp (g ≫ h) _ (by rw [comp_descOfIsLocallySplit_assoc])).symm

/-- When `p : Y ⟶ X` is Zariski-locally split, any `g : Y ⟶ Z` satisfying
`IsKernelPairInvariant p g` factors uniquely through `p`. -/
theorem IsKernelPairInvariant.existsUnique_comp_eq {p : Y ⟶ X} (hp : IsLocallySplit p)
    {Z : Scheme.{u}} {g : Y ⟶ Z} (hg : IsKernelPairInvariant p g) :
    ∃! g' : X ⟶ Z, p ≫ g' = g :=
  ⟨descOfIsLocallySplit hp g hg, comp_descOfIsLocallySplit hp g hg,
    fun _ hg' ↦ descOfIsLocallySplit_unique hp g hg hg'⟩

/-- Along a Zariski-locally split morphism `p : Y ⟶ X`, `g : Y ⟶ Z` is kernel-pair invariant if
and only if there exists a unique `g' : X ⟶ Z` satisfying `p ≫ g' = g`. -/
theorem existsUnique_comp_eq_of_isLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p)
    (g : Y ⟶ Z) :
    IsKernelPairInvariant p g ↔ ∃! g' : X ⟶ Z, p ≫ g' = g :=
  ⟨fun hg ↦ hg.existsUnique_comp_eq hp, fun ⟨_, hg', _⟩ ↦ isKernelPairInvariant_of_comp hg'⟩

/-- Along a Zariski-locally split morphism `p : Y ⟶ X`, `g : Y ⟶ Z` is kernel-pair invariant if
and only if `g` factors through `p`. -/
theorem isKernelPairInvariant_iff_exists_comp_eq {p : Y ⟶ X} (hp : IsLocallySplit p)
    (g : Y ⟶ Z) :
    IsKernelPairInvariant p g ↔ ∃ g' : X ⟶ Z, p ≫ g' = g :=
  ⟨fun hg ↦ ⟨descOfIsLocallySplit hp g hg, comp_descOfIsLocallySplit hp g hg⟩,
    fun ⟨_, hg'⟩ ↦ isKernelPairInvariant_of_comp hg'⟩

/-- Every Zariski-locally split morphism `p : Y ⟶ X` exhibits `X` as the categorical coequalizer
of its kernel pair `pullback.fst p p, pullback.snd p p : pullback p p ⟶ Y`. -/
@[expose]
noncomputable def isColimitCoforkOfIsLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) :
    IsColimit (Cofork.ofπ p pullback.condition) :=
  Cofork.IsColimit.mk _
    (fun s ↦ descOfIsLocallySplit hp s.π ((isKernelPairInvariant_iff p s.π).mpr s.condition))
    (fun s ↦ comp_descOfIsLocallySplit hp s.π
      ((isKernelPairInvariant_iff p s.π).mpr s.condition))
    (fun s _ hm ↦ hom_ext_of_isLocallySplit hp (hm.trans (comp_descOfIsLocallySplit hp s.π
      ((isKernelPairInvariant_iff p s.π).mpr s.condition)).symm))

/-- The colimit-cofork descent morphism `(isColimitCoforkOfIsLocallySplit hp).desc s` coincides
with `descOfIsLocallySplit hp s.π _` for any cofork `s` of the kernel pair of `p`. -/
@[simp]
lemma isColimitCoforkOfIsLocallySplit_desc {p : Y ⟶ X} (hp : IsLocallySplit p)
    (s : Cofork (pullback.fst p p) (pullback.snd p p)) :
    (isColimitCoforkOfIsLocallySplit hp).desc s =
      descOfIsLocallySplit hp s.π ((isKernelPairInvariant_iff p s.π).mpr s.condition) :=
  rfl

/-- Every Zariski-locally split morphism `p : Y ⟶ X` is a regular epimorphism in `Scheme`. -/
theorem isRegularEpi_of_isLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) :
    IsRegularEpi p :=
  ⟨⟨regularEpiOfKernelPair p (isColimitCoforkOfIsLocallySplit hp)⟩⟩

/-- Every Zariski-locally split morphism `p : Y ⟶ X` is an effective epimorphism in `Scheme`. -/
theorem effectiveEpi_of_isLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) :
    EffectiveEpi p :=
  effectiveEpi_of_kernelPair p (isColimitCoforkOfIsLocallySplit hp)

/-- Pointwise evaluation identity `(descOfIsLocallySplit hp g hg) (p y) = g y`. -/
@[simp, grind =]
theorem descOfIsLocallySplit_apply {p : Y ⟶ X} (hp : IsLocallySplit p) {Z : Scheme.{u}}
    (g : Y ⟶ Z) (hg : IsKernelPairInvariant p g) (y : Y) :
    descOfIsLocallySplit hp g hg (p y) = g y := by
  rw [← Scheme.Hom.comp_apply, comp_descOfIsLocallySplit]

/-- Compatibility of `descOfIsLocallySplit` with topological quotient-map descent on underlying
continuous maps. -/
theorem coe_base_descOfIsLocallySplit_eq_quotientLift {p : Y ⟶ X} (hp : IsLocallySplit p)
    {Z : Scheme.{u}} (g : Y ⟶ Z) (hg : IsKernelPairInvariant p g) :
    (descOfIsLocallySplit hp g hg).base.hom =
      (isQuotientMap_of_isLocallySplit hp).lift ⟨g, g.continuous⟩
        (fun _ _ hy ↦ hg.apply_eq hy) := by
  ext x
  obtain ⟨y, rfl⟩ := surjective_base_of_isLocallySplit hp x
  have hlift := ContinuousMap.congr_fun
    ((isQuotientMap_of_isLocallySplit hp).lift_comp ⟨g, g.continuous⟩
      (fun _ _ hy ↦ hg.apply_eq hy)) y
  exact (descOfIsLocallySplit_apply hp g hg y).trans hlift.symm

end KernelPairDescent

/-! ### Equivariant descent and reduced-source criteria -/

section EquivariantAndReducedCriteria

variable {Y₁ X₁ Y₂ X₂ Y₃ X₃ : Scheme.{u}}

/-- Equivariant descent of `φ : Y₁ ⟶ Y₂` along a Zariski-locally split `p₁ : Y₁ ⟶ X₁` and an
arbitrary `p₂ : Y₂ ⟶ X₂` when `φ ≫ p₂` is kernel-pair invariant along `p₁`. -/
noncomputable def descEquivariantOfIsLocallySplit {p₁ : Y₁ ⟶ X₁} (hp₁ : IsLocallySplit p₁)
    (p₂ : Y₂ ⟶ X₂) (φ : Y₁ ⟶ Y₂) (hφ : IsKernelPairInvariant p₁ (φ ≫ p₂)) : X₁ ⟶ X₂ :=
  descOfIsLocallySplit hp₁ (φ ≫ p₂) hφ

/-- Global equivariance `p₁ ≫ descEquivariantOfIsLocallySplit hp₁ p₂ φ hφ = φ ≫ p₂`. -/
@[reassoc (attr := simp)]
theorem comp_descEquivariantOfIsLocallySplit {p₁ : Y₁ ⟶ X₁} (hp₁ : IsLocallySplit p₁)
    (p₂ : Y₂ ⟶ X₂) (φ : Y₁ ⟶ Y₂) (hφ : IsKernelPairInvariant p₁ (φ ≫ p₂)) :
    p₁ ≫ descEquivariantOfIsLocallySplit hp₁ p₂ φ hφ = φ ≫ p₂ :=
  comp_descOfIsLocallySplit hp₁ (φ ≫ p₂) hφ

/-- Restricting `descEquivariantOfIsLocallySplit` to an open section `s` of `p₁` yields
`s ≫ φ ≫ p₂`. -/
@[reassoc]
theorem section_comp_descEquivariantOfIsLocallySplit {p₁ : Y₁ ⟶ X₁} (hp₁ : IsLocallySplit p₁)
    (p₂ : Y₂ ⟶ X₂) (φ : Y₁ ⟶ Y₂) (hφ : IsKernelPairInvariant p₁ (φ ≫ p₂))
    {U : X₁.Opens} {s : U.toScheme ⟶ Y₁} (hs : IsSectionOn p₁ U s) :
    U.ι ≫ descEquivariantOfIsLocallySplit hp₁ p₂ φ hφ = s ≫ φ ≫ p₂ :=
  section_comp_descOfIsLocallySplit hp₁ (φ ≫ p₂) hφ hs

/-- Uniqueness of equivariant descent: any `φ' : X₁ ⟶ X₂` satisfying `p₁ ≫ φ' = φ ≫ p₂` equals
`descEquivariantOfIsLocallySplit hp₁ p₂ φ hφ`. -/
theorem descEquivariantOfIsLocallySplit_unique {p₁ : Y₁ ⟶ X₁} (hp₁ : IsLocallySplit p₁)
    (p₂ : Y₂ ⟶ X₂) (φ : Y₁ ⟶ Y₂) (hφ : IsKernelPairInvariant p₁ (φ ≫ p₂))
    {φ' : X₁ ⟶ X₂} (hcomm : p₁ ≫ φ' = φ ≫ p₂) :
    φ' = descEquivariantOfIsLocallySplit hp₁ p₂ φ hφ :=
  descOfIsLocallySplit_unique hp₁ (φ ≫ p₂) hφ hcomm

/-- Along a Zariski-locally split `p₁ : Y₁ ⟶ X₁`, `φ ≫ p₂` is kernel-pair invariant along `p₁`
iff there exists a unique `φ' : X₁ ⟶ X₂` satisfying `p₁ ≫ φ' = φ ≫ p₂`. -/
theorem existsUnique_comp_eq_equivariant_of_isLocallySplit {p₁ : Y₁ ⟶ X₁}
    (hp₁ : IsLocallySplit p₁) (p₂ : Y₂ ⟶ X₂) (φ : Y₁ ⟶ Y₂) :
    IsKernelPairInvariant p₁ (φ ≫ p₂) ↔ ∃! φ' : X₁ ⟶ X₂, p₁ ≫ φ' = φ ≫ p₂ :=
  existsUnique_comp_eq_of_isLocallySplit hp₁ (φ ≫ p₂)

/-- Equivariantly descending `𝟙 Y₁` along `p₁ : Y₁ ⟶ X₁` yields `𝟙 X₁`. -/
@[simp]
theorem descEquivariantOfIsLocallySplit_id {p₁ : Y₁ ⟶ X₁} (hp₁ : IsLocallySplit p₁) :
    descEquivariantOfIsLocallySplit hp₁ p₁ (𝟙 Y₁)
      (isKernelPairInvariant_of_comp (g' := 𝟙 X₁) (by rw [Category.comp_id, Category.id_comp])) =
      𝟙 X₁ :=
  (descEquivariantOfIsLocallySplit_unique hp₁ p₁ (𝟙 Y₁) _
    (by rw [Category.comp_id, Category.id_comp])).symm

/-- Composition closure of equivariant kernel-pair invariance along Zariski-locally split
morphisms `p₁ : Y₁ ⟶ X₁` and `p₂ : Y₂ ⟶ X₂`. -/
theorem IsKernelPairInvariant.equivariant_comp {p₁ : Y₁ ⟶ X₁} (hp₁ : IsLocallySplit p₁)
    {p₂ : Y₂ ⟶ X₂} (hp₂ : IsLocallySplit p₂) {p₃ : Y₃ ⟶ X₃}
    {φ₁₂ : Y₁ ⟶ Y₂} (hφ₁₂ : IsKernelPairInvariant p₁ (φ₁₂ ≫ p₂))
    {φ₂₃ : Y₂ ⟶ Y₃} (hφ₂₃ : IsKernelPairInvariant p₂ (φ₂₃ ≫ p₃)) :
    IsKernelPairInvariant p₁ ((φ₁₂ ≫ φ₂₃) ≫ p₃) :=
  isKernelPairInvariant_of_comp
    (g' := descEquivariantOfIsLocallySplit hp₁ p₂ φ₁₂ hφ₁₂ ≫
      descEquivariantOfIsLocallySplit hp₂ p₃ φ₂₃ hφ₂₃)
    (by rw [← Category.assoc, comp_descEquivariantOfIsLocallySplit, Category.assoc,
      comp_descEquivariantOfIsLocallySplit, Category.assoc])

/-- Functoriality of `descEquivariantOfIsLocallySplit` with respect to composition. -/
theorem descEquivariantOfIsLocallySplit_comp {p₁ : Y₁ ⟶ X₁} (hp₁ : IsLocallySplit p₁)
    {p₂ : Y₂ ⟶ X₂} (hp₂ : IsLocallySplit p₂) (p₃ : Y₃ ⟶ X₃)
    (φ₁₂ : Y₁ ⟶ Y₂) (hφ₁₂ : IsKernelPairInvariant p₁ (φ₁₂ ≫ p₂))
    (φ₂₃ : Y₂ ⟶ Y₃) (hφ₂₃ : IsKernelPairInvariant p₂ (φ₂₃ ≫ p₃)) :
    descEquivariantOfIsLocallySplit hp₁ p₃ (φ₁₂ ≫ φ₂₃)
      (hφ₁₂.equivariant_comp hp₁ hp₂ hφ₂₃) =
      descEquivariantOfIsLocallySplit hp₁ p₂ φ₁₂ hφ₁₂ ≫
        descEquivariantOfIsLocallySplit hp₂ p₃ φ₂₃ hφ₂₃ :=
  (descEquivariantOfIsLocallySplit_unique hp₁ p₃ (φ₁₂ ≫ φ₂₃) _
    (by rw [← Category.assoc, comp_descEquivariantOfIsLocallySplit, Category.assoc,
      comp_descEquivariantOfIsLocallySplit, Category.assoc])).symm

/-- Scheme isomorphism `X₁ ≅ X₂` descended from an isomorphism `φ : Y₁ ≅ Y₂` whose forward and
inverse morphisms are equivariantly kernel-pair invariant along Zariski-locally split `p₁, p₂`. -/
@[expose]
noncomputable def isoEquivariantOfIsLocallySplit {p₁ : Y₁ ⟶ X₁} (hp₁ : IsLocallySplit p₁)
    {p₂ : Y₂ ⟶ X₂} (hp₂ : IsLocallySplit p₂) (φ : Y₁ ≅ Y₂)
    (hhom : IsKernelPairInvariant p₁ (φ.hom ≫ p₂))
    (hinv : IsKernelPairInvariant p₂ (φ.inv ≫ p₁)) : X₁ ≅ X₂ where
  hom := descEquivariantOfIsLocallySplit hp₁ p₂ φ.hom hhom
  inv := descEquivariantOfIsLocallySplit hp₂ p₁ φ.inv hinv
  hom_inv_id := hom_ext_of_isLocallySplit hp₁ <| by
    rw [← Category.assoc, comp_descEquivariantOfIsLocallySplit, Category.assoc,
      comp_descEquivariantOfIsLocallySplit, ← Category.assoc, φ.hom_inv_id, Category.id_comp,
      Category.comp_id]
  inv_hom_id := hom_ext_of_isLocallySplit hp₂ <| by
    rw [← Category.assoc, comp_descEquivariantOfIsLocallySplit, Category.assoc,
      comp_descEquivariantOfIsLocallySplit, ← Category.assoc, φ.inv_hom_id, Category.id_comp,
      Category.comp_id]

/-- The forward morphism of `isoEquivariantOfIsLocallySplit hp₁ hp₂ φ hhom hinv` is
`descEquivariantOfIsLocallySplit hp₁ p₂ φ.hom hhom`. -/
@[simp]
lemma isoEquivariantOfIsLocallySplit_hom {p₁ : Y₁ ⟶ X₁} (hp₁ : IsLocallySplit p₁)
    {p₂ : Y₂ ⟶ X₂} (hp₂ : IsLocallySplit p₂) (φ : Y₁ ≅ Y₂)
    (hhom : IsKernelPairInvariant p₁ (φ.hom ≫ p₂))
    (hinv : IsKernelPairInvariant p₂ (φ.inv ≫ p₁)) :
    (isoEquivariantOfIsLocallySplit hp₁ hp₂ φ hhom hinv).hom =
      descEquivariantOfIsLocallySplit hp₁ p₂ φ.hom hhom :=
  rfl

/-- The inverse morphism of `isoEquivariantOfIsLocallySplit hp₁ hp₂ φ hhom hinv` is
`descEquivariantOfIsLocallySplit hp₂ p₁ φ.inv hinv`. -/
@[simp]
lemma isoEquivariantOfIsLocallySplit_inv {p₁ : Y₁ ⟶ X₁} (hp₁ : IsLocallySplit p₁)
    {p₂ : Y₂ ⟶ X₂} (hp₂ : IsLocallySplit p₂) (φ : Y₁ ≅ Y₂)
    (hhom : IsKernelPairInvariant p₁ (φ.hom ≫ p₂))
    (hinv : IsKernelPairInvariant p₂ (φ.inv ≫ p₁)) :
    (isoEquivariantOfIsLocallySplit hp₁ hp₂ φ hhom hinv).inv =
      descEquivariantOfIsLocallySplit hp₂ p₁ φ.inv hinv :=
  rfl

/-- Global equivariance of the forward morphism of `isoEquivariantOfIsLocallySplit`:
`p₁ ≫ (isoEquivariantOfIsLocallySplit hp₁ hp₂ φ hhom hinv).hom = φ.hom ≫ p₂`. -/
@[reassoc]
theorem comp_isoEquivariantOfIsLocallySplit_hom {p₁ : Y₁ ⟶ X₁} (hp₁ : IsLocallySplit p₁)
    {p₂ : Y₂ ⟶ X₂} (hp₂ : IsLocallySplit p₂) (φ : Y₁ ≅ Y₂)
    (hhom : IsKernelPairInvariant p₁ (φ.hom ≫ p₂))
    (hinv : IsKernelPairInvariant p₂ (φ.inv ≫ p₁)) :
    p₁ ≫ (isoEquivariantOfIsLocallySplit hp₁ hp₂ φ hhom hinv).hom = φ.hom ≫ p₂ :=
  comp_descEquivariantOfIsLocallySplit hp₁ p₂ φ.hom hhom

/-- If `p₁, p₂` are Zariski-locally split and `φ : Y₁ ≅ Y₂` has kernel-pair invariant `φ.hom ≫ p₂`
and `φ.inv ≫ p₁`, then `descEquivariantOfIsLocallySplit hp₁ p₂ φ.hom hhom` is an isomorphism. -/
theorem isIso_descEquivariantOfIsLocallySplit {p₁ : Y₁ ⟶ X₁} (hp₁ : IsLocallySplit p₁)
    {p₂ : Y₂ ⟶ X₂} (hp₂ : IsLocallySplit p₂) (φ : Y₁ ≅ Y₂)
    (hhom : IsKernelPairInvariant p₁ (φ.hom ≫ p₂))
    (hinv : IsKernelPairInvariant p₂ (φ.inv ≫ p₁)) :
    IsIso (descEquivariantOfIsLocallySplit hp₁ p₂ φ.hom hhom) :=
  (isoEquivariantOfIsLocallySplit hp₁ hp₂ φ hhom hinv).isIso_hom

/-- Residue-field criterion for kernel-pair invariance when `pullback p p` is reduced and
`qZ : Z ⟶ B` is separated: if `g ≫ qZ` is kernel-pair invariant along `p` and
`pullback.fst p p ≫ g` and `pullback.snd p p ≫ g` agree at residue fields across a dense subset
`S` of `pullback p p`, then `IsKernelPairInvariant p g`. -/
theorem isKernelPairInvariant_of_fromSpecResidueField_eq {Y X Z B : Scheme.{u}}
    (p : Y ⟶ X) (g : Y ⟶ Z) (qZ : Z ⟶ B) [IsSeparated qZ] [IsReduced (pullback p p)]
    (S : Set ↥(pullback p p)) (hS : Dense S)
    (hres : ∀ z ∈ S,
      (pullback p p).fromSpecResidueField z ≫ pullback.fst p p ≫ g =
        (pullback p p).fromSpecResidueField z ≫ pullback.snd p p ≫ g)
    (hB : IsKernelPairInvariant p (g ≫ qZ)) :
    IsKernelPairInvariant p g := by
  rw [isKernelPairInvariant_iff]
  refine AlgebraicGeometry.ext_of_fromSpecResidueField_eq (pullback.fst p p ≫ g)
    (pullback.snd p p ≫ g) qZ S hS hres ?_
  simpa only [isKernelPairInvariant_iff, Category.assoc] using hB

private lemma apply_chosenSection_homOfLE {Y X : Scheme.{u}} {p : Y ⟶ X} (hp : IsLocallySplit p)
    {V : X.Opens} (x : X) (hVx : V ≤ chosenOpen hp x) (u : V.toScheme) :
    p (chosenSection hp x (X.homOfLE hVx u)) = V.ι u := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, chosenSection_comp, Scheme.homOfLE_ι]

/-- Over an algebraically closed field `K`, for `K`-morphisms `p : Y ⟶ X` and `g : Y ⟶ Z`
(`p ≫ qX = g ≫ qZ`) between schemes locally of finite type over `Spec (.of K)` with `Y` reduced,
`Z` separated over `Spec (.of K)`, and `p` Zariski-locally split, set-theoretic fiber-constancy
(`p y₁ = p y₂ → g y₁ = g y₂`) implies `IsKernelPairInvariant p g`. -/
theorem isKernelPairInvariant_of_apply_eq_of_isLocallySplit
    {Y X Z : Scheme.{u}} {p : Y ⟶ X} (hp : IsLocallySplit p) (g : Y ⟶ Z)
    {K : Type u} [Field K] [IsAlgClosed K]
    (qX : X ⟶ Spec (.of K)) (qZ : Z ⟶ Spec (.of K))
    [IsReduced Y] [LocallyOfFiniteType qX] [LocallyOfFiniteType (p ≫ qX)]
    [LocallyOfFiniteType qZ] [IsSeparated qZ]
    (hcomm : p ≫ qX = g ≫ qZ)
    (hconst : ∀ y₁ y₂ : Y, p y₁ = p y₂ → g y₁ = g y₂) :
    IsKernelPairInvariant p g := by
  have : IsReduced X := isReduced_target_of_isLocallySplit hp
  -- Step 1: Check overlap compatibility of `chosenSection hp x ≫ g` via `ext_of_apply_eq`.
  have hcompat : ∀ x₁ x₂ : X,
      X.homOfLE inf_le_left ≫ (chosenSection hp x₁ ≫ g) =
        X.homOfLE inf_le_right ≫ (chosenSection hp x₂ ≫ g) := by
    intro x₁ x₂
    have hleft_q : (X.homOfLE (inf_le_left (b := chosenOpen hp x₂)) ≫ chosenSection hp x₁ ≫ g) ≫
        qZ = (chosenOpen hp x₁ ⊓ chosenOpen hp x₂).ι ≫ qX := by
      rw [Category.assoc, Category.assoc, ← hcomm, ← Category.assoc (chosenSection hp x₁),
        chosenSection_comp, ← Category.assoc, Scheme.homOfLE_ι]
    have hright_q : (X.homOfLE (inf_le_right (a := chosenOpen hp x₁)) ≫ chosenSection hp x₂ ≫ g) ≫
        qZ = (chosenOpen hp x₁ ⊓ chosenOpen hp x₂).ι ≫ qX := by
      rw [Category.assoc, Category.assoc, ← hcomm, ← Category.assoc (chosenSection hp x₂),
        chosenSection_comp, ← Category.assoc, Scheme.homOfLE_ι]
    have : LocallyOfFiniteType
        ((X.homOfLE (inf_le_left (b := chosenOpen hp x₂)) ≫ chosenSection hp x₁ ≫ g) ≫ qZ) := by
      rw [hleft_q]
      infer_instance
    refine AlgebraicGeometry.ext_of_apply_eq qZ Set.univ isOpen_univ.isLocallyClosed dense_univ
      (fun u _ _ ↦ ?_) (hleft_q.trans hright_q.symm)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    refine hconst _ _ ?_
    exact (apply_chosenSection_homOfLE hp x₁ inf_le_left u).trans
      (apply_chosenSection_homOfLE hp x₂ inf_le_right u).symm
  -- Step 2: Glue the local sections to a global `K`-morphism `g' : X ⟶ Z`.
  let g' : X ⟶ Z :=
    glueSections (chosenOpen hp) (iSup_chosenOpen_eq_top hp)
      (fun x ↦ chosenSection hp x ≫ g) hcompat
  have hg'_q : g' ≫ qZ = qX := by
    refine Scheme.hom_ext_of_forall _ _ fun x ↦ ⟨chosenOpen hp x, mem_chosenOpen hp x, ?_⟩
    rw [← Category.assoc, ι_glueSections, Category.assoc, ← hcomm, ← Category.assoc,
      chosenSection_comp]
  -- Step 3: Compare `p ≫ g'` and `g` on the reduced Jacobson `K`-scheme `Y` via `ext_of_apply_eq`.
  have hpg' : p ≫ g' = g := by
    have hleft_q : (p ≫ g') ≫ qZ = p ≫ qX := by rw [Category.assoc, hg'_q]
    have : LocallyOfFiniteType ((p ≫ g') ≫ qZ) := by
      rw [hleft_q]
      infer_instance
    refine AlgebraicGeometry.ext_of_apply_eq qZ Set.univ isOpen_univ.isLocallyClosed dense_univ
      (fun y _ _ ↦ ?_) (hleft_q.trans hcomm)
    let x := p y
    let ux : (chosenOpen hp x).toScheme := ⟨x, mem_chosenOpen hp x⟩
    have h1 : (p ≫ g') y = ((chosenOpen hp x).ι ≫ g') ux := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      rfl
    rw [h1, ι_glueSections, Scheme.Hom.comp_apply]
    refine hconst _ _ ?_
    change (chosenSection hp x ≫ p) ux = x
    rw [chosenSection_comp]
    rfl
  exact isKernelPairInvariant_of_comp hpg'

end EquivariantAndReducedCriteria

/-! ### Explicit examples on affine lines and localizations -/

section Examples

/-- The projection `Spec (ℚ[X][Y]) ⟶ Spec (ℚ[X])` admits a global section via evaluation at
`Y = 0`. -/
theorem hasGlobalSection_Spec_algebraMap_polynomial_rat :
    HasGlobalSection (Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ))) :=
  (hasGlobalSection_Spec_algebraMap_iff (R := Polynomial ℚ)
    (A := Polynomial (Polynomial ℚ))).mpr ⟨Polynomial.aeval 0⟩

/-- The projection `Spec (ℚ[X][Y]) ⟶ Spec (ℚ[X])` is Zariski-locally split. -/
theorem isLocallySplit_Spec_algebraMap_polynomial_rat :
    IsLocallySplit (Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ))) :=
  hasGlobalSection_Spec_algebraMap_polynomial_rat.isLocallySplit

private noncomputable def shiftPolyRatRingHom : Polynomial ℚ →+* Polynomial ℚ :=
  (Polynomial.aeval (Polynomial.X + 1 : Polynomial ℚ)).toRingHom

/-- Endomorphism of `Spec (ℚ[X][Y])` translating the base coordinate `X ↦ X + 1` and fixing `Y`. -/
noncomputable def shiftBasePolyRatEnd :
    Spec (.of (Polynomial (Polynomial ℚ))) ⟶ Spec (.of (Polynomial (Polynomial ℚ))) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom shiftPolyRatRingHom))

private lemma shiftPolyRatRingHom_ne_id : shiftPolyRatRingHom ≠ RingHom.id (Polynomial ℚ) := by
  intro h
  have hX := congrArg (fun f : Polynomial ℚ →+* Polynomial ℚ ↦ Polynomial.eval 0 (f Polynomial.X)) h
  simp [shiftPolyRatRingHom] at hX

private lemma comm_shiftBasePolyRatEnd :
    Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)) ≫
      Spec.map (CommRingCat.ofHom shiftPolyRatRingHom) =
    shiftBasePolyRatEnd ≫ Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)) := by
  rw [shiftBasePolyRatEnd, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun f ↦ ?_)
  simp [Polynomial.algebraMap_eq]

/-- `shiftBasePolyRatEnd` is a non-identity endomorphism of `Spec (ℚ[X][Y])`. -/
theorem shiftBasePolyRatEnd_ne_id :
    shiftBasePolyRatEnd ≠ 𝟙 (Spec (.of (Polynomial (Polynomial ℚ)))) := by
  intro h
  rw [shiftBasePolyRatEnd, ← Spec.map_id] at h
  have hring := CommRingCat.hom_ext_iff.mp (Spec.map_injective h)
  refine shiftPolyRatRingHom_ne_id (RingHom.ext fun f ↦ ?_)
  have hf := RingHom.congr_fun hring (Polynomial.C f)
  simpa using congrArg (Polynomial.eval 0) hf

/-- `shiftBasePolyRatEnd` is equivariantly kernel-pair invariant along
`Spec (ℚ[X][Y]) ⟶ Spec (ℚ[X])`. -/
theorem isKernelPairInvariant_shiftBasePolyRatEnd :
    IsKernelPairInvariant (Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)))
      (shiftBasePolyRatEnd ≫ Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ))) :=
  isKernelPairInvariant_of_comp comm_shiftBasePolyRatEnd

/-- Equivariantly descending `shiftBasePolyRatEnd` along `Spec (ℚ[X][Y]) ⟶ Spec (ℚ[X])` yields a
non-identity endomorphism of the nontrivial base `Spec (ℚ[X])`. -/
theorem descEquivariant_shiftBasePolyRatEnd_ne_id :
    descEquivariantOfIsLocallySplit
        isLocallySplit_Spec_algebraMap_polynomial_rat
        (Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)))
        shiftBasePolyRatEnd isKernelPairInvariant_shiftBasePolyRatEnd ≠
      𝟙 (Spec (.of (Polynomial ℚ))) := by
  have hdesc :
      descEquivariantOfIsLocallySplit
          isLocallySplit_Spec_algebraMap_polynomial_rat
          (Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)))
          shiftBasePolyRatEnd isKernelPairInvariant_shiftBasePolyRatEnd =
        Spec.map (CommRingCat.ofHom shiftPolyRatRingHom) :=
    (descEquivariantOfIsLocallySplit_unique isLocallySplit_Spec_algebraMap_polynomial_rat _ _ _
      comm_shiftBasePolyRatEnd).symm
  rw [hdesc]
  intro h
  rw [← Spec.map_id] at h
  exact shiftPolyRatRingHom_ne_id (CommRingCat.hom_ext_iff.mp (Spec.map_injective h))

private noncomputable def shearPolyRatRingHom :
    Polynomial (Polynomial ℚ) →+* Polynomial (Polynomial ℚ) :=
  Polynomial.eval₂RingHom
    ((Polynomial.aeval
      (Polynomial.C Polynomial.X + Polynomial.X : Polynomial (Polynomial ℚ))).toRingHom)
    Polynomial.X

/-- Shear endomorphism of `Spec (ℚ[X][Y])` induced by `X ↦ X + Y` and `Y ↦ Y`. -/
noncomputable def shearPolyRatEnd :
    Spec (.of (Polynomial (Polynomial ℚ))) ⟶ Spec (.of (Polynomial (Polynomial ℚ))) :=
  Spec.map (CommRingCat.ofHom shearPolyRatRingHom)

private lemma spec_aeval_comp_algebraMap (c : Polynomial ℚ) :
    Spec.map (CommRingCat.ofHom (Polynomial.aeval c).toRingHom) ≫
        Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)) =
      𝟙 (Spec (.of (Polynomial ℚ))) := by
  rw [Spec.algebraMap, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun f ↦ by simp)

/-- The shear endomorphism `X ↦ X + Y` on `Spec (ℚ[X][Y])` fails kernel-pair invariance along
`Spec (ℚ[X][Y]) ⟶ Spec (ℚ[X])`. -/
theorem not_isKernelPairInvariant_shearPolyRatEnd :
    ¬ IsKernelPairInvariant (Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)))
      (shearPolyRatEnd ≫ Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ))) := by
  intro hinv
  let p := Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ))
  let s₀ : Spec (.of (Polynomial ℚ)) ⟶ Spec (.of (Polynomial (Polynomial ℚ))) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : Polynomial ℚ)).toRingHom)
  let s₁ : Spec (.of (Polynomial ℚ)) ⟶ Spec (.of (Polynomial (Polynomial ℚ))) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (1 : Polynomial ℚ)).toRingHom)
  have hs : s₀ ≫ p = s₁ ≫ p :=
    (spec_aeval_comp_algebraMap 0).trans (spec_aeval_comp_algebraMap 1).symm
  have heq := hinv.comp_eq hs
  dsimp only [s₀, s₁, p] at heq
  rw [← Category.assoc, ← Category.assoc, shearPolyRatEnd, Spec.algebraMap,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp] at heq
  have hring := CommRingCat.hom_ext_iff.mp (Spec.map_injective heq)
  have hX := congrArg (Polynomial.eval 0) (RingHom.congr_fun hring Polynomial.X)
  simp [shearPolyRatRingHom, Polynomial.algebraMap_eq] at hX

/-- Consequently, `shearPolyRatEnd` admits no descended base endomorphism `g'` on `Spec (ℚ[X])`
satisfying `p ≫ g' = shearPolyRatEnd ≫ p`. -/
theorem not_exists_comp_eq_shearPolyRatEnd :
    ¬ ∃ g' : Spec (.of (Polynomial ℚ)) ⟶ Spec (.of (Polynomial ℚ)),
      Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)) ≫ g' =
        shearPolyRatEnd ≫ Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)) := by
  rintro ⟨g', hg'⟩
  exact not_isKernelPairInvariant_shearPolyRatEnd (isKernelPairInvariant_of_comp hg')

example :
    Nontrivial (Spec (.of (Polynomial ℚ))) ∧
      IsLocallySplit (Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ))) ∧
      IsKernelPairInvariant (Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)))
        (shiftBasePolyRatEnd ≫ Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ))) ∧
      descEquivariantOfIsLocallySplit
          isLocallySplit_Spec_algebraMap_polynomial_rat
          (Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)))
          shiftBasePolyRatEnd isKernelPairInvariant_shiftBasePolyRatEnd ≠
        𝟙 (Spec (.of (Polynomial ℚ))) ∧
      ¬ IsKernelPairInvariant (Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)))
        (shearPolyRatEnd ≫ Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ))) ∧
      ¬ ∃ g' : Spec (.of (Polynomial ℚ)) ⟶ Spec (.of (Polynomial ℚ)),
        Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)) ≫ g' =
          shearPolyRatEnd ≫ Spec.algebraMap (Polynomial ℚ) (Polynomial (Polynomial ℚ)) := by
  refine ⟨?_, isLocallySplit_Spec_algebraMap_polynomial_rat,
    isKernelPairInvariant_shiftBasePolyRatEnd, descEquivariant_shiftBasePolyRatEnd_ne_id,
    not_isKernelPairInvariant_shearPolyRatEnd, not_exists_comp_eq_shearPolyRatEnd⟩
  let p₀ : PrimeSpectrum (Polynomial ℚ) := ⊥
  let p₁ : PrimeSpectrum (Polynomial ℚ) := PrimeSpectrum.comap (Polynomial.evalRingHom 0) ⊥
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  have hmem : (Polynomial.X : Polynomial ℚ) ∈ p₁.asIdeal := by simp [p₁]
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (h ▸ hmem))

/-- `Spec (ℤ[1/2] × ℤ[1/3]) ⟶ Spec ℤ` is a regular epimorphism in `Scheme`. -/
theorem isRegularEpi_Spec_algebraMap_int_away_two_prod_three :
    IsRegularEpi
      (Spec.algebraMap ℤ (Localization.Away (2 : ℤ) × Localization.Away (3 : ℤ))) :=
  isRegularEpi_of_isLocallySplit isLocallySplit_Spec_algebraMap_int_away_two_prod_three

/-- `Spec (ℤ[1/2] × ℤ[1/3]) ⟶ Spec ℤ` is an effective epimorphism in `Scheme`. -/
theorem effectiveEpi_Spec_algebraMap_int_away_two_prod_three :
    EffectiveEpi
      (Spec.algebraMap ℤ (Localization.Away (2 : ℤ) × Localization.Away (3 : ℤ))) :=
  effectiveEpi_of_isLocallySplit isLocallySplit_Spec_algebraMap_int_away_two_prod_three

/-- `Spec (ℤ[1/2] × ℤ[1/3]) ⟶ Spec ℤ` is not a split epimorphism, separating `IsLocallySplit`,
`IsRegularEpi`, and `EffectiveEpi` from `IsSplitEpi` over the nontrivial base `Spec ℤ`. -/
theorem not_isSplitEpi_Spec_algebraMap_int_away_two_prod_three :
    ¬ IsSplitEpi
      (Spec.algebraMap ℤ (Localization.Away (2 : ℤ) × Localization.Away (3 : ℤ))) := by
  rw [← hasGlobalSection_iff_isSplitEpi]
  exact not_hasGlobalSection_Spec_algebraMap_int_away_two_prod_three

end Examples

end PaperLib.AlgebraicGeometry.Morphisms
