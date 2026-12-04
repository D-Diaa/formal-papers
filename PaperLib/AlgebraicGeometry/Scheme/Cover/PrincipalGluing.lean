/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.OpenImmersion.ChartOverlap
public import Mathlib.AlgebraicGeometry.Pullbacks

import PaperLib.AlgebraicGeometry.Cover.Refinement
import TauCeti.AlgebraicGeometry.Cover.Open

/-!
# Algebraic Overlap Gluing on Principal-Localization Covers

Given a commutative ring $R$, an indexed family $s : \iota \to R$, commutative $R$-algebras $A_i$
satisfying `IsLocalization.Away (s i) (A i)`, and pairwise overlap $R$-algebras $P_{i, k}$
satisfying `IsLocalization.Away (s i * s k) (P i k)`, localization universality furnishes canonical
transition open immersions $u^{\mathrm{L}}_{i, k} : \mathrm{Spec}(P_{i, k}) \to \mathrm{Spec}(A_i)$
and $u^{\mathrm{R}}_{i, k} : \mathrm{Spec}(P_{i, k}) \to \mathrm{Spec}(A_k)$ represented by
`AlgebraicGeometry.specAwayToAwayRightHom` and `AlgebraicGeometry.specAwayToAwayLeftHom`.

This module develops algebraic overlap compatibility and global morphism amalgamation along
principal-localization covers of $\mathrm{Spec}(R)$. All results are proved unconditionally under
standard Lean axioms:

- `PaperLib.AlgebraicGeometry.IsPrincipalOverlapCompatible` expresses overlap compatibility of a
  chart family $g_i : \mathrm{Spec}(A_i) \to X$ purely on $\mathrm{Spec}(P_{i, k})$, and
  `PaperLib.AlgebraicGeometry.isPrincipalOverlapCompatible_iff_pullback` proves equivalence with
  pullback compatibility on $\mathrm{Spec}(A_i) \times_{\mathrm{Spec}(R)} \mathrm{Spec}(A_k)$.
- Under `Ideal.span (Set.range s) = ⊤`, `PaperLib.AlgebraicGeometry.glueOfIsLocalizationAway` and
  `PaperLib.AlgebraicGeometry.principalLocalizationHomEquiv` establish extensionality (generalizing
  `TauCeti.AlgebraicGeometry.Spec.hom_ext_of_span_eq_top`), gluing, and Hom-set bijections in any
  index universe, specialized to `Localization.Away` for indexed families and subsets.
- Over any base scheme $S$,
  `PaperLib.AlgebraicGeometry.isOver_iff_of_isLocalizationAway_span_eq_top`,
  `PaperLib.AlgebraicGeometry.isOver_glueOfIsLocalizationAway`, and
  `PaperLib.AlgebraicGeometry.principalLocalizationOverHomEquiv` establish relative $S$-morphism
  descent.

## Main definitions

- `PaperLib.AlgebraicGeometry.IsPrincipalOverlapCompatible`: overlap compatibility on
  $\mathrm{Spec}(P_{i, k})$ along `specAwayToAwayRightHom` and `specAwayToAwayLeftHom`.
- `PaperLib.AlgebraicGeometry.glueOfIsLocalizationAway`,
  `PaperLib.AlgebraicGeometry.principalLocalizationHomEquiv`: gluing and Hom-set bijection for
  arbitrary `IsLocalization.Away` chart families.
- `PaperLib.AlgebraicGeometry.glueOfLocalizationAway`,
  `PaperLib.AlgebraicGeometry.localizationAwayHomEquiv`,
  `PaperLib.AlgebraicGeometry.glueOfSpanEqTop`,
  `PaperLib.AlgebraicGeometry.spanEqTopHomEquiv`: specializations to canonical
  `Localization.Away` charts for indexed families and subset generators.
- `PaperLib.AlgebraicGeometry.principalLocalizationOverHomEquiv`: relative $S$-scheme Hom-set
  bijection along principal-localization covers.

## Main results

- `PaperLib.AlgebraicGeometry.isPrincipalOverlapCompatible_iff_pullback`,
  `PaperLib.AlgebraicGeometry.isPrincipalOverlapCompatible_congr_overlap`,
  `PaperLib.AlgebraicGeometry.isPrincipalOverlapCompatible_reindex_iff_of_surjective`: equivalence
  with categorical pullback compatibility, overlap-ring independence, and surjective reindexing.
- `PaperLib.AlgebraicGeometry.hom_ext_of_isLocalizationAway_span_eq_top`,
  `PaperLib.AlgebraicGeometry.hom_eq_iff_of_isLocalizationAway_span_eq_top`,
  `PaperLib.AlgebraicGeometry.existsUnique_of_isPrincipalOverlapCompatible`,
  `PaperLib.AlgebraicGeometry.exists_comp_eq_iff_isPrincipalOverlapCompatible`: extensionality,
  unique gluing, and extendability characterization on $\mathrm{Spec}(R)$.
- `PaperLib.AlgebraicGeometry.hom_ext_of_span_range_eq_top`,
  `PaperLib.AlgebraicGeometry.hom_eq_iff_of_span_range_eq_top`,
  `PaperLib.AlgebraicGeometry.hom_eq_iff_of_span_eq_top`: extensionality on `Localization.Away`
  charts for indexed families and unit-ideal-generating subsets.
- `PaperLib.AlgebraicGeometry.isOver_iff_of_isLocalizationAway_span_eq_top`,
  `PaperLib.AlgebraicGeometry.isOver_glueOfIsLocalizationAway_iff`,
  `PaperLib.AlgebraicGeometry.isOver_glueOfIsLocalizationAway`,
  `PaperLib.AlgebraicGeometry.existsUnique_isOver_of_isPrincipalOverlapCompatible`: relative
  $S$-morphism descent and gluing.

## References

- [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften 166, Ch. I,
  §§2–3, ISBN 978-3-540-05113-8.
- [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52, xvi+496,
  Ch. II, §2, ISBN 0-387-90244-9, MR463157.
- [The Stacks Project, Section 26.14, Gluing schemes](https://stacks.math.columbia.edu/tag/01JA).

## Tags

scheme, open cover, localization, principal open, gluing, pullback, relative scheme
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u v w

namespace PaperLib.AlgebraicGeometry

section OverlapCompatibility

variable {R : Type u} [CommRing R] {ι : Type v}
  (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  (P : ι → ι → Type u) [∀ i k, CommRing (P i k)] [∀ i k, Algebra R (P i k)]
  (s : ι → R) [∀ i, IsLocalization.Away (s i) (A i)]
  [∀ i k, IsLocalization.Away (s i * s k) (P i k)]

/-- Compatibility of a chart family $g_i : \mathrm{Spec}(A_i) \to X$ on multiplicative localization
overlaps $\mathrm{Spec}(P_{i, k})$ along `specAwayToAwayRightHom` and `specAwayToAwayLeftHom`. -/
@[expose]
def IsPrincipalOverlapCompatible {X : Scheme.{u}} (g : ∀ i, Spec (.of (A i)) ⟶ X) : Prop :=
  ∀ i k : ι,
    specAwayToAwayRightHom (A i) (P i k) (s i) (s k) ≫ g i =
      specAwayToAwayLeftHom (A k) (P i k) (s i) (s k) ≫ g k

/-- Logical characterization of `PaperLib.AlgebraicGeometry.IsPrincipalOverlapCompatible`. -/
@[grind =]
theorem isPrincipalOverlapCompatible_iff {X : Scheme.{u}} (g : ∀ i, Spec (.of (A i)) ⟶ X) :
    IsPrincipalOverlapCompatible A P s g ↔ ∀ i k : ι,
      specAwayToAwayRightHom (A i) (P i k) (s i) (s k) ≫ g i =
        specAwayToAwayLeftHom (A k) (P i k) (s i) (s k) ≫ g k :=
  Iff.rfl

/-- The structure inclusions `Spec.algebraMap R (A i)` are compatible on overlaps. -/
theorem isPrincipalOverlapCompatible_specAlgebraMap :
    IsPrincipalOverlapCompatible A P s (fun i ↦ Spec.algebraMap R (A i)) := fun i k ↦ by
  rw [specAwayToAwayRightHom_comp_algebraMap, specAwayToAwayLeftHom_comp_algebraMap]

/-- Restricting any morphism $f : \mathrm{Spec}(R) \to X$ to `Spec (A i)` is overlap-compatible. -/
theorem isPrincipalOverlapCompatible_restrict {X : Scheme.{u}} (f : Spec (.of R) ⟶ X) :
    IsPrincipalOverlapCompatible A P s (fun i ↦ Spec.algebraMap R (A i) ≫ f) := fun i k ↦ by
  rw [specAwayToAwayRightHom_comp_algebraMap_assoc, specAwayToAwayLeftHom_comp_algebraMap_assoc]

/-- Algebraic overlap compatibility on $\mathrm{Spec}(P_{i, k})$ is equivalent to categorical
pullback compatibility on $\mathrm{Spec}(A_i) \times_{\mathrm{Spec}(R)} \mathrm{Spec}(A_k)$. -/
theorem isPrincipalOverlapCompatible_iff_pullback {X : Scheme.{u}}
    (g : ∀ i, Spec (.of (A i)) ⟶ X) :
    IsPrincipalOverlapCompatible A P s g ↔ ∀ i k : ι,
      pullback.fst (Spec.algebraMap R (A i)) (Spec.algebraMap R (A k)) ≫ g i =
        pullback.snd (Spec.algebraMap R (A i)) (Spec.algebraMap R (A k)) ≫ g k := by
  refine ⟨fun hg i k ↦ ?_, fun hp i k ↦ ?_⟩
  · rw [← cancel_epi (specLocalizationAwayMulIsoPullback (A i) (A k) (P i k) (s i) (s k)).hom,
      specLocalizationAwayMulIsoPullback_hom_fst_assoc,
      specLocalizationAwayMulIsoPullback_hom_snd_assoc]
    exact hg i k
  · rw [← specLocalizationAwayMulIsoPullback_hom_fst (A i) (A k) (P i k) (s i) (s k),
      ← specLocalizationAwayMulIsoPullback_hom_snd (A i) (A k) (P i k) (s i) (s k),
      Category.assoc, Category.assoc, hp i k]

end OverlapCompatibility

section OverlapCompatibilityDot

variable {R : Type u} [CommRing R] {ι : Type v}
  {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  {P : ι → ι → Type u} [∀ i k, CommRing (P i k)] [∀ i k, Algebra R (P i k)]
  {s : ι → R} [∀ i, IsLocalization.Away (s i) (A i)]
  [∀ i k, IsLocalization.Away (s i * s k) (P i k)]

/-- Pairwise overlap identity extracted from `IsPrincipalOverlapCompatible`. -/
theorem IsPrincipalOverlapCompatible.eq {X : Scheme.{u}} {g : ∀ i, Spec (.of (A i)) ⟶ X}
    (hg : IsPrincipalOverlapCompatible A P s g) (i k : ι) :
    specAwayToAwayRightHom (A i) (P i k) (s i) (s k) ≫ g i =
      specAwayToAwayLeftHom (A k) (P i k) (s i) (s k) ≫ g k :=
  hg i k

/-- Postcomposing an overlap-compatible family with $h : X \to Y$ preserves compatibility. -/
theorem IsPrincipalOverlapCompatible.comp {X Y : Scheme.{u}}
    {g : ∀ i, Spec (.of (A i)) ⟶ X} (hg : IsPrincipalOverlapCompatible A P s g) (h : X ⟶ Y) :
    IsPrincipalOverlapCompatible A P s (fun i ↦ g i ≫ h) := fun i k ↦ by
  rw [← Category.assoc, hg.eq i k, Category.assoc]

end OverlapCompatibilityDot

section OverlapCompatibilityClosure

variable {R : Type u} [CommRing R] {ι : Type v}

/-- Postcomposition with a monomorphism $h : X \to Y$ reflects and preserves compatibility. -/
theorem isPrincipalOverlapCompatible_comp_mono_iff (A : ι → Type u) [∀ i, CommRing (A i)]
    [∀ i, Algebra R (A i)] (P : ι → ι → Type u) [∀ i k, CommRing (P i k)]
    [∀ i k, Algebra R (P i k)] (s : ι → R) [∀ i, IsLocalization.Away (s i) (A i)]
    [∀ i k, IsLocalization.Away (s i * s k) (P i k)] {X Y : Scheme.{u}}
    (g : ∀ i, Spec (.of (A i)) ⟶ X) (h : X ⟶ Y) [Mono h] :
    IsPrincipalOverlapCompatible A P s (fun i ↦ g i ≫ h) ↔ IsPrincipalOverlapCompatible A P s g :=
  ⟨fun H i k ↦ (cancel_mono h).mp (by simpa only [Category.assoc] using H.eq i k),
    fun hg ↦ hg.comp h⟩

/-- Overlap compatibility is independent of the chosen overlap localizations $P_{i, k}$. -/
theorem isPrincipalOverlapCompatible_congr_overlap (A : ι → Type u) [∀ i, CommRing (A i)]
    [∀ i, Algebra R (A i)] (P P' : ι → ι → Type u) [∀ i k, CommRing (P i k)]
    [∀ i k, CommRing (P' i k)] [∀ i k, Algebra R (P i k)] [∀ i k, Algebra R (P' i k)]
    (s : ι → R) [∀ i, IsLocalization.Away (s i) (A i)]
    [∀ i k, IsLocalization.Away (s i * s k) (P i k)]
    [∀ i k, IsLocalization.Away (s i * s k) (P' i k)]
    {X : Scheme.{u}} (g : ∀ i, Spec (.of (A i)) ⟶ X) :
    IsPrincipalOverlapCompatible A P s g ↔ IsPrincipalOverlapCompatible A P' s g :=
  (isPrincipalOverlapCompatible_iff_pullback A P s g).trans
    (isPrincipalOverlapCompatible_iff_pullback A P' s g).symm

/-- Reindexing along a surjection $\sigma : \kappa \to \iota$ preserves and reflects
compatibility. -/
theorem isPrincipalOverlapCompatible_reindex_iff_of_surjective (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (P : ι → ι → Type u) [∀ i k, CommRing (P i k)]
    [∀ i k, Algebra R (P i k)] (s : ι → R) [∀ i, IsLocalization.Away (s i) (A i)]
    [∀ i k, IsLocalization.Away (s i * s k) (P i k)] {κ : Type w} {σ : κ → ι}
    (hσ : Function.Surjective σ) {X : Scheme.{u}} (g : ∀ i, Spec (.of (A i)) ⟶ X) :
    IsPrincipalOverlapCompatible (fun a ↦ A (σ a)) (fun a b ↦ P (σ a) (σ b))
        (fun a ↦ s (σ a)) (fun a ↦ g (σ a)) ↔ IsPrincipalOverlapCompatible A P s g := by
  refine ⟨fun H i k ↦ ?_, fun hg a b ↦ hg.eq (σ a) (σ b)⟩
  obtain ⟨a, rfl⟩ := hσ i
  obtain ⟨b, rfl⟩ := hσ k
  exact H.eq a b

end OverlapCompatibilityClosure

section Extensionality

variable {R : Type u} [CommRing R] {ι : Type v}
  (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  (s : ι → R) [∀ i, IsLocalization.Away (s i) (A i)]

/-- Two morphisms out of $\mathrm{Spec}(R)$ agree once they agree on every localization chart
$\mathrm{Spec}(A_i)$ of a family $s : \iota \to R$ generating the unit ideal. -/
theorem hom_ext_of_isLocalizationAway_span_eq_top (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} {f₁ f₂ : Spec (.of R) ⟶ X}
    (h : ∀ i : ι, Spec.algebraMap R (A i) ≫ f₁ = Spec.algebraMap R (A i) ≫ f₂) : f₁ = f₂ :=
  (Scheme.localizationAwayOpenCover A s hs).openCover.hom_ext f₁ f₂ h

/-- Two morphisms out of $\mathrm{Spec}(R)$ are equal if and only if they agree on every
localization chart $\mathrm{Spec}(A_i)$ of a unit-ideal-generating family $s : \iota \to R$. -/
theorem hom_eq_iff_of_isLocalizationAway_span_eq_top (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} {f₁ f₂ : Spec (.of R) ⟶ X} :
    f₁ = f₂ ↔ ∀ i : ι, Spec.algebraMap R (A i) ≫ f₁ = Spec.algebraMap R (A i) ≫ f₂ :=
  ⟨fun h _ ↦ h ▸ rfl, hom_ext_of_isLocalizationAway_span_eq_top A s hs⟩

end Extensionality

section Gluing

variable {R : Type u} [CommRing R] {ι : Type v}
  (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  (P : ι → ι → Type u) [∀ i k, CommRing (P i k)] [∀ i k, Algebra R (P i k)]
  (s : ι → R) [∀ i, IsLocalization.Away (s i) (A i)]
  [∀ i k, IsLocalization.Away (s i * s k) (P i k)]

/-- Glues an `IsPrincipalOverlapCompatible` family $g_i : \mathrm{Spec}(A_i) \to X$ over a
unit-ideal-generating family $s : \iota \to R$ into a global morphism $\mathrm{Spec}(R) \to X$. -/
noncomputable def glueOfIsLocalizationAway (hs : Ideal.span (Set.range s) = ⊤) {X : Scheme.{u}}
    (g : ∀ i, Spec (.of (A i)) ⟶ X)
    (hg : IsPrincipalOverlapCompatible A P s g) : Spec (.of R) ⟶ X :=
  (Scheme.localizationAwayOpenCover A s hs).openCover.glueMorphisms g
    ((isPrincipalOverlapCompatible_iff_pullback A P s g).mp hg)

/-- Restricting `glueOfIsLocalizationAway` to each chart `Spec (A i)` recovers `g i`. -/
@[reassoc (attr := simp)]
theorem specAlgebraMap_glueOfIsLocalizationAway (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} (g : ∀ i, Spec (.of (A i)) ⟶ X)
    (hg : IsPrincipalOverlapCompatible A P s g) (i : ι) :
    Spec.algebraMap R (A i) ≫ glueOfIsLocalizationAway A P s hs g hg = g i :=
  (Scheme.localizationAwayOpenCover A s hs).openCover.ι_glueMorphisms g
    ((isPrincipalOverlapCompatible_iff_pullback A P s g).mp hg) i

/-- Uniqueness of the glued morphism out of $\mathrm{Spec}(R)$ from its chart restrictions. -/
theorem glueOfIsLocalizationAway_unique (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} {g : ∀ i, Spec (.of (A i)) ⟶ X}
    (hg : IsPrincipalOverlapCompatible A P s g) {f : Spec (.of R) ⟶ X}
    (hf : ∀ i : ι, Spec.algebraMap R (A i) ≫ f = g i) :
    f = glueOfIsLocalizationAway A P s hs g hg :=
  hom_ext_of_isLocalizationAway_span_eq_top A s hs fun i ↦
    (hf i).trans (specAlgebraMap_glueOfIsLocalizationAway A P s hs g hg i).symm

/-- Characterization of equality with `glueOfIsLocalizationAway` by chart restrictions. -/
theorem eq_glueOfIsLocalizationAway_iff (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} {g : ∀ i, Spec (.of (A i)) ⟶ X}
    (hg : IsPrincipalOverlapCompatible A P s g) {f : Spec (.of R) ⟶ X} :
    f = glueOfIsLocalizationAway A P s hs g hg ↔ ∀ i : ι, Spec.algebraMap R (A i) ≫ f = g i :=
  ⟨fun h i ↦ h ▸ specAlgebraMap_glueOfIsLocalizationAway A P s hs g hg i,
    glueOfIsLocalizationAway_unique A P s hs hg⟩

/-- `glueOfIsLocalizationAway` depends only on $g_i$ and not on the chosen overlap rings $P$. -/
theorem glueOfIsLocalizationAway_congr
    {P' : ι → ι → Type u} [∀ i k, CommRing (P' i k)] [∀ i k, Algebra R (P' i k)]
    [∀ i k, IsLocalization.Away (s i * s k) (P' i k)]
    (hs : Ideal.span (Set.range s) = ⊤) {X : Scheme.{u}} {g₁ g₂ : ∀ i, Spec (.of (A i)) ⟶ X}
    (hg₁ : IsPrincipalOverlapCompatible A P s g₁)
    (hg₂ : IsPrincipalOverlapCompatible A P' s g₂) (h : ∀ i : ι, g₁ i = g₂ i) :
    glueOfIsLocalizationAway A P s hs g₁ hg₁ = glueOfIsLocalizationAway A P' s hs g₂ hg₂ :=
  glueOfIsLocalizationAway_unique A P' s hs hg₂ fun i ↦
    (specAlgebraMap_glueOfIsLocalizationAway A P s hs g₁ hg₁ i).trans (h i)

/-- Every overlap-compatible chart family over a unit-ideal-generating family extends to a unique
morphism out of $\mathrm{Spec}(R)$. -/
theorem existsUnique_of_isPrincipalOverlapCompatible (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} {g : ∀ i, Spec (.of (A i)) ⟶ X}
    (hg : IsPrincipalOverlapCompatible A P s g) :
    ∃! f : Spec (.of R) ⟶ X, ∀ i : ι, Spec.algebraMap R (A i) ≫ f = g i :=
  ⟨glueOfIsLocalizationAway A P s hs g hg,
    specAlgebraMap_glueOfIsLocalizationAway A P s hs g hg,
    fun _ hf ↦ glueOfIsLocalizationAway_unique A P s hs hg hf⟩

/-- Over a unit-ideal-generating family, a chart family extends to $\mathrm{Spec}(R) \to X$ if and
only if it satisfies `IsPrincipalOverlapCompatible`. -/
theorem exists_comp_eq_iff_isPrincipalOverlapCompatible (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} (g : ∀ i, Spec (.of (A i)) ⟶ X) :
    (∃ f : Spec (.of R) ⟶ X, ∀ i : ι, Spec.algebraMap R (A i) ≫ f = g i) ↔
      IsPrincipalOverlapCompatible A P s g := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hg ↦ ⟨glueOfIsLocalizationAway A P s hs g hg,
    specAlgebraMap_glueOfIsLocalizationAway A P s hs g hg⟩⟩
  rw [show g = fun i ↦ Spec.algebraMap R (A i) ≫ f from funext fun i ↦ (hf i).symm]
  exact isPrincipalOverlapCompatible_restrict A P s f

/-- Gluing the open immersions `Spec.algebraMap R (A i)` recovers the identity on `Spec R`. -/
@[simp]
theorem glueOfIsLocalizationAway_specAlgebraMap (hs : Ideal.span (Set.range s) = ⊤)
    {hg : IsPrincipalOverlapCompatible A P s (fun i ↦ Spec.algebraMap R (A i))} :
    glueOfIsLocalizationAway A P s hs (fun i ↦ Spec.algebraMap R (A i)) hg = 𝟙 (Spec (.of R)) :=
  (glueOfIsLocalizationAway_unique A P s hs hg fun _ ↦ Category.comp_id _).symm

/-- Gluing the chart restrictions of $f : \mathrm{Spec}(R) \to X$ recovers $f$. -/
@[simp]
theorem glueOfIsLocalizationAway_restrict (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} (f : Spec (.of R) ⟶ X)
    {hg : IsPrincipalOverlapCompatible A P s (fun i ↦ Spec.algebraMap R (A i) ≫ f)} :
    glueOfIsLocalizationAway A P s hs (fun i ↦ Spec.algebraMap R (A i) ≫ f) hg = f :=
  (glueOfIsLocalizationAway_unique A P s hs hg fun _ ↦ rfl).symm

/-- `glueOfIsLocalizationAway` commutes with postcomposition along $h : X \to Y$. -/
@[reassoc]
theorem glueOfIsLocalizationAway_comp (hs : Ideal.span (Set.range s) = ⊤)
    {X Y : Scheme.{u}} (g : ∀ i, Spec (.of (A i)) ⟶ X)
    (hg : IsPrincipalOverlapCompatible A P s g) (h : X ⟶ Y) :
    glueOfIsLocalizationAway A P s hs g hg ≫ h =
      glueOfIsLocalizationAway A P s hs (fun i ↦ g i ≫ h) (hg.comp h) :=
  glueOfIsLocalizationAway_unique A P s hs (hg.comp h) fun i ↦
    specAlgebraMap_glueOfIsLocalizationAway_assoc A P s hs g hg i h

/-- Bijection between morphisms $\mathrm{Spec}(R) \to X$ and overlap-compatible chart families
$\mathrm{Spec}(A_i) \to X$, induced by restriction along `Spec.algebraMap R (A i)`. -/
@[expose]
noncomputable def principalLocalizationHomEquiv (hs : Ideal.span (Set.range s) = ⊤)
    (X : Scheme.{u}) :
    (Spec (.of R) ⟶ X) ≃
      {g : ∀ i, Spec (.of (A i)) ⟶ X // IsPrincipalOverlapCompatible A P s g} where
  toFun f := ⟨fun i ↦ Spec.algebraMap R (A i) ≫ f, isPrincipalOverlapCompatible_restrict A P s f⟩
  invFun g := glueOfIsLocalizationAway A P s hs g.1 g.2
  left_inv f := glueOfIsLocalizationAway_restrict A P s hs f
  right_inv g := Subtype.ext <| funext fun i ↦
    specAlgebraMap_glueOfIsLocalizationAway A P s hs g.1 g.2 i

/-- Forward evaluation of `principalLocalizationHomEquiv` at chart index `i`. -/
@[simp, grind =]
theorem principalLocalizationHomEquiv_apply (hs : Ideal.span (Set.range s) = ⊤) (X : Scheme.{u})
    (f : Spec (.of R) ⟶ X) (i : ι) :
    (principalLocalizationHomEquiv A P s hs X f).1 i = Spec.algebraMap R (A i) ≫ f := rfl

/-- Inverse evaluation of `principalLocalizationHomEquiv` via `glueOfIsLocalizationAway`. -/
@[simp, grind =]
theorem principalLocalizationHomEquiv_symm_apply (hs : Ideal.span (Set.range s) = ⊤)
    (X : Scheme.{u})
    (g : {g : ∀ i, Spec (.of (A i)) ⟶ X // IsPrincipalOverlapCompatible A P s g}) :
    (principalLocalizationHomEquiv A P s hs X).symm g =
      glueOfIsLocalizationAway A P s hs g.1 g.2 := rfl

/-- `principalLocalizationHomEquiv` sends $\mathrm{id}_{\mathrm{Spec}(R)}$ to
`(Spec.algebraMap R (A i))`. -/
@[simp]
theorem principalLocalizationHomEquiv_id (hs : Ideal.span (Set.range s) = ⊤) :
    principalLocalizationHomEquiv A P s hs (Spec (.of R)) (𝟙 (Spec (.of R))) =
      ⟨fun i ↦ Spec.algebraMap R (A i), isPrincipalOverlapCompatible_specAlgebraMap A P s⟩ := by
  ext i; exact Category.comp_id _

/-- `principalLocalizationHomEquiv` commutes with postcomposition along $h : X \to Y$. -/
theorem principalLocalizationHomEquiv_comp (hs : Ideal.span (Set.range s) = ⊤)
    {X Y : Scheme.{u}} (f : Spec (.of R) ⟶ X) (h : X ⟶ Y) :
    principalLocalizationHomEquiv A P s hs Y (f ≫ h) =
      ⟨fun i ↦ (principalLocalizationHomEquiv A P s hs X f).1 i ≫ h,
        (principalLocalizationHomEquiv A P s hs X f).2.comp h⟩ := by
  ext i; exact (Category.assoc _ _ _).symm

end Gluing

section CanonicalLocalizationAway

variable {R : Type u} [CommRing R]

section IndexedFamily

variable {ι : Type v} (s : ι → R)

/-- Two morphisms out of $\mathrm{Spec}(R)$ agree once they agree on every
`Spec (Localization.Away (s i))` chart of a unit-ideal-generating family $s : \iota \to R$. -/
theorem hom_ext_of_span_range_eq_top (hs : Ideal.span (Set.range s) = ⊤) {X : Scheme.{u}}
    {f₁ f₂ : Spec (.of R) ⟶ X}
    (h : ∀ i : ι, Spec.algebraMap R (Localization.Away (s i)) ≫ f₁ =
      Spec.algebraMap R (Localization.Away (s i)) ≫ f₂) : f₁ = f₂ :=
  hom_ext_of_isLocalizationAway_span_eq_top (fun i ↦ Localization.Away (s i)) s hs h

/-- Equality of morphisms out of $\mathrm{Spec}(R)$ on `Localization.Away (s i)` charts. -/
theorem hom_eq_iff_of_span_range_eq_top (hs : Ideal.span (Set.range s) = ⊤) {X : Scheme.{u}}
    {f₁ f₂ : Spec (.of R) ⟶ X} :
    f₁ = f₂ ↔ ∀ i : ι, Spec.algebraMap R (Localization.Away (s i)) ≫ f₁ =
      Spec.algebraMap R (Localization.Away (s i)) ≫ f₂ :=
  hom_eq_iff_of_isLocalizationAway_span_eq_top (fun i ↦ Localization.Away (s i)) s hs

/-- Glues a compatible family on `Spec (Localization.Away (s i))` over unit-ideal generators. -/
noncomputable def glueOfLocalizationAway (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} (g : ∀ i, Spec (.of (Localization.Away (s i))) ⟶ X)
    (hg : IsPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
      (fun i k ↦ Localization.Away (s i * s k)) s g) : Spec (.of R) ⟶ X :=
  glueOfIsLocalizationAway (fun i ↦ Localization.Away (s i))
    (fun i k ↦ Localization.Away (s i * s k)) s hs g hg

/-- Restricting `glueOfLocalizationAway` to `Spec (Localization.Away (s i))` recovers `g i`. -/
@[reassoc (attr := simp)]
theorem specAlgebraMap_glueOfLocalizationAway (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} (g : ∀ i, Spec (.of (Localization.Away (s i))) ⟶ X)
    (hg : IsPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
      (fun i k ↦ Localization.Away (s i * s k)) s g) (i : ι) :
    Spec.algebraMap R (Localization.Away (s i)) ≫ glueOfLocalizationAway s hs g hg = g i :=
  specAlgebraMap_glueOfIsLocalizationAway (fun i ↦ Localization.Away (s i))
    (fun i k ↦ Localization.Away (s i * s k)) s hs g hg i

/-- Uniqueness of `glueOfLocalizationAway` from its chart restrictions. -/
theorem glueOfLocalizationAway_unique (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} {g : ∀ i, Spec (.of (Localization.Away (s i))) ⟶ X}
    (hg : IsPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
      (fun i k ↦ Localization.Away (s i * s k)) s g) {f : Spec (.of R) ⟶ X}
    (hf : ∀ i : ι, Spec.algebraMap R (Localization.Away (s i)) ≫ f = g i) :
    f = glueOfLocalizationAway s hs g hg :=
  glueOfIsLocalizationAway_unique (fun i ↦ Localization.Away (s i))
    (fun i k ↦ Localization.Away (s i * s k)) s hs hg hf

/-- Characterization of equality with `glueOfLocalizationAway` by chart restrictions. -/
theorem eq_glueOfLocalizationAway_iff (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} {g : ∀ i, Spec (.of (Localization.Away (s i))) ⟶ X}
    (hg : IsPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
      (fun i k ↦ Localization.Away (s i * s k)) s g) {f : Spec (.of R) ⟶ X} :
    f = glueOfLocalizationAway s hs g hg ↔
      ∀ i : ι, Spec.algebraMap R (Localization.Away (s i)) ≫ f = g i :=
  eq_glueOfIsLocalizationAway_iff (fun i ↦ Localization.Away (s i))
    (fun i k ↦ Localization.Away (s i * s k)) s hs hg

/-- Every compatible family on `Spec (Localization.Away (s i))` extends uniquely to `Spec R`. -/
theorem existsUnique_of_span_range_eq_top (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} {g : ∀ i, Spec (.of (Localization.Away (s i))) ⟶ X}
    (hg : IsPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
      (fun i k ↦ Localization.Away (s i * s k)) s g) :
    ∃! f : Spec (.of R) ⟶ X,
      ∀ i : ι, Spec.algebraMap R (Localization.Away (s i)) ≫ f = g i :=
  existsUnique_of_isPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
    (fun i k ↦ Localization.Away (s i * s k)) s hs hg

/-- Global extendability on `Localization.Away` charts is equivalent to overlap compatibility. -/
theorem exists_comp_eq_iff_of_span_range_eq_top (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} (g : ∀ i, Spec (.of (Localization.Away (s i))) ⟶ X) :
    (∃ f : Spec (.of R) ⟶ X, ∀ i : ι, Spec.algebraMap R (Localization.Away (s i)) ≫ f = g i) ↔
      IsPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
        (fun i k ↦ Localization.Away (s i * s k)) s g :=
  exists_comp_eq_iff_isPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
    (fun i k ↦ Localization.Away (s i * s k)) s hs g

/-- Gluing the open immersions `Spec.algebraMap R (Localization.Away (s i))` gives `𝟙 (Spec R)`. -/
@[simp]
theorem glueOfLocalizationAway_specAlgebraMap (hs : Ideal.span (Set.range s) = ⊤)
    {hg : IsPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
      (fun i k ↦ Localization.Away (s i * s k)) s
      (fun i ↦ Spec.algebraMap R (Localization.Away (s i)))} :
    glueOfLocalizationAway s hs (fun i ↦ Spec.algebraMap R (Localization.Away (s i))) hg =
      𝟙 (Spec (.of R)) :=
  glueOfIsLocalizationAway_specAlgebraMap (fun i ↦ Localization.Away (s i))
    (fun i k ↦ Localization.Away (s i * s k)) s hs

/-- Gluing the `Localization.Away (s i)` chart restrictions of `f` recovers `f`. -/
@[simp]
theorem glueOfLocalizationAway_restrict (hs : Ideal.span (Set.range s) = ⊤)
    {X : Scheme.{u}} (f : Spec (.of R) ⟶ X)
    {hg : IsPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
      (fun i k ↦ Localization.Away (s i * s k)) s
      (fun i ↦ Spec.algebraMap R (Localization.Away (s i)) ≫ f)} :
    glueOfLocalizationAway s hs (fun i ↦ Spec.algebraMap R (Localization.Away (s i)) ≫ f) hg =
      f :=
  glueOfIsLocalizationAway_restrict (fun i ↦ Localization.Away (s i))
    (fun i k ↦ Localization.Away (s i * s k)) s hs f

/-- `glueOfLocalizationAway` commutes with postcomposition along `h : X ⟶ Y`. -/
@[reassoc]
theorem glueOfLocalizationAway_comp (hs : Ideal.span (Set.range s) = ⊤)
    {X Y : Scheme.{u}} (g : ∀ i, Spec (.of (Localization.Away (s i))) ⟶ X)
    (hg : IsPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
      (fun i k ↦ Localization.Away (s i * s k)) s g) (h : X ⟶ Y) :
    glueOfLocalizationAway s hs g hg ≫ h =
      glueOfLocalizationAway s hs (fun i ↦ g i ≫ h) (hg.comp h) :=
  glueOfIsLocalizationAway_comp (fun i ↦ Localization.Away (s i))
    (fun i k ↦ Localization.Away (s i * s k)) s hs g hg h

/-- Canonical ring-localization gluing bijection out of $\mathrm{Spec}(R)$ for $s : \iota \to R$. -/
@[expose]
noncomputable def localizationAwayHomEquiv (hs : Ideal.span (Set.range s) = ⊤) (X : Scheme.{u}) :
    (Spec (.of R) ⟶ X) ≃
      {g : ∀ i, Spec (.of (Localization.Away (s i))) ⟶ X //
        IsPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
          (fun i k ↦ Localization.Away (s i * s k)) s g} :=
  principalLocalizationHomEquiv (fun i ↦ Localization.Away (s i))
    (fun i k ↦ Localization.Away (s i * s k)) s hs X

/-- Forward evaluation of `localizationAwayHomEquiv` at chart index `i`. -/
@[simp, grind =]
theorem localizationAwayHomEquiv_apply (hs : Ideal.span (Set.range s) = ⊤)
    (X : Scheme.{u}) (f : Spec (.of R) ⟶ X) (i : ι) :
    (localizationAwayHomEquiv s hs X f).1 i = Spec.algebraMap R (Localization.Away (s i)) ≫ f :=
  rfl

/-- Inverse evaluation of `localizationAwayHomEquiv` via `glueOfLocalizationAway`. -/
@[simp, grind =]
theorem localizationAwayHomEquiv_symm_apply (hs : Ideal.span (Set.range s) = ⊤) (X : Scheme.{u})
    (g : {g : ∀ i, Spec (.of (Localization.Away (s i))) ⟶ X //
      IsPrincipalOverlapCompatible (fun i ↦ Localization.Away (s i))
        (fun i k ↦ Localization.Away (s i * s k)) s g}) :
    (localizationAwayHomEquiv s hs X).symm g = glueOfLocalizationAway s hs g.1 g.2 := by
  rfl

/-- `localizationAwayHomEquiv` sends `𝟙 (Spec (.of R))` to the structure immersions. -/
@[simp]
theorem localizationAwayHomEquiv_id (hs : Ideal.span (Set.range s) = ⊤) :
    localizationAwayHomEquiv s hs (Spec (.of R)) (𝟙 (Spec (.of R))) =
      ⟨fun i ↦ Spec.algebraMap R (Localization.Away (s i)),
        isPrincipalOverlapCompatible_specAlgebraMap _ _ s⟩ :=
  principalLocalizationHomEquiv_id (fun i ↦ Localization.Away (s i))
    (fun i k ↦ Localization.Away (s i * s k)) s hs

/-- `localizationAwayHomEquiv` commutes with postcomposition along `h : X ⟶ Y`. -/
theorem localizationAwayHomEquiv_comp (hs : Ideal.span (Set.range s) = ⊤)
    {X Y : Scheme.{u}} (f : Spec (.of R) ⟶ X) (h : X ⟶ Y) :
    localizationAwayHomEquiv s hs Y (f ≫ h) =
      ⟨fun i ↦ (localizationAwayHomEquiv s hs X f).1 i ≫ h,
        (localizationAwayHomEquiv s hs X f).2.comp h⟩ :=
  principalLocalizationHomEquiv_comp (fun i ↦ Localization.Away (s i))
    (fun i k ↦ Localization.Away (s i * s k)) s hs f h

end IndexedFamily

section SubsetGenerators

variable (E : Set R)

/-- Equality of morphisms out of `Spec R` via $a \in E$ when `Ideal.span E = ⊤`. -/
theorem hom_eq_iff_of_span_eq_top (hE : Ideal.span E = ⊤) {X : Scheme.{u}}
    {f₁ f₂ : Spec (.of R) ⟶ X} :
    f₁ = f₂ ↔ ∀ a : E, Spec.algebraMap R (Localization.Away a.1) ≫ f₁ =
      Spec.algebraMap R (Localization.Away a.1) ≫ f₂ :=
  ⟨fun h _ ↦ h ▸ rfl, TauCeti.AlgebraicGeometry.Spec.hom_ext_of_span_eq_top E hE⟩

/-- Glues a compatible family indexed by $E \subseteq R$ with `Ideal.span E = ⊤`. -/
noncomputable def glueOfSpanEqTop (hE : Ideal.span E = ⊤)
    {X : Scheme.{u}} (g : ∀ a : E, Spec (.of (Localization.Away a.1)) ⟶ X)
    (hg : IsPrincipalOverlapCompatible (fun a : E ↦ Localization.Away a.1)
      (fun a b : E ↦ Localization.Away (a.1 * b.1)) Subtype.val g) : Spec (.of R) ⟶ X :=
  glueOfLocalizationAway (Subtype.val : E → R) (by rwa [Subtype.range_coe]) g hg

/-- Restricting `glueOfSpanEqTop` to `Spec (Localization.Away a.1)` recovers `g a`. -/
@[reassoc (attr := simp)]
theorem specAlgebraMap_glueOfSpanEqTop (hE : Ideal.span E = ⊤)
    {X : Scheme.{u}} (g : ∀ a : E, Spec (.of (Localization.Away a.1)) ⟶ X)
    (hg : IsPrincipalOverlapCompatible (fun a : E ↦ Localization.Away a.1)
      (fun a b : E ↦ Localization.Away (a.1 * b.1)) Subtype.val g) (a : E) :
    Spec.algebraMap R (Localization.Away a.1) ≫ glueOfSpanEqTop E hE g hg = g a :=
  specAlgebraMap_glueOfLocalizationAway (Subtype.val : E → R) (by rwa [Subtype.range_coe]) g hg a

/-- Uniqueness of `glueOfSpanEqTop` from its chart restrictions over `a : E`. -/
theorem glueOfSpanEqTop_unique (hE : Ideal.span E = ⊤)
    {X : Scheme.{u}} {g : ∀ a : E, Spec (.of (Localization.Away a.1)) ⟶ X}
    (hg : IsPrincipalOverlapCompatible (fun a : E ↦ Localization.Away a.1)
      (fun a b : E ↦ Localization.Away (a.1 * b.1)) Subtype.val g) {f : Spec (.of R) ⟶ X}
    (hf : ∀ a : E, Spec.algebraMap R (Localization.Away a.1) ≫ f = g a) :
    f = glueOfSpanEqTop E hE g hg :=
  glueOfLocalizationAway_unique (Subtype.val : E → R) (by rwa [Subtype.range_coe]) hg hf

/-- Characterization of equality with `glueOfSpanEqTop` by chart restrictions over `a : E`. -/
theorem eq_glueOfSpanEqTop_iff (hE : Ideal.span E = ⊤)
    {X : Scheme.{u}} {g : ∀ a : E, Spec (.of (Localization.Away a.1)) ⟶ X}
    (hg : IsPrincipalOverlapCompatible (fun a : E ↦ Localization.Away a.1)
      (fun a b : E ↦ Localization.Away (a.1 * b.1)) Subtype.val g) {f : Spec (.of R) ⟶ X} :
    f = glueOfSpanEqTop E hE g hg ↔
      ∀ a : E, Spec.algebraMap R (Localization.Away a.1) ≫ f = g a :=
  eq_glueOfLocalizationAway_iff (Subtype.val : E → R) (by rwa [Subtype.range_coe]) hg

/-- Every compatible family indexed by `a : E` (`Ideal.span E = ⊤`) extends uniquely to `Spec R`.
-/
theorem existsUnique_of_span_eq_top (hE : Ideal.span E = ⊤)
    {X : Scheme.{u}} {g : ∀ a : E, Spec (.of (Localization.Away a.1)) ⟶ X}
    (hg : IsPrincipalOverlapCompatible (fun a : E ↦ Localization.Away a.1)
      (fun a b : E ↦ Localization.Away (a.1 * b.1)) Subtype.val g) :
    ∃! f : Spec (.of R) ⟶ X,
      ∀ a : E, Spec.algebraMap R (Localization.Away a.1) ≫ f = g a :=
  existsUnique_of_span_range_eq_top (Subtype.val : E → R) (by rwa [Subtype.range_coe]) hg

/-- Global extendability across $a \in E$ (`Ideal.span E = ⊤`) iff overlap compatibility. -/
theorem exists_comp_eq_iff_of_span_eq_top (hE : Ideal.span E = ⊤)
    {X : Scheme.{u}} (g : ∀ a : E, Spec (.of (Localization.Away a.1)) ⟶ X) :
    (∃ f : Spec (.of R) ⟶ X, ∀ a : E, Spec.algebraMap R (Localization.Away a.1) ≫ f = g a) ↔
      IsPrincipalOverlapCompatible (fun a : E ↦ Localization.Away a.1)
        (fun a b : E ↦ Localization.Away (a.1 * b.1)) Subtype.val g :=
  exists_comp_eq_iff_of_span_range_eq_top (Subtype.val : E → R) (by rwa [Subtype.range_coe]) g

/-- Gluing the open immersions `Spec.algebraMap R (Localization.Away a.1)` gives `𝟙 (Spec R)`. -/
@[simp]
theorem glueOfSpanEqTop_specAlgebraMap (hE : Ideal.span E = ⊤)
    {hg : IsPrincipalOverlapCompatible (fun a : E ↦ Localization.Away a.1)
      (fun a b : E ↦ Localization.Away (a.1 * b.1)) Subtype.val
      (fun a : E ↦ Spec.algebraMap R (Localization.Away a.1))} :
    glueOfSpanEqTop E hE (fun a : E ↦ Spec.algebraMap R (Localization.Away a.1)) hg =
      𝟙 (Spec (.of R)) :=
  glueOfLocalizationAway_specAlgebraMap (Subtype.val : E → R) (by rwa [Subtype.range_coe])

/-- Gluing the restrictions of `f : Spec (.of R) ⟶ X` over `a : E` recovers `f`. -/
@[simp]
theorem glueOfSpanEqTop_restrict (hE : Ideal.span E = ⊤)
    {X : Scheme.{u}} (f : Spec (.of R) ⟶ X)
    {hg : IsPrincipalOverlapCompatible (fun a : E ↦ Localization.Away a.1)
      (fun a b : E ↦ Localization.Away (a.1 * b.1)) Subtype.val
      (fun a : E ↦ Spec.algebraMap R (Localization.Away a.1) ≫ f)} :
    glueOfSpanEqTop E hE (fun a : E ↦ Spec.algebraMap R (Localization.Away a.1) ≫ f) hg = f :=
  glueOfLocalizationAway_restrict (Subtype.val : E → R) (by rwa [Subtype.range_coe]) f

/-- `glueOfSpanEqTop` commutes with postcomposition along `h : X ⟶ Y`. -/
@[reassoc]
theorem glueOfSpanEqTop_comp (hE : Ideal.span E = ⊤)
    {X Y : Scheme.{u}} (g : ∀ a : E, Spec (.of (Localization.Away a.1)) ⟶ X)
    (hg : IsPrincipalOverlapCompatible (fun a : E ↦ Localization.Away a.1)
      (fun a b : E ↦ Localization.Away (a.1 * b.1)) Subtype.val g) (h : X ⟶ Y) :
    glueOfSpanEqTop E hE g hg ≫ h = glueOfSpanEqTop E hE (fun a ↦ g a ≫ h) (hg.comp h) :=
  glueOfLocalizationAway_comp (Subtype.val : E → R) (by rwa [Subtype.range_coe]) g hg h

/-- Hom-set bijection out of `Spec R` for a subset $E \subseteq R$ with `Ideal.span E = ⊤`. -/
@[expose]
noncomputable def spanEqTopHomEquiv (hE : Ideal.span E = ⊤) (X : Scheme.{u}) :
    (Spec (.of R) ⟶ X) ≃
      {g : ∀ a : E, Spec (.of (Localization.Away a.1)) ⟶ X //
        IsPrincipalOverlapCompatible (fun a : E ↦ Localization.Away a.1)
          (fun a b : E ↦ Localization.Away (a.1 * b.1)) Subtype.val g} :=
  localizationAwayHomEquiv (Subtype.val : E → R) (by rwa [Subtype.range_coe]) X

/-- Forward evaluation of `spanEqTopHomEquiv` at generator `a : E`. -/
@[simp, grind =]
theorem spanEqTopHomEquiv_apply (hE : Ideal.span E = ⊤) (X : Scheme.{u})
    (f : Spec (.of R) ⟶ X) (a : E) :
    (spanEqTopHomEquiv E hE X f).1 a = Spec.algebraMap R (Localization.Away a.1) ≫ f := rfl

/-- Inverse evaluation of `spanEqTopHomEquiv` via `glueOfSpanEqTop`. -/
@[simp, grind =]
theorem spanEqTopHomEquiv_symm_apply (hE : Ideal.span E = ⊤) (X : Scheme.{u})
    (g : {g : ∀ a : E, Spec (.of (Localization.Away a.1)) ⟶ X //
      IsPrincipalOverlapCompatible (fun a : E ↦ Localization.Away a.1)
        (fun a b : E ↦ Localization.Away (a.1 * b.1)) Subtype.val g}) :
    (spanEqTopHomEquiv E hE X).symm g = glueOfSpanEqTop E hE g.1 g.2 := by
  rfl

/-- `spanEqTopHomEquiv` sends `𝟙 (Spec (.of R))` to the structure immersions over `a : E`. -/
@[simp]
theorem spanEqTopHomEquiv_id (hE : Ideal.span E = ⊤) :
    spanEqTopHomEquiv E hE (Spec (.of R)) (𝟙 (Spec (.of R))) =
      ⟨fun a : E ↦ Spec.algebraMap R (Localization.Away a.1),
        isPrincipalOverlapCompatible_specAlgebraMap _ _ Subtype.val⟩ :=
  localizationAwayHomEquiv_id (Subtype.val : E → R) (by rwa [Subtype.range_coe])

/-- `spanEqTopHomEquiv` commutes with postcomposition along `h : X ⟶ Y`. -/
theorem spanEqTopHomEquiv_comp (hE : Ideal.span E = ⊤)
    {X Y : Scheme.{u}} (f : Spec (.of R) ⟶ X) (h : X ⟶ Y) :
    spanEqTopHomEquiv E hE Y (f ≫ h) =
      ⟨fun a ↦ (spanEqTopHomEquiv E hE X f).1 a ≫ h,
        (spanEqTopHomEquiv E hE X f).2.comp h⟩ :=
  localizationAwayHomEquiv_comp (Subtype.val : E → R) (by rwa [Subtype.range_coe]) f h

end SubsetGenerators

end CanonicalLocalizationAway

section RelativeOverExt

variable {R : Type u} [CommRing R] {ι : Type v}
  (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  (s : ι → R) [∀ i, IsLocalization.Away (s i) (A i)]

/-- Relative to $S$, $f : \mathrm{Spec}(R) \to X$ is an $S$-morphism iff it commutes with the
structure morphisms to $S$ on every localization chart `Spec (A i)`. -/
theorem isOver_iff_of_isLocalizationAway_span_eq_top (hs : Ideal.span (Set.range s) = ⊤)
    (S : Scheme.{u}) {X : Scheme.{u}} [(Spec (.of R)).Over S] [X.Over S] (f : Spec (.of R) ⟶ X) :
    f.IsOver S ↔ ∀ i : ι,
      Spec.algebraMap R (A i) ≫ f ≫ (X ↘ S) = Spec.algebraMap R (A i) ≫ (Spec (.of R) ↘ S) := by
  rw [Scheme.Hom.isOver_iff, hom_eq_iff_of_isLocalizationAway_span_eq_top A s hs]

end RelativeOverExt

section RelativeOverGluing

variable {R : Type u} [CommRing R] {ι : Type v}
  (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  (P : ι → ι → Type u) [∀ i k, CommRing (P i k)] [∀ i k, Algebra R (P i k)]
  (s : ι → R) [∀ i, IsLocalization.Away (s i) (A i)]
  [∀ i k, IsLocalization.Away (s i * s k) (P i k)]

/-- `glueOfIsLocalizationAway` is an $S$-morphism iff each $g_i$ commutes with `↘ S`. -/
theorem isOver_glueOfIsLocalizationAway_iff (hs : Ideal.span (Set.range s) = ⊤)
    (S : Scheme.{u}) {X : Scheme.{u}} [(Spec (.of R)).Over S] [X.Over S]
    (g : ∀ i, Spec (.of (A i)) ⟶ X) (hg : IsPrincipalOverlapCompatible A P s g) :
    (glueOfIsLocalizationAway A P s hs g hg).IsOver S ↔
      ∀ i : ι, g i ≫ (X ↘ S) = Spec.algebraMap R (A i) ≫ (Spec (.of R) ↘ S) := by
  rw [isOver_iff_of_isLocalizationAway_span_eq_top A s hs S]
  exact forall_congr' fun i ↦ by rw [specAlgebraMap_glueOfIsLocalizationAway_assoc]

/-- An overlap-compatible family commuting chartwise with `↘ S` glues to an $S$-morphism. -/
theorem isOver_glueOfIsLocalizationAway (hs : Ideal.span (Set.range s) = ⊤)
    (S : Scheme.{u}) {X : Scheme.{u}} [(Spec (.of R)).Over S] [X.Over S]
    {g : ∀ i, Spec (.of (A i)) ⟶ X} (hg : IsPrincipalOverlapCompatible A P s g)
    (hS : ∀ i : ι, g i ≫ (X ↘ S) = Spec.algebraMap R (A i) ≫ (Spec (.of R) ↘ S)) :
    (glueOfIsLocalizationAway A P s hs g hg).IsOver S :=
  (isOver_glueOfIsLocalizationAway_iff A P s hs S g hg).mpr hS

/-- Unique $S$-morphism amalgamation for an overlap-compatible relative chart family. -/
theorem existsUnique_isOver_of_isPrincipalOverlapCompatible (hs : Ideal.span (Set.range s) = ⊤)
    (S : Scheme.{u}) {X : Scheme.{u}} [(Spec (.of R)).Over S] [X.Over S]
    {g : ∀ i, Spec (.of (A i)) ⟶ X} (hg : IsPrincipalOverlapCompatible A P s g)
    (hS : ∀ i : ι, g i ≫ (X ↘ S) = Spec.algebraMap R (A i) ≫ (Spec (.of R) ↘ S)) :
    ∃! f : Spec (.of R) ⟶ X, f.IsOver S ∧ ∀ i : ι, Spec.algebraMap R (A i) ≫ f = g i :=
  ⟨glueOfIsLocalizationAway A P s hs g hg,
    ⟨isOver_glueOfIsLocalizationAway A P s hs S hg hS,
      specAlgebraMap_glueOfIsLocalizationAway A P s hs g hg⟩,
    fun _ hf ↦ glueOfIsLocalizationAway_unique A P s hs hg hf.2⟩

/-- Bijection between $S$-morphisms `Spec R ⟶ X` and overlap-compatible $S$-chart families. -/
@[expose]
noncomputable def principalLocalizationOverHomEquiv (hs : Ideal.span (Set.range s) = ⊤)
    (S X : Scheme.{u}) [(Spec (.of R)).Over S] [X.Over S] :
    {f : Spec (.of R) ⟶ X // f.IsOver S} ≃
      {g : ∀ i, Spec (.of (A i)) ⟶ X //
        IsPrincipalOverlapCompatible A P s g ∧
          ∀ i : ι, g i ≫ (X ↘ S) = Spec.algebraMap R (A i) ≫ (Spec (.of R) ↘ S)} where
  toFun f :=
    ⟨fun i ↦ Spec.algebraMap R (A i) ≫ f.1, isPrincipalOverlapCompatible_restrict A P s f.1,
      (isOver_iff_of_isLocalizationAway_span_eq_top A s hs S f.1).mp f.2⟩
  invFun g :=
    ⟨glueOfIsLocalizationAway A P s hs g.1 g.2.1,
      isOver_glueOfIsLocalizationAway A P s hs S g.2.1 g.2.2⟩
  left_inv f := Subtype.ext <| glueOfIsLocalizationAway_restrict A P s hs f.1
  right_inv g := Subtype.ext <| funext fun i ↦
    specAlgebraMap_glueOfIsLocalizationAway A P s hs g.1 g.2.1 i

/-- Forward evaluation of `principalLocalizationOverHomEquiv` at chart index `i`. -/
@[simp, grind =]
theorem principalLocalizationOverHomEquiv_apply (hs : Ideal.span (Set.range s) = ⊤)
    (S X : Scheme.{u}) [(Spec (.of R)).Over S] [X.Over S]
    (f : {f : Spec (.of R) ⟶ X // f.IsOver S}) (i : ι) :
    (principalLocalizationOverHomEquiv A P s hs S X f).1 i = Spec.algebraMap R (A i) ≫ f.1 := rfl

/-- Inverse evaluation of `principalLocalizationOverHomEquiv` via `glueOfIsLocalizationAway`. -/
@[simp, grind =]
theorem principalLocalizationOverHomEquiv_symm_apply (hs : Ideal.span (Set.range s) = ⊤)
    (S X : Scheme.{u}) [(Spec (.of R)).Over S] [X.Over S]
    (g : {g : ∀ i, Spec (.of (A i)) ⟶ X //
      IsPrincipalOverlapCompatible A P s g ∧
        ∀ i : ι, g i ≫ (X ↘ S) = Spec.algebraMap R (A i) ≫ (Spec (.of R) ↘ S)}) :
    ((principalLocalizationOverHomEquiv A P s hs S X).symm g).1 =
      glueOfIsLocalizationAway A P s hs g.1 g.2.1 := rfl

end RelativeOverGluing

section PolynomialRatWitnesses

private noncomputable def evalPrimePointRat (c : ℚ) : Spec (.of (Polynomial ℚ)) :=
  PrimeSpectrum.comap (Polynomial.evalRingHom c)
    ⟨⊥, ⟨bot_ne_top, fun {a b} hab ↦ by simpa only [Ideal.mem_bot, mul_eq_zero] using hab⟩⟩

private lemma mem_evalPrimePointRat_iff (c : ℚ) (p : Polynomial ℚ) :
    p ∈ (evalPrimePointRat c).asIdeal ↔ Polynomial.eval c p = 0 := by
  change Polynomial.evalRingHom c p ∈ (⊥ : Ideal ℚ) ↔ Polynomial.eval c p = 0
  rw [Ideal.mem_bot, Polynomial.coe_evalRingHom]

private noncomputable def principalGluingPosChart (i : Fin 2) :
    Spec (.of (Localization.Away (![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] i))) ⟶
      Spec (.of (Polynomial ℚ)) :=
  let s : Fin 2 → Polynomial ℚ := ![Polynomial.X, 1 - Polynomial.X]
  Fin.cases
    (Spec.map (CommRingCat.ofHom
      (Polynomial.aeval
        (algebraMap (Polynomial ℚ) (Localization.Away (s 0)) (Polynomial.X ^ 2 - Polynomial.X) *
          IsLocalization.Away.invSelf (S := Localization.Away (s 0)) (s 0))).toRingHom))
    (fun j ↦ Fin.cases
      (Spec.map (CommRingCat.ofHom
        (Polynomial.aeval
          (-algebraMap (Polynomial ℚ) (Localization.Away (s (Fin.succ 0)))
            (1 - Polynomial.X))).toRingHom))
      (fun k ↦ k.elim0) j) i

private lemma principalGluingPosChart_zero :
    principalGluingPosChart 0 =
      let s : Fin 2 → Polynomial ℚ := ![Polynomial.X, 1 - Polynomial.X]
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval
          (algebraMap (Polynomial ℚ) (Localization.Away (s 0)) (Polynomial.X ^ 2 - Polynomial.X) *
            IsLocalization.Away.invSelf (S := Localization.Away (s 0)) (s 0))).toRingHom) := rfl

private lemma principalGluingPosChart_one :
    principalGluingPosChart 1 =
      let s : Fin 2 → Polynomial ℚ := ![Polynomial.X, 1 - Polynomial.X]
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval
          (-algebraMap (Polynomial ℚ) (Localization.Away (s 1)) (1 - Polynomial.X))).toRingHom) :=
  rfl

private lemma specAlgebraMap_comp_shift_eq_principalGluingPosChart (i : Fin 2) :
    Spec.algebraMap (Polynomial ℚ)
        (Localization.Away (![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] i)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℚ)).toRingHom) =
      principalGluingPosChart i := by
  let s : Fin 2 → Polynomial ℚ := ![Polynomial.X, 1 - Polynomial.X]
  have haeval : ∀ (S : Type) [CommRing S] [Algebra ℚ S] [Algebra (Polynomial ℚ) S]
      [IsScalarTower ℚ (Polynomial ℚ) S] (t : S),
      t = algebraMap (Polynomial ℚ) S (Polynomial.X - 1) →
        (algebraMap (Polynomial ℚ) S).comp
            (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℚ)).toRingHom =
          (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] S).toRingHom := by
    intro S _ _ _ _ t ht; subst ht; apply Polynomial.ringHom_ext'
    · ext q; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Polynomial.aeval_C]
      exact (IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) S q).symm
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Polynomial.aeval_X]
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ k.elim0) j) i
  · rw [principalGluingPosChart_zero, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; apply haeval (Localization.Away (s 0))
    have hpoly : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℚ) = (Polynomial.X - 1) * s 0 := by
      simp only [s, Matrix.cons_val_zero]; ring
    rw [hpoly, map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
  · change Spec.algebraMap (Polynomial ℚ) (Localization.Away (s 1)) ≫ _ = principalGluingPosChart 1
    rw [principalGluingPosChart_one, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; apply haeval (Localization.Away (s 1)); rw [← map_neg, neg_sub]

private lemma isPrincipalOverlapCompatible_principalGluingPosChart :
    IsPrincipalOverlapCompatible
      (fun i ↦ Localization.Away (![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] i))
      (fun i k ↦ Localization.Away
        (![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] i *
          ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] k))
      ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] principalGluingPosChart :=
  (exists_comp_eq_iff_of_span_range_eq_top ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X]
    Scheme.span_range_X_oneSubX_eq_top principalGluingPosChart).mp
    ⟨Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℚ)).toRingHom),
      specAlgebraMap_comp_shift_eq_principalGluingPosChart⟩

private lemma glueOfLocalizationAway_principalGluingPosChart :
    glueOfLocalizationAway ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X]
        Scheme.span_range_X_oneSubX_eq_top principalGluingPosChart
        isPrincipalOverlapCompatible_principalGluingPosChart =
      Spec.map
        (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℚ)).toRingHom) :=
  (glueOfLocalizationAway_unique ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X]
    Scheme.span_range_X_oneSubX_eq_top isPrincipalOverlapCompatible_principalGluingPosChart
    specAlgebraMap_comp_shift_eq_principalGluingPosChart).symm

private noncomputable def principalGluingNegChart (i : Fin 2) :
    Spec (.of (Localization.Away (![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] i))) ⟶
      Spec (.of (Polynomial ℚ)) :=
  let s : Fin 2 → Polynomial ℚ := ![Polynomial.X, 1 - Polynomial.X]
  Fin.cases
    (Spec.map (CommRingCat.ofHom
      (Polynomial.aeval
        (IsLocalization.Away.invSelf (S := Localization.Away (s 0)) (s 0))).toRingHom))
    (fun j ↦ Fin.cases
      (Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (0 : Localization.Away (s (Fin.succ 0)))).toRingHom))
      (fun k ↦ k.elim0) j) i

private lemma principalGluingNegChart_zero :
    principalGluingNegChart 0 =
      let s : Fin 2 → Polynomial ℚ := ![Polynomial.X, 1 - Polynomial.X]
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval
          (IsLocalization.Away.invSelf (S := Localization.Away (s 0)) (s 0))).toRingHom) := rfl

private lemma principalGluingNegChart_one :
    principalGluingNegChart 1 =
      let s : Fin 2 → Polynomial ℚ := ![Polynomial.X, 1 - Polynomial.X]
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (0 : Localization.Away (s 1))).toRingHom) := rfl

private lemma not_isPrincipalOverlapCompatible_principalGluingNegChart :
    ¬ IsPrincipalOverlapCompatible
        (fun i ↦ Localization.Away (![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] i))
        (fun i k ↦ Localization.Away
          (![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] i *
            ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] k))
        ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] principalGluingNegChart := by
  let s : Fin 2 → Polynomial ℚ := ![Polynomial.X, 1 - Polynomial.X]
  intro hcompat
  have h01 := hcompat 0 1
  change specAwayToAwayRightHom (Localization.Away (s 0)) (Localization.Away (s 0 * s 1))
        (s 0) (s 1) ≫ principalGluingNegChart 0 =
      specAwayToAwayLeftHom (Localization.Away (s 1)) (Localization.Away (s 0 * s 1))
        (s 0) (s 1) ≫ principalGluingNegChart 1 at h01
  rw [principalGluingNegChart_zero, principalGluingNegChart_one,
    specAwayToAwayRightHom_def, specAwayToAwayLeftHom_def,
    ← Spec.map_comp, ← Spec.map_comp] at h01
  have hevalX := congrArg (fun φ ↦ φ Polynomial.X) (Spec.map_injective h01)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Polynomial.aeval_X, map_zero] at hevalX
  have hone_eq_zero : (1 : Localization.Away (s 0 * s 1)) = 0 := by
    let φR : Localization.Away (s 0) →+* Localization.Away (s 0 * s 1) :=
      IsLocalization.Away.awayToAwayRight (s 0) (s 1)
    have hmul :
        φR (algebraMap (Polynomial ℚ) (Localization.Away (s 0)) (s 0) *
          IsLocalization.Away.invSelf (s 0)) = 0 := by
      rw [map_mul, hevalX, mul_zero]
    rwa [IsLocalization.Away.mul_invSelf, map_one] at hmul
  let evalTwo : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 2
  have hu : IsUnit (evalTwo (s 0 * s 1)) := by
    have hval : evalTwo (s 0 * s 1) = -2 := by
      simp only [s, evalTwo, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_sub, map_one,
        Polynomial.coe_evalRingHom, Polynomial.eval_X]
      norm_num
    rw [hval]; exact IsUnit.mk0 (-2 : ℚ) (by norm_num)
  let ψ : Localization.Away (s 0 * s 1) →+* ℚ := IsLocalization.Away.lift (s 0 * s 1) hu
  exact one_ne_zero ((map_one ψ).symm.trans ((congrArg ψ hone_eq_zero).trans (map_zero ψ)))

-- Positive non-vacuity check on `Spec ℚ[X]`: `(T ↦ (X^2 - X) X^{-1}, T ↦ -(1 - X))` glues to a
-- non-constant endomorphism `Spec (T ↦ X - 1)`.
example :
    glueOfLocalizationAway ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X]
        Scheme.span_range_X_oneSubX_eq_top principalGluingPosChart
        isPrincipalOverlapCompatible_principalGluingPosChart =
      Spec.map
        (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℚ)).toRingHom) ∧
    ∃ x y : Spec (.of (Polynomial ℚ)),
      glueOfLocalizationAway ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X]
          Scheme.span_range_X_oneSubX_eq_top principalGluingPosChart
          isPrincipalOverlapCompatible_principalGluingPosChart x ≠
        glueOfLocalizationAway ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X]
          Scheme.span_range_X_oneSubX_eq_top principalGluingPosChart
          isPrincipalOverlapCompatible_principalGluingPosChart y := by
  refine ⟨glueOfLocalizationAway_principalGluingPosChart,
    evalPrimePointRat 0, evalPrimePointRat 1, fun h ↦ ?_⟩
  rw [glueOfLocalizationAway_principalGluingPosChart] at h
  have hmem : (Polynomial.X : Polynomial ℚ) ∈
      (Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℚ)).toRingHom)
        (evalPrimePointRat 1)).asIdeal := by
    change (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℚ)) Polynomial.X ∈
      (evalPrimePointRat 1).asIdeal
    rw [Polynomial.aeval_X, mem_evalPrimePointRat_iff, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sub_self]
  rw [← h] at hmem
  change (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℚ)) Polynomial.X ∈
    (evalPrimePointRat 0).asIdeal at hmem
  rw [Polynomial.aeval_X, mem_evalPrimePointRat_iff, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, zero_sub] at hmem
  exact neg_ne_zero.mpr one_ne_zero hmem

-- Negative sharpness check on `Spec ℚ[X]`: `(T ↦ X^{-1}, T ↦ 0)` fails overlap compatibility and
-- admits no global extension.
example :
    ¬ IsPrincipalOverlapCompatible
        (fun i ↦ Localization.Away (![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] i))
        (fun i k ↦ Localization.Away
          (![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] i *
            ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] k))
        ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] principalGluingNegChart ∧
    ¬ ∃ f : Spec (.of (Polynomial ℚ)) ⟶ Spec (.of (Polynomial ℚ)),
        ∀ i : Fin 2,
          Spec.algebraMap (Polynomial ℚ)
            (Localization.Away (![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] i)) ≫ f =
            principalGluingNegChart i := by
  refine ⟨not_isPrincipalOverlapCompatible_principalGluingNegChart, ?_⟩
  rw [exists_comp_eq_iff_of_span_range_eq_top ![(Polynomial.X : Polynomial ℚ), 1 - Polynomial.X]
    Scheme.span_range_X_oneSubX_eq_top]
  exact not_isPrincipalOverlapCompatible_principalGluingNegChart

end PolynomialRatWitnesses

end PaperLib.AlgebraicGeometry
