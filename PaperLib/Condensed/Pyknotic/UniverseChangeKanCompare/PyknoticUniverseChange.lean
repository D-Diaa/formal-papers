/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Preserves
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Sites.Coherent.CoherentTopology
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.Category.Stonean.Limits
public import Mathlib.Topology.Category.TopCat.ULift

import Mathlib.Analysis.Real.Cardinality
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.EffectiveEpi.Enough
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveTopology
import Mathlib.CategoryTheory.Sites.Coherent.ReflectsPreregular
import Mathlib.CategoryTheory.Sites.Coherent.SheafComparison
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Condensed.TopComparison
import Mathlib.Order.Filter.Ultrafilter.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Category.CompHaus.EffectiveEpi
import Mathlib.Topology.Category.CompHaus.Projective
import Mathlib.Topology.Category.CompHausLike.EffectiveEpi
import Mathlib.Topology.Category.Stonean.EffectiveEpi
import Mathlib.Topology.Category.TopCat.Yoneda
import Mathlib.Topology.UrysohnsLemma

/-!
# Cutoff Change, Kan Extension Adjunctions, and Compactly Generated Comparison for Pyknotic Sets

For a strong limit cardinal `κ`, this module constructs the sites `StoneanKappa κ` and
`CompHausKappa κ` of `κ`-small extremally disconnected and compact Hausdorff spaces, establishes
their finitary extensive, preregular, precoherent, and projectivity properties, and defines
`PyknoticSet κ` as coherent sheaves on `StoneanKappa κ`. For strong limit cardinals `κ ≤ μ`,
it constructs the cutoff-change adjoint triple and compares `κ`-compactly generated topological
spaces across cutoffs under standard Lean axioms.

## Main definitions

* `PaperLib.Condensed.QcqsSequentialPyknotic.StoneanKappa`,
  `PaperLib.Condensed.QcqsSequentialPyknotic.CompHausKappa`: `κ`-small extremally disconnected
  and compact Hausdorff sites.
* `PaperLib.Condensed.QcqsSequentialPyknotic.PyknoticSet`: category of `κ`-pyknotic sets.
* `PaperLib.Condensed.QcqsSequentialPyknotic.pyknoticLeftKan`,
  `PaperLib.Condensed.QcqsSequentialPyknotic.pyknoticRestriction`,
  `PaperLib.Condensed.QcqsSequentialPyknotic.pyknoticRightKan`: cutoff-change Kan extension and
  restriction functors along `κ ≤ μ`.
* `PaperLib.Condensed.QcqsSequentialPyknotic.IsKappaCompactlyGenerated`,
  `PaperLib.Condensed.QcqsSequentialPyknotic.CompactlyGeneratedKappa`,
  `PaperLib.Condensed.QcqsSequentialPyknotic.pyknoticToTop`,
  `PaperLib.Condensed.QcqsSequentialPyknotic.topCatToPyknotic`: `κ`-compactly generated
  topological spaces and their adjunction with `PyknoticSet κ`.

## Main results

* `PaperLib.Condensed.QcqsSequentialPyknotic.pyknoticRestrictionLeftRightKanAdjunction`:
  adjoint triple `pyknoticLeftKan κ μ hκμ ⊣ pyknoticRestriction κ μ hκμ ⊣ pyknoticRightKan κ μ hκμ`
  with fully faithful Kan extensions and finite-limit preservation of `pyknoticLeftKan`.
* `PaperLib.Condensed.QcqsSequentialPyknotic.compactlyGeneratedUniverseChangeFullyFaithful`:
  full faithfulness of `CompactlyGeneratedKappa κ ⥤ PyknoticSet μ`.
* `PaperLib.Condensed.QcqsSequentialPyknotic.pyknoticLeftKan_yoneda_iso_of_t2_card_lt`: Yoneda
  comparison isomorphism for Hausdorff spaces of cardinality `< κ`.
* `PaperLib.Condensed.QcqsSequentialPyknotic.isStrongLimit_beth_omega`,
  `PaperLib.Condensed.QcqsSequentialPyknotic.aleph0_lt_beth_omega`: strong-limit witnesses
  showing `ℵ₀ < ℶ_ ω` for concrete cutoff-change instantiations.

## References

* P. Scholze, *Lectures on Condensed Mathematics*, 2019, Lecture 1.
* C. Barwick and P. Haine, *Pyknotic objects, I. Basic notions*, `arXiv:1904.09966`, 2019.
* E. Riehl, *Category Theory in Context*, Dover Publications, 2017, Chapter 6,
  `ISBN 048680903X`.
-/

public section

universe u w

open CategoryTheory CategoryTheory.Limits Opposite Topology Cardinal

namespace PaperLib.Condensed.QcqsSequentialPyknotic

/-! ### Strong Limit Cardinal Arithmetic -/

/-- Sum of two cardinals strictly below a strong limit cardinal `κ` is strictly below `κ`. -/
theorem cardinal_add_lt_of_isStrongLimit {κ a b : Cardinal.{u}}
    (hκ : κ.IsStrongLimit) (ha : a < κ) (hb : b < κ) : a + b < κ := by
  by_cases h : max a b < ℵ₀
  · exact lt_of_lt_of_le (Cardinal.add_lt_aleph0 ((le_max_left a b).trans_lt h)
      ((le_max_right a b).trans_lt h)) hκ.aleph0_le
  · push Not at h
    exact ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq
      (Cardinal.add_eq_self h)).trans_lt (max_lt ha hb)

/-- Product of two cardinals strictly below a strong limit cardinal `κ` is strictly below `κ`. -/
theorem cardinal_mul_lt_of_isStrongLimit {κ a b : Cardinal.{u}}
    (hκ : κ.IsStrongLimit) (ha : a < κ) (hb : b < κ) : a * b < κ := by
  by_cases h : max a b < ℵ₀
  · exact lt_of_lt_of_le (Cardinal.mul_lt_aleph0 ((le_max_left a b).trans_lt h)
      ((le_max_right a b).trans_lt h)) hκ.aleph0_le
  · push Not at h
    exact ((mul_le_mul' (le_max_left _ _) (le_max_right _ _)).trans_eq
      (Cardinal.mul_eq_self h)).trans_lt (max_lt ha hb)

/-- A finite sum of cardinals strictly below a strong limit cardinal `κ` is strictly below `κ`. -/
theorem cardinal_sum_lt_of_finite {κ : Cardinal.{u}} (hκ : κ.IsStrongLimit)
    {α : Type} [Finite α] (f : α → Cardinal.{u}) (hf : ∀ a, f a < κ) : Cardinal.sum f < κ := by
  rcases isEmpty_or_nonempty α with _ | _
  · exact ((Cardinal.sum_le_lift_mk_mul_iSup f).trans_eq
      (by simp [Cardinal.mk_eq_zero])).trans_lt hκ.ne_zero.bot_lt
  · obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := f)
    exact ((Cardinal.sum_le_lift_mk_mul_iSup f).trans_eq (by rw [ha])).trans_lt
      (cardinal_mul_lt_of_isStrongLimit hκ (lt_of_lt_of_le (by simp) hκ.aleph0_le) (hf a))

/-- For a strong limit cardinal `κ`, `#α < κ` implies `#(Ultrafilter α) < κ`. -/
theorem cardinal_mk_ultrafilter_lt_of_isStrongLimit {κ : Cardinal.{u}}
    (hκ : κ.IsStrongLimit) {α : Type u} (hα : #α < κ) : #(Ultrafilter α) < κ := by
  by_cases h : Finite α
  · rwa [Cardinal.mk_ultrafilter_of_finite]
  · have : Infinite α := not_finite_iff_infinite.mp h
    rw [Cardinal.mk_ultrafilter_of_infinite]; exact hκ.isStrongPrelimit (hκ.isStrongPrelimit hα)

/-- The cardinal `ℶ_ ω` is a strong limit cardinal. -/
theorem isStrongLimit_beth_omega : (ℶ_ (Ordinal.omega0.{u})).IsStrongLimit := by
  rw [Cardinal.isStrongLimit_beth]; exact Ordinal.isSuccLimit_omega0.isSuccPrelimit

/-- Strict inequality `ℵ₀ < ℶ_ ω`. -/
theorem aleph0_lt_beth_omega : (ℵ₀ : Cardinal.{u}) < ℶ_ (Ordinal.omega0.{u}) :=
  Cardinal.beth_zero ▸ Cardinal.beth_strictMono Ordinal.omega0_pos

/-- Non-strict inequality `ℵ₀ ≤ ℶ_ ω`. -/
theorem aleph0_le_beth_omega : (ℵ₀ : Cardinal.{u}) ≤ ℶ_ (Ordinal.omega0.{u}) :=
  le_of_lt aleph0_lt_beth_omega

/-! ### `κ`-Small Extremally Disconnected and Compact Hausdorff Sites -/

/-- Predicate on `TopCat.{u}` for `κ`-small extremally disconnected spaces. -/
@[expose] def StoneanKappaPred (κ : Cardinal.{u}) (Y : TopCat.{u}) : Prop :=
  ExtremallyDisconnected Y ∧ Cardinal.mk Y < κ
lemma stoneanKappaPred_def (κ : Cardinal.{u}) (Y : TopCat.{u}) :
    StoneanKappaPred κ Y ↔ ExtremallyDisconnected Y ∧ Cardinal.mk Y < κ := Iff.rfl
/-- Predicate on `TopCat.{u}` for `κ`-small compact Hausdorff spaces. -/
@[expose] def CompHausKappaPred (κ : Cardinal.{u}) (Y : TopCat.{u}) : Prop := Cardinal.mk Y < κ
lemma compHausKappaPred_def (κ : Cardinal.{u}) (Y : TopCat.{u}) :
    CompHausKappaPred κ Y ↔ Cardinal.mk Y < κ := Iff.rfl
/-- The category of `κ`-small extremally disconnected compact Hausdorff spaces. -/
abbrev StoneanKappa (κ : Cardinal.{u}) : Type (u + 1) := CompHausLike (StoneanKappaPred κ)
/-- The category of `κ`-small compact Hausdorff spaces. -/
abbrev CompHausKappa (κ : Cardinal.{u}) : Type (u + 1) := CompHausLike (CompHausKappaPred κ)
instance instExtremallyDisconnectedStoneanKappa {κ : Cardinal.{u}} (S : StoneanKappa κ) :
    ExtremallyDisconnected S := S.prop.1
/-- Every object of `StoneanKappa κ` has cardinality strictly below `κ`. -/
theorem stoneanKappa_card_lt {κ : Cardinal.{u}} (S : StoneanKappa κ) : Cardinal.mk S < κ := S.prop.2
/-- Every object of `CompHausKappa κ` has cardinality strictly below `κ`. -/
theorem compHausKappa_card_lt {κ : Cardinal.{u}} (K : CompHausKappa κ) : Cardinal.mk K < κ := K.prop

/-- Forgetful inclusion `StoneanKappa κ ⥤ Stonean`. -/
@[expose] def stoneanKappaToStonean (κ : Cardinal.{u}) : StoneanKappa κ ⥤ Stonean.{u} :=
  CompHausLike.toCompHausLike fun _ h ↦ h.1
@[simp] theorem stoneanKappaToStonean_obj (κ : Cardinal.{u}) (S : StoneanKappa κ) :
    ((stoneanKappaToStonean κ).obj S).toTop = S.toTop := rfl
@[simp] theorem stoneanKappaToStonean_map (κ : Cardinal.{u}) {S₁ S₂ : StoneanKappa κ}
    (f : S₁ ⟶ S₂) :
    ConcreteCategory.hom ((stoneanKappaToStonean κ).map f) = ConcreteCategory.hom f := rfl
/-- Forgetful inclusion `StoneanKappa κ ⥤ CompHausKappa κ`. -/
@[expose] def stoneanKappaToCompHausKappa (κ : Cardinal.{u}) :
    StoneanKappa κ ⥤ CompHausKappa κ := CompHausLike.toCompHausLike fun _ h ↦ h.2
@[simp] theorem stoneanKappaToCompHausKappa_obj (κ : Cardinal.{u}) (S : StoneanKappa κ) :
    ((stoneanKappaToCompHausKappa κ).obj S).toTop = S.toTop := rfl
@[simp] theorem stoneanKappaToCompHausKappa_map (κ : Cardinal.{u}) {S₁ S₂ : StoneanKappa κ}
    (f : S₁ ⟶ S₂) :
    ConcreteCategory.hom ((stoneanKappaToCompHausKappa κ).map f) = ConcreteCategory.hom f := rfl
/-- Forgetful inclusion `CompHausKappa κ ⥤ CompHaus`. -/
@[expose] def compHausKappaToCompHaus (κ : Cardinal.{u}) : CompHausKappa κ ⥤ CompHaus.{u} :=
  compHausLikeToCompHaus (CompHausKappaPred κ)
@[simp] theorem compHausKappaToCompHaus_obj (κ : Cardinal.{u}) (K : CompHausKappa κ) :
    ((compHausKappaToCompHaus κ).obj K).toTop = K.toTop := rfl
/-- For `κ ≤ μ`, the canonical full inclusion `StoneanKappa κ ⥤ StoneanKappa μ`. -/
@[expose] def stoneanKappaInclusion {κ μ : Cardinal.{u}} (hκμ : κ ≤ μ) :
    StoneanKappa κ ⥤ StoneanKappa μ :=
  CompHausLike.toCompHausLike fun _ h ↦ ⟨h.1, lt_of_lt_of_le h.2 hκμ⟩
@[simp] theorem stoneanKappaInclusion_obj {κ μ : Cardinal.{u}} (hκμ : κ ≤ μ)
    (S : StoneanKappa κ) : ((stoneanKappaInclusion hκμ).obj S).toTop = S.toTop := rfl
@[simp] theorem stoneanKappaInclusion_map {κ μ : Cardinal.{u}} (hκμ : κ ≤ μ)
    {S₁ S₂ : StoneanKappa κ} (f : S₁ ⟶ S₂) :
    ConcreteCategory.hom ((stoneanKappaInclusion hκμ).map f) = ConcreteCategory.hom f := rfl
/-- `stoneanKappaInclusion` is fully faithful. -/
def stoneanKappaInclusionFullyFaithful {κ μ : Cardinal.{u}} (hκμ : κ ≤ μ) :
    (stoneanKappaInclusion hκμ).FullyFaithful := CompHausLike.fullyFaithfulToCompHausLike _
instance instFullStoneanKappaInclusion {κ μ : Cardinal.{u}} (hκμ : κ ≤ μ) :
    (stoneanKappaInclusion hκμ).Full := (stoneanKappaInclusionFullyFaithful hκμ).full
instance instFaithfulStoneanKappaInclusion {κ μ : Cardinal.{u}} (hκμ : κ ≤ μ) :
    (stoneanKappaInclusion hκμ).Faithful := (stoneanKappaInclusionFullyFaithful hκμ).faithful
instance instFullStoneanKappaToCompHausKappa (κ : Cardinal.{u}) :
    (stoneanKappaToCompHausKappa κ).Full := (CompHausLike.fullyFaithfulToCompHausLike _).full
instance instFaithfulStoneanKappaToCompHausKappa (κ : Cardinal.{u}) :
    (stoneanKappaToCompHausKappa κ).Faithful :=
  (CompHausLike.fullyFaithfulToCompHausLike _).faithful
/-- Construct a `StoneanKappa κ` object from a finite discrete type when `κ` is a strong limit. -/
@[expose] def stoneanKappaMkFinite (κ : Cardinal.{u}) [hκ : Fact κ.IsStrongLimit]
    (X : Type u) [Finite X] [TopologicalSpace X] [DiscreteTopology X] : StoneanKappa κ where
  toTop := TopCat.of X; is_compact := inferInstance; is_hausdorff := inferInstance
  prop := ⟨⟨fun _ _ ↦ isOpen_discrete _⟩,
    lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite X) hκ.out.aleph0_le⟩
/-- The one-point space in `StoneanKappa κ`. -/
@[expose] def stoneanKappaPUnit (κ : Cardinal.{u}) [Fact κ.IsStrongLimit] : StoneanKappa κ :=
  stoneanKappaMkFinite κ PUnit.{u + 1}
/-- The empty space in `StoneanKappa κ`. -/
@[expose] def stoneanKappaPEmpty (κ : Cardinal.{u}) [Fact κ.IsStrongLimit] : StoneanKappa κ :=
  stoneanKappaMkFinite κ PEmpty.{u + 1}
/-- The two-point discrete space in `StoneanKappa κ`. -/
@[expose] def stoneanKappaFin2 (κ : Cardinal.{u}) [Fact κ.IsStrongLimit] : StoneanKappa κ :=
  stoneanKappaMkFinite κ (ULift.{u} (Fin 2))
private lemma card_sigma_lt_of_finite {κ : Cardinal.{u}} (hκ : κ.IsStrongLimit)
    {α : Type} [Finite α] (X : α → Type u) (hX : ∀ a, #(X a) < κ) : #(Σ a, X a) < κ := by
  simpa [Cardinal.mk_sigma] using cardinal_sum_lt_of_finite hκ (fun a ↦ #(X a)) hX
instance instHasExplicitFiniteCoproductsCompHausKappa (κ : Cardinal.{u})
    [hκ : Fact κ.IsStrongLimit] :
    CompHausLike.HasExplicitFiniteCoproducts.{0, u} (CompHausKappaPred κ) :=
  ⟨fun X ↦ ⟨card_sigma_lt_of_finite hκ.out (fun a ↦ X a) fun a ↦ (X a).prop⟩⟩
instance instHasExplicitFiniteCoproductsStoneanKappa (κ : Cardinal.{u})
    [hκ : Fact κ.IsStrongLimit] :
    CompHausLike.HasExplicitFiniteCoproducts.{0, u} (StoneanKappaPred κ) :=
  ⟨fun X ↦ ⟨⟨show ExtremallyDisconnected (Σ a, X a) from inferInstance,
    card_sigma_lt_of_finite hκ.out (fun a ↦ X a) fun a ↦ (X a).prop.2⟩⟩⟩
instance instHasExplicitPullbacksCompHausKappa (κ : Cardinal.{u}) [hκ : Fact κ.IsStrongLimit] :
    CompHausLike.HasExplicitPullbacks (CompHausKappaPred κ) :=
  ⟨fun {X Y _B} _ _ ↦ ⟨lt_of_le_of_lt ((Cardinal.mk_subtype_le _).trans_eq
    (by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]))
    (cardinal_mul_lt_of_isStrongLimit hκ.out X.prop Y.prop)⟩⟩
instance instHasExplicitPullbacksOfInclusionsStoneanKappa (κ : Cardinal.{u})
    [hκ : Fact κ.IsStrongLimit] :
    CompHausLike.HasExplicitPullbacksOfInclusions (StoneanKappaPred κ) :=
  CompHausLike.hasPullbacksOfInclusions fun X Y _B f g hf ↦ ⟨⟨
    Stonean.extremallyDisconnected_pullback
      (f := (stoneanKappaToStonean κ).map f) ((stoneanKappaToStonean κ).map g) hf,
    lt_of_le_of_lt ((Cardinal.mk_subtype_le _).trans_eq (by simp))
      (cardinal_mul_lt_of_isStrongLimit hκ.out X.prop.2 Y.prop.2)⟩⟩
noncomputable instance instPreservesFiniteCoproductsStoneanKappaInclusion
    (κ μ : Cardinal.{u}) [Fact κ.IsStrongLimit] (hκμ : κ ≤ μ) :
    PreservesFiniteCoproducts (stoneanKappaInclusion hκμ) :=
  CompHausLike.instPreservesFiniteCoproductsToCompHausLike fun _ h ↦ ⟨h.1, lt_of_lt_of_le h.2 hκμ⟩
private lemma compHausLike_clopen_epi_contra {P : TopCat.{u} → Prop} {X Y : CompHausLike P}
    (f : X ⟶ Y) (hf : Epi f) [CompHausLike.HasProp P (ULift.{u, 0} (Fin 2))]
    {V : Set Y} (hV : IsClopen V) {y : Y} (hyV : y ∈ V) (hDisj : ∀ x : X, f x ∉ V) : False := by
  classical
  let B : CompHausLike P := CompHausLike.of P (ULift.{u, 0} (Fin 2))
  let g₁ : Y ⟶ B := ConcreteCategory.ofHom
    ⟨(LocallyConstant.ofIsClopen hV).map ULift.up, LocallyConstant.continuous _⟩
  let g₂ : Y ⟶ B := ConcreteCategory.ofHom ⟨fun _ ↦ ULift.up 1, continuous_const⟩
  have hEq : f ≫ g₂ = f ≫ g₁ := ConcreteCategory.hom_ext _ _ fun x ↦ ULift.ext <| by
    change (1 : Fin 2) = if f x ∈ V then 0 else 1; simp [hDisj x]
  have hyEq := congrArg (fun e : Y ⟶ B ↦ (e y).down) ((cancel_epi f).mp hEq)
  change (1 : Fin 2) = if y ∈ V then 0 else 1 at hyEq; simp [hyV] at hyEq

section SiteAPI
variable (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]

/-- A morphism in `StoneanKappa κ` is an epimorphism iff it is surjective. -/
theorem stoneanKappa_epi_iff_surjective {X Y : StoneanKappa κ} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  refine ⟨fun h y ↦ ?_, fun h ↦ ConcreteCategory.epi_of_surjective f h⟩
  by_contra! hy
  obtain ⟨V, hV, hyV, hVU⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    ((isCompact_range f.hom.hom.continuous).isClosed.compl_mem_nhds fun ⟨x, hx⟩ ↦ hy x hx)
  have : CompHausLike.HasProp (StoneanKappaPred κ) (ULift.{u, 0} (Fin 2)) :=
    ⟨(stoneanKappaFin2 κ).prop⟩
  exact compHausLike_clopen_epi_contra f h hV hyV fun x hx ↦ hVU hx ⟨x, rfl⟩
/-- A morphism in `CompHausKappa κ` is an epimorphism iff it is surjective. -/
theorem compHausKappa_epi_iff_surjective {X Y : CompHausKappa κ} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  refine ⟨fun h y ↦ ?_, fun h ↦ ConcreteCategory.epi_of_surjective f h⟩
  by_contra! hy; by_cases hκ0 : κ = ℵ₀
  · have : Finite Y := Cardinal.lt_aleph0_iff_finite.mp (hκ0 ▸ Y.prop)
    have : DiscreteTopology Y := Finite.instDiscreteTopology
    have : CompHausLike.HasProp (CompHausKappaPred κ) (ULift.{u, 0} (Fin 2)) :=
      ⟨((stoneanKappaToCompHausKappa κ).obj (stoneanKappaFin2 κ)).prop⟩
    exact compHausLike_clopen_epi_contra f h ⟨isClosed_singleton, isOpen_discrete _⟩ rfl
      fun x hx ↦ hy x (by simpa using hx)
  · have hIccCard : #(ULift.{u, 0} (Set.Icc (0 : ℝ) 1)) < κ := by
      rw [Cardinal.mk_uLift]
      refine (Cardinal.lift_le.mpr (Cardinal.mk_subtype_le _)).trans_lt ?_
      rw [Cardinal.mk_real, Cardinal.lift_continuum, ← Cardinal.two_power_aleph0]
      exact (Fact.out : κ.IsStrongLimit).isStrongPrelimit
        (lt_of_le_of_ne (Fact.out : κ.IsStrongLimit).aleph0_le (Ne.symm hκ0))
    let I : CompHausKappa κ := ⟨TopCat.of (ULift.{u, 0} (Set.Icc (0 : ℝ) 1)), hIccCard⟩
    obtain ⟨φ, hφ0, hφ1, hφIcc⟩ := exists_continuous_zero_one_of_isClosed
      (isCompact_range f.hom.hom.continuous).isClosed isClosed_singleton
      (Set.disjoint_singleton_right.mpr fun ⟨x, hx⟩ ↦ hy x hx)
    let g₁ : Y ⟶ I := ConcreteCategory.ofHom
      ⟨fun z ↦ ULift.up ⟨φ z, hφIcc z⟩, continuous_uliftUp.comp (φ.continuous.subtype_mk hφIcc)⟩
    let g₂ : Y ⟶ I := ConcreteCategory.ofHom
      ⟨fun _ ↦ ULift.up ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, continuous_const⟩
    have hEq : g₁ = g₂ := by rw [← cancel_epi f]; ext x; exact hφ0 ⟨x, rfl⟩
    have hy0 : φ y = 0 := congrArg (fun e : Y ⟶ I ↦ (e y).down.val) hEq
    have hy1 : φ y = 1 := hφ1 rfl; linarith
/-- In `StoneanKappa κ`, effective epimorphisms coincide with surjective morphisms. -/
theorem stoneanKappa_effectiveEpi_iff_surjective {X Y : StoneanKappa κ} (f : X ⟶ Y) :
    EffectiveEpi f ↔ Function.Surjective f :=
  ⟨fun _ ↦ (stoneanKappa_epi_iff_surjective κ f).mp inferInstance,
    fun h ↦ ⟨⟨CompHausLike.effectiveEpiStruct f h⟩⟩⟩
/-- In `CompHausKappa κ`, effective epimorphisms coincide with surjective morphisms. -/
theorem compHausKappa_effectiveEpi_iff_surjective {X Y : CompHausKappa κ} (f : X ⟶ Y) :
    EffectiveEpi f ↔ Function.Surjective f :=
  ⟨fun _ ↦ (compHausKappa_epi_iff_surjective κ f).mp inferInstance,
    fun h ↦ ⟨⟨CompHausLike.effectiveEpiStruct f h⟩⟩⟩
instance instProjectiveStoneanKappa (S : StoneanKappa κ) : Projective S where
  factors φ f _ :=
    let ⟨f', hf'c, hf'eq⟩ := CompactT2.ExtremallyDisconnected.projective φ.hom.hom.continuous
      f.hom.hom.continuous ((stoneanKappa_epi_iff_surjective κ f).mp inferInstance)
    ⟨ConcreteCategory.ofHom ⟨f', hf'c⟩, by ext x; exact congrFun hf'eq x⟩
instance instProjectiveStoneanKappaInCompHausKappa (S : StoneanKappa κ) :
    Projective ((stoneanKappaToCompHausKappa κ).obj S) where
  factors φ f _ :=
    have : ExtremallyDisconnected ((stoneanKappaToCompHausKappa κ).obj S).toTop := S.prop.1
    let ⟨f', hf'c, hf'eq⟩ := CompactT2.ExtremallyDisconnected.projective φ.hom.hom.continuous
      f.hom.hom.continuous ((compHausKappa_epi_iff_surjective κ f).mp inferInstance)
    ⟨ConcreteCategory.ofHom ⟨f', hf'c⟩, by ext x; exact congrFun hf'eq x⟩
/-- Stone–Čech ultrafilter presentation of `K : CompHausKappa κ` inside `StoneanKappa κ`. -/
noncomputable def stoneanKappaPresentation (K : CompHausKappa κ) : StoneanKappa κ :=
  let P := CompHaus.presentation ((compHausKappaToCompHaus κ).obj K)
  { toTop := P.toTop, is_compact := P.is_compact, is_hausdorff := P.is_hausdorff
    prop := ⟨P.prop, cardinal_mk_ultrafilter_lt_of_isStrongLimit Fact.out K.prop⟩ }
/-- Canonical surjection `stoneanKappaPresentation κ K ⟶ K` in `CompHausKappa κ`. -/
noncomputable def stoneanKappaPresentationPi (K : CompHausKappa κ) :
    (stoneanKappaToCompHausKappa κ).obj (stoneanKappaPresentation κ K) ⟶ K :=
  ConcreteCategory.ofHom (CompHaus.presentation.π ((compHausKappaToCompHaus κ).obj K)).hom.hom
/-- The canonical presentation map `stoneanKappaPresentation κ K ⟶ K` is surjective. -/
theorem stoneanKappaPresentationPi_surjective (K : CompHausKappa κ) :
    Function.Surjective (stoneanKappaPresentationPi κ K) :=
  (CompHaus.epi_iff_surjective
    (CompHaus.presentation.π ((compHausKappaToCompHaus κ).obj K))).mp inferInstance
instance instEpiStoneanKappaPresentationPi (K : CompHausKappa κ) :
    Epi (stoneanKappaPresentationPi κ K) :=
  ConcreteCategory.epi_of_surjective _ (stoneanKappaPresentationPi_surjective κ K)
instance instEffectiveEpiStoneanKappaPresentationPi (K : CompHausKappa κ) :
    EffectiveEpi (stoneanKappaPresentationPi κ K) :=
  (compHausKappa_effectiveEpi_iff_surjective κ _).mpr (stoneanKappaPresentationPi_surjective κ K)
end SiteAPI

instance instPreregularCompHausKappa (κ : Cardinal.{u}) [Fact κ.IsStrongLimit] :
    Preregular (CompHausKappa κ) :=
  CompHausLike.preregular fun _ _ f hf ↦ (compHausKappa_effectiveEpi_iff_surjective κ f).mp hf
instance instPrecoherentCompHausKappa (κ : Cardinal.{u}) [Fact κ.IsStrongLimit] :
    Precoherent (CompHausKappa κ) :=
  CompHausLike.precoherent fun _ _ f hf ↦ (compHausKappa_effectiveEpi_iff_surjective κ f).mp hf
private instance instPreservesEffectiveEpisStoneanKappaToCompHausKappa (κ : Cardinal.{u})
    [Fact κ.IsStrongLimit] : (stoneanKappaToCompHausKappa κ).PreservesEffectiveEpis :=
  ⟨fun f hf ↦ (compHausKappa_effectiveEpi_iff_surjective κ _).mpr
    ((stoneanKappa_effectiveEpi_iff_surjective κ f).mp hf)⟩
private instance instReflectsEffectiveEpisStoneanKappaToCompHausKappa (κ : Cardinal.{u})
    [Fact κ.IsStrongLimit] : (stoneanKappaToCompHausKappa κ).ReflectsEffectiveEpis :=
  ⟨fun f hf ↦ (stoneanKappa_effectiveEpi_iff_surjective κ f).mpr
    ((compHausKappa_effectiveEpi_iff_surjective κ _).mp hf)⟩
private instance instEffectivelyEnoughStoneanKappaToCompHausKappa (κ : Cardinal.{u})
    [Fact κ.IsStrongLimit] : (stoneanKappaToCompHausKappa κ).EffectivelyEnough :=
  ⟨fun K ↦ ⟨⟨stoneanKappaPresentation κ K, stoneanKappaPresentationPi κ K, inferInstance⟩⟩⟩
instance instPreregularStoneanKappa (κ : Cardinal.{u}) [Fact κ.IsStrongLimit] :
    Preregular (StoneanKappa κ) := (stoneanKappaToCompHausKappa κ).reflects_preregular
instance instPrecoherentStoneanKappa (κ : Cardinal.{u}) [Fact κ.IsStrongLimit] :
    Precoherent (StoneanKappa κ) := inferInstance

/-! ### `κ`-Pyknotic Sets and Cutoff-Change Kan Extensions -/

/-- The category of `κ`-pyknotic sets as coherent sheaves on `StoneanKappa κ`. -/
abbrev PyknoticSet (κ : Cardinal.{u}) [Fact κ.IsStrongLimit] : Type (u + 2) :=
  Sheaf (coherentTopology (StoneanKappa κ)) (Type (u + 1))
/-- A presheaf on `StoneanKappa κ` is a coherent sheaf iff it preserves finite products. -/
theorem pyknoticSet_isSheaf_iff_preservesFiniteProducts (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    (F : (StoneanKappa κ)ᵒᵖ ⥤ Type (u + 1)) :
    Presheaf.IsSheaf (coherentTopology (StoneanKappa κ)) F ↔ PreservesFiniteProducts F :=
  Presheaf.isSheaf_iff_preservesFiniteProducts_of_projective F
noncomputable instance instPreservesFiniteProductsPyknoticSetObj (κ : Cardinal.{u})
    [Fact κ.IsStrongLimit] (F : PyknoticSet κ) : PreservesFiniteProducts F.obj :=
  (pyknoticSet_isSheaf_iff_preservesFiniteProducts κ F.obj).mp F.property

section CutoffChange
variable (κ μ : Cardinal.{u}) [Fact κ.IsStrongLimit] [Fact μ.IsStrongLimit]

/-- Restriction of a `μ`-pyknotic set along `κ ≤ μ` is a coherent sheaf on `StoneanKappa κ`. -/
theorem pyknoticRestriction_isSheaf (hκμ : κ ≤ μ) (F : PyknoticSet μ) :
    Presheaf.IsSheaf (coherentTopology (StoneanKappa κ))
      ((stoneanKappaInclusion hκμ).op ⋙ F.obj) :=
  (pyknoticSet_isSheaf_iff_preservesFiniteProducts κ _).mpr <|
    let _ : PreservesFiniteProducts (stoneanKappaInclusion hκμ).op :=
      preservesFiniteProducts_op (stoneanKappaInclusion hκμ)
    comp_preservesFiniteProducts (stoneanKappaInclusion hκμ).op F.obj
/-- Restriction of `μ`-pyknotic sets to `κ`-pyknotic sets along `κ ≤ μ`. -/
@[expose] noncomputable def pyknoticRestriction (hκμ : κ ≤ μ) : PyknoticSet μ ⥤ PyknoticSet κ where
  obj F := ⟨(stoneanKappaInclusion hκμ).op ⋙ F.obj, pyknoticRestriction_isSheaf κ μ hκμ F⟩
  map f := ⟨Functor.whiskerLeft (stoneanKappaInclusion hκμ).op f.hom⟩
@[simp] theorem pyknoticRestriction_obj_obj (hκμ : κ ≤ μ) (F : PyknoticSet μ) :
    ((pyknoticRestriction κ μ hκμ).obj F).obj = (stoneanKappaInclusion hκμ).op ⋙ F.obj := rfl
@[simp] theorem pyknoticRestriction_map_hom (hκμ : κ ≤ μ) {F G : PyknoticSet μ} (f : F ⟶ G) :
    ((pyknoticRestriction κ μ hκμ).map f).hom =
      Functor.whiskerLeft (stoneanKappaInclusion hκμ).op f.hom := rfl
private noncomputable def stoneanKappaLift (hκμ : κ ≤ μ) (T : StoneanKappa μ)
    (K : CompHausKappa κ) (g : C(T, K)) :
    Σ' f : T ⟶ (stoneanKappaInclusion hκμ).obj (stoneanKappaPresentation κ K),
      ∀ t, stoneanKappaPresentationPi κ K (f t) = g t :=
  let lift := CompactT2.ExtremallyDisconnected.projective g.continuous
    (stoneanKappaPresentationPi κ K).hom.hom.continuous (stoneanKappaPresentationPi_surjective κ K)
  ⟨ConcreteCategory.ofHom ⟨lift.choose, lift.choose_spec.1⟩, fun t ↦ congrFun lift.choose_spec.2 t⟩
private noncomputable def stoneanKappaEqualizerLift (hκμ : κ ≤ μ) {T : StoneanKappa μ}
    (k : CostructuredArrow (stoneanKappaInclusion hκμ).op (op T)) {Z : Type*}
    [TopologicalSpace Z] [T2Space Z] (g₁ g₂ : C(k.left.unop, Z))
    (hg : ∀ t, g₁ (k.hom.unop t) = g₂ (k.hom.unop t)) :
    Σ' k' : CostructuredArrow (stoneanKappaInclusion hκμ).op (op T),
      Σ' φ : k ⟶ k', ∀ s : k'.left.unop, g₁ (φ.left.unop s) = g₂ (φ.left.unop s) :=
  let S := k.left.unop
  have : CompactSpace { s : S | g₁ s = g₂ s } :=
    isCompact_iff_compactSpace.mp (isClosed_eq g₁.continuous g₂.continuous).isCompact
  let E : CompHausKappa κ :=
    ⟨TopCat.of { s : S | g₁ s = g₂ s }, lt_of_le_of_lt (Cardinal.mk_subtype_le _) S.prop.2⟩
  let π := stoneanKappaPresentationPi κ E
  let lift := stoneanKappaLift κ μ hκμ T E
    ⟨fun t ↦ ⟨k.hom.unop t, hg t⟩, k.hom.unop.hom.hom.continuous.subtype_mk hg⟩
  ⟨CostructuredArrow.mk lift.1.op, CostructuredArrow.homMk (ConcreteCategory.ofHom
      ⟨fun s ↦ (π s).1, continuous_subtype_val.comp π.hom.hom.continuous⟩ :
      stoneanKappaPresentation κ E ⟶ S).op
    (Quiver.Hom.unop_inj (by ext t; exact congrArg Subtype.val (lift.2 t))), fun s ↦ (π s).2⟩
/-- For strong limit cardinals `κ ≤ μ` and `T : StoneanKappa μ`, `CostructuredArrow L (op T)` is
filtered. -/
instance instIsFilteredCostructuredArrowOpStoneanKappaInclusion (hκμ : κ ≤ μ)
    (T : StoneanKappa μ) :
    IsFiltered (CostructuredArrow (stoneanKappaInclusion hκμ).op (op T)) where
  nonempty := ⟨CostructuredArrow.mk (ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
    : T ⟶ (stoneanKappaInclusion hκμ).obj (stoneanKappaPUnit κ)).op⟩
  cocone_objs X Y := by
    let S₁ := X.left.unop; let S₂ := Y.left.unop
    let P : CompHausKappa κ := ⟨TopCat.of (S₁ × S₂), by
      change #(S₁ × S₂) < κ; rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact cardinal_mul_lt_of_isStrongLimit Fact.out S₁.prop.2 S₂.prop.2⟩
    let π := stoneanKappaPresentationPi κ P
    obtain ⟨h, hfac⟩ := stoneanKappaLift κ μ hκμ T P ⟨fun t ↦ (X.hom.unop t, Y.hom.unop t),
      X.hom.unop.hom.hom.continuous.prodMk Y.hom.unop.hom.hom.continuous⟩
    exact ⟨CostructuredArrow.mk h.op,
      CostructuredArrow.homMk (ConcreteCategory.ofHom ⟨fun s ↦ (π s).1,
        continuous_fst.comp π.hom.hom.continuous⟩ : stoneanKappaPresentation κ P ⟶ S₁).op
        (Quiver.Hom.unop_inj (by ext t; exact congrArg Prod.fst (hfac t))),
      CostructuredArrow.homMk (ConcreteCategory.ofHom ⟨fun s ↦ (π s).2,
        continuous_snd.comp π.hom.hom.continuous⟩ : stoneanKappaPresentation κ P ⟶ S₂).op
        (Quiver.Hom.unop_inj (by ext t; exact congrArg Prod.snd (hfac t))), trivial⟩
  cocone_maps {X Y} g₁ g₂ :=
    let ⟨k', φ, heq⟩ := stoneanKappaEqualizerLift κ μ hκμ Y g₁.left.unop.hom.hom
      g₂.left.unop.hom.hom
      fun t ↦ (congrArg (fun k : _ ⟶ op T ↦ k.unop t) (CostructuredArrow.w g₁)).trans
        (congrArg (fun k : _ ⟶ op T ↦ k.unop t) (CostructuredArrow.w g₂)).symm
    ⟨k', φ, CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _
      fun s ↦ heq s))⟩
/-- Left adjoint `Φ` on costructured arrow categories over a binary coproduct. -/
@[expose] noncomputable def stoneanKappaCostructuredArrowCoprodLeft (hκμ : κ ≤ μ)
    (T₁ T₂ : StoneanKappa μ) :
    CostructuredArrow (stoneanKappaInclusion hκμ).op (op (T₁ ⨿ T₂)) ⥤
      CostructuredArrow (stoneanKappaInclusion hκμ).op (op T₁) ×
        CostructuredArrow (stoneanKappaInclusion hκμ).op (op T₂) where
  obj X := (CostructuredArrow.mk (X.hom ≫ (coprod.inl : T₁ ⟶ T₁ ⨿ T₂).op),
            CostructuredArrow.mk (X.hom ≫ (coprod.inr : T₂ ⟶ T₁ ⨿ T₂).op))
  map φ :=
    (CostructuredArrow.homMk φ.left (by
       have hw := CostructuredArrow.w φ
       dsimp at hw ⊢
       rw [← Category.assoc, hw]),
     CostructuredArrow.homMk φ.left (by
       have hw := CostructuredArrow.w φ
       dsimp at hw ⊢
       rw [← Category.assoc, hw]))
omit [Fact κ.IsStrongLimit] in
@[simp] theorem stoneanKappaCostructuredArrowCoprodLeft_obj (hκμ : κ ≤ μ) (T₁ T₂ : StoneanKappa μ)
    (X : CostructuredArrow (stoneanKappaInclusion hκμ).op (op (T₁ ⨿ T₂))) :
    (stoneanKappaCostructuredArrowCoprodLeft κ μ hκμ T₁ T₂).obj X =
      (CostructuredArrow.mk (X.hom ≫ (coprod.inl : T₁ ⟶ T₁ ⨿ T₂).op),
       CostructuredArrow.mk (X.hom ≫ (coprod.inr : T₂ ⟶ T₁ ⨿ T₂).op)) := rfl
/-- Right adjoint `Ψ` on costructured arrow categories over a binary coproduct. -/
@[expose] noncomputable def stoneanKappaCostructuredArrowCoprodRight (hκμ : κ ≤ μ)
    (T₁ T₂ : StoneanKappa μ) :
    CostructuredArrow (stoneanKappaInclusion hκμ).op (op T₁) ×
      CostructuredArrow (stoneanKappaInclusion hκμ).op (op T₂) ⥤
    CostructuredArrow (stoneanKappaInclusion hκμ).op (op (T₁ ⨿ T₂)) where
  obj X := CostructuredArrow.mk (Y := op (X.1.left.unop ⨿ X.2.left.unop))
    (coprod.desc (X := T₁) (Y := T₂)
      ((X.1.hom.unop : T₁ ⟶ _) ≫ (stoneanKappaInclusion hκμ).map coprod.inl)
      ((X.2.hom.unop : T₂ ⟶ _) ≫ (stoneanKappaInclusion hκμ).map coprod.inr)).op
  map φ := CostructuredArrow.homMk (coprod.map φ.1.left.unop φ.2.left.unop).op (by
    apply Quiver.Hom.unop_inj; dsimp; apply coprod.hom_ext
    · have h1 := congrArg Quiver.Hom.unop (CostructuredArrow.w φ.1); dsimp at h1
      rw [coprod.inl_desc_assoc, Category.assoc, ← Functor.map_comp, coprod.inl_map,
        Functor.map_comp, ← Category.assoc, h1, coprod.inl_desc]
    · have h2 := congrArg Quiver.Hom.unop (CostructuredArrow.w φ.2); dsimp at h2
      rw [coprod.inr_desc_assoc, Category.assoc, ← Functor.map_comp, coprod.inr_map,
        Functor.map_comp, ← Category.assoc, h2, coprod.inr_desc])
/-- The adjunction `Φ ⊣ Ψ` between costructured arrow categories over a binary coproduct. -/
noncomputable def stoneanKappaCostructuredArrowCoprodAdjunction (hκμ : κ ≤ μ)
    (T₁ T₂ : StoneanKappa μ) :
    stoneanKappaCostructuredArrowCoprodLeft κ μ hκμ T₁ T₂ ⊣
      stoneanKappaCostructuredArrowCoprodRight κ μ hκμ T₁ T₂ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun φ ↦ CostructuredArrow.homMk (coprod.desc φ.1.left.unop φ.2.left.unop).op (by
            apply Quiver.Hom.unop_inj; dsimp [stoneanKappaCostructuredArrowCoprodRight]
            apply coprod.hom_ext
            · rw [coprod.inl_desc_assoc, Category.assoc, ← Functor.map_comp, coprod.inl_desc]
              simpa using congrArg Quiver.Hom.unop (CostructuredArrow.w φ.1)
            · rw [coprod.inr_desc_assoc, Category.assoc, ← Functor.map_comp, coprod.inr_desc]
              simpa using congrArg Quiver.Hom.unop (CostructuredArrow.w φ.2))
          invFun := fun ψ ↦
            (CostructuredArrow.homMk (coprod.inl ≫ ψ.left.unop).op (Quiver.Hom.unop_inj (by
               have hw := congrArg Quiver.Hom.unop (CostructuredArrow.w ψ)
               dsimp [stoneanKappaCostructuredArrowCoprodRight] at hw ⊢
               rw [Functor.map_comp, ← Category.assoc, ← hw, ← Category.assoc, coprod.inl_desc])),
             CostructuredArrow.homMk (coprod.inr ≫ ψ.left.unop).op (Quiver.Hom.unop_inj (by
               have hw := congrArg Quiver.Hom.unop (CostructuredArrow.w ψ)
               dsimp [stoneanKappaCostructuredArrowCoprodRight] at hw ⊢
               rw [Functor.map_comp, ← Category.assoc, ← hw, ← Category.assoc, coprod.inr_desc])))
          left_inv := fun _ ↦ Prod.ext
            (CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
              (by change _ ≫ coprod.desc _ _ = _; simp)))
            (CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
              (by change _ ≫ coprod.desc _ _ = _; simp)))
          right_inv := fun _ ↦ CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (by
            apply coprod.hom_ext <;> change _ ≫ coprod.desc _ _ = _ <;> simp <;> rfl)) }
      homEquiv_naturality_left_symm := fun _ _ ↦ by
        apply Prod.ext <;> apply CostructuredArrow.hom_ext <;> apply Quiver.Hom.unop_inj <;>
          dsimp [stoneanKappaCostructuredArrowCoprodLeft] <;> exact (Category.assoc _ _ _).symm
      homEquiv_naturality_right := fun _ _ ↦ CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (by
        apply coprod.hom_ext <;> dsimp [stoneanKappaCostructuredArrowCoprodRight] <;>
          change _ ≫ coprod.desc _ _ = _ ≫ _ ≫ coprod.desc _ _ <;> simp <;> rfl)) }
/-- The coproduct functor `Ψ` on costructured arrow categories is final. -/
theorem stoneanKappaCostructuredArrowCoprod_final (hκμ : κ ≤ μ) (T₁ T₂ : StoneanKappa μ) :
    (stoneanKappaCostructuredArrowCoprodRight κ μ hκμ T₁ T₂).Final :=
  Functor.final_of_adjunction (stoneanKappaCostructuredArrowCoprodAdjunction κ μ hκμ T₁ T₂)
end CutoffChange

section CutoffChangeHelpers
variable {κ μ : Cardinal.{u}} [Fact κ.IsStrongLimit] [Fact μ.IsStrongLimit]

private def isInitialStoneanKappaPEmpty : IsInitial (stoneanKappaPEmpty κ) :=
  let _ : DiscreteTopology (stoneanKappaPEmpty κ) := inferInstanceAs (DiscreteTopology PEmpty)
  IsInitial.ofUniqueHom
    (fun _ ↦ ConcreteCategory.ofHom ⟨PEmpty.elim, continuous_of_discreteTopology⟩)
    fun _ _ ↦ by ext x; exact x.elim
section LanColimit
omit [Fact κ.IsStrongLimit] [Fact μ.IsStrongLimit]
private instance instHasPointwiseLanStoneanKappa (hκμ : κ ≤ μ)
    (F : (StoneanKappa κ)ᵒᵖ ⥤ Type (u + 1)) :
    (stoneanKappaInclusion hκμ).op.HasPointwiseLeftKanExtension F := fun _ ↦ inferInstance
private instance instHasPointwiseRanStoneanKappa (hκμ : κ ≤ μ)
    (F : (StoneanKappa κ)ᵒᵖ ⥤ Type (u + 1)) :
    (stoneanKappaInclusion hκμ).op.HasPointwiseRightKanExtension F := fun _ ↦ inferInstance
private noncomputable def lanObjIsoColimit (hκμ : κ ≤ μ) (F : (StoneanKappa κ)ᵒᵖ ⥤ Type (u + 1))
    (T : (StoneanKappa μ)ᵒᵖ) : ((stoneanKappaInclusion hκμ).op.lan.obj F).obj T ≅
      colimit (CostructuredArrow.proj (stoneanKappaInclusion hκμ).op T ⋙ F) :=
  (stoneanKappaInclusion hκμ).op.leftKanExtensionObjIsoColimit F T
private lemma ι_lanObjIsoColimit_inv (hκμ : κ ≤ μ) (F : (StoneanKappa κ)ᵒᵖ ⥤ Type (u + 1))
    (T : (StoneanKappa μ)ᵒᵖ) (j : CostructuredArrow (stoneanKappaInclusion hκμ).op T) :
    colimit.ι (CostructuredArrow.proj (stoneanKappaInclusion hκμ).op T ⋙ F) j ≫
      (lanObjIsoColimit hκμ F T).inv =
      ((stoneanKappaInclusion hκμ).op.lanUnit.app F).app j.left ≫
        ((stoneanKappaInclusion hκμ).op.lan.obj F).map j.hom :=
  (stoneanKappaInclusion hκμ).op.ι_leftKanExtensionObjIsoColimit_inv F T j
private lemma ι_lanObjIsoColimit_hom (hκμ : κ ≤ μ) (F : (StoneanKappa κ)ᵒᵖ ⥤ Type (u + 1))
    (T : (StoneanKappa μ)ᵒᵖ) (j : CostructuredArrow (stoneanKappaInclusion hκμ).op T) :
    ((stoneanKappaInclusion hκμ).op.lanUnit.app F).app j.left ≫
      ((stoneanKappaInclusion hκμ).op.lan.obj F).map j.hom ≫ (lanObjIsoColimit hκμ F T).hom =
      colimit.ι (CostructuredArrow.proj (stoneanKappaInclusion hκμ).op T ⋙ F) j :=
  (stoneanKappaInclusion hκμ).op.ι_leftKanExtensionObjIsoColimit_hom F T j
private lemma lanObjIsoColimit_nat (hκμ : κ ≤ μ) {X Y : (StoneanKappa κ)ᵒᵖ ⥤ Type (u + 1)}
    (f : X ⟶ Y) (T : (StoneanKappa μ)ᵒᵖ) : (lanObjIsoColimit hκμ X T).inv ≫
      ((stoneanKappaInclusion hκμ).op.lan.map f).app T ≫ (lanObjIsoColimit hκμ Y T).hom =
      colimMap
        (Functor.whiskerLeft (CostructuredArrow.proj (stoneanKappaInclusion hκμ).op T) f) := by
  let L := (stoneanKappaInclusion hκμ).op; apply colimit.hom_ext; intro j
  rw [← Category.assoc, ι_lanObjIsoColimit_inv hκμ X T j, Category.assoc, ι_colimMap]
  have hnat := congrArg (fun τ : X ⟶ L ⋙ L.lan.obj Y ↦ τ.app j.left) (L.lanUnit.naturality f)
  dsimp [L] at hnat ⊢; rw [NatTrans.naturality_assoc, ← Category.assoc, ← hnat, Category.assoc]
  exact congrArg (f.app j.left ≫ ·) (ι_lanObjIsoColimit_hom hκμ Y T j)
end LanColimit
private lemma preservesFiniteProducts_of_stoneanKappaCoprod (G : (StoneanKappa μ)ᵒᵖ ⥤ Type (u + 1))
    (hTerm : Unique (G.obj (op (stoneanKappaPEmpty μ)))) (hBin : ∀ (T₁ T₂ : StoneanKappa μ),
      ∃ inv : G.obj (op T₁) → G.obj (op T₂) → G.obj (op (T₁ ⨿ T₂)),
        (∀ x, inv (G.map coprod.inl.op x) (G.map coprod.inr.op x) = x) ∧ (∀ y₁ y₂,
          G.map coprod.inl.op (inv y₁ y₂) = y₁ ∧ G.map coprod.inr.op (inv y₁ y₂) = y₂)) :
    PreservesFiniteProducts G := by
  have : PreservesLimit (Functor.empty.{0} (StoneanKappa μ)ᵒᵖ) G :=
    preservesLimit_of_preserves_limit_cone isInitialStoneanKappaPEmpty.op
      ((isLimitMapConeEmptyConeEquiv G _).symm (IsTerminal.ofUniqueHom
        (fun _ ↦ TypeCat.ofHom fun _ ↦ hTerm.default) fun _ _ ↦ by ext _; exact hTerm.uniq _))
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) G :=
    preservesLimitsOfShape_pempty_of_preservesTerminal G
  have : PreservesLimitsOfShape (Discrete WalkingPair) G := ⟨fun {K} ↦ by
    suffices PreservesLimit (pair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) G from
      preservesLimit_of_iso_diagram G (diagramIsoPair K).symm
    obtain ⟨inv, hleft, hright⟩ := hBin (K.obj ⟨.left⟩).unop (K.obj ⟨.right⟩).unop
    exact preservesLimit_of_preserves_limit_cone
      (BinaryCofan.IsColimit.op (coprodIsCoprod (K.obj ⟨.left⟩).unop (K.obj ⟨.right⟩).unop))
      ((isLimitMapConeBinaryFanEquiv G _ _).symm (BinaryFan.IsLimit.mk _
        (fun f₁ f₂ ↦ TypeCat.ofHom fun p ↦ inv (f₁ p) (f₂ p))
        (fun f₁ f₂ ↦ by ext p; exact (hright (f₁ p) (f₂ p)).1)
        (fun f₁ f₂ ↦ by ext p; exact (hright (f₁ p) (f₂ p)).2)
        (fun f₁ f₂ m hm₁ hm₂ ↦ by
          ext p; exact (congr($hm₁ p) ▸ congr($hm₂ p) ▸ hleft (m p)).symm)))⟩
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal G
section CoprodEquiv
variable (F : (StoneanKappa κ)ᵒᵖ ⥤ Type (u + 1)) [PreservesFiniteProducts F]
private noncomputable def pyknoticCoprodEquiv (S₁ S₂ : StoneanKappa κ) :
    F.obj (op (S₁ ⨿ S₂)) ≃ F.obj (op S₁) × F.obj (op S₂) :=
  let hFc := (isLimitMapConeBinaryFanEquiv F _ _).1
    (isLimitOfPreserves F (BinaryCofan.IsColimit.op (coprodIsCoprod S₁ S₂)))
  { toFun := fun x ↦ (F.map coprod.inl.op x, F.map coprod.inr.op x)
    invFun := fun p ↦ hFc.lift (BinaryFan.mk (P := PUnit.{u + 2})
      (TypeCat.ofHom fun _ ↦ p.1) (TypeCat.ofHom fun _ ↦ p.2)) PUnit.unit
    left_inv := fun x ↦ congr($((hFc.uniq (BinaryFan.mk (P := PUnit.{u + 2})
      (TypeCat.ofHom fun _ ↦ F.map coprod.inl.op x) (TypeCat.ofHom fun _ ↦ F.map coprod.inr.op x))
      (TypeCat.ofHom fun _ ↦ x) (by rintro ⟨_ | _⟩ <;> rfl)).symm) PUnit.unit)
    right_inv := fun p ↦
      let s := BinaryFan.mk (P := PUnit.{u + 2})
        (TypeCat.ofHom fun _ ↦ p.1) (TypeCat.ofHom fun _ ↦ p.2)
      Prod.ext congr($(hFc.fac s ⟨.left⟩) PUnit.unit) congr($(hFc.fac s ⟨.right⟩) PUnit.unit) }
private lemma pyknoticCoprodEquiv_symm_inl (S₁ S₂ : StoneanKappa κ) (x₁ : F.obj (op S₁))
    (x₂ : F.obj (op S₂)) : F.map coprod.inl.op ((pyknoticCoprodEquiv F S₁ S₂).symm (x₁, x₂)) = x₁ :=
  congrArg Prod.fst ((pyknoticCoprodEquiv F S₁ S₂).apply_symm_apply (x₁, x₂))
private lemma pyknoticCoprodEquiv_symm_inr (S₁ S₂ : StoneanKappa κ) (x₁ : F.obj (op S₁))
    (x₂ : F.obj (op S₂)) : F.map coprod.inr.op ((pyknoticCoprodEquiv F S₁ S₂).symm (x₁, x₂)) = x₂ :=
  congrArg Prod.snd ((pyknoticCoprodEquiv F S₁ S₂).apply_symm_apply (x₁, x₂))
private lemma pyknoticCoprodEquiv_ext {S₁ S₂ : StoneanKappa κ} {x y : F.obj (op (S₁ ⨿ S₂))}
    (h1 : F.map coprod.inl.op x = F.map coprod.inl.op y)
    (h2 : F.map coprod.inr.op x = F.map coprod.inr.op y) : x = y :=
  (pyknoticCoprodEquiv F S₁ S₂).injective (Prod.ext h1 h2)
private lemma pyknoticCoprodEquiv_symm_map {S₁ S₁' S₂ S₂' : StoneanKappa κ}
    (f₁ : S₁' ⟶ S₁) (f₂ : S₂' ⟶ S₂) (x₁ : F.obj (op S₁)) (x₂ : F.obj (op S₂)) :
    F.map (coprod.map f₁ f₂).op ((pyknoticCoprodEquiv F S₁ S₂).symm (x₁, x₂)) =
      (pyknoticCoprodEquiv F S₁' S₂').symm (F.map f₁.op x₁, F.map f₂.op x₂) := by
  apply pyknoticCoprodEquiv_ext F <;> rw [← comp_apply, ← Functor.map_comp, ← op_comp] <;>
    simp [pyknoticCoprodEquiv_symm_inl, pyknoticCoprodEquiv_symm_inr]
end CoprodEquiv
end CutoffChangeHelpers

section CutoffChange
variable (κ μ : Cardinal.{u}) [Fact κ.IsStrongLimit] [Fact μ.IsStrongLimit]

/-- For every `F : PyknoticSet κ`, the pointwise presheaf left Kan extension along
`(stoneanKappaInclusion hκμ).op` already preserves finite products (hence is a sheaf). -/
theorem pyknoticLeftKan_preservesFiniteProducts (hκμ : κ ≤ μ) (F : PyknoticSet κ) :
    PreservesFiniteProducts ((stoneanKappaInclusion hκμ).op.lan.obj F.obj) := by
  let L := (stoneanKappaInclusion hκμ).op; let G := L.lan.obj F.obj
  let e (T : StoneanKappa μ) := lanObjIsoColimit hκμ F.obj (op T)
  refine preservesFiniteProducts_of_stoneanKappaCoprod G ?_ ?_
  · let _ : DiscreteTopology (stoneanKappaPEmpty μ) := inferInstanceAs (DiscreteTopology PEmpty)
    let tObj : CostructuredArrow L (op (stoneanKappaPEmpty μ)) := CostructuredArrow.mk
      (Y := op (stoneanKappaPEmpty κ)) (ConcreteCategory.ofHom
        ⟨PEmpty.elim, continuous_of_discreteTopology⟩ : stoneanKappaPEmpty μ ⟶ _).op
    have htTerm : IsTerminal tObj := IsTerminal.ofUniqueHom
      (fun _ ↦ CostructuredArrow.homMk (isInitialStoneanKappaPEmpty.to _).op
        (Quiver.Hom.unop_inj (isInitialStoneanKappaPEmpty.hom_ext _ _)))
      fun _ _ ↦ CostructuredArrow.hom_ext _ _
        (Quiver.Hom.unop_inj (isInitialStoneanKappaPEmpty.hom_ext _ _))
    have := isIso_ι_of_isTerminal htTerm (CostructuredArrow.proj L _ ⋙ F.obj)
    exact Types.isTerminalEquivUnique _ ((IsTerminal.isTerminalObj F.obj _
      isInitialStoneanKappaPEmpty.op).ofIso ((e (stoneanKappaPEmpty μ)) ≪≫
        (asIso (colimit.ι (CostructuredArrow.proj L _ ⋙ F.obj) tObj)).symm).symm)
  · intro T₁ T₂
    let D₁ := CostructuredArrow.proj L (op T₁) ⋙ F.obj
    let D₂ := CostructuredArrow.proj L (op T₂) ⋙ F.obj
    let D₁₂ := CostructuredArrow.proj L (op (T₁ ⨿ T₂)) ⋙ F.obj
    let p₁ : colimit D₁₂ ⟶ colimit D₁ := (e _).inv ≫ G.map coprod.inl.op ≫ (e T₁).hom
    let p₂ : colimit D₁₂ ⟶ colimit D₂ := (e _).inv ≫ G.map coprod.inr.op ≫ (e T₂).hom
    have hpMap : ∀ {T : StoneanKappa μ} (u : T ⟶ T₁ ⨿ T₂) (j : CostructuredArrow L (op (T₁ ⨿ T₂)))
        (x : D₁₂.obj j), ((e _).inv ≫ G.map u.op ≫ (e T).hom) (colimit.ι D₁₂ j x) =
          colimit.ι (CostructuredArrow.proj L (op T) ⋙ F.obj) (.mk (j.hom ≫ u.op)) x := by
      intro T u j x
      have h : colimit.ι D₁₂ j ≫ (e _).inv ≫ G.map u.op ≫ (e T).hom =
          colimit.ι (CostructuredArrow.proj L (op T) ⋙ F.obj) (.mk (j.hom ≫ u.op)) := by
        rw [← Category.assoc, ι_lanObjIsoColimit_inv hκμ F.obj (op (T₁ ⨿ T₂)) j,
          Category.assoc, ← Functor.map_comp_assoc]
        exact ι_lanObjIsoColimit_hom hκμ F.obj (op T) (.mk (j.hom ≫ u.op))
      exact ConcreteCategory.congr_hom h x
    let Ψ := stoneanKappaCostructuredArrowCoprodRight κ μ hκμ T₁ T₂
    have hψ : ∀ {j₁ j₁' : CostructuredArrow L (op T₁)} {j₂ j₂' : CostructuredArrow L (op T₂)}
        (φ₁ : j₁ ⟶ j₁') (φ₂ : j₂ ⟶ j₂') (x₁ : D₁.obj j₁) (x₂ : D₂.obj j₂),
        colimit.ι D₁₂ (Ψ.obj (j₁', j₂')) ((pyknoticCoprodEquiv F.obj j₁'.left.unop
          j₂'.left.unop).symm (D₁.map φ₁ x₁, D₂.map φ₂ x₂)) = colimit.ι D₁₂ (Ψ.obj (j₁, j₂))
          ((pyknoticCoprodEquiv F.obj j₁.left.unop j₂.left.unop).symm (x₁, x₂)) := by
      intro j₁ j₁' j₂ j₂' φ₁ φ₂ x₁ x₂
      have hwa := ConcreteCategory.congr_hom
        (colimit.w D₁₂ (Ψ.map ((φ₁, φ₂) : (j₁, j₂) ⟶ (j₁', j₂'))))
        ((pyknoticCoprodEquiv F.obj j₁.left.unop j₂.left.unop).symm (x₁, x₂))
      change colimit.ι D₁₂ (Ψ.obj (j₁', j₂')) (F.obj.map (coprod.map φ₁.left.unop
        φ₂.left.unop).op _) = _ at hwa
      rwa [pyknoticCoprodEquiv_symm_map] at hwa
    let c₂ (j₁ : CostructuredArrow L (op T₁)) (x₁ : D₁.obj j₁) : Cocone D₂ := ⟨colimit D₁₂,
      { app := fun j₂ ↦ TypeCat.ofHom fun x₂ ↦ colimit.ι D₁₂ (Ψ.obj (j₁, j₂))
          ((pyknoticCoprodEquiv F.obj j₁.left.unop j₂.left.unop).symm (x₁, x₂))
        naturality := fun _ _ φ₂ ↦ by ext x₂; simpa [D₁] using hψ (𝟙 j₁) φ₂ x₁ x₂ }⟩
    let c₁ : Cocone D₁ := ⟨colimit D₂ → colimit D₁₂,
      { app := fun j₁ ↦ TypeCat.ofHom fun x₁ ↦ ⇑(colimit.desc D₂ (c₂ j₁ x₁))
        naturality := fun j₁ j₁' φ₁ ↦ by
          ext x₁
          funext y₂
          obtain ⟨j₂, x₂, rfl⟩ :=
            Types.jointly_surjective_of_isColimit (colimit.isColimit D₂) y₂
          change colimit.desc D₂ (c₂ j₁' (D₁.map φ₁ x₁)) (colimit.ι D₂ j₂ x₂) =
            colimit.desc D₂ (c₂ j₁ x₁) (colimit.ι D₂ j₂ x₂)
          rw [← comp_apply, colimit.ι_desc, ← comp_apply, colimit.ι_desc]
          simpa [c₂, D₂] using hψ φ₁ (𝟙 j₂) x₁ x₂ }⟩
    let invC : colimit D₁ → colimit D₂ → colimit D₁₂ := colimit.desc D₁ c₁
    have hinv j₁ x₁ j₂ x₂ : invC (colimit.ι D₁ j₁ x₁) (colimit.ι D₂ j₂ x₂) = colimit.ι D₁₂
        (Ψ.obj (j₁, j₂)) ((pyknoticCoprodEquiv F.obj j₁.left.unop j₂.left.unop).symm (x₁, x₂)) :=
      by change (colimit.desc D₁ c₁ (colimit.ι D₁ j₁ x₁)) (colimit.ι D₂ j₂ x₂) = _
         rw [← comp_apply, colimit.ι_desc]
         exact ConcreteCategory.congr_hom (colimit.ι_desc (c₂ j₁ x₁) j₂) x₂
    refine ⟨fun y₁ y₂ ↦ (e _).inv (invC ((e T₁).hom y₁) ((e T₂).hom y₂)), fun x ↦ ?_,
      fun y₁ y₂ ↦ ?_⟩
    · have hleft (z) : invC (p₁ z) (p₂ z) = z := by
        obtain ⟨j, a, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D₁₂) z
        change invC (p₁ (colimit.ι D₁₂ j a)) (p₂ (colimit.ι D₁₂ j a)) = colimit.ι D₁₂ j a
        rw [hpMap coprod.inl, hpMap coprod.inr, hinv]
        let pJ := (CostructuredArrow.mk (j.hom ≫ (coprod.inl : T₁ ⟶ T₁ ⨿ T₂).op),
          CostructuredArrow.mk (j.hom ≫ (coprod.inr : T₂ ⟶ T₁ ⨿ T₂).op))
        let φ : j ⟶ Ψ.obj pJ := CostructuredArrow.homMk
          (coprod.desc (𝟙 j.left.unop) (𝟙 j.left.unop)).op (Quiver.Hom.unop_inj (by
            dsimp [Ψ, pJ, stoneanKappaCostructuredArrowCoprodRight, L]; apply coprod.hom_ext
            · rw [coprod.inl_desc_assoc, Category.assoc, ← Functor.map_comp, coprod.inl_desc]; simp
            · rw [coprod.inr_desc_assoc, Category.assoc, ← Functor.map_comp, coprod.inr_desc]
              simp))
        have hwa := ConcreteCategory.congr_hom (colimit.w D₁₂ φ) a
        change colimit.ι D₁₂ (Ψ.obj pJ) (F.obj.map (coprod.desc (𝟙 _) (𝟙 _)).op a) = _ at hwa
        rw [← hwa]; congr 1; apply pyknoticCoprodEquiv_ext F.obj
        · rw [pyknoticCoprodEquiv_symm_inl, ← comp_apply, ← Functor.map_comp, ← op_comp]
          change a = F.obj.map (coprod.inl ≫ coprod.desc (𝟙 _) (𝟙 _)).op a
          rw [coprod.inl_desc, op_id, CategoryTheory.Functor.map_id]; rfl
        · rw [pyknoticCoprodEquiv_symm_inr, ← comp_apply, ← Functor.map_comp, ← op_comp]
          change a = F.obj.map (coprod.inr ≫ coprod.desc (𝟙 _) (𝟙 _)).op a
          rw [coprod.inr_desc, op_id, CategoryTheory.Functor.map_id]; rfl
      dsimp only
      rw [← (by simp [p₁] : p₁ ((e _).hom x) = (e T₁).hom (G.map coprod.inl.op x)),
        ← (by simp [p₂] : p₂ ((e _).hom x) = (e T₂).hom (G.map coprod.inr.op x)),
        hleft, (e _).hom_inv_id_apply]
    · have hright (w₁ w₂) : p₁ (invC w₁ w₂) = w₁ ∧ p₂ (invC w₁ w₂) = w₂ := by
        obtain ⟨j₁, x₁, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D₁) w₁
        obtain ⟨j₂, x₂, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D₂) w₂
        change p₁ (invC (colimit.ι D₁ j₁ x₁) (colimit.ι D₂ j₂ x₂)) = colimit.ι D₁ j₁ x₁ ∧
          p₂ (invC (colimit.ι D₁ j₁ x₁) (colimit.ι D₂ j₂ x₂)) = colimit.ι D₂ j₂ x₂
        rw [hinv]; refine ⟨(hpMap coprod.inl (Ψ.obj (j₁, j₂)) _).trans ?_,
          (hpMap coprod.inr (Ψ.obj (j₁, j₂)) _).trans ?_⟩
        · let φ₁ : CostructuredArrow.mk ((Ψ.obj (j₁, j₂)).hom ≫ coprod.inl.op) ⟶ j₁ :=
            CostructuredArrow.homMk (coprod.inl : j₁.left.unop ⟶ _).op (Quiver.Hom.unop_inj (by
              dsimp [Ψ, stoneanKappaCostructuredArrowCoprodRight]
              exact (coprod.inl_desc _ _).symm))
          have hwa := ConcreteCategory.congr_hom (colimit.w D₁ φ₁)
            ((pyknoticCoprodEquiv F.obj j₁.left.unop j₂.left.unop).symm (x₁, x₂))
          change colimit.ι D₁ j₁ (F.obj.map coprod.inl.op _) = _ at hwa
          rw [pyknoticCoprodEquiv_symm_inl] at hwa; exact hwa.symm
        · let φ₂ : CostructuredArrow.mk ((Ψ.obj (j₁, j₂)).hom ≫ coprod.inr.op) ⟶ j₂ :=
            CostructuredArrow.homMk (coprod.inr : j₂.left.unop ⟶ _).op (Quiver.Hom.unop_inj (by
              dsimp [Ψ, stoneanKappaCostructuredArrowCoprodRight]
              exact (coprod.inr_desc _ _).symm))
          have hwa := ConcreteCategory.congr_hom (colimit.w D₂ φ₂)
            ((pyknoticCoprodEquiv F.obj j₁.left.unop j₂.left.unop).symm (x₁, x₂))
          change colimit.ι D₂ j₂ (F.obj.map coprod.inr.op _) = _ at hwa
          rw [pyknoticCoprodEquiv_symm_inr] at hwa; exact hwa.symm
      obtain ⟨h1, h2⟩ := hright ((e T₁).hom y₁) ((e T₂).hom y₂)
      exact ⟨by simpa [p₁] using congrArg (e T₁).inv h1, by simpa [p₂] using congrArg (e T₂).inv h2⟩
/-- Left Kan extension of `κ`-pyknotic sets to `μ`-pyknotic sets along `κ ≤ μ`. -/
@[expose] noncomputable def pyknoticLeftKan (hκμ : κ ≤ μ) : PyknoticSet κ ⥤ PyknoticSet μ where
  obj F := ⟨(stoneanKappaInclusion hκμ).op.lan.obj F.obj,
    (pyknoticSet_isSheaf_iff_preservesFiniteProducts μ _).mpr
      (pyknoticLeftKan_preservesFiniteProducts κ μ hκμ F)⟩
  map f := ⟨(stoneanKappaInclusion hκμ).op.lan.map f.hom⟩
@[simp] theorem pyknoticLeftKan_obj_obj (hκμ : κ ≤ μ) (F : PyknoticSet κ) :
    ((pyknoticLeftKan κ μ hκμ).obj F).obj = (stoneanKappaInclusion hκμ).op.lan.obj F.obj := rfl
@[simp] theorem pyknoticLeftKan_map_hom (hκμ : κ ≤ μ) {F G : PyknoticSet κ} (f : F ⟶ G) :
    ((pyknoticLeftKan κ μ hκμ).map f).hom = (stoneanKappaInclusion hκμ).op.lan.map f.hom := rfl
/-- The adjunction `pyknoticLeftKan κ μ hκμ ⊣ pyknoticRestriction κ μ hκμ`. -/
noncomputable def pyknoticLeftKanAdjunction (hκμ : κ ≤ μ) :
    pyknoticLeftKan κ μ hκμ ⊣ pyknoticRestriction κ μ hκμ :=
  ((stoneanKappaInclusion hκμ).op.lanAdjunction (Type (u + 1))).restrictFullyFaithful
    (iC := sheafToPresheaf _ _) (iD := sheafToPresheaf _ _)
    (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _) (Iso.refl _) (Iso.refl _)
private lemma pyknoticLeftKanAdjunction_unit_hom (hκμ : κ ≤ μ) (F : PyknoticSet κ) :
    ((pyknoticLeftKanAdjunction κ μ hκμ).unit.app F).hom =
      (stoneanKappaInclusion hκμ).op.lanUnit.app F.obj := by
  simpa [pyknoticLeftKanAdjunction, Functor.lanAdjunction_unit] using
    Adjunction.map_restrictFullyFaithful_unit_app
      ((stoneanKappaInclusion hκμ).op.lanAdjunction (Type (u + 1)))
      (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _)
      (L := pyknoticLeftKan κ μ hκμ) (R := pyknoticRestriction κ μ hκμ)
      (Iso.refl _) (Iso.refl _) F
/-- `pyknoticLeftKan κ μ hκμ` is fully faithful. -/
noncomputable def pyknoticLeftKanFullyFaithful (hκμ : κ ≤ μ) :
    (pyknoticLeftKan κ μ hκμ).FullyFaithful := by
  let L := (stoneanKappaInclusion hκμ).op
  have : IsIso (pyknoticLeftKanAdjunction κ μ hκμ).unit := by
    rw [NatTrans.isIso_iff_isIso_app]; intro F
    have : IsIso ((sheafToPresheaf _ _).map ((pyknoticLeftKanAdjunction κ μ hκμ).unit.app F)) := by
      change IsIso ((pyknoticLeftKanAdjunction κ μ hκμ).unit.app F).hom
      rw [pyknoticLeftKanAdjunction_unit_hom]
      exact (L.isPointwiseLeftKanExtensionOfIsLeftKanExtension (L.lan.obj F.obj)
        (L.lanUnit.app F.obj)).isIso_hom
    exact isIso_of_fully_faithful (sheafToPresheaf _ _) _
  exact (pyknoticLeftKanAdjunction κ μ hκμ).fullyFaithfulLOfIsIsoUnit
instance instFullPyknoticLeftKan (hκμ : κ ≤ μ) : (pyknoticLeftKan κ μ hκμ).Full :=
  (pyknoticLeftKanFullyFaithful κ μ hκμ).full
instance instFaithfulPyknoticLeftKan (hκμ : κ ≤ μ) : (pyknoticLeftKan κ μ hκμ).Faithful :=
  (pyknoticLeftKanFullyFaithful κ μ hκμ).faithful
noncomputable instance instPreservesFiniteLimitsPyknoticLeftKan (hκμ : κ ≤ μ) :
    PreservesFiniteLimits (pyknoticLeftKan κ μ hκμ) := by
  let L := (stoneanKappaInclusion hκμ).op
  have : PreservesFiniteLimits (L.lan (H := Type (u + 1))) := ⟨fun J _ _ ↦ by
    apply preservesLimitsOfShape_of_evaluation; intro T
    let e : L.lan (H := Type (u + 1)) ⋙ (evaluation _ _).obj T ≅
        (Functor.whiskeringLeft _ _ _).obj (CostructuredArrow.proj L T) ⋙ colim :=
      NatIso.ofComponents (fun F ↦ lanObjIsoColimit hκμ F T) fun f ↦
        (Iso.inv_comp_eq _).mp (lanObjIsoColimit_nat hκμ f T)
    have : IsFiltered (CostructuredArrow L T) :=
      instIsFilteredCostructuredArrowOpStoneanKappaInclusion κ μ hκμ T.unop
    have : PreservesLimitsOfShape J (colim (J := CostructuredArrow L T) (C := Type (u + 1))) :=
      preservesLimitsOfShapeOfPreservesFiniteLimits _ J
    exact preservesLimitsOfShape_of_natIso e.symm⟩
  have : PreservesFiniteLimits (pyknoticLeftKan κ μ hκμ ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ _ ⋙ L.lan))
  exact preservesFiniteLimits_of_reflects_of_preserves
    (pyknoticLeftKan κ μ hκμ) (sheafToPresheaf _ _)
instance instPreservesEpimorphismsPyknoticLeftKan (hκμ : κ ≤ μ) :
    (pyknoticLeftKan κ μ hκμ).PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_adjunction (pyknoticLeftKanAdjunction κ μ hκμ)
instance instPreservesEffectiveEpisPyknoticLeftKan (hκμ : κ ≤ μ) :
    (pyknoticLeftKan κ μ hκμ).PreservesEffectiveEpis where
  preserves {X Y} f _ :=
    let adj := pyknoticLeftKanAdjunction κ μ hκμ
    ⟨⟨{ desc := fun {W} e he ↦ (adj.homEquiv Y W).symm <| EffectiveEpi.desc f (adj.homEquiv X W e)
          fun {Z} g₁ g₂ hg ↦ by
            simpa [Adjunction.homEquiv_naturality_left] using congrArg (adj.homEquiv Z W)
              (he ((pyknoticLeftKan κ μ hκμ).map g₁) ((pyknoticLeftKan κ μ hκμ).map g₂)
                (by rw [← Functor.map_comp, ← Functor.map_comp, hg]))
        fac := fun {W} e _ ↦ (adj.homEquiv X W).injective <| by
          rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
          exact EffectiveEpi.fac f _ _
        uniq := fun {W} e _ m hm ↦ (adj.homEquiv Y W).injective <| by
          rw [Equiv.apply_symm_apply]; apply EffectiveEpi.uniq f (adj.homEquiv X W e)
          rw [← Adjunction.homEquiv_naturality_left, hm] }⟩⟩
/-- Pointwise surjectivity on `StoneanKappa κ` is preserved by `pyknoticLeftKan κ μ hκμ`. -/
theorem pyknoticLeftKan_map_surjective (hκμ : κ ≤ μ) {F G : PyknoticSet κ} (α : F ⟶ G)
    (hα : ∀ S : StoneanKappa κ, Function.Surjective (α.hom.app (op S))) (T : StoneanKappa μ) :
    Function.Surjective (((pyknoticLeftKan κ μ hκμ).map α).hom.app (op T)) := by
  let L := (stoneanKappaInclusion hκμ).op
  let DF := CostructuredArrow.proj L (op T) ⋙ F.obj
  let DG := CostructuredArrow.proj L (op T) ⋙ G.obj
  let eF := lanObjIsoColimit hκμ F.obj (op T); let eG := lanObjIsoColimit hκμ G.obj (op T)
  intro y
  obtain ⟨j, yj, hyj⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit DG) (eG.hom y)
  obtain ⟨xj, hxj⟩ := hα j.left.unop yj
  refine ⟨eF.inv (colimit.ι DF j xj), (Iso.toEquiv eG).injective ?_⟩
  change (eF.inv ≫ (L.lan.map α.hom).app (op T) ≫ eG.hom) (colimit.ι DF j xj) = eG.hom y
  rw [congr($(lanObjIsoColimit_nat hκμ α.hom (op T)) (colimit.ι DF j xj)), ← comp_apply,
    ι_colimMap]; simpa [hxj] using hyj
end CutoffChange

/-! ### Extensive Cover-Lifting and Right Kan Extension -/

section ExtensiveCoverLifting
variable {κ μ : Cardinal.{u}} [Fact κ.IsStrongLimit] [Fact μ.IsStrongLimit]

private instance instIsCocontinuousStoneanKappaInclusion (hκμ : κ ≤ μ) :
    (stoneanKappaInclusion hκμ).IsCocontinuous
      (extensiveTopology (StoneanKappa κ)) (extensiveTopology (StoneanKappa μ)) where
  cover_lift {U S} hS := by
    rw [extensiveTopology.mem_sieves_iff_contains_colimit_cofan] at hS ⊢
    rcases hS with ⟨α, hfin, Y, π, ⟨hc⟩, hπS⟩
    have : CompHausLike.HasProp (StoneanKappaPred μ) (TopCat.of (Σ a : α, Y a)) :=
      (instHasExplicitFiniteCoproductsStoneanKappa μ).hasProp Y
    let c₀ := CompHausLike.finiteCoproduct.isColimit Y
    let e : CompHausLike.finiteCoproduct Y ≅ (stoneanKappaInclusion hκμ).obj U :=
      c₀.coconePointUniqueUpToIso hc
    have he_bij : Function.Bijective e.hom :=
      (TopCat.homeoOfIso ((CompHausLike.compHausLikeToTop _).mapIso e)).bijective
    have hcard : ∀ a : α, #(Y a) < κ := fun a ↦ by
      have hcomp : CompHausLike.finiteCoproduct.ι Y a ≫ e.hom = π a :=
        c₀.comp_coconePointUniqueUpToIso_hom hc ⟨a⟩
      have hinj : Function.Injective (π a) := by
        rw [← hcomp]
        exact he_bij.1.comp (CompHausLike.finiteCoproduct.ι_injective Y a)
      exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hinj) U.prop.2
    let Y' : α → StoneanKappa κ := fun a ↦ ⟨(Y a).toTop, ⟨(Y a).prop.1, hcard a⟩⟩
    let π' : (a : α) → Y' a ⟶ U := fun a ↦ ConcreteCategory.ofHom (π a).hom.hom
    have : CompHausLike.HasProp (StoneanKappaPred κ) (TopCat.of (Σ a : α, Y' a)) :=
      (instHasExplicitFiniteCoproductsStoneanKappa κ).hasProp Y'
    let c₀' := CompHausLike.finiteCoproduct.isColimit Y'
    let desc' : CompHausLike.finiteCoproduct Y' ⟶ U := CompHausLike.finiteCoproduct.desc Y' π'
    have hdesc_eq : ∀ z : Σ a : α, Y a, desc' z = e.hom z := fun ⟨a, x⟩ ↦ by
      have h1 : desc' (CompHausLike.finiteCoproduct.ι Y' a x) = π' a x :=
        CompHausLike.finiteCoproduct.ι_desc_apply Y' a x
      have h2 : (CompHausLike.finiteCoproduct.ι Y a ≫ e.hom) x = π a x :=
        ConcreteCategory.congr_hom (c₀.comp_coconePointUniqueUpToIso_hom hc ⟨a⟩) x
      exact h1.trans h2.symm
    have hdesc_bij : Function.Bijective desc' :=
      ⟨fun z₁ z₂ h ↦ he_bij.1 ((hdesc_eq z₁).symm.trans (h.trans (hdesc_eq z₂))),
       fun u ↦ let ⟨z, hz⟩ := he_bij.2 u; ⟨z, (hdesc_eq z).trans hz⟩⟩
    have : IsIso desc' := CompHausLike.isIso_of_bijective desc' hdesc_bij
    let hc' : IsColimit (Cofan.mk U π') :=
      IsColimit.ofIsoColimit c₀'
        (Cofan.ext (asIso desc') fun a ↦ CompHausLike.finiteCoproduct.ι_desc Y' π' a)
    exact ⟨α, hfin, Y', π', ⟨hc'⟩, hπS⟩
end ExtensiveCoverLifting

section RightKanCutoffChange
variable (κ μ : Cardinal.{u}) [Fact κ.IsStrongLimit] [Fact μ.IsStrongLimit]

/-- For every `F : PyknoticSet κ`, the pointwise presheaf right Kan extension along
`(stoneanKappaInclusion hκμ).op` preserves finite products (hence lands in `PyknoticSet μ`). -/
theorem pyknoticRightKan_preservesFiniteProducts (hκμ : κ ≤ μ) (F : PyknoticSet κ) :
    PreservesFiniteProducts ((stoneanKappaInclusion hκμ).op.ran.obj F.obj) := by
  have hShExt : Presheaf.IsSheaf (extensiveTopology (StoneanKappa κ)) F.obj :=
    (Presheaf.isSheaf_iff_extensiveSheaf_of_projective F.obj).mp F.property
  let ℱ : Sheaf (extensiveTopology (StoneanKappa κ)) (Type (u + 1)) := ⟨F.obj, hShExt⟩
  have hRanSh : Presheaf.IsSheaf (extensiveTopology (StoneanKappa μ))
      ((stoneanKappaInclusion hκμ).op.ran.obj ℱ.obj) :=
    ran_isSheaf_of_isCocontinuous (stoneanKappaInclusion hκμ)
      (extensiveTopology (StoneanKappa μ)) ℱ
  exact (Presheaf.isSheaf_iff_preservesFiniteProducts _).mp hRanSh

/-- Right Kan extension of `κ`-pyknotic sets to `μ`-pyknotic sets along `κ ≤ μ`. -/
@[expose] noncomputable def pyknoticRightKan (hκμ : κ ≤ μ) : PyknoticSet κ ⥤ PyknoticSet μ where
  obj F := ⟨(stoneanKappaInclusion hκμ).op.ran.obj F.obj,
    (pyknoticSet_isSheaf_iff_preservesFiniteProducts μ _).mpr
      (pyknoticRightKan_preservesFiniteProducts κ μ hκμ F)⟩
  map f := ⟨(stoneanKappaInclusion hκμ).op.ran.map f.hom⟩
@[simp] theorem pyknoticRightKan_obj_obj (hκμ : κ ≤ μ) (F : PyknoticSet κ) :
    ((pyknoticRightKan κ μ hκμ).obj F).obj = (stoneanKappaInclusion hκμ).op.ran.obj F.obj := rfl
@[simp] theorem pyknoticRightKan_map_hom (hκμ : κ ≤ μ) {F G : PyknoticSet κ} (f : F ⟶ G) :
    ((pyknoticRightKan κ μ hκμ).map f).hom = (stoneanKappaInclusion hκμ).op.ran.map f.hom := rfl
/-- The adjunction `pyknoticRestriction κ μ hκμ ⊣ pyknoticRightKan κ μ hκμ`. -/
noncomputable def pyknoticRightKanAdjunction (hκμ : κ ≤ μ) :
    pyknoticRestriction κ μ hκμ ⊣ pyknoticRightKan κ μ hκμ :=
  ((stoneanKappaInclusion hκμ).op.ranAdjunction (Type (u + 1))).restrictFullyFaithful
    (iC := sheafToPresheaf _ _) (iD := sheafToPresheaf _ _)
    (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _) (Iso.refl _) (Iso.refl _)
/-- `pyknoticRightKan κ μ hκμ` is fully faithful. -/
noncomputable def pyknoticRightKanFullyFaithful (hκμ : κ ≤ μ) :
    (pyknoticRightKan κ μ hκμ).FullyFaithful := by
  let L := (stoneanKappaInclusion hκμ).op
  have : IsIso (pyknoticRightKanAdjunction κ μ hκμ).counit := by
    rw [NatTrans.isIso_iff_isIso_app]; intro F
    have hcomp : ((pyknoticRightKanAdjunction κ μ hκμ).counit.app F).hom =
        L.ranCounit.app F.obj :=
      (Adjunction.map_restrictFullyFaithful_counit_app (L.ranAdjunction (Type (u + 1)))
        (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _)
        (L := pyknoticRestriction κ μ hκμ) (R := pyknoticRightKan κ μ hκμ)
        (Iso.refl _) (Iso.refl _) F
        ).trans (by apply NatTrans.ext; funext S; dsimp [L]; simp [Functor.ranAdjunction_counit])
    have : IsIso ((sheafToPresheaf _ _).map
        ((pyknoticRightKanAdjunction κ μ hκμ).counit.app F)) := by
      change IsIso ((pyknoticRightKanAdjunction κ μ hκμ).counit.app F).hom
      rw [hcomp]; exact (L.isPointwiseRightKanExtensionRanCounit F.obj).isIso_hom
    exact isIso_of_fully_faithful (sheafToPresheaf _ _) _
  exact (pyknoticRightKanAdjunction κ μ hκμ).fullyFaithfulROfIsIsoCounit
instance instFullPyknoticRightKan (hκμ : κ ≤ μ) : (pyknoticRightKan κ μ hκμ).Full :=
  (pyknoticRightKanFullyFaithful κ μ hκμ).full
instance instFaithfulPyknoticRightKan (hκμ : κ ≤ μ) : (pyknoticRightKan κ μ hκμ).Faithful :=
  (pyknoticRightKanFullyFaithful κ μ hκμ).faithful
/-- The adjoint triple
`pyknoticLeftKan κ μ hκμ ⊣ pyknoticRestriction κ μ hκμ ⊣ pyknoticRightKan κ μ hκμ`. -/
noncomputable def pyknoticRestrictionLeftRightKanAdjunction (hκμ : κ ≤ μ) :
    (pyknoticLeftKan κ μ hκμ ⊣ pyknoticRestriction κ μ hκμ) ×
      (pyknoticRestriction κ μ hκμ ⊣ pyknoticRightKan κ μ hκμ) :=
  ⟨pyknoticLeftKanAdjunction κ μ hκμ, pyknoticRightKanAdjunction κ μ hκμ⟩
end RightKanCutoffChange

/-! ### `κ`-Compactly Generated Spaces and Cutoff-Change Comparison -/

/-- A space `X` is `κ`-compactly generated iff closed subsets are detected by `StoneanKappa κ`. -/
def IsKappaCompactlyGenerated (κ : Cardinal.{u}) (X : Type w) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, IsClosed s ↔ ∀ (S : StoneanKappa κ) (f : C(S, X)), IsClosed (f ⁻¹' s)

lemma isKappaCompactlyGenerated_def (κ : Cardinal.{u}) (X : Type w) [TopologicalSpace X] :
    IsKappaCompactlyGenerated κ X ↔
      ∀ s : Set X, IsClosed s ↔ ∀ (S : StoneanKappa κ) (f : C(S, X)), IsClosed (f ⁻¹' s) :=
  Iff.rfl

section CompactlyGenerated
/-- `IsKappaCompactlyGenerated` is equivalent to detecting closed subsets via `CompHausKappa κ`. -/
theorem isKappaCompactlyGenerated_iff_compHausKappa (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    (X : Type w) [TopologicalSpace X] : IsKappaCompactlyGenerated κ X ↔
      ∀ s : Set X, IsClosed s ↔ ∀ (K : CompHausKappa κ) (f : C(K, X)), IsClosed (f ⁻¹' s) := by
  refine ⟨fun hX s ↦ ⟨fun hs _ f ↦ hs.preimage f.continuous,
      fun h ↦ (hX s).mpr fun S f ↦ h ((stoneanKappaToCompHausKappa κ).obj S) f⟩,
    fun hX s ↦ ⟨fun hs _ f ↦ hs.preimage f.continuous, fun h ↦ (hX s).mpr fun K f ↦ ?_⟩⟩
  rw [← (Topology.IsQuotientMap.of_surjective_continuous
    (stoneanKappaPresentationPi_surjective κ K)
    (stoneanKappaPresentationPi κ K).hom.hom.continuous).isClosed_preimage]
  exact h (stoneanKappaPresentation κ K) (f.comp (stoneanKappaPresentationPi κ K).hom.hom)
/-- Continuity out of a `κ`-compactly generated space is detected by `StoneanKappa κ`. -/
theorem isKappaCompactlyGenerated_continuous_iff {κ : Cardinal.{u}} {X : Type w}
    [TopologicalSpace X] (hX : IsKappaCompactlyGenerated κ X) {Y : Type*} [TopologicalSpace Y]
    (g : X → Y) :
    Continuous g ↔ ∀ (S : StoneanKappa κ) (f : C(S, X)), Continuous (g ∘ f) :=
  ⟨fun hg _ f ↦ hg.comp f.continuous, fun h ↦ continuous_iff_isClosed.mpr fun t ht ↦
    (hX (g ⁻¹' t)).mpr fun S f ↦ ht.preimage (h S f)⟩
/-- Every discrete topological space is `κ`-compactly generated. -/
theorem isKappaCompactlyGenerated_of_discrete {κ : Cardinal.{u}} (X : Type w) [TopologicalSpace X]
    [DiscreteTopology X] : IsKappaCompactlyGenerated κ X :=
  fun s ↦ ⟨fun _ _ f ↦ (isClosed_discrete s).preimage f.continuous, fun _ ↦ isClosed_discrete s⟩
/-- Every `κ`-small compact Hausdorff space is `κ`-compactly generated. -/
theorem isKappaCompactlyGenerated_of_compHausKappa (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    (K : CompHausKappa κ) : IsKappaCompactlyGenerated κ K :=
  (isKappaCompactlyGenerated_iff_compHausKappa κ K).mpr fun _ ↦
    ⟨fun hs _ f ↦ hs.preimage f.continuous, fun h ↦ h K (ContinuousMap.id K)⟩
/-- Homeomorphisms preserve `IsKappaCompactlyGenerated`. -/
theorem isKappaCompactlyGenerated_of_homeo {κ : Cardinal.{u}} {X : Type w} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : IsKappaCompactlyGenerated κ X) :
    IsKappaCompactlyGenerated κ Y := fun s ↦ ⟨fun hs _ f ↦ hs.preimage f.continuous, fun h ↦ by
  simpa [Set.preimage_preimage] using ((hX (e ⁻¹' s)).mpr fun S f ↦
    h S ((⟨e, e.continuous⟩ : C(X, Y)).comp f)).preimage e.symm.continuous⟩
end CompactlyGenerated

/-- The full subcategory of `TopCat.{u}` spanned by `κ`-compactly generated spaces. -/
@[ext]
structure CompactlyGeneratedKappa (κ : Cardinal.{u}) : Type (u + 1) where
  /-- The underlying topological space. -/
  toTop : TopCat.{u}
  /-- Proof that the underlying space is `κ`-compactly generated. -/
  isKappaCompactlyGenerated : IsKappaCompactlyGenerated κ toTop
instance instCoeSortCompactlyGeneratedKappa {κ : Cardinal.{u}} :
    CoeSort (CompactlyGeneratedKappa κ) (Type u) := ⟨fun X ↦ X.toTop⟩
instance instCategoryCompactlyGeneratedKappa {κ : Cardinal.{u}} :
    Category.{u, u + 1} (CompactlyGeneratedKappa κ) :=
  inferInstanceAs (Category (InducedCategory TopCat.{u} CompactlyGeneratedKappa.toTop))
instance instConcreteCategoryCompactlyGeneratedKappa {κ : Cardinal.{u}} :
    ConcreteCategory.{u} (CompactlyGeneratedKappa κ) (C(·, ·)) :=
  inferInstanceAs (ConcreteCategory (InducedCategory TopCat.{u} CompactlyGeneratedKappa.toTop) _)
/-- The full inclusion `CompactlyGeneratedKappa κ ⥤ TopCat.{u}`. -/
@[expose] def compactlyGeneratedKappaToTop (κ : Cardinal.{u}) :
    CompactlyGeneratedKappa κ ⥤ TopCat.{u} := inducedFunctor CompactlyGeneratedKappa.toTop
@[simp] theorem compactlyGeneratedKappaToTop_obj (κ : Cardinal.{u})
    (X : CompactlyGeneratedKappa κ) : (compactlyGeneratedKappaToTop κ).obj X = X.toTop := rfl
@[simp] theorem compactlyGeneratedKappaToTop_map (κ : Cardinal.{u})
    {X Y : CompactlyGeneratedKappa κ} (f : X ⟶ Y) :
    ConcreteCategory.hom ((compactlyGeneratedKappaToTop κ).map f) = ConcreteCategory.hom f := rfl
/-- `compactlyGeneratedKappaToTop κ` is fully faithful. -/
def compactlyGeneratedKappaToTopFullyFaithful (κ : Cardinal.{u}) :
    (compactlyGeneratedKappaToTop κ).FullyFaithful :=
  fullyFaithfulInducedFunctor CompactlyGeneratedKappa.toTop
instance instFullCompactlyGeneratedKappaToTop (κ : Cardinal.{u}) :
    (compactlyGeneratedKappaToTop κ).Full := (compactlyGeneratedKappaToTopFullyFaithful κ).full
instance instFaithfulCompactlyGeneratedKappaToTop (κ : Cardinal.{u}) :
    (compactlyGeneratedKappaToTop κ).Faithful :=
  (compactlyGeneratedKappaToTopFullyFaithful κ).faithful

section TopPyknotic
/-- Continuous maps out of `StoneanKappa κ` into a space form a coherent sheaf. -/
theorem topCatToPyknotic_isSheaf (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    (X : TopCat.{u + 1}) : Presheaf.IsSheaf (coherentTopology (StoneanKappa κ))
      { obj := fun S ↦ C(S.unop, X), map := fun f ↦ TypeCat.ofHom (·.comp f.unop.hom.hom) } :=
  (pyknoticSet_isSheaf_iff_preservesFiniteProducts κ _).mpr <| show PreservesFiniteProducts
    (ContinuousMap.yonedaPresheaf (CompHausLike.compHausLikeToTop (StoneanKappaPred κ)) X)
    from inferInstance
/-- The restricted Yoneda functor `TopCat.{u + 1} ⥤ PyknoticSet κ` sending `X` to `S ↦ C(S, X)`. -/
@[expose] noncomputable def topCatToPyknotic (κ : Cardinal.{u}) [Fact κ.IsStrongLimit] :
    TopCat.{u + 1} ⥤ PyknoticSet κ where
  obj X := ⟨{ obj := fun S ↦ C(S.unop, X), map := fun f ↦ TypeCat.ofHom (·.comp f.unop.hom.hom) },
    topCatToPyknotic_isSheaf κ X⟩
  map f := ⟨{ app := fun _ ↦ TypeCat.ofHom (f.hom.comp ·), naturality := fun _ _ _ ↦ rfl }⟩
theorem topCatToPyknotic_obj_obj_obj (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    (X : TopCat.{u + 1}) (S : (StoneanKappa κ)ᵒᵖ) :
    ((topCatToPyknotic κ).obj X).obj.obj S = C(S.unop, X) := rfl
@[simp] theorem topCatToPyknotic_map_hom_app (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    {X Y : TopCat.{u + 1}} (f : X ⟶ Y) (S : (StoneanKappa κ)ᵒᵖ) (g : C(S.unop, X)) :
    ((topCatToPyknotic κ).map f).hom.app S g = f.hom.comp g := rfl
/-- Evaluation map from all `StoneanKappa κ`-sections of `F` into `F(*)`. -/
@[expose] noncomputable def pyknoticCoinducingMap (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    (F : PyknoticSet κ) :
    (Σ (i : (S : StoneanKappa κ) × F.obj.obj (op S)), i.1) →
      F.obj.obj (op (stoneanKappaPUnit κ)) := fun ⟨⟨S, x⟩, s⟩ ↦
  F.obj.map (ConcreteCategory.ofHom (⟨fun _ ↦ s, continuous_const⟩ :
    C(stoneanKappaPUnit κ, S))).op x
private lemma continuous_pyknoticCoinducing (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    (F : PyknoticSet κ) {S : StoneanKappa κ} (x : F.obj.obj (op S)) :
    @Continuous S (F.obj.obj (op (stoneanKappaPUnit κ))) _
      (TopologicalSpace.coinduced (pyknoticCoinducingMap κ F) inferInstance)
      (fun s ↦ pyknoticCoinducingMap κ F ⟨⟨S, x⟩, s⟩) :=
  let _ : TopologicalSpace (F.obj.obj (op (stoneanKappaPUnit κ))) :=
    TopologicalSpace.coinduced (pyknoticCoinducingMap κ F) inferInstance
  (continuous_sigma_iff.mp (continuous_coinduced_rng (f := pyknoticCoinducingMap κ F))) ⟨S, x⟩
/-- Left adjoint `PyknoticSet κ ⥤ TopCat.{u + 1}` coinducing the topology on `F(*)`. -/
@[expose] noncomputable def pyknoticToTop (κ : Cardinal.{u}) [Fact κ.IsStrongLimit] :
    PyknoticSet κ ⥤ TopCat.{u + 1} where
  obj F := @TopCat.of (F.obj.obj (op (stoneanKappaPUnit κ)))
    (TopologicalSpace.coinduced (pyknoticCoinducingMap κ F) inferInstance)
  map {F G} f :=
    let _ : TopologicalSpace (F.obj.obj (op (stoneanKappaPUnit κ))) :=
      TopologicalSpace.coinduced (pyknoticCoinducingMap κ F) inferInstance
    let _ : TopologicalSpace (G.obj.obj (op (stoneanKappaPUnit κ))) :=
      TopologicalSpace.coinduced (pyknoticCoinducingMap κ G) inferInstance
    TopCat.ofHom ⟨f.hom.app (op (stoneanKappaPUnit κ)), by
      rw [continuous_coinduced_dom, continuous_sigma_iff]; rintro ⟨S, x⟩
      convert continuous_pyknoticCoinducing κ G (f.hom.app (op S) x) using 1
      exact funext fun _ ↦ NatTrans.naturality_apply f.hom _ x⟩
@[simp] theorem pyknoticToTop_map_apply (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    {F G : PyknoticSet κ} (f : F ⟶ G) (x : (pyknoticToTop κ).obj F) :
    (pyknoticToTop κ).map f x = f.hom.app (op (stoneanKappaPUnit κ)) x := rfl
/-- The adjunction `pyknoticToTop κ ⊣ topCatToPyknotic κ`. -/
noncomputable def pyknoticTopAdjunction (κ : Cardinal.{u}) [Fact κ.IsStrongLimit] :
    pyknoticToTop κ ⊣ topCatToPyknotic κ :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun F ↦ ⟨{
            app := fun S ↦ TypeCat.ofHom fun x ↦
              ⟨fun s ↦ pyknoticCoinducingMap κ F ⟨⟨S.unop, x⟩, s⟩,
                continuous_pyknoticCoinducing κ F x⟩
            naturality := fun S T g ↦ by
              ext x; apply ContinuousMap.ext; intro t
              change pyknoticCoinducingMap κ F ⟨⟨T.unop, F.obj.map g x⟩, t⟩ =
                pyknoticCoinducingMap κ F ⟨⟨S.unop, x⟩, g.unop t⟩
              dsimp [pyknoticCoinducingMap]; rw [← comp_apply, ← Functor.map_comp]; rfl }⟩
          naturality := fun _ _ f ↦ by
            ext _ x; apply ContinuousMap.ext; intro _
            exact (NatTrans.naturality_apply f.hom _ x).symm }
      counit :=
        { app := fun X ↦
            let _ := TopologicalSpace.coinduced
              (pyknoticCoinducingMap κ ((topCatToPyknotic κ).obj X)) inferInstance
            TopCat.ofHom ⟨fun g ↦ ContinuousMap.toFun g (PUnit.unit : stoneanKappaPUnit κ), by
              rw [continuous_coinduced_dom, continuous_sigma_iff]; exact fun ⟨_, f⟩ ↦ f.continuous⟩
          naturality := fun _ _ _ ↦ by ext _; rfl }
      left_triangle := by
        ext F x; change F.obj.map (𝟙 (op (stoneanKappaPUnit κ))) x = x
        rw [CategoryTheory.Functor.map_id]; rfl
      right_triangle := by ext _ _ _; apply ContinuousMap.ext; intro _; rfl }
/-- Homeomorphism witnessing the counit isomorphism at any `κ`-compactly generated space. -/
noncomputable def pyknoticTopAdjunctionCounitHomeo (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    (X : TopCat.{u + 1}) (hX : IsKappaCompactlyGenerated κ X) :
    (pyknoticToTop κ).obj ((topCatToPyknotic κ).obj X) ≃ₜ X where
  toFun g := ContinuousMap.toFun g (PUnit.unit : stoneanKappaPUnit κ)
  invFun x := (ContinuousMap.const (stoneanKappaPUnit κ) x : C(stoneanKappaPUnit κ, X))
  left_inv _ := ContinuousMap.ext fun ⟨⟩ ↦ rfl
  right_inv _ := rfl
  continuous_toFun := ((pyknoticTopAdjunction κ).counit.app X).hom.continuous
  continuous_invFun := (isKappaCompactlyGenerated_continuous_iff hX _).mpr fun _ f ↦
    continuous_pyknoticCoinducing κ ((topCatToPyknotic κ).obj X) f
/-- The counit of `pyknoticToTop κ ⊣ topCatToPyknotic κ` is an iso on `κ`-compactly generated
spaces. -/
theorem pyknoticTopAdjunction_counit_isIso (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    (X : TopCat.{u + 1}) (hX : IsKappaCompactlyGenerated κ X) :
    IsIso ((pyknoticTopAdjunction κ).counit.app X) := by
  have h : (pyknoticTopAdjunction κ).counit.app X =
      (TopCat.isoOfHomeo (pyknoticTopAdjunctionCounitHomeo κ X hX)).hom := by ext _; rfl
  rw [h]; infer_instance
/-- The restricted Yoneda functor `TopCat.{u} ⥤ PyknoticSet κ` (`X ↦ (S ↦ C(S, ULift X))`). -/
@[expose] noncomputable def topCatSmallToPyknotic (κ : Cardinal.{u}) [Fact κ.IsStrongLimit] :
    TopCat.{u} ⥤ PyknoticSet κ := TopCat.uliftFunctor.{u + 1, u} ⋙ topCatToPyknotic κ
@[simp] theorem topCatSmallToPyknotic_obj (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    (X : TopCat.{u}) : (topCatSmallToPyknotic κ).obj X =
      (topCatToPyknotic κ).obj (TopCat.uliftFunctor.{u + 1, u}.obj X) := rfl
/-- The restricted Yoneda embedding `CompactlyGeneratedKappa κ ⥤ PyknoticSet κ`. -/
@[expose] noncomputable def compactlyGeneratedKappaToPyknotic (κ : Cardinal.{u})
    [Fact κ.IsStrongLimit] : CompactlyGeneratedKappa κ ⥤ PyknoticSet κ :=
  compactlyGeneratedKappaToTop κ ⋙ topCatSmallToPyknotic κ
@[simp] theorem compactlyGeneratedKappaToPyknotic_obj (κ : Cardinal.{u}) [Fact κ.IsStrongLimit]
    (X : CompactlyGeneratedKappa κ) :
    (compactlyGeneratedKappaToPyknotic κ).obj X = (topCatSmallToPyknotic κ).obj X.toTop := rfl

/-- `compactlyGeneratedKappaToPyknotic κ` is fully faithful. -/
noncomputable def compactlyGeneratedKappaToPyknoticFullyFaithful (κ : Cardinal.{u})
    [Fact κ.IsStrongLimit] : (compactlyGeneratedKappaToPyknotic κ).FullyFaithful := by
  let adj := pyknoticTopAdjunction κ; let U := TopCat.uliftFunctor.{u + 1, u}
  have hCG (X : CompactlyGeneratedKappa κ) : IsKappaCompactlyGenerated κ (U.obj X.toTop) :=
    isKappaCompactlyGenerated_of_homeo (TopCat.uliftFunctorObjHomeo X.toTop)
      X.isKappaCompactlyGenerated
  have hIso (X : CompactlyGeneratedKappa κ) : IsIso (adj.counit.app (U.obj X.toTop)) :=
    pyknoticTopAdjunction_counit_isIso κ _ (hCG X)
  let invC (X : CompactlyGeneratedKappa κ) := @inv _ _ _ _ (adj.counit.app (U.obj X.toTop)) (hIso X)
  let pre {X Y : CompactlyGeneratedKappa κ} (α : (compactlyGeneratedKappaToPyknotic κ).obj X ⟶
      (compactlyGeneratedKappaToPyknotic κ).obj Y) : X ⟶ Y :=
    (compactlyGeneratedKappaToTopFullyFaithful κ).preimage
      (TopCat.uliftFunctorFullyFaithful.{u + 1, u}.preimage
        (invC X ≫ (pyknoticToTop κ).map α ≫ adj.counit.app (U.obj Y.toTop)))
  refine Functor.FullyFaithful.mk pre (fun {X Y} α ↦ ?_) fun {X Y} f ↦ ?_
  · ext S f; apply ContinuousMap.ext; intro s
    have hmap : (compactlyGeneratedKappaToPyknotic κ).map (pre α) = (topCatToPyknotic κ).map
        (invC X ≫ (pyknoticToTop κ).map α ≫ adj.counit.app (U.obj Y.toTop)) := by
      dsimp only [compactlyGeneratedKappaToPyknotic, topCatSmallToPyknotic, pre, Functor.comp_map]
      rw [Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage]; rfl
    rw [hmap]; have : IsIso (adj.counit.app (U.obj X.toTop)) := hIso X
    have hinv : invC X = (TopCat.isoOfHomeo (pyknoticTopAdjunctionCounitHomeo κ _ (hCG X))).inv :=
      IsIso.inv_eq_of_hom_inv_id (by
        ext g; exact (pyknoticTopAdjunctionCounitHomeo κ _ (hCG X)).left_inv g)
    change (adj.counit.app (U.obj Y.toTop))
      (((pyknoticToTop κ).map α) (invC X (ContinuousMap.toFun f s))) =
      ContinuousMap.toFun (α.hom.app S f) s
    rw [hinv]; exact congrFun (congrArg ContinuousMap.toFun (NatTrans.naturality_apply α.hom
      (ConcreteCategory.ofHom (⟨fun _ ↦ s, continuous_const⟩ :
        C(stoneanKappaPUnit κ, S.unop))).op f)) (PUnit.unit : stoneanKappaPUnit κ)
  · apply (compactlyGeneratedKappaToTopFullyFaithful κ).map_injective
    apply TopCat.uliftFunctorFullyFaithful.{u + 1, u}.map_injective
    dsimp only [pre]; rw [Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage]
    let g : X.toTop ⟶ Y.toTop := (compactlyGeneratedKappaToTop κ).map f
    have : IsIso (adj.counit.app (U.obj X.toTop)) := hIso X
    change invC X ≫ (topCatToPyknotic κ ⋙ pyknoticToTop κ).map (U.map g) ≫
      adj.counit.app (U.obj Y.toTop) = U.map g
    rw [adj.counit.naturality]; exact IsIso.inv_hom_id_assoc _ _
end TopPyknotic

section Comparison
variable (κ μ : Cardinal.{u}) [Fact κ.IsStrongLimit] [Fact μ.IsStrongLimit]

/-- The cutoff-change embedding of `κ`-compactly generated topological spaces into `μ`-pyknotic
sets is fully faithful for all strong limit cardinals `κ ≤ μ`. -/
noncomputable def compactlyGeneratedUniverseChangeFullyFaithful (hκμ : κ ≤ μ) :
    (compactlyGeneratedKappaToPyknotic κ ⋙ pyknoticLeftKan κ μ hκμ).FullyFaithful :=
  (compactlyGeneratedKappaToPyknoticFullyFaithful κ).comp (pyknoticLeftKanFullyFaithful κ μ hκμ)

/-- Canonical comparison morphism `pyknoticLeftKan κ μ (y_κ X) ⟶ y_μ X` for `X : TopCat.{u}`. -/
noncomputable def pyknoticLeftKanYonedaComparison (hκμ : κ ≤ μ) (X : TopCat.{u}) :
    (pyknoticLeftKan κ μ hκμ).obj ((topCatSmallToPyknotic κ).obj X) ⟶
      (topCatSmallToPyknotic μ).obj X :=
  ((pyknoticLeftKanAdjunction κ μ hκμ).homEquiv _ _).symm
    ⟨{ app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ rfl }⟩

/-- For any Hausdorff space `X : TopCat.{u}` with `#X < κ`,
`pyknoticLeftKanYonedaComparison κ μ hκμ X` is an isomorphism. -/
theorem pyknoticLeftKan_yoneda_iso_of_t2_card_lt (hκμ : κ ≤ μ) (X : TopCat.{u}) [T2Space X]
    (hX : #X < κ) : IsIso (pyknoticLeftKanYonedaComparison κ μ hκμ X) := by
  let L := (stoneanKappaInclusion hκμ).op
  let yκ := (topCatSmallToPyknotic κ).obj X; let yμ := (topCatSmallToPyknotic μ).obj X
  let comp := pyknoticLeftKanYonedaComparison κ μ hκμ X
  let compHom : L.lan.obj yκ.obj ⟶ yμ.obj := comp.hom
  suffices hIso : IsIso compHom from
    have : IsIso ((sheafToPresheaf _ _).map comp) := hIso
    isIso_of_fully_faithful (sheafToPresheaf _ _) comp
  rw [NatTrans.isIso_iff_isIso_app]; intro T; rw [isIso_iff_bijective]
  let DT := CostructuredArrow.proj L T ⋙ yκ.obj; let eT := lanObjIsoColimit hκμ yκ.obj T
  have hunitComp : L.lanUnit.app yκ.obj ≫ Functor.whiskerLeft L compHom =
      { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ rfl } := by
    have h1 := ((pyknoticLeftKanAdjunction κ μ hκμ).homEquiv yκ yμ).apply_symm_apply
      ⟨{ app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ rfl }⟩
    rw [Adjunction.homEquiv_unit] at h1
    have h2 : ((pyknoticLeftKanAdjunction κ μ hκμ).unit.app yκ).hom ≫
        Functor.whiskerLeft L compHom = _ := congrArg (·.hom) h1
    rwa [pyknoticLeftKanAdjunction_unit_hom] at h2
  have hcomp_eval (j : CostructuredArrow L T) (g : C(j.left.unop, ULift.{u + 1} X)) :
      compHom.app T (eT.inv (colimit.ι DT j g)) = g.comp j.hom.unop.hom.hom := by
    have hcomm : colimit.ι DT j ≫ eT.inv ≫ compHom.app T =
        (yμ.obj.map j.hom : DT.obj j ⟶ yμ.obj.obj T) := by
      dsimp only [eT, DT]
      rw [← Category.assoc, ι_lanObjIsoColimit_inv hκμ yκ.obj T j, Category.assoc]
      have h2 : (L.lan.obj yκ.obj).map j.hom ≫ compHom.app T =
          compHom.app (L.obj j.left) ≫ yμ.obj.map j.hom := compHom.naturality j.hom
      have h3 : (L.lanUnit.app yκ.obj).app j.left ≫ compHom.app (L.obj j.left) =
          𝟙 (yκ.obj.obj j.left) :=
        congrArg (fun τ : yκ.obj ⟶ L ⋙ yμ.obj ↦ τ.app j.left) hunitComp
      rw [h2, ← Category.assoc, h3]
      ext x
      rfl
    exact ConcreteCategory.congr_hom hcomm g
  have hbij : Function.Bijective (fun z : colimit DT ↦ compHom.app T (eT.inv z)) :=
    ⟨fun z₁ z₂ hz ↦ by
      obtain ⟨j₁, g₁, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit DT) z₁
      obtain ⟨j₂, g₂, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit DT) z₂
      have : IsFiltered (CostructuredArrow L T) :=
        instIsFilteredCostructuredArrowOpStoneanKappaInclusion κ μ hκμ T.unop
      let k := IsFiltered.max j₁ j₂
      let φ₁ := IsFiltered.leftToMax j₁ j₂; let φ₂ := IsFiltered.rightToMax j₁ j₂
      change compHom.app T (eT.inv (colimit.ι DT j₁ g₁)) =
        compHom.app T (eT.inv (colimit.ι DT j₂ g₂)) at hz
      change colimit.ι DT j₁ g₁ = colimit.ι DT j₂ g₂
      rw [← ConcreteCategory.congr_hom (colimit.w DT φ₁) g₁,
        ← ConcreteCategory.congr_hom (colimit.w DT φ₂) g₂] at hz ⊢
      let S := k.left.unop
      let g₁' : C(S, ULift.{u + 1} X) := g₁.comp φ₁.left.unop.hom.hom
      let g₂' : C(S, ULift.{u + 1} X) := g₂.comp φ₂.left.unop.hom.hom
      change compHom.app T (eT.inv (colimit.ι DT k g₁')) =
        compHom.app T (eT.inv (colimit.ι DT k g₂')) at hz
      rw [hcomp_eval, hcomp_eval] at hz
      have : CompactSpace { s : S | g₁' s = g₂' s } := isCompact_iff_compactSpace.mp
        (isClosed_eq g₁'.continuous g₂'.continuous).isCompact
      let E : CompHausKappa κ := ⟨TopCat.of { s : S | g₁' s = g₂' s },
        lt_of_le_of_lt (Cardinal.mk_subtype_le _) S.prop.2⟩
      let π := stoneanKappaPresentationPi κ E
      have hfE : ∀ t : T.unop, g₁' (k.hom.unop t) = g₂' (k.hom.unop t) := fun t ↦ congr($hz t)
      obtain ⟨h, hfac⟩ := stoneanKappaLift κ μ hκμ T.unop E
        ⟨fun t ↦ ⟨k.hom.unop t, hfE t⟩, k.hom.unop.hom.hom.continuous.subtype_mk hfE⟩
      let ψ : k ⟶ CostructuredArrow.mk h.op := CostructuredArrow.homMk
        (ConcreteCategory.ofHom ⟨fun s ↦ (π s).1,
          continuous_subtype_val.comp π.hom.hom.continuous⟩ :
          stoneanKappaPresentation κ E ⟶ S).op
        (Quiver.Hom.unop_inj (by ext t; exact congrArg Subtype.val (hfac t)))
      change colimit.ι DT k g₁' = colimit.ι DT k g₂'
      rw [← ConcreteCategory.congr_hom (colimit.w DT ψ) g₁',
        ← ConcreteCategory.congr_hom (colimit.w DT ψ) g₂']
      exact congrArg (colimit.ι DT _) (ContinuousMap.ext fun s' ↦ (π s').2),
     fun (h : C(T.unop, ULift.{u + 1} X)) ↦ by
      have : CompactSpace (ULift.down '' Set.range h : Set X) := isCompact_iff_compactSpace.mp
        ((isCompact_range h.continuous).image continuous_uliftDown)
      let K : CompHausKappa κ := ⟨TopCat.of (ULift.down '' Set.range h : Set X),
        lt_of_le_of_lt (Cardinal.mk_subtype_le _) hX⟩
      let π := stoneanKappaPresentationPi κ K
      obtain ⟨f, ffac⟩ := stoneanKappaLift κ μ hκμ T.unop K
        ⟨fun t ↦ ⟨(h t).down, ⟨h t, ⟨t, rfl⟩, rfl⟩⟩,
          (continuous_uliftDown.comp h.continuous).subtype_mk _⟩
      let g : C(stoneanKappaPresentation κ K, ULift.{u + 1} X) :=
        ⟨fun s ↦ ULift.up (π s).1,
          continuous_uliftUp.comp (continuous_subtype_val.comp π.hom.hom.continuous)⟩
      refine ⟨colimit.ι DT (CostructuredArrow.mk f.op) g, ?_⟩
      exact (hcomp_eval (CostructuredArrow.mk f.op) g).trans
        (ContinuousMap.ext fun t ↦ ULift.ext (congrArg (fun z : K ↦ z.1) (ffac t)))⟩
  exact ⟨fun a b hab ↦ eT.toEquiv.injective (hbij.1 (by
    change compHom.app T (eT.inv (eT.hom a)) = compHom.app T (eT.inv (eT.hom b)); simpa using hab)),
    fun y ↦ let ⟨z, hz⟩ := hbij.2 y; ⟨eT.inv z, hz⟩⟩
end Comparison

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness: the cutoff-change adjoint triple exists for `ℵ₀ ≤ ℶ_ ω`. -/
noncomputable def pyknoticRestrictionLeftRightKanAdjunctionAleph0BethOmega :
    let _ : Fact (Cardinal.aleph0.{u}.IsStrongLimit) := ⟨Cardinal.isStrongLimit_aleph0⟩
    let _ : Fact ((ℶ_ (Ordinal.omega0.{u})).IsStrongLimit) := ⟨isStrongLimit_beth_omega⟩
    (pyknoticLeftKan ℵ₀ (ℶ_ (Ordinal.omega0.{u})) aleph0_le_beth_omega ⊣
      pyknoticRestriction ℵ₀ (ℶ_ (Ordinal.omega0.{u})) aleph0_le_beth_omega) ×
    (pyknoticRestriction ℵ₀ (ℶ_ (Ordinal.omega0.{u})) aleph0_le_beth_omega ⊣
      pyknoticRightKan ℵ₀ (ℶ_ (Ordinal.omega0.{u})) aleph0_le_beth_omega) :=
  let _ : Fact (Cardinal.aleph0.{u}.IsStrongLimit) := ⟨Cardinal.isStrongLimit_aleph0⟩
  let _ : Fact ((ℶ_ (Ordinal.omega0.{u})).IsStrongLimit) := ⟨isStrongLimit_beth_omega⟩
  pyknoticRestrictionLeftRightKanAdjunction ℵ₀ (ℶ_ (Ordinal.omega0.{u})) aleph0_le_beth_omega
/-- Non-vacuity witness: `Fin 2` is `ℵ₀`-compactly generated with comparison iso at `ℵ₀ ≤ ℶ_ ω`. -/
theorem pyknoticLeftKan_yoneda_iso_fin2_aleph0_bethOmega :
    let _ : Fact (Cardinal.aleph0.{u}.IsStrongLimit) := ⟨Cardinal.isStrongLimit_aleph0⟩
    let _ : Fact ((ℶ_ (Ordinal.omega0.{u})).IsStrongLimit) := ⟨isStrongLimit_beth_omega⟩
    IsKappaCompactlyGenerated (ℵ₀ : Cardinal.{u}) (ULift.{u} (Fin 2)) ∧
      IsIso (pyknoticLeftKanYonedaComparison ℵ₀ (ℶ_ (Ordinal.omega0.{u}))
        aleph0_le_beth_omega (TopCat.of (ULift.{u} (Fin 2)))) :=
  let _ : Fact (Cardinal.aleph0.{u}.IsStrongLimit) := ⟨Cardinal.isStrongLimit_aleph0⟩
  let _ : Fact ((ℶ_ (Ordinal.omega0.{u})).IsStrongLimit) := ⟨isStrongLimit_beth_omega⟩
  ⟨isKappaCompactlyGenerated_of_discrete _,
    pyknoticLeftKan_yoneda_iso_of_t2_card_lt ℵ₀ (ℶ_ (Ordinal.omega0.{u})) aleph0_le_beth_omega
      (TopCat.of (ULift.{u} (Fin 2))) (Cardinal.lt_aleph0_of_finite _)⟩
/-- Non-vacuity witness: Cantor space `ℕ → Bool` separates `CompHausKappa ℵ₀` from
`CompHausKappa (ℶ_ ω)`. -/
theorem pyknoticCantor_mem_bethOmega_not_aleph0 :
    CompHausKappaPred (ℶ_ (Ordinal.omega0.{u})) (TopCat.of (ULift.{u} (ℕ → Bool))) ∧
      ¬ CompHausKappaPred (ℵ₀ : Cardinal.{u}) (TopCat.of (ULift.{u} (ℕ → Bool))) := by
  have hcard : #(ULift.{u} (ℕ → Bool)) = (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) := by
    simp [Cardinal.mk_pi, Cardinal.prod_const]
  refine ⟨?_, ?_⟩
  · rw [compHausKappaPred_def]
    change #(ULift.{u} (ℕ → Bool)) < ℶ_ (Ordinal.omega0.{u})
    rw [hcard]
    exact isStrongLimit_beth_omega.isStrongPrelimit aleph0_lt_beth_omega
  · rw [compHausKappaPred_def]
    change ¬ #(ULift.{u} (ℕ → Bool)) < (ℵ₀ : Cardinal.{u})
    rw [hcard, not_lt]
    exact (Cardinal.cantor (ℵ₀ : Cardinal.{u})).le

end PaperLib.Condensed.QcqsSequentialPyknotic
