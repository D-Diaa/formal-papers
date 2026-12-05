/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.Condensed.Equivalence
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.Condensed.Explicit
import Mathlib.Order.Filter.Ultrafilter.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Category.CompHausLike.Limits

/-!
# Pyknotic Cutoff-Cardinal Site Change and Left Kan Extension Comparison

Strong-limit cutoff-cardinal formalism of Barwick--Haine and Clausen--Scholze for extremally
disconnected (`Stonean`) and profinite sites: site-change inclusions `ExtrDisc_κ ↪ ExtrDisc_{κ'}`
(`κ ≤ κ'`), exactness and full faithfulness of left Kan extension on `κ`-condensed sets,
internal-Hom compatibility, and stabilization across cutoffs. All results use standard Lean axioms.

## Main definitions

* `PaperLib.Condensed.NuclearPyknoticSixFunc.CutoffCardinal`,
  `PaperLib.Condensed.NuclearPyknoticSixFunc.cutoffAleph0`,
  `PaperLib.Condensed.NuclearPyknoticSixFunc.cutoffBethOmega`,
  `PaperLib.Condensed.NuclearPyknoticSixFunc.cutoffAbove`: strong-limit cutoff cardinals.
* `PaperLib.Condensed.NuclearPyknoticSixFunc.ExtrDiscKappa`,
  `PaperLib.Condensed.NuclearPyknoticSixFunc.ProfiniteKappa`,
  `PaperLib.Condensed.NuclearPyknoticSixFunc.extrDiscCutoffIncl`,
  `PaperLib.Condensed.NuclearPyknoticSixFunc.profiniteCutoffIncl`: `κ`-small sites and
  site-change inclusions.
* `PaperLib.Condensed.NuclearPyknoticSixFunc.KappaCondensed`,
  `PaperLib.Condensed.NuclearPyknoticSixFunc.cutoffRestrict`,
  `PaperLib.Condensed.NuclearPyknoticSixFunc.cutoffLeftKan`,
  `PaperLib.Condensed.NuclearPyknoticSixFunc.kappaInternalHom`: `κ`-condensed objects, restriction,
  left Kan extension, and Gleason-cover internal Hom.

## Main results

* `PaperLib.Condensed.NuclearPyknoticSixFunc.profiniteKappaGleasonCover_card_lt`,
  `PaperLib.Condensed.NuclearPyknoticSixFunc.extrDiscCutoffIncl_representablyFlat`: Gleason-cover
  stability and representable flatness of cutoff site-change inclusions.
* `PaperLib.Condensed.NuclearPyknoticSixFunc.kappaCondensed_leftKanExtension_fullyFaithful`: full
  faithfulness and finite-limit exactness of left Kan extension on `κ`-condensed sets.
* `PaperLib.Condensed.NuclearPyknoticSixFunc.cutoffRestrictKappaInternalHomIso`,
  `PaperLib.Condensed.NuclearPyknoticSixFunc.cutoffLeftKanKappaInternalHomEvalEquiv`,
  `PaperLib.Condensed.NuclearPyknoticSixFunc.filteredCutoffColimit_pyknoticStabilization`:
  internal-Hom compatibility and stabilization across chains of strong-limit cutoffs.

## References

* [P. Scholze, *Lectures on Condensed Mathematics*][scholze2019condensed] (2019), Lecture 1.
* C. Barwick and P. Haine, *Pyknotic objects, I. Basic notions* (2019), arXiv:1904.09966.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 6,
  ISBN 048680903X, Zbl 1348.18001.
-/

public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Cardinal Ordinal

namespace PaperLib.Condensed.NuclearPyknoticSixFunc

/-! ### Section 1: Strong-limit cutoff cardinals -/

/-- A strong-limit cutoff cardinal `κ` satisfying `κ.IsStrongLimit` and `ℵ₀ ≤ κ`. -/
structure CutoffCardinal : Type (u + 1) where
  /-- The underlying cardinal. -/
  κ : Cardinal.{u}
  /-- Strong-limit closure: `κ ≠ 0` and `∀ μ < κ, 2 ^ μ < κ`. -/
  isStrongLimit : κ.IsStrongLimit
  /-- Every cutoff cardinal is at least `ℵ₀`. -/
  aleph0_le : ℵ₀ ≤ κ

@[ext] theorem CutoffCardinal.ext {c₁ c₂ : CutoffCardinal.{u}} (h : c₁.κ = c₂.κ) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [CutoffCardinal.mk.injEq]; exact h

/-- A cutoff cardinal is strictly positive. -/
theorem CutoffCardinal.pos (c : CutoffCardinal.{u}) : 0 < c.κ :=
  pos_iff_ne_zero.mpr c.isStrongLimit.ne_zero

/-- A cutoff cardinal is closed under taking `2 ^ ·`. -/
theorem CutoffCardinal.two_power_lt {c : CutoffCardinal.{u}} {μ : Cardinal.{u}}
    (hμ : μ < c.κ) : (2 : Cardinal.{u}) ^ μ < c.κ := c.isStrongLimit.2 hμ

/-- Every natural number lies strictly below a cutoff cardinal. -/
theorem CutoffCardinal.nat_lt (c : CutoffCardinal.{u}) (n : ℕ) : (n : Cardinal.{u}) < c.κ :=
  lt_of_lt_of_le (Cardinal.natCast_lt_aleph0 (n := n)) c.aleph0_le

/-- A cutoff cardinal is closed under binary cardinal addition. -/
theorem CutoffCardinal.add_lt {c : CutoffCardinal.{u}} {μ ν : Cardinal.{u}}
    (hμ : μ < c.κ) (hν : ν < c.κ) : μ + ν < c.κ := Cardinal.add_lt_of_lt c.aleph0_le hμ hν

/-- A cutoff cardinal is closed under binary cardinal multiplication. -/
theorem CutoffCardinal.mul_lt {c : CutoffCardinal.{u}} {μ ν : Cardinal.{u}}
    (hμ : μ < c.κ) (hν : ν < c.κ) : μ * ν < c.κ := Cardinal.mul_lt_of_lt c.aleph0_le hμ hν

/-- A cutoff cardinal is closed under finite disjoint sums of types. -/
theorem CutoffCardinal.mk_sigma_lt_of_finite {c : CutoffCardinal.{u}} {ι : Type} [Finite ι]
    {α : ι → Type u} (hα : ∀ i, #(α i) < c.κ) : #(Σ i : ι, α i) < c.κ := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    rw [Cardinal.mk_congr (Equiv.sigmaCongrLeft' e.symm)]; exact ih (fun j ↦ hα (e j))
  | h_empty => simpa using c.pos
  | @h_option β _ ih =>
    have he : (Σ i : Option β, α i) ≃ α none ⊕ Σ j : β, α (some j) :=
      { toFun := fun | ⟨none, x⟩ => Sum.inl x | ⟨some j, x⟩ => Sum.inr ⟨j, x⟩
        invFun := fun | Sum.inl x => ⟨none, x⟩ | Sum.inr ⟨j, x⟩ => ⟨some j, x⟩
        left_inv := fun ⟨i, _⟩ ↦ by cases i <;> rfl
        right_inv := fun s ↦ by cases s <;> rfl }
    rw [Cardinal.mk_congr he, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact c.add_lt (hα none) (ih (fun j ↦ hα (some j)))

/-- Strong-limit stability of ultrafilter spaces: if `#α < c.κ`, then `#(Ultrafilter α) < c.κ`. -/
theorem CutoffCardinal.mk_ultrafilter_lt {c : CutoffCardinal.{u}} {α : Type u}
    (hα : #α < c.κ) : #(Ultrafilter α) < c.κ := by
  by_cases hfin : Finite α
  · rw [Cardinal.mk_ultrafilter_of_finite]; exact hα
  · have : Infinite α := not_finite_iff_infinite.mp hfin
    rw [Cardinal.mk_ultrafilter_of_infinite]; exact c.two_power_lt (c.two_power_lt hα)

/-- The countable strong-limit cutoff `ℵ₀`. -/
noncomputable def cutoffAleph0 : CutoffCardinal.{u} :=
  ⟨ℵ₀, by rw [← Cardinal.beth_zero]; exact Cardinal.isStrongLimit_beth.mpr Order.isSuccPrelimit_bot,
    le_rfl⟩

/-- The first uncountable strong-limit cutoff `ℶ_ ω`. -/
noncomputable def cutoffBethOmega : CutoffCardinal.{u} :=
  ⟨ℶ_ (ω : Ordinal.{u}),
    Cardinal.isStrongLimit_beth.mpr Ordinal.isSuccLimit_omega0.isSuccPrelimit,
    Cardinal.aleph0_le_beth _⟩

/-- `ℵ₀` is strictly smaller than `ℶ_ ω`. -/
theorem cutoffAleph0_lt_cutoffBethOmega : cutoffAleph0.{u}.κ < cutoffBethOmega.{u}.κ := by
  change ℵ₀ < ℶ_ (ω : Ordinal.{u})
  rw [← Cardinal.beth_zero]; exact Cardinal.beth_lt_beth.mpr Ordinal.omega0_pos

/-- For every cardinal `μ`, `ℶ_ (μ.ord + ω)` is an uncountable strong-limit cutoff above `μ`. -/
noncomputable def cutoffAbove (μ : Cardinal.{u}) : CutoffCardinal.{u} :=
  ⟨ℶ_ (μ.ord + (ω : Ordinal.{u})), Cardinal.isStrongLimit_beth.mpr
    (Ordinal.isSuccLimit_add μ.ord Ordinal.isSuccLimit_omega0).isSuccPrelimit,
    Cardinal.aleph0_le_beth _⟩

/-- Every cardinal lies strictly below `cutoffAbove μ`. -/
theorem lt_cutoffAbove (μ : Cardinal.{u}) : μ < (cutoffAbove μ).κ :=
  lt_of_le_of_lt (Cardinal.le_beth_ord μ)
    (Cardinal.beth_lt_beth.mpr (lt_add_of_pos_right μ.ord Ordinal.omega0_pos))

/-- Every `cutoffAbove μ` is uncountable. -/
theorem cutoffAbove_uncountable (μ : Cardinal.{u}) : ℵ₀ < (cutoffAbove μ).κ := by
  change ℵ₀ < ℶ_ (μ.ord + (ω : Ordinal.{u}))
  rw [← Cardinal.beth_zero]
  exact Cardinal.beth_lt_beth.mpr (lt_of_lt_of_le Ordinal.omega0_pos (le_add_left le_rfl))

/-! ### Section 2: `κ`-small Stonean and Profinite sites -/

/-- The object property on `Stonean.{u}` of having underlying cardinality `< κ`. -/
abbrev extrDiscKappaProp (κ : Cardinal.{u}) : ObjectProperty Stonean.{u} := fun S ↦ #S < κ

/-- The object property on `Profinite.{u}` of having underlying cardinality `< κ`. -/
abbrev profiniteKappaProp (κ : Cardinal.{u}) : ObjectProperty Profinite.{u} := fun S ↦ #S < κ

/-- The site of `κ`-small extremally disconnected compact Hausdorff spaces. -/
abbrev ExtrDiscKappa (κ : Cardinal.{u}) : Type (u + 1) := (extrDiscKappaProp κ).FullSubcategory

/-- The site of `κ`-small profinite spaces. -/
abbrev ProfiniteKappa (κ : Cardinal.{u}) : Type (u + 1) := (profiniteKappaProp κ).FullSubcategory

/-- Forgetful inclusion `ExtrDiscKappa κ ⥤ Stonean`. -/
abbrev extrDiscKappaForget (κ : Cardinal.{u}) : ExtrDiscKappa.{u} κ ⥤ Stonean.{u} :=
  (extrDiscKappaProp κ).ι

/-- Forgetful inclusion `ProfiniteKappa κ ⥤ Profinite`. -/
abbrev profiniteKappaForget (κ : Cardinal.{u}) : ProfiniteKappa.{u} κ ⥤ Profinite.{u} :=
  (profiniteKappaProp κ).ι

private def extrDiscHom {κ : Cardinal.{u}} {S T : ExtrDiscKappa.{u} κ}
    (f : S.obj → T.obj) (hf : Continuous f) : S ⟶ T :=
  ObjectProperty.homMk (InducedCategory.homMk (TopCat.ofHom ⟨f, hf⟩))

private def extrDiscHomOfProfinite {κ : Cardinal.{u}} {S T : ExtrDiscKappa.{u} κ}
    (f : Stonean.toProfinite.obj S.obj ⟶ Stonean.toProfinite.obj T.obj) : S ⟶ T :=
  ObjectProperty.homMk (InducedCategory.homMk f.hom)

private theorem presheaf_map_comp_apply {C : Type*} [Category* C]
    (F : Cᵒᵖ ⥤ Type (u + 1)) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj (op Z)) :
    F.map f.op (F.map g.op x) = F.map (f ≫ g).op x := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]

/-- Inclusion of `κ`-small extremally disconnected spaces into `κ`-small profinite spaces. -/
def extrDiscKappaToProfiniteKappa (κ : Cardinal.{u}) :
    ExtrDiscKappa.{u} κ ⥤ ProfiniteKappa.{u} κ where
  obj S := ⟨Stonean.toProfinite.obj S.obj, S.property⟩
  map f := ObjectProperty.homMk (Stonean.toProfinite.map f.hom)

/-- Site-change inclusion `ExtrDiscKappa κ ⥤ ExtrDiscKappa κ'` for `κ ≤ κ'`. -/
abbrev extrDiscCutoffIncl {κ κ' : Cardinal.{u}} (h : κ ≤ κ') :
    ExtrDiscKappa.{u} κ ⥤ ExtrDiscKappa.{u} κ' :=
  ObjectProperty.ιOfLE (fun _ hS ↦ lt_of_lt_of_le hS h)

/-- Site-change inclusion `ProfiniteKappa κ ⥤ ProfiniteKappa κ'` for `κ ≤ κ'`. -/
abbrev profiniteCutoffIncl {κ κ' : Cardinal.{u}} (h : κ ≤ κ') :
    ProfiniteKappa.{u} κ ⥤ ProfiniteKappa.{u} κ' :=
  ObjectProperty.ιOfLE (fun _ hS ↦ lt_of_lt_of_le hS h)

/-- `extrDiscCutoffIncl h` is fully faithful. -/
def extrDiscCutoffInclFullyFaithful {κ κ' : Cardinal.{u}} (h : κ ≤ κ') :
    (extrDiscCutoffIncl h).FullyFaithful := ObjectProperty.fullyFaithfulιOfLE _

/-- Compatibility of `extrDiscCutoffIncl` with the forgetful functor to `Stonean`. -/
def extrDiscCutoffInclCompForgetIso {κ κ' : Cardinal.{u}} (h : κ ≤ κ') :
    extrDiscCutoffIncl h ⋙ extrDiscKappaForget κ' ≅ extrDiscKappaForget κ :=
  NatIso.ofComponents (fun S ↦ Iso.refl S.obj) (fun _ ↦ by simp)

/-- `extrDiscKappaProp κ` is closed under isomorphisms in `Stonean`. -/
theorem extrDiscKappaProp_isClosedUnderIsomorphisms (κ : Cardinal.{u}) :
    (extrDiscKappaProp κ).IsClosedUnderIsomorphisms :=
  ⟨fun e hX ↦ by
    change #_ < κ; rw [← Cardinal.mk_congr (CompHausLike.homeoOfIso e).toEquiv]; exact hX⟩

/-- The empty Stonean space belongs to `ExtrDiscKappa c.κ`. -/
@[expose] def extrDiscKappaEmpty (c : CutoffCardinal.{u}) : ExtrDiscKappa.{u} c.κ :=
  ⟨Stonean.of PEmpty.{u + 1}, by change #(PEmpty.{u + 1}) < c.κ; simp [c.pos]⟩

/-- The one-point Stonean space belongs to `ExtrDiscKappa c.κ`. -/
def extrDiscKappaUnit (c : CutoffCardinal.{u}) : ExtrDiscKappa.{u} c.κ :=
  ⟨Stonean.of PUnit.{u + 1}, by change #(PUnit.{u + 1}) < c.κ; simpa using c.nat_lt 1⟩

/-- Every finite discrete space belongs to `ExtrDiscKappa c.κ`. -/
def extrDiscKappaFinite (c : CutoffCardinal.{u}) (X : Type u) [Finite X] [TopologicalSpace X]
    [DiscreteTopology X] : ExtrDiscKappa.{u} c.κ :=
  ⟨Stonean.mkFinite X, by
    change #X < c.κ; have := Fintype.ofFinite X; rw [Cardinal.mk_fintype]; exact c.nat_lt _⟩

/-- Binary coproduct of two objects in `ExtrDiscKappa c.κ`, built explicitly as a disjoint union. -/
def extrDiscKappaBinCoprod (c : CutoffCardinal.{u}) (S T : ExtrDiscKappa.{u} c.κ) :
    ExtrDiscKappa.{u} c.κ :=
  ⟨CompHausLike.finiteCoproduct.{0, u} (fun b : Bool ↦ cond b S.obj T.obj),
    c.mk_sigma_lt_of_finite (α := fun b : Bool ↦ (cond b S.obj T.obj : Stonean.{u}))
      (fun b ↦ by cases b <;> [exact T.property; exact S.property])⟩

/-- Strong-limit stability of Gleason covers: `#S < c.κ` implies `#(S.presentation) < c.κ`. -/
theorem profiniteKappaGleasonCover_card_lt (c : CutoffCardinal.{u}) (S : Profinite.{u})
    (hS : #S < c.κ) : #(S.presentation) < c.κ := c.mk_ultrafilter_lt hS

/-- The Gleason cover of a `κ`-small profinite space lies in `ExtrDiscKappa c.κ`. -/
noncomputable def profiniteKappaGleasonCover (c : CutoffCardinal.{u})
    (S : ProfiniteKappa.{u} c.κ) : ExtrDiscKappa.{u} c.κ :=
  ⟨S.obj.presentation, profiniteKappaGleasonCover_card_lt c S.obj S.property⟩

/-- The Gleason cover projection in `ProfiniteKappa c.κ`. -/
noncomputable def profiniteKappaGleasonCoverHom (c : CutoffCardinal.{u})
    (S : ProfiniteKappa.{u} c.κ) :
    (extrDiscKappaToProfiniteKappa c.κ).obj (profiniteKappaGleasonCover c S) ⟶ S :=
  ObjectProperty.homMk (Profinite.presentation.π S.obj)

/-- The Gleason cover projection is surjective. -/
theorem profiniteKappaGleasonCoverHom_surjective (c : CutoffCardinal.{u})
    (S : ProfiniteKappa.{u} c.κ) : Function.Surjective (Profinite.presentation.π S.obj) :=
  (Profinite.epi_iff_surjective _).mp inferInstance

private theorem stoneanHasFiniteCoproducts : HasFiniteCoproducts Stonean.{u} := by
  have : CompHausLike.HasExplicitFiniteCoproducts.{0, u} (fun Y ↦ ExtremallyDisconnected Y) :=
    inferInstance
  infer_instance

private theorem extrDiscKappaProp_isClosedUnderFiniteCoproducts (c : CutoffCardinal.{u}) :
    ObjectProperty.IsClosedUnderFiniteCoproducts (extrDiscKappaProp c.κ) := by
  have := extrDiscKappaProp_isClosedUnderIsomorphisms c.κ
  refine ObjectProperty.IsClosedUnderFiniteCoproducts.of_isClosedUnderColimitsOfShape.{0} fun J _ ↦
    ObjectProperty.IsClosedUnderColimitsOfShape.mk fun X ⟨hX⟩ ↦ ?_
  let G : J → Stonean.{u} := fun j ↦ hX.diag.obj ⟨j⟩
  have hcol' : IsColimit ((Cocone.precompose Discrete.natIsoFunctor.symm.inv).obj
      (CompHausLike.finiteCoproduct.cofan.{0, u} G)) :=
    (IsColimit.equivOfNatIsoOfIso Discrete.natIsoFunctor.symm _ _
      (Cocone.ext (Iso.refl _) (fun j ↦ by cases j; simp)))
      (CompHausLike.finiteCoproduct.isColimit.{0, u} G)
  exact this.of_iso (hX.isColimit.coconePointUniqueUpToIso hcol').symm
    (c.mk_sigma_lt_of_finite (α := fun j : J ↦ (G j : Type u)) (fun j ↦ hX.prop_diag_obj ⟨j⟩))

/-- `ExtrDiscKappa c.κ` has all finite coproducts. -/
theorem extrDiscKappa_hasFiniteCoproducts (c : CutoffCardinal.{u}) :
    HasFiniteCoproducts (ExtrDiscKappa.{u} c.κ) := by
  have := extrDiscKappaProp_isClosedUnderFiniteCoproducts c
  have := stoneanHasFiniteCoproducts.{u}; infer_instance

/-- The forgetful functor `extrDiscKappaForget c.κ` preserves finite coproducts. -/
theorem extrDiscKappaForget_preservesFiniteCoproducts (c : CutoffCardinal.{u}) :
    PreservesFiniteCoproducts (extrDiscKappaForget c.κ) := by
  have := extrDiscKappaProp_isClosedUnderFiniteCoproducts c
  have := stoneanHasFiniteCoproducts.{u}; have := extrDiscKappa_hasFiniteCoproducts c
  exact ⟨fun _ ↦ inferInstance⟩

/-- The site-change inclusion `extrDiscCutoffIncl h` preserves finite coproducts. -/
theorem extrDiscCutoffIncl_preservesFiniteCoproducts {c c' : CutoffCardinal.{u}}
    (h : c.κ ≤ c'.κ) : PreservesFiniteCoproducts (extrDiscCutoffIncl h) := by
  have := extrDiscKappaProp_isClosedUnderFiniteCoproducts c'
  have := stoneanHasFiniteCoproducts.{u}; have := extrDiscKappa_hasFiniteCoproducts c
  have := extrDiscKappa_hasFiniteCoproducts c'
  have := extrDiscKappaForget_preservesFiniteCoproducts c
  refine ⟨fun n ↦ ?_⟩
  have : PreservesColimitsOfShape (Discrete (Fin n))
      (extrDiscCutoffIncl h ⋙ extrDiscKappaForget c'.κ) :=
    preservesColimitsOfShape_of_natIso (extrDiscCutoffInclCompForgetIso h).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (extrDiscCutoffIncl h) (extrDiscKappaForget c'.κ)

/-! ### Section 3: Filteredness of the cutoff comma category -/

/-- The cutoff site-change inclusion `extrDiscCutoffIncl h` is representably flat for every
strong-limit cutoff `c` and `h : c.κ ≤ κ'`. -/
theorem extrDiscCutoffIncl_representablyFlat {c : CutoffCardinal.{u}} {κ' : Cardinal.{u}}
    (h : c.κ ≤ κ') : RepresentablyFlat (extrDiscCutoffIncl h) := by
  refine ⟨fun T ↦ ?_⟩
  have : Nonempty (StructuredArrow T (extrDiscCutoffIncl h)) :=
    ⟨StructuredArrow.mk (Y := extrDiscKappaUnit c)
      (extrDiscHom (fun _ ↦ PUnit.unit) continuous_const)⟩
  have : IsCofilteredOrEmpty (StructuredArrow T (extrDiscCutoffIncl h)) := ⟨fun A B ↦ ?_,
    fun A B u v ↦ ?_⟩
  · exact IsCofiltered.mk
  · let P : Profinite.{u} := Profinite.of (A.right.obj × B.right.obj)
    let Qκ : ExtrDiscKappa.{u} c.κ := ⟨P.presentation, profiniteKappaGleasonCover_card_lt c P
      (by change #(A.right.obj × B.right.obj) < c.κ
          simpa [Cardinal.mk_prod] using c.mul_lt A.right.property B.right.property)⟩
    let φP : Stonean.toProfinite.obj T.obj ⟶ P := CompHausLike.ofHom _
      ⟨fun t ↦ (A.hom.hom t, B.hom.hom t),
        A.hom.hom.hom.hom.continuous.prodMk B.hom.hom.hom.hom.continuous⟩
    have hl := Profinite.lift_lifts φP (Profinite.presentation.π P)
    exact ⟨StructuredArrow.mk (Y := Qκ)
        (extrDiscHomOfProfinite (Profinite.lift φP (Profinite.presentation.π P))),
      StructuredArrow.homMk (extrDiscHom (fun q ↦ (Profinite.presentation.π P q).1)
        (continuous_fst.comp (Profinite.presentation.π P).hom.hom.continuous))
        (by apply ObjectProperty.hom_ext; ext t
            exact congrArg Prod.fst (ConcreteCategory.congr_hom hl t)),
      StructuredArrow.homMk (extrDiscHom (fun q ↦ (Profinite.presentation.π P q).2)
        (continuous_snd.comp (Profinite.presentation.π P).hom.hom.continuous))
        (by apply ObjectProperty.hom_ext; ext t
            exact congrArg Prod.snd (ConcreteCategory.congr_hom hl t)), trivial⟩
  · let E : Set A.right.obj := { x | u.right.hom x = v.right.hom x }
    have : CompactSpace E := isCompact_iff_compactSpace.mp
      (isClosed_eq u.right.hom.hom.hom.continuous v.right.hom.hom.hom.continuous).isCompact
    let PE : Profinite.{u} := Profinite.of E
    let Qκ : ExtrDiscKappa.{u} c.κ := ⟨PE.presentation, profiniteKappaGleasonCover_card_lt c PE
      (lt_of_le_of_lt (Cardinal.mk_subtype_le _) A.right.property)⟩
    have hmem : ∀ t : T.obj, A.hom.hom t ∈ E := fun t ↦
      (ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom u.w) t).trans
        (ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom v.w) t).symm
    let φE : Stonean.toProfinite.obj T.obj ⟶ PE := CompHausLike.ofHom _
      ⟨fun t ↦ ⟨A.hom.hom t, hmem t⟩, A.hom.hom.hom.hom.continuous.subtype_mk hmem⟩
    have hl := Profinite.lift_lifts φE (Profinite.presentation.π PE)
    refine ⟨StructuredArrow.mk (Y := Qκ)
        (extrDiscHomOfProfinite (Profinite.lift φE (Profinite.presentation.π PE))),
      StructuredArrow.homMk (extrDiscHom (fun q ↦ (Profinite.presentation.π PE q).1)
        (continuous_subtype_val.comp (Profinite.presentation.π PE).hom.hom.continuous))
        (by apply ObjectProperty.hom_ext; ext t
            exact congrArg Subtype.val (ConcreteCategory.congr_hom hl t)), ?_⟩
    ext q; exact (Profinite.presentation.π PE q).2

/-- For every strong-limit cutoff `c`, `h : c.κ ≤ κ'`, and `T : ExtrDiscKappa κ'`, the comma
category `CostructuredArrow (extrDiscCutoffIncl h).op (op T)` is filtered. -/
theorem costructuredArrow_extrDiscCutoffIncl_isFiltered {c : CutoffCardinal.{u}}
    {κ' : Cardinal.{u}} (h : c.κ ≤ κ') (T : ExtrDiscKappa.{u} κ') :
    IsFiltered (CostructuredArrow (extrDiscCutoffIncl h).op (op T)) := by
  have := extrDiscCutoffIncl_representablyFlat h
  exact RepresentablyCoflat.filtered (F := (extrDiscCutoffIncl h).op) (op T)

/-! ### Section 4: `κ`-condensed objects, left Kan extension, exactness, and full faithfulness -/

/-- A `κ`-condensed object in `𝒞` is a finite-product-preserving presheaf on `ExtrDiscKappa κ`. -/
structure KappaCondensed (κ : Cardinal.{u}) (𝒞 : Type w) [Category.{v} 𝒞] :
    Type (max (u + 1) v w) where
  /-- The underlying presheaf on `κ`-small extremally disconnected spaces. -/
  val : (ExtrDiscKappa.{u} κ)ᵒᵖ ⥤ 𝒞
  /-- Preservation of finite products (the sheaf condition on extremally disconnected spaces). -/
  preservesFiniteProducts : PreservesFiniteProducts val

/-- Morphisms of `κ`-condensed objects are natural transformations of underlying presheaves. -/
@[ext]
structure KappaCondensed.Hom {κ : Cardinal.{u}} {𝒞 : Type w} [Category.{v} 𝒞]
    (X Y : KappaCondensed.{u} κ 𝒞) : Type (max (u + 1) v) where
  /-- The underlying natural transformation of presheaves. -/
  hom : X.val ⟶ Y.val

/-- Category structure on `KappaCondensed κ 𝒞` induced by the full inclusion into presheaves. -/
instance instCategoryKappaCondensed (κ : Cardinal.{u}) (𝒞 : Type w) [Category.{v} 𝒞] :
    Category.{max (u + 1) v} (KappaCondensed.{u} κ 𝒞) where
  Hom X Y := KappaCondensed.Hom X Y; id X := ⟨𝟙 X.val⟩; comp f g := ⟨f.hom ≫ g.hom⟩

@[simp] theorem KappaCondensed.id_hom {κ : Cardinal.{u}} {𝒞 : Type w} [Category.{v} 𝒞]
    (X : KappaCondensed.{u} κ 𝒞) : (𝟙 X : X ⟶ X).hom = 𝟙 X.val := rfl

@[simp] theorem KappaCondensed.comp_hom {κ : Cardinal.{u}} {𝒞 : Type w} [Category.{v} 𝒞]
    {X Y Z : KappaCondensed.{u} κ 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

instance instPreservesFiniteProductsKappaCondensedVal {κ : Cardinal.{u}} {𝒞 : Type w}
    [Category.{v} 𝒞] (X : KappaCondensed.{u} κ 𝒞) : PreservesFiniteProducts X.val :=
  X.preservesFiniteProducts

@[ext] theorem KappaCondensed.hom_ext {κ : Cardinal.{u}} {𝒞 : Type w} [Category.{v} 𝒞]
    {X Y : KappaCondensed.{u} κ 𝒞} {f g : X ⟶ Y}
    (h : ∀ S : (ExtrDiscKappa.{u} κ)ᵒᵖ, f.hom.app S = g.hom.app S) : f = g := by
  cases f; cases g; congr; ext S; exact h S

/-- Construct an isomorphism in `KappaCondensed κ 𝒞` from an isomorphism of presheaves. -/
def KappaCondensed.isoMk {κ : Cardinal.{u}} {𝒞 : Type w} [Category.{v} 𝒞]
    {X Y : KappaCondensed.{u} κ 𝒞} (e : X.val ≅ Y.val) : X ≅ Y where
  hom := ⟨e.hom⟩; inv := ⟨e.inv⟩
  hom_inv_id := by ext S; exact congrArg (fun η ↦ η.app S) e.hom_inv_id
  inv_hom_id := by ext S; exact congrArg (fun η ↦ η.app S) e.inv_hom_id

/-- The forgetful functor from `κ`-condensed objects to presheaves on `ExtrDiscKappa κ`. -/
def KappaCondensed.forget (κ : Cardinal.{u}) (𝒞 : Type w) [Category.{v} 𝒞] :
    KappaCondensed.{u} κ 𝒞 ⥤ ((ExtrDiscKappa.{u} κ)ᵒᵖ ⥤ 𝒞) where
  obj X := X.val; map f := f.hom

/-- `KappaCondensed.forget` is fully faithful. -/
def KappaCondensed.fullyFaithfulForget (κ : Cardinal.{u}) (𝒞 : Type w) [Category.{v} 𝒞] :
    (KappaCondensed.forget κ 𝒞).FullyFaithful where
  preimage f := ⟨f⟩; map_preimage _ := rfl; preimage_map _ := rfl

instance instFullKappaCondensedForget (κ : Cardinal.{u}) (𝒞 : Type w) [Category.{v} 𝒞] :
    (KappaCondensed.forget κ 𝒞).Full := (KappaCondensed.fullyFaithfulForget κ 𝒞).full

instance instFaithfulKappaCondensedForget (κ : Cardinal.{u}) (𝒞 : Type w) [Category.{v} 𝒞] :
    (KappaCondensed.forget κ 𝒞).Faithful := (KappaCondensed.fullyFaithfulForget κ 𝒞).faithful

private theorem limit_preservesFiniteProducts {κ : Cardinal.{u}} {J : Type} [Category.{0} J]
    (D : J ⥤ (ExtrDiscKappa.{u} κ)ᵒᵖ ⥤ Type (u + 1))
    (hD : ∀ j, PreservesFiniteProducts (D.obj j)) : PreservesFiniteProducts (limit D) :=
  ⟨fun _ ↦ ⟨fun {K} ↦ ⟨fun {s} hs ↦ ⟨by
    let cFlip : Cone (K ⋙ D.flip) := ⟨D.flip.obj s.pt, ⟨fun i ↦ D.flip.map (s.π.app i),
      fun _ _ u ↦ by dsimp; rw [← D.flip.map_comp, s.w u, Category.id_comp]⟩⟩
    have hcFlip : IsLimit cFlip := evaluationJointlyReflectsLimits cFlip fun j ↦ by
      have := hD j
      exact IsLimit.ofIsoLimit (isLimitOfPreserves (D.obj j) hs)
        (Cone.ext (Iso.refl _) (fun _ ↦ by simp [cFlip]))
    exact IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv
      (Functor.isoWhiskerLeft K (limitFlipIsoCompLim D.flip).symm) _).symm
        (isLimitOfPreserves lim hcFlip))
      (Cone.ext ((limitFlipIsoCompLim D.flip).symm.app s.pt) fun i ↦
        (limitFlipIsoCompLim D.flip).inv.naturality (s.π.app i))⟩⟩⟩⟩

@[instance_reducible]
private noncomputable def kappaCondensedCreatesLimitOfShape {κ : Cardinal.{u}}
    (J : Type) [Category.{0} J] (D : J ⥤ KappaCondensed.{u} κ (Type (u + 1))) :
    CreatesLimit D (KappaCondensed.forget κ (Type (u + 1))) := by
  let F := D ⋙ KappaCondensed.forget κ (Type (u + 1))
  let cL : Cone D :=
    ⟨⟨limit F, limit_preservesFiniteProducts F (fun j ↦ (D.obj j).preservesFiniteProducts)⟩,
     ⟨fun j ↦ ⟨limit.π F j⟩, fun _ _ f ↦ by
       apply KappaCondensed.Hom.ext; change 𝟙 (limit F) ≫ _ = _ ≫ _
       rw [Category.id_comp]; exact (limit.w F f).symm⟩⟩
  have hcL : (KappaCondensed.forget κ (Type (u + 1))).mapCone cL ≅ limit.cone F :=
    Cone.ext (Iso.refl _) (fun _ ↦ (Category.id_comp _).symm)
  exact createsLimitOfReflectsIso fun _ hc ↦
    ⟨⟨cL, hcL ≪≫ (limit.isLimit F).uniqueUpToIso hc⟩,
     isLimitOfReflects (KappaCondensed.forget κ (Type (u + 1)))
       (IsLimit.ofIsoLimit (limit.isLimit F) hcL.symm)⟩

/-- `KappaCondensed κ (Type (u + 1))` has all finite limits. -/
theorem kappaCondensed_hasFiniteLimits (κ : Cardinal.{u}) :
    HasFiniteLimits (KappaCondensed.{u} κ (Type (u + 1))) :=
  ⟨fun J _ _ ↦ ⟨fun {D} ↦ by
    have := kappaCondensedCreatesLimitOfShape J D
    exact hasLimit_of_created D (KappaCondensed.forget κ (Type (u + 1)))⟩⟩

/-- `KappaCondensed.forget` preserves all finite limits in `Type (u + 1)`. -/
theorem kappaCondensedForget_preservesFiniteLimits (κ : Cardinal.{u}) :
    PreservesFiniteLimits (KappaCondensed.forget κ (Type (u + 1))) :=
  ⟨fun J _ _ ↦ ⟨fun {D} ↦ by
    have := kappaCondensedCreatesLimitOfShape J D
    have : HasLimit D := hasLimit_of_created D (KappaCondensed.forget κ (Type (u + 1)))
    exact preservesLimit_of_createsLimit_and_hasLimit D (KappaCondensed.forget κ (Type (u + 1)))⟩⟩

/-- `KappaCondensed.forget` reflects all finite limits in `Type (u + 1)`. -/
theorem kappaCondensedForget_reflectsFiniteLimits (κ : Cardinal.{u}) :
    ReflectsFiniteLimits (KappaCondensed.forget κ (Type (u + 1))) :=
  ⟨fun J _ _ ↦ ⟨fun {D} ↦ by
    have := kappaCondensedCreatesLimitOfShape J D
    have : HasLimit D := hasLimit_of_created D (KappaCondensed.forget κ (Type (u + 1)))
    exact reflectsLimit_of_reflectsIsomorphisms D (KappaCondensed.forget κ (Type (u + 1)))⟩⟩

/-- Restriction functor `KappaCondensed c'.κ 𝒞 ⥤ KappaCondensed c.κ 𝒞` along `c.κ ≤ c'.κ`. -/
def cutoffRestrict {c c' : CutoffCardinal.{u}} (h : c.κ ≤ c'.κ)
    (𝒞 : Type w) [Category.{v} 𝒞] : KappaCondensed.{u} c'.κ 𝒞 ⥤ KappaCondensed.{u} c.κ 𝒞 where
  obj X := ⟨(extrDiscCutoffIncl h).op ⋙ X.val, by
    have := extrDiscCutoffIncl_preservesFiniteCoproducts h
    have := preservesFiniteProducts_op (extrDiscCutoffIncl h)
    have := X.preservesFiniteProducts; exact ⟨fun _ ↦ inferInstance⟩⟩
  map f := ⟨Functor.whiskerLeft (extrDiscCutoffIncl h).op f.hom⟩
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- Transitivity coherence for restriction along `c₁.κ ≤ c₂.κ ≤ c₃.κ`. -/
def cutoffRestrictCompIso {c₁ c₂ c₃ : CutoffCardinal.{u}} (h₁₂ : c₁.κ ≤ c₂.κ)
    (h₂₃ : c₂.κ ≤ c₃.κ) (𝒞 : Type w) [Category.{v} 𝒞] :
    cutoffRestrict h₂₃ 𝒞 ⋙ cutoffRestrict h₁₂ 𝒞 ≅ cutoffRestrict (h₁₂.trans h₂₃) 𝒞 :=
  NatIso.ofComponents (fun _ ↦ KappaCondensed.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by simp [cutoffRestrict])))
    (fun _ ↦ by ext S; simp [cutoffRestrict, KappaCondensed.isoMk]; rfl)

/-- Pointwise left Kan extension on presheaves along `(extrDiscCutoffIncl h).op`. -/
noncomputable def cutoffLeftKanPresheaf {κ κ' : Cardinal.{u}} (h : κ ≤ κ') :
    ((ExtrDiscKappa.{u} κ)ᵒᵖ ⥤ Type (u + 1)) ⥤ ((ExtrDiscKappa.{u} κ')ᵒᵖ ⥤ Type (u + 1)) :=
  (extrDiscCutoffIncl h).op.lan

private noncomputable def lanEvaluationIsoColimPoly
    {C : Type*} [Category* C] {D : Type*} [Category* D] {E : Type*} [Category* E]
    (L : C ⥤ D) (X : D) [∀ F : C ⥤ E, L.HasPointwiseLeftKanExtension F]
    [HasColimitsOfShape (CostructuredArrow L X) E] :
    L.lan ⋙ (evaluation D E).obj X ≅
      (Functor.whiskeringLeft _ _ E).obj (CostructuredArrow.proj L X) ⋙ colim :=
  NatIso.ofComponents (fun F ↦ L.leftKanExtensionObjIsoColimit F X) fun {F₁ F₂} φ ↦ by
    apply (L.isPointwiseLeftKanExtensionLeftKanExtensionUnit F₁ X).hom_ext; intro T
    let α : L.leftKanExtension F₁ ⟶ L.leftKanExtension F₂ := L.lan.map φ
    have h₁ := L.leftKanExtensionUnit_leftKanExtension_map_leftKanExtensionObjIsoColimit_hom F₁ X T
    have h₂ := L.leftKanExtensionUnit_leftKanExtension_map_leftKanExtensionObjIsoColimit_hom F₂ X T
    have hnat : (L.leftKanExtensionUnit F₁).app T.left ≫ α.app (L.obj T.left) =
        φ.app T.left ≫ (L.leftKanExtensionUnit F₂).app T.left :=
      (NatTrans.congr_app (L.lanUnit.naturality φ) T.left).symm
    change ((L.leftKanExtensionUnit F₁).app T.left ≫ (L.leftKanExtension F₁).map T.hom) ≫
        (α.app X ≫ (L.leftKanExtensionObjIsoColimit F₂ X).hom) =
      ((L.leftKanExtensionUnit F₁).app T.left ≫ (L.leftKanExtension F₁).map T.hom) ≫
        ((L.leftKanExtensionObjIsoColimit F₁ X).hom ≫
          colimMap (Functor.whiskerLeft (CostructuredArrow.proj L X) φ))
    rw [Category.assoc, ← Category.assoc ((L.leftKanExtension F₁).map T.hom) (α.app X),
      α.naturality T.hom, Category.assoc, ← Category.assoc ((L.leftKanExtensionUnit F₁).app _),
      hnat, Category.assoc, h₂, Category.assoc,
      ← Category.assoc ((L.leftKanExtension F₁).map T.hom),
      ← Category.assoc ((L.leftKanExtensionUnit F₁).app T.left), h₁, ι_colimMap]; rfl

/-- For a strong-limit cutoff `c` and `h : c.κ ≤ κ'`, the presheaf left Kan extension
`cutoffLeftKanPresheaf h` preserves all finite limits. -/
theorem cutoffLeftKanPresheaf_preservesFiniteLimits {c : CutoffCardinal.{u}} {κ' : Cardinal.{u}}
    (h : c.κ ≤ κ') : PreservesFiniteLimits (cutoffLeftKanPresheaf h) :=
  ⟨fun J _ _ ↦ preservesLimitsOfShape_of_evaluation (cutoffLeftKanPresheaf h) J fun K ↦ by
    have := costructuredArrow_extrDiscCutoffIncl_isFiltered h K.unop
    have : PreservesFiniteLimits
        (colim : (CostructuredArrow (extrDiscCutoffIncl h).op K ⥤ Type (u + 1)) ⥤ Type (u + 1)) :=
      filtered_colim_preservesFiniteLimits_of_types
    exact preservesLimitsOfShape_of_natIso
      (lanEvaluationIsoColimPoly (extrDiscCutoffIncl h).op K).symm⟩

private def walkingPairEquivFin2 : WalkingPair ≃ Fin 2 where
  toFun | .left => 0 | .right => 1
  invFun | ⟨0, _⟩ => .left | ⟨1, _⟩ => .right
  left_inv | .left => rfl | .right => rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private def mkPairSection {C : Type*} [Category* C] (F : C ⥤ Type (u + 1)) {A B : C}
    (x : F.obj A) (y : F.obj B) : (pair A B ⋙ F).sections :=
  ⟨fun | ⟨.left⟩ => x | ⟨.right⟩ => y, fun {j₁ j₂} f ↦ by
    rcases j₁ with ⟨j₁⟩; rcases j₂ with ⟨j₂⟩; obtain rfl : j₁ = j₂ := Discrete.eq_of_hom f
    have : f = 𝟙 _ := Subsingleton.elim _ _; subst this; simp⟩

private noncomputable def isLimitBinaryFanOfBijective {A B P : Type (u + 1)} (p₁ : P ⟶ A)
    (p₂ : P ⟶ B) (hbij : Function.Bijective (fun y : P ↦ (p₁ y, p₂ y))) :
    IsLimit (BinaryFan.mk p₁ p₂) := by
  let e := Equiv.ofBijective _ hbij
  refine IsLimit.ofIsoLimit (Types.binaryProductLimitCone A B).isLimit
    (Cone.ext e.toIso.symm fun ⟨j⟩ ↦ ?_)
  cases j <;> ext p
  · exact (congrArg Prod.fst (e.apply_symm_apply p)).symm
  · exact (congrArg Prod.snd (e.apply_symm_apply p)).symm

private def extrDiscKappaEmptyIsInitial (c : CutoffCardinal.{u}) :
    IsInitial (extrDiscKappaEmpty c) :=
  IsInitial.ofUniqueHom
    (fun _ ↦ extrDiscHom PEmpty.elim (continuous_iff_continuousAt.mpr fun x ↦ PEmpty.elim x))
    (fun _ _ ↦ by apply ObjectProperty.hom_ext; ext x; exact PEmpty.elim x)

private def extrDiscKappaIsoEmpty {c : CutoffCardinal.{u}}
    (S : ExtrDiscKappa.{u} c.κ) (hS : IsEmpty S.obj) : S ≅ extrDiscKappaEmpty c :=
  ⟨extrDiscHom (fun s ↦ hS.elim s) (continuous_iff_continuousAt.mpr fun s ↦ hS.elim s),
   (extrDiscKappaEmptyIsInitial c).to S,
   by apply ObjectProperty.hom_ext; ext s; exact hS.elim s,
   by apply ObjectProperty.hom_ext; ext x; exact PEmpty.elim x⟩

private def extrDiscKappaBinCoprodInl (c : CutoffCardinal.{u})
    (S T : ExtrDiscKappa.{u} c.κ) : S ⟶ extrDiscKappaBinCoprod c S T :=
  ObjectProperty.homMk (CompHausLike.finiteCoproduct.ι.{0, u} (fun b ↦ cond b S.obj T.obj) true)

private def extrDiscKappaBinCoprodInr (c : CutoffCardinal.{u})
    (S T : ExtrDiscKappa.{u} c.κ) : T ⟶ extrDiscKappaBinCoprod c S T :=
  ObjectProperty.homMk (CompHausLike.finiteCoproduct.ι.{0, u} (fun b ↦ cond b S.obj T.obj) false)

private def extrDiscKappaBinCoprodDesc (c : CutoffCardinal.{u}) {S T W : ExtrDiscKappa.{u} c.κ}
    (f : S ⟶ W) (g : T ⟶ W) : extrDiscKappaBinCoprod c S T ⟶ W :=
  ObjectProperty.homMk (CompHausLike.finiteCoproduct.desc.{0, u}
    (fun b ↦ cond b S.obj T.obj) (fun | true => f.hom | false => g.hom))

private def extrDiscKappaBinCoprodOpIsLimit (c : CutoffCardinal.{u})
    (S T : ExtrDiscKappa.{u} c.κ) :
    IsLimit (BinaryFan.mk (extrDiscKappaBinCoprodInl c S T).op
      (extrDiscKappaBinCoprodInr c S T).op) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ (extrDiscKappaBinCoprodDesc c f.unop g.unop).op)
    (fun _ _ ↦ Quiver.Hom.unop_inj (by apply ObjectProperty.hom_ext; rfl))
    (fun _ _ ↦ Quiver.Hom.unop_inj (by apply ObjectProperty.hom_ext; rfl))
    (fun _ _ _ hm1 hm2 ↦ Quiver.Hom.unop_inj (by
      apply ObjectProperty.hom_ext; ext ⟨b, x⟩
      cases b with
      | true =>
        exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.hom.hom) (Quiver.Hom.op_inj hm1)) x
      | false =>
        exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.hom.hom) (Quiver.Hom.op_inj hm2)) x))

private def isColimitCoconeOfTerminalObj {I : Type*} [Category* I] {C : Type*} [Category* C]
    (H : I ⥤ C) {t : I} (ht : IsTerminal t) :
    IsColimit (Cocone.mk (H.obj t)
      { app := fun i ↦ H.map (ht.from i)
        naturality := fun _ j f ↦ by
          dsimp
          rw [Category.comp_id, ← H.map_comp, ht.hom_ext (f ≫ ht.from j) (ht.from _)] }) where
  desc s := s.ι.app t; fac s i := s.w (ht.from i)
  uniq _ _ hm := by have h := hm t; dsimp at h; rwa [ht.hom_ext (ht.from t) (𝟙 t), H.map_id,
    Category.id_comp] at h

private theorem preservesEmptyLimits_of_isTerminal {C : Type*} [Category* C]
    {D : Type*} [Category* D] (G : C ⥤ D) {X : C}
    (hX : IsTerminal X) (hGX : IsTerminal (G.obj X)) :
    PreservesLimitsOfShape (Discrete.{0} PEmpty) G :=
  ⟨fun {K} ↦ by
    have : PreservesLimit (Functor.empty.{0} C) G :=
      preservesLimit_of_preserves_limit_cone hX ((isLimitMapConeEmptyConeEquiv G _).symm hGX)
    exact preservesLimit_of_iso_diagram G (Functor.emptyExt (Functor.empty C) K)⟩

private theorem cutoffLeftKanPresheaf_obj_preservesTerminal {c c' : CutoffCardinal.{u}}
    (h : c.κ ≤ c'.κ) (F : (ExtrDiscKappa.{u} c.κ)ᵒᵖ ⥤ Type (u + 1)) [PreservesFiniteProducts F] :
    PreservesLimitsOfShape (Discrete.{0} PEmpty) ((cutoffLeftKanPresheaf h).obj F) := by
  let L := (extrDiscCutoffIncl h).op; let G := L.leftKanExtension F
  have hTermC := IsInitial.op _ (extrDiscKappaEmptyIsInitial c)
  have hTermC' := IsInitial.op _ (extrDiscKappaEmptyIsInitial c')
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) F :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence finZeroEquiv') F
  let t : CostructuredArrow L (op (extrDiscKappaEmpty c')) :=
    CostructuredArrow.mk (Y := op (extrDiscKappaEmpty c))
      (ObjectProperty.homMk (𝟙 (Stonean.of PEmpty.{u + 1}))).op
  have ht : IsTerminal t := IsTerminal.ofUniqueHom
    (fun a ↦ CostructuredArrow.homMk ((extrDiscKappaEmptyIsInitial c).to a.left.unop).op
      (Quiver.Hom.unop_inj (by apply ObjectProperty.hom_ext; ext x; exact PEmpty.elim x)))
    (fun _ _ ↦ by
      apply CostructuredArrow.hom_ext; apply Quiver.Hom.unop_inj
      apply ObjectProperty.hom_ext; ext x; exact PEmpty.elim x)
  exact preservesEmptyLimits_of_isTerminal G hTermC' ((hTermC.isTerminalObj F _).ofIso
    ((L.isPointwiseLeftKanExtensionLeftKanExtensionUnit F _).coconePointUniqueUpToIso
      (isColimitCoconeOfTerminalObj _ ht)).symm)

private theorem cutoffLeftKanPresheaf_obj_preservesBinaryProducts {c c' : CutoffCardinal.{u}}
    (h : c.κ ≤ c'.κ) (F : (ExtrDiscKappa.{u} c.κ)ᵒᵖ ⥤ Type (u + 1)) [PreservesFiniteProducts F] :
    PreservesLimitsOfShape (Discrete WalkingPair) ((cutoffLeftKanPresheaf h).obj F) := by
  let L := (extrDiscCutoffIncl h).op; let G := L.leftKanExtension F
  let η := L.leftKanExtensionUnit F
  refine ⟨fun {K} ↦ ?_⟩
  let T₁ := (K.obj ⟨WalkingPair.left⟩).unop; let T₂ := (K.obj ⟨WalkingPair.right⟩).unop
  have hIsoK : pair (op T₁) (op T₂) ≅ K :=
    Discrete.natIso fun j ↦ by rcases j with ⟨_ | _⟩ <;> exact Iso.refl _
  suffices PreservesLimit (pair (op T₁) (op T₂)) G from preservesLimit_of_iso_diagram G hIsoK
  let T := extrDiscKappaBinCoprod c' T₁ T₂
  let inlT := extrDiscKappaBinCoprodInl c' T₁ T₂; let inrT := extrDiscKappaBinCoprodInr c' T₁ T₂
  refine preservesLimit_of_preserves_limit_cone (extrDiscKappaBinCoprodOpIsLimit c' T₁ T₂)
    ((isLimitMapConeBinaryFanEquiv G _ _).symm ?_)
  let coc (U : ExtrDiscKappa.{u} c'.κ) := (Functor.LeftExtension.mk G η).coconeAt (op U)
  let cU (U : ExtrDiscKappa.{u} c'.κ) := L.isPointwiseLeftKanExtensionLeftKanExtensionUnit F (op U)
  have (U : ExtrDiscKappa.{u} c'.κ) := costructuredArrow_extrDiscCutoffIncl_isFiltered h U
  have : PreservesLimitsOfShape (Discrete WalkingPair) F :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence walkingPairEquivFin2.symm) F
  refine isLimitBinaryFanOfBijective (G.map inlT.op) (G.map inrT.op) ⟨?_, ?_⟩
  · intro y y' hEq; dsimp only at hEq; rcases Prod.mk.inj hEq with ⟨hEq₁, hEq₂⟩
    obtain ⟨a, x, x', hy, hy'⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ (cU T) y y'
    let S := a.left.unop; let φ : T ⟶ (extrDiscCutoffIncl h).obj S := a.hom.unop
    let a₁ : CostructuredArrow L (op T₁) := CostructuredArrow.mk (Y := op S) (inlT ≫ φ).op
    let a₂ : CostructuredArrow L (op T₂) := CostructuredArrow.mk (Y := op S) (inrT ≫ φ).op
    have h1' : (coc T₁).ι.app a₁ x = (coc T₁).ι.app a₁ x' := by
      have hι (z) : G.map inlT.op ((coc T).ι.app a z) = (coc T₁).ι.app a₁ z :=
        presheaf_map_comp_apply G inlT φ (η.app (op S) z)
      rw [← hι x, ← hι x', hy, hy', hEq₁]
    have h2' : (coc T₂).ι.app a₂ x = (coc T₂).ι.app a₂ x' := by
      have hι (z) : G.map inrT.op ((coc T).ι.app a z) = (coc T₂).ι.app a₂ z :=
        presheaf_map_comp_apply G inrT φ (η.app (op S) z)
      rw [← hι x, ← hι x', hy, hy', hEq₂]
    obtain ⟨b₁, m₁, hm₁⟩ := (Types.FilteredColimit.isColimit_eq_iff' (cU T₁) (i := a₁) x x').mp h1'
    obtain ⟨b₂, m₂, hm₂⟩ := (Types.FilteredColimit.isColimit_eq_iff' (cU T₂) (i := a₂) x x').mp h2'
    let S₁ := b₁.left.unop; let S₂ := b₂.left.unop; let S' := extrDiscKappaBinCoprod c S₁ S₂
    let g₁ : S₁ ⟶ S := m₁.left.unop; let g₂ : S₂ ⟶ S := m₂.left.unop
    have hw₁ : b₁.hom.unop ≫ (extrDiscCutoffIncl h).map g₁ = inlT ≫ φ :=
      Quiver.Hom.op_inj (by simpa [a₁, L, g₁] using m₁.w)
    have hw₂ : b₂.hom.unop ≫ (extrDiscCutoffIncl h).map g₂ = inrT ≫ φ :=
      Quiver.Hom.op_inj (by simpa [a₂, L, g₂] using m₂.w)
    let inlS := extrDiscKappaBinCoprodInl c S₁ S₂; let inrS := extrDiscKappaBinCoprodInr c S₁ S₂
    let g : S' ⟶ S := extrDiscKappaBinCoprodDesc c g₁ g₂
    let ψ : T ⟶ (extrDiscCutoffIncl h).obj S' := extrDiscKappaBinCoprodDesc c'
      (b₁.hom.unop ≫ (extrDiscCutoffIncl h).map inlS)
      (b₂.hom.unop ≫ (extrDiscCutoffIncl h).map inrS)
    have hψg : ψ ≫ (extrDiscCutoffIncl h).map g = φ := by
      apply ObjectProperty.hom_ext; ext ⟨b, z⟩; cases b with
      | true => exact ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom hw₁) z
      | false => exact ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom hw₂) z
    have hFg : F.map g.op x = F.map g.op x' := by
      apply (Types.isLimitEquivSections
        (isLimitOfPreserves F (extrDiscKappaBinCoprodOpIsLimit c S₁ S₂))).injective
      ext ⟨j⟩; cases j with
      | left =>
        have hc : inlS ≫ g = g₁ := by apply ObjectProperty.hom_ext; rfl
        change F.map inlS.op _ = F.map inlS.op _
        rw [presheaf_map_comp_apply, presheaf_map_comp_apply, hc]; exact hm₁
      | right =>
        have hc : inrS ≫ g = g₂ := by apply ObjectProperty.hom_ext; rfl
        change F.map inrS.op _ = F.map inrS.op _
        rw [presheaf_map_comp_apply, presheaf_map_comp_apply, hc]; exact hm₂
    let b : CostructuredArrow L (op T) := CostructuredArrow.mk (Y := op S') ψ.op
    let m : a ⟶ b := CostructuredArrow.homMk g.op (Quiver.Hom.unop_inj hψg)
    rw [← hy, ← hy', ← ConcreteCategory.congr_hom ((coc T).w m) x,
      ← ConcreteCategory.congr_hom ((coc T).w m) x']; exact congrArg ((coc T).ι.app b) hFg
  · rintro ⟨y₁, y₂⟩
    obtain ⟨a₁, x₁, rfl⟩ := Types.jointly_surjective_of_isColimit (cU T₁) y₁
    obtain ⟨a₂, x₂, rfl⟩ := Types.jointly_surjective_of_isColimit (cU T₂) y₂
    let S₁ := a₁.left.unop; let S₂ := a₂.left.unop; let S := extrDiscKappaBinCoprod c S₁ S₂
    let inlS := extrDiscKappaBinCoprodInl c S₁ S₂; let inrS := extrDiscKappaBinCoprodInr c S₁ S₂
    have hFbin := isLimitOfPreserves F (extrDiscKappaBinCoprodOpIsLimit c S₁ S₂)
    let x : F.obj (op S) := (Types.isLimitEquivSections hFbin).symm (mkPairSection F x₁ x₂)
    have hsec := (Types.isLimitEquivSections hFbin).apply_symm_apply (mkPairSection F x₁ x₂)
    let φ : T ⟶ (extrDiscCutoffIncl h).obj S := extrDiscKappaBinCoprodDesc c'
      (a₁.hom.unop ≫ (extrDiscCutoffIncl h).map inlS)
      (a₂.hom.unop ≫ (extrDiscCutoffIncl h).map inrS)
    have hstep : ∀ {T' : ExtrDiscKappa.{u} c'.κ} (inT : T' ⟶ T) (a' : CostructuredArrow L (op T'))
        (inS : a'.left.unop ⟶ S) (_ : inT ≫ φ = a'.hom.unop ≫ (extrDiscCutoffIncl h).map inS)
        (x' : F.obj a'.left) (_ : F.map inS.op x = x'),
        G.map inT.op (G.map φ.op (η.app (op S) x)) = G.map a'.hom (η.app a'.left x') := by
      intro _ inT a' inS hcomp x' hx'
      rw [presheaf_map_comp_apply, hcomp, op_comp, G.map_comp, ConcreteCategory.comp_apply]
      change G.map a'.hom ((η.app (op S) ≫ (L ⋙ G).map inS.op) x) = _
      rw [← ConcreteCategory.congr_hom (η.naturality inS.op) x]
      exact congrArg (G.map a'.hom ∘ η.app a'.left) hx'
    exact ⟨(coc T).ι.app (CostructuredArrow.mk (Y := op S) φ.op) x, Prod.ext
      (hstep inlT a₁ inlS (by apply ObjectProperty.hom_ext; rfl) x₁
        (congrFun (congrArg Subtype.val hsec) ⟨.left⟩))
      (hstep inrT a₂ inrS (by apply ObjectProperty.hom_ext; rfl) x₂
        (congrFun (congrArg Subtype.val hsec) ⟨.right⟩))⟩

/-- For strong-limit cutoffs `c.κ ≤ c'.κ`, left Kan extension preserves finite products. -/
theorem cutoffLeftKanPresheaf_obj_preservesFiniteProducts {c c' : CutoffCardinal.{u}}
    (h : c.κ ≤ c'.κ) (F : (ExtrDiscKappa.{u} c.κ)ᵒᵖ ⥤ Type (u + 1)) [PreservesFiniteProducts F] :
    PreservesFiniteProducts ((cutoffLeftKanPresheaf h).obj F) := by
  have := extrDiscKappa_hasFiniteCoproducts c'
  have : HasFiniteProducts (ExtrDiscKappa.{u} c'.κ)ᵒᵖ := inferInstance
  have := cutoffLeftKanPresheaf_obj_preservesTerminal h F
  have := cutoffLeftKanPresheaf_obj_preservesBinaryProducts h F
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-- Left Kan extension on `κ`-condensed sets. -/
noncomputable def cutoffLeftKan {c c' : CutoffCardinal.{u}} (h : c.κ ≤ c'.κ) :
    KappaCondensed.{u} c.κ (Type (u + 1)) ⥤ KappaCondensed.{u} c'.κ (Type (u + 1)) where
  obj X := ⟨(cutoffLeftKanPresheaf h).obj X.val,
    cutoffLeftKanPresheaf_obj_preservesFiniteProducts h X.val⟩
  map f := ⟨(cutoffLeftKanPresheaf h).map f.hom⟩
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- Compatibility of `cutoffLeftKan` with `KappaCondensed.forget`. -/
noncomputable def cutoffLeftKanCompForgetIso {c c' : CutoffCardinal.{u}} (h : c.κ ≤ c'.κ) :
    cutoffLeftKan h ⋙ KappaCondensed.forget c'.κ (Type (u + 1)) ≅
      KappaCondensed.forget c.κ (Type (u + 1)) ⋙ cutoffLeftKanPresheaf h :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by ext S; simp [cutoffLeftKan, KappaCondensed.forget])

/-- The adjunction `cutoffLeftKan h ⊣ cutoffRestrict h (Type (u + 1))`. -/
noncomputable def cutoffLeftKanAdjunction {c c' : CutoffCardinal.{u}} (h : c.κ ≤ c'.κ) :
    cutoffLeftKan h ⊣ cutoffRestrict h (Type (u + 1)) :=
  let adj := (extrDiscCutoffIncl h).op.lanAdjunction (Type (u + 1))
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ ⟨fun f ↦ ⟨adj.homEquiv X.val Y.val f.hom⟩,
        fun g ↦ ⟨(adj.homEquiv X.val Y.val).symm g.hom⟩,
        fun ⟨f⟩ ↦ congrArg KappaCondensed.Hom.mk ((adj.homEquiv _ _).left_inv f),
        fun ⟨g⟩ ↦ congrArg KappaCondensed.Hom.mk ((adj.homEquiv _ _).right_inv g)⟩
      homEquiv_naturality_left_symm := fun f g ↦ by
        apply KappaCondensed.hom_ext; intro S
        exact congrArg (fun η ↦ η.app S) (adj.homEquiv_naturality_left_symm f.hom g.hom)
      homEquiv_naturality_right := fun f g ↦ by
        apply KappaCondensed.hom_ext; intro S
        exact congrArg (fun η ↦ η.app S) (adj.homEquiv_naturality_right f.hom g.hom) }

/-- The unit of `cutoffLeftKanAdjunction h` is a natural isomorphism. -/
theorem cutoffLeftKanAdjunction_isIso_unit {c c' : CutoffCardinal.{u}} (h : c.κ ≤ c'.κ) :
    IsIso (cutoffLeftKanAdjunction h).unit := by
  have : IsIso ((extrDiscCutoffIncl h).op.lanAdjunction (Type (u + 1))).unit :=
    Functor.coreflective' (extrDiscCutoffIncl h).op (H := Type (u + 1))
  rw [NatTrans.isIso_iff_isIso_app]; intro X
  have hX : IsIso (((extrDiscCutoffIncl h).op.lanAdjunction (Type (u + 1))).unit.app X.val) :=
    inferInstance
  have hEq : ((cutoffLeftKanAdjunction h).unit.app X).hom =
      ((extrDiscCutoffIncl h).op.lanAdjunction (Type (u + 1))).unit.app X.val := by
    change (((extrDiscCutoffIncl h).op.lanAdjunction (Type (u + 1))).homEquiv X.val _) (𝟙 _) = _
    rw [Adjunction.homEquiv_unit]; simp
  have : IsIso ((KappaCondensed.forget c.κ (Type (u + 1))).map
      ((cutoffLeftKanAdjunction h).unit.app X)) := by
    change IsIso ((cutoffLeftKanAdjunction h).unit.app X).hom; rwa [hEq]
  exact isIso_of_fully_faithful (KappaCondensed.forget c.κ (Type (u + 1))) _

/-- `cutoffLeftKan h` is fully faithful on `κ`-condensed sets. -/
noncomputable def cutoffLeftKanFullyFaithful {c c' : CutoffCardinal.{u}} (h : c.κ ≤ c'.κ) :
    (cutoffLeftKan h).FullyFaithful := by
  have := cutoffLeftKanAdjunction_isIso_unit h
  exact (cutoffLeftKanAdjunction h).fullyFaithfulLOfIsIsoUnit

/-- `cutoffLeftKan h` preserves all finite limits on `κ`-condensed sets. -/
theorem cutoffLeftKan_preservesFiniteLimits {c c' : CutoffCardinal.{u}} (h : c.κ ≤ c'.κ) :
    PreservesFiniteLimits (cutoffLeftKan h) := by
  have := kappaCondensedForget_preservesFiniteLimits c.κ
  have := kappaCondensedForget_reflectsFiniteLimits c'.κ
  have := cutoffLeftKanPresheaf_preservesFiniteLimits h
  refine ⟨fun J _ _ ↦ ?_⟩
  have : PreservesLimitsOfShape J
      (cutoffLeftKan h ⋙ KappaCondensed.forget c'.κ (Type (u + 1))) :=
    preservesLimitsOfShape_of_natIso (cutoffLeftKanCompForgetIso h).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves
    (cutoffLeftKan h) (KappaCondensed.forget c'.κ (Type (u + 1)))

/-- **Main Exactness & Full-Faithfulness Comparison**: For strong-limit cutoffs `c.κ ≤ c'.κ`,
left Kan extension `cutoffLeftKan h` is fully faithful, has an invertible adjunction unit,
and preserves all finite limits. -/
theorem kappaCondensed_leftKanExtension_fullyFaithful {c c' : CutoffCardinal.{u}}
    (h : c.κ ≤ c'.κ) :
    Nonempty (cutoffLeftKan h).FullyFaithful ∧
      IsIso (cutoffLeftKanAdjunction h).unit ∧
      PreservesFiniteLimits (cutoffLeftKan h) :=
  ⟨⟨cutoffLeftKanFullyFaithful h⟩, cutoffLeftKanAdjunction_isIso_unit h,
    cutoffLeftKan_preservesFiniteLimits h⟩

/-- Transitivity coherence for left Kan extension along `c₁.κ ≤ c₂.κ ≤ c₃.κ`. -/
noncomputable def cutoffLeftKanCompIso {c₁ c₂ c₃ : CutoffCardinal.{u}}
    (h₁₂ : c₁.κ ≤ c₂.κ) (h₂₃ : c₂.κ ≤ c₃.κ) :
    cutoffLeftKan h₁₂ ⋙ cutoffLeftKan h₂₃ ≅ cutoffLeftKan (h₁₂.trans h₂₃) :=
  (((cutoffLeftKanAdjunction h₁₂).comp (cutoffLeftKanAdjunction h₂₃)).ofNatIsoRight
    (cutoffRestrictCompIso h₁₂ h₂₃ (Type (u + 1)))).leftAdjointUniq
    (cutoffLeftKanAdjunction (h₁₂.trans h₂₃))

/-! ### Section 5: Internal Hom out of `κ`-small spaces & Cutoff Stabilization -/

private abbrev prodProfinite {κ : Cardinal.{u}} (T S : ExtrDiscKappa.{u} κ) : Profinite.{u} :=
  Profinite.of (T.obj × S.obj)

private theorem prodProfinite_card_lt {c : CutoffCardinal.{u}}
    (T S : ExtrDiscKappa.{u} c.κ) : #(prodProfinite T S) < c.κ := by
  change #(T.obj × S.obj) < c.κ; simpa [Cardinal.mk_prod] using c.mul_lt T.property S.property

private noncomputable abbrev prodCoverObj (c : CutoffCardinal.{u})
    (T S : ExtrDiscKappa.{u} c.κ) : ExtrDiscKappa.{u} c.κ :=
  ⟨(prodProfinite T S).presentation,
    profiniteKappaGleasonCover_card_lt c _ (prodProfinite_card_lt T S)⟩

private noncomputable abbrev prodCoverRelSet {κ : Cardinal.{u}} (T S : ExtrDiscKappa.{u} κ) :
    Set ((prodProfinite T S).presentation × (prodProfinite T S).presentation) :=
  { q | Profinite.presentation.π (prodProfinite T S) q.1 =
    Profinite.presentation.π (prodProfinite T S) q.2 }

private instance instCompactSpaceProdCoverRelSet {κ : Cardinal.{u}}
    (T S : ExtrDiscKappa.{u} κ) : CompactSpace (prodCoverRelSet T S) :=
  isCompact_iff_compactSpace.mp (isClosed_eq
    ((Profinite.presentation.π (prodProfinite T S)).hom.hom.continuous.comp continuous_fst)
    ((Profinite.presentation.π (prodProfinite T S)).hom.hom.continuous.comp
      continuous_snd)).isCompact

private noncomputable abbrev prodCoverRelProfinite {κ : Cardinal.{u}}
    (T S : ExtrDiscKappa.{u} κ) : Profinite.{u} := Profinite.of (prodCoverRelSet T S)

private theorem prodCoverRelProfinite_card_lt (c : CutoffCardinal.{u})
    (T S : ExtrDiscKappa.{u} c.κ) : #(prodCoverRelProfinite T S) < c.κ := by
  have hQ := profiniteKappaGleasonCover_card_lt c _ (prodProfinite_card_lt T S)
  exact lt_of_le_of_lt (Cardinal.mk_subtype_le _)
    (by simpa [Cardinal.mk_prod] using c.mul_lt hQ hQ)

private noncomputable abbrev prodCoverRelObj (c : CutoffCardinal.{u})
    (T S : ExtrDiscKappa.{u} c.κ) : ExtrDiscKappa.{u} c.κ :=
  ⟨(prodCoverRelProfinite T S).presentation,
    profiniteKappaGleasonCover_card_lt c _ (prodCoverRelProfinite_card_lt c T S)⟩

private noncomputable def prodCoverProj₁ (c : CutoffCardinal.{u})
    (T S : ExtrDiscKappa.{u} c.κ) : prodCoverRelObj c T S ⟶ prodCoverObj c T S :=
  extrDiscHom (fun r ↦ ((Profinite.presentation.π (prodCoverRelProfinite T S) r).1).1)
    (continuous_fst.comp (continuous_subtype_val.comp
      (Profinite.presentation.π (prodCoverRelProfinite T S)).hom.hom.continuous))

private noncomputable def prodCoverProj₂ (c : CutoffCardinal.{u})
    (T S : ExtrDiscKappa.{u} c.κ) : prodCoverRelObj c T S ⟶ prodCoverObj c T S :=
  extrDiscHom (fun r ↦ ((Profinite.presentation.π (prodCoverRelProfinite T S) r).1).2)
    (continuous_snd.comp (continuous_subtype_val.comp
      (Profinite.presentation.π (prodCoverRelProfinite T S)).hom.hom.continuous))

private theorem eq_of_same_prodCover_proj {c : CutoffCardinal.{u}}
    {W T S : ExtrDiscKappa.{u} c.κ} {X : KappaCondensed.{u} c.κ (Type (u + 1))}
    (l₁ l₂ : W ⟶ prodCoverObj c T S)
    (hl : ∀ w : W.obj, Profinite.presentation.π (prodProfinite T S) (l₁.hom w) =
      Profinite.presentation.π (prodProfinite T S) (l₂.hom w))
    (x : X.val.obj (op (prodCoverObj c T S)))
    (hx : X.val.map (prodCoverProj₁ c T S).op x = X.val.map (prodCoverProj₂ c T S).op x) :
    X.val.map l₁.op x = X.val.map l₂.op x := by
  let R := prodCoverRelProfinite T S
  let φR : Stonean.toProfinite.obj W.obj ⟶ R := CompHausLike.ofHom _
    ⟨fun w ↦ ⟨(l₁.hom w, l₂.hom w), hl w⟩,
      (l₁.hom.hom.hom.continuous.prodMk l₂.hom.hom.hom.continuous).subtype_mk hl⟩
  let m : W ⟶ prodCoverRelObj c T S :=
    extrDiscHomOfProfinite (Profinite.lift φR (Profinite.presentation.π R))
  have hlift := Profinite.lift_lifts φR (Profinite.presentation.π R)
  have hm₁ : m ≫ prodCoverProj₁ c T S = l₁ := by
    apply ObjectProperty.hom_ext; ext w
    exact congrArg (fun p ↦ p.1.1) (ConcreteCategory.congr_hom hlift w)
  have hm₂ : m ≫ prodCoverProj₂ c T S = l₂ := by
    apply ObjectProperty.hom_ext; ext w
    exact congrArg (fun p ↦ p.1.2) (ConcreteCategory.congr_hom hlift w)
  rw [← hm₁, ← hm₂, ← presheaf_map_comp_apply, ← presheaf_map_comp_apply, hx]

/-- Section-level carrier of the internal Hom `[S, X](T)` via Gleason-cover descent on `T × S`. -/
noncomputable def kappaInternalHomObj (c : CutoffCardinal.{u})
    (S T : ExtrDiscKappa.{u} c.κ) (X : KappaCondensed.{u} c.κ (Type (u + 1))) : Type (u + 1) :=
  { x : X.val.obj (op (prodCoverObj c T S)) //
    X.val.map (prodCoverProj₁ c T S).op x = X.val.map (prodCoverProj₂ c T S).op x }

private noncomputable def prodCoverMapBase (c : CutoffCardinal.{u})
    {T₁ T₂ : ExtrDiscKappa.{u} c.κ} (S : ExtrDiscKappa.{u} c.κ) (f : T₁ ⟶ T₂) :
    Stonean.toProfinite.obj (prodCoverObj c T₁ S).obj ⟶ prodProfinite T₂ S :=
  let π₁ := Profinite.presentation.π (prodProfinite T₁ S)
  CompHausLike.ofHom _ ⟨fun q ↦ (f.hom (π₁ q).1, (π₁ q).2),
    (f.hom.hom.hom.continuous.comp (continuous_fst.comp π₁.hom.hom.continuous)).prodMk
      (continuous_snd.comp π₁.hom.hom.continuous)⟩

private noncomputable def prodCoverMap (c : CutoffCardinal.{u})
    {T₁ T₂ : ExtrDiscKappa.{u} c.κ} (S : ExtrDiscKappa.{u} c.κ) (f : T₁ ⟶ T₂) :
    prodCoverObj c T₁ S ⟶ prodCoverObj c T₂ S :=
  extrDiscHomOfProfinite
    (Profinite.lift (prodCoverMapBase c S f) (Profinite.presentation.π (prodProfinite T₂ S)))

private theorem prodCoverMap_proj (c : CutoffCardinal.{u})
    {T₁ T₂ : ExtrDiscKappa.{u} c.κ} (S : ExtrDiscKappa.{u} c.κ) (f : T₁ ⟶ T₂)
    (q : (prodCoverObj c T₁ S).obj) :
    Profinite.presentation.π (prodProfinite T₂ S) ((prodCoverMap c S f).hom q) =
      (f.hom (Profinite.presentation.π (prodProfinite T₁ S) q).1,
        (Profinite.presentation.π (prodProfinite T₁ S) q).2) :=
  ConcreteCategory.congr_hom (Profinite.lift_lifts (prodCoverMapBase c S f)
    (Profinite.presentation.π (prodProfinite T₂ S))) q

/-- Underlying presheaf of the internal Hom `[S, X]` on `ExtrDiscKappa c.κ`. -/
noncomputable def kappaInternalHomPresheaf (c : CutoffCardinal.{u})
    (S : ExtrDiscKappa.{u} c.κ) (X : KappaCondensed.{u} c.κ (Type (u + 1))) :
    (ExtrDiscKappa.{u} c.κ)ᵒᵖ ⥤ Type (u + 1) where
  obj T := kappaInternalHomObj c S T.unop X
  map {T₂ T₁} f := TypeCat.ofHom fun x ↦
    ⟨X.val.map (prodCoverMap c S f.unop).op x.1, by
      rw [presheaf_map_comp_apply, presheaf_map_comp_apply]
      refine eq_of_same_prodCover_proj (prodCoverProj₁ c T₁.unop S ≫ prodCoverMap c S f.unop)
        (prodCoverProj₂ c T₁.unop S ≫ prodCoverMap c S f.unop) (fun r ↦ ?_) x.1 x.2
      change Profinite.presentation.π _ ((prodCoverMap c S f.unop).hom _) =
        Profinite.presentation.π _ ((prodCoverMap c S f.unop).hom _)
      rw [prodCoverMap_proj, prodCoverMap_proj]
      exact congrArg (fun p : T₁.unop.obj × S.obj ↦ (f.unop.hom p.1, p.2))
        (Profinite.presentation.π (prodCoverRelProfinite T₁.unop S) r).2⟩
  map_id T := by
    ext x; apply Subtype.ext
    have hEq := eq_of_same_prodCover_proj (prodCoverMap c S (𝟙 T.unop))
      (𝟙 (prodCoverObj c T.unop S))
      (fun _ ↦ by rw [prodCoverMap_proj]; exact Prod.ext rfl rfl) x.1 x.2
    rw [op_id, X.val.map_id] at hEq; exact hEq
  map_comp {T₃ T₂ T₁} g f := by
    ext x; apply Subtype.ext
    change X.val.map _ _ = X.val.map (prodCoverMap c S f.unop).op
      (X.val.map (prodCoverMap c S g.unop).op x.1)
    rw [presheaf_map_comp_apply]
    refine eq_of_same_prodCover_proj (prodCoverMap c S (f.unop ≫ g.unop))
      (prodCoverMap c S f.unop ≫ prodCoverMap c S g.unop) (fun q ↦ ?_) x.1 x.2
    change Profinite.presentation.π _ ((prodCoverMap c S (f.unop ≫ g.unop)).hom q) =
      Profinite.presentation.π _ ((prodCoverMap c S g.unop).hom ((prodCoverMap c S f.unop).hom q))
    rw [prodCoverMap_proj, prodCoverMap_proj, prodCoverMap_proj]; rfl

private theorem isClopen_extremallyDisconnected {X : Type u} [TopologicalSpace X]
    [ExtremallyDisconnected X] {U : Set X} (hU : IsClopen U) : ExtremallyDisconnected U :=
  ⟨fun V hV ↦ by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image V]
    exact (ExtremallyDisconnected.open_closure _
      (hU.isOpen.isOpenMap_subtype_val _ hV)).preimage continuous_subtype_val⟩

private noncomputable def binCoprodCoverProj (c : CutoffCardinal.{u})
    (S T₁ T₂ : ExtrDiscKappa.{u} c.κ) :
    Stonean.toProfinite.obj
      (extrDiscKappaBinCoprod c (prodCoverObj c T₁ S) (prodCoverObj c T₂ S)).obj ⟶
      prodProfinite (extrDiscKappaBinCoprod c T₁ T₂) S :=
  let P₁ := prodProfinite T₁ S; let P₂ := prodProfinite T₂ S
  CompHausLike.ofHom _ ⟨fun
      | ⟨true, q⟩ => (⟨true, (Profinite.presentation.π P₁ q).1⟩, (Profinite.presentation.π P₁ q).2)
      | ⟨false, q⟩ => (⟨false, (Profinite.presentation.π P₂ q).1⟩,
          (Profinite.presentation.π P₂ q).2),
    continuous_sigma fun
      | true => ((continuous_sigmaMk (σ := fun b : Bool ↦ (cond b T₁.obj T₂.obj : Stonean.{u}))
          ).comp (continuous_fst.comp (Profinite.presentation.π P₁).hom.hom.continuous)).prodMk
          (continuous_snd.comp (Profinite.presentation.π P₁).hom.hom.continuous)
      | false => ((continuous_sigmaMk (σ := fun b : Bool ↦ (cond b T₁.obj T₂.obj : Stonean.{u}))
          ).comp (continuous_fst.comp (Profinite.presentation.π P₂).hom.hom.continuous)).prodMk
          (continuous_snd.comp (Profinite.presentation.π P₂).hom.hom.continuous)⟩

private theorem binCoprodCoverProj_true (c : CutoffCardinal.{u})
    (S T₁ T₂ : ExtrDiscKappa.{u} c.κ) (q : (prodCoverObj c T₁ S).obj) :
    binCoprodCoverProj c S T₁ T₂ ⟨true, q⟩ =
      (⟨true, (Profinite.presentation.π (prodProfinite T₁ S) q).1⟩,
        (Profinite.presentation.π (prodProfinite T₁ S) q).2) := rfl

private theorem binCoprodCoverProj_false (c : CutoffCardinal.{u})
    (S T₁ T₂ : ExtrDiscKappa.{u} c.κ) (q : (prodCoverObj c T₂ S).obj) :
    binCoprodCoverProj c S T₁ T₂ ⟨false, q⟩ =
      (⟨false, (Profinite.presentation.π (prodProfinite T₂ S) q).1⟩,
        (Profinite.presentation.π (prodProfinite T₂ S) q).2) := rfl

private def factorBinCoprod {c : CutoffCardinal.{u}} {W Q₁ Q₂ : ExtrDiscKappa.{u} c.κ}
    (b0 : Bool) (a : W ⟶ extrDiscKappaBinCoprod c Q₁ Q₂)
    (ha : ∀ w : W.obj, (a.hom w).1 = b0) :
    { f : W ⟶ cond b0 Q₁ Q₂ //
      a = f ≫ match b0 with
        | true => extrDiscKappaBinCoprodInl c Q₁ Q₂
        | false => extrDiscKappaBinCoprodInr c Q₁ Q₂ } := by
  cases b0 with
  | true =>
    let g : W.obj → Q₁.obj := fun w ↦ cast (congrArg
      (fun b : Bool ↦ ((cond b Q₁.obj Q₂.obj : Stonean.{u}) : Type u)) (ha w)) (a.hom w).2
    have hmk : ∀ w, (⟨true, g w⟩ : Σ b : Bool, (cond b Q₁.obj Q₂.obj : Stonean.{u})) = a.hom w :=
      fun w ↦ Sigma.ext (ha w).symm (cast_heq _ _)
    have hg : Continuous g := (Topology.IsEmbedding.sigmaMk (i := true)
      (σ := fun b : Bool ↦ (cond b Q₁.obj Q₂.obj : Stonean.{u}))).continuous_iff.mpr
      (by rw [show Sigma.mk true ∘ g = a.hom from funext hmk]; exact a.hom.hom.hom.continuous)
    exact ⟨extrDiscHom g hg, by apply ObjectProperty.hom_ext; ext w; exact (hmk w).symm⟩
  | false =>
    let g : W.obj → Q₂.obj := fun w ↦ cast (congrArg
      (fun b : Bool ↦ ((cond b Q₁.obj Q₂.obj : Stonean.{u}) : Type u)) (ha w)) (a.hom w).2
    have hmk : ∀ w, (⟨false, g w⟩ : Σ b : Bool, (cond b Q₁.obj Q₂.obj : Stonean.{u})) = a.hom w :=
      fun w ↦ Sigma.ext (ha w).symm (cast_heq _ _)
    have hg : Continuous g := (Topology.IsEmbedding.sigmaMk (i := false)
      (σ := fun b : Bool ↦ (cond b Q₁.obj Q₂.obj : Stonean.{u}))).continuous_iff.mpr
      (by rw [show Sigma.mk false ∘ g = a.hom from funext hmk]; exact a.hom.hom.hom.continuous)
    exact ⟨extrDiscHom g hg, by apply ObjectProperty.hom_ext; ext w; exact (hmk w).symm⟩

private theorem eq_on_binCoprod_of_same_proj {c : CutoffCardinal.{u}}
    {S T₁ T₂ : ExtrDiscKappa.{u} c.κ} {X : KappaCondensed.{u} c.κ (Type (u + 1))}
    (x₁ : kappaInternalHomObj c S T₁ X) (x₂ : kappaInternalHomObj c S T₂ X)
    (x12 : X.val.obj (op (extrDiscKappaBinCoprod c (prodCoverObj c T₁ S) (prodCoverObj c T₂ S))))
    (hx1 : X.val.map (extrDiscKappaBinCoprodInl c _ _).op x12 = x₁.1)
    (hx2 : X.val.map (extrDiscKappaBinCoprodInr c _ _).op x12 = x₂.1) {W : ExtrDiscKappa.{u} c.κ}
    (a b : W ⟶ extrDiscKappaBinCoprod c (prodCoverObj c T₁ S) (prodCoverObj c T₂ S))
    (hab : ∀ w : W.obj,
      binCoprodCoverProj c S T₁ T₂ (a.hom w) = binCoprodCoverProj c S T₁ T₂ (b.hom w)) :
    X.val.map a.op x12 = X.val.map b.op x12 := by
  have hfc : Continuous (fun w : W.obj ↦ (a.hom w).1) :=
    (continuous_sigma fun (_ : Bool) ↦ continuous_const).comp a.hom.hom.hom.continuous
  let U (b0 : Bool) : Set W.obj := { w | (a.hom w).1 = b0 }
  have hU (b0 : Bool) : IsClopen (U b0) :=
    ⟨isClosed_eq hfc continuous_const, (isOpen_discrete ({b0} : Set Bool)).preimage hfc⟩
  have (b0 : Bool) : CompactSpace (U b0) := isCompact_iff_compactSpace.mp (hU b0).isClosed.isCompact
  have (b0 : Bool) : ExtremallyDisconnected (U b0) := isClopen_extremallyDisconnected (hU b0)
  let Wb (b0 : Bool) : ExtrDiscKappa.{u} c.κ :=
    ⟨Stonean.of (U b0), lt_of_le_of_lt (Cardinal.mk_subtype_le _) W.property⟩
  let ib (b0 : Bool) : Wb b0 ⟶ W := extrDiscHom Subtype.val continuous_subtype_val
  let eqv : (extrDiscKappaBinCoprod c (Wb true) (Wb false)).obj ≃ W.obj :=
    ⟨fun ⟨b, x⟩ ↦ match b, x with | true, x => x.1 | false, x => x.1,
     fun w ↦ if h : (a.hom w).1 = true then ⟨true, ⟨w, h⟩⟩
       else ⟨false, ⟨w, Bool.eq_false_iff.mpr h⟩⟩,
     fun ⟨b, x⟩ ↦ by cases b with
       | true => have hx : (a.hom x.1).1 = true := x.2; simp [hx]; rfl
       | false => have hx : (a.hom x.1).1 = false := x.2; simp [hx]; rfl,
     fun w ↦ by by_cases h : (a.hom w).1 = true <;> simp [h]⟩
  have heqv_cont : Continuous eqv :=
    continuous_sigma fun | true => continuous_subtype_val | false => continuous_subtype_val
  let eW : extrDiscKappaBinCoprod c (Wb true) (Wb false) ≅ W :=
    ⟨extrDiscHom eqv heqv_cont,
     extrDiscHom eqv.symm (heqv_cont.homeoOfEquivCompactToT2 (f := eqv)).symm.continuous,
     by apply ObjectProperty.hom_ext; ext x; exact eqv.left_inv x,
     by apply ObjectProperty.hom_ext; ext w; exact eqv.right_inv w⟩
  have : PreservesLimitsOfShape (Discrete WalkingPair) X.val :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence walkingPairEquivFin2.symm) X.val
  have hfst_eq : ∀ w : W.obj, (a.hom w).1 = (b.hom w).1 := fun w ↦ by
    have hEqw := congrArg (fun p ↦ p.1.1) (hab w)
    rcases ha : a.hom w with ⟨ba, qa⟩; rcases hb : b.hom w with ⟨bb, qb⟩; rw [ha, hb] at hEqw
    cases ba <;> cases bb
    · rfl
    · rw [binCoprodCoverProj_false, binCoprodCoverProj_true] at hEqw; cases hEqw
    · rw [binCoprodCoverProj_true, binCoprodCoverProj_false] at hEqw; cases hEqw
    · rfl
  apply (X.val.mapIso eW.op).toEquiv.injective
  apply (Types.isLimitEquivSections
    (isLimitOfPreserves X.val (extrDiscKappaBinCoprodOpIsLimit c (Wb true) (Wb false)))).injective
  ext ⟨j⟩; cases j with
  | left =>
    have hli : extrDiscKappaBinCoprodInl c (Wb true) (Wb false) ≫ eW.hom = ib true := by
      apply ObjectProperty.hom_ext; rfl
    change X.val.map (extrDiscKappaBinCoprodInl c _ _).op (X.val.map eW.hom.op _) =
      X.val.map (extrDiscKappaBinCoprodInl c _ _).op (X.val.map eW.hom.op _)
    rw [presheaf_map_comp_apply, presheaf_map_comp_apply,
      presheaf_map_comp_apply, presheaf_map_comp_apply, hli]
    obtain ⟨a₁, ha₁⟩ := factorBinCoprod true (ib true ≫ a) (fun w ↦ w.2)
    obtain ⟨b₁, hb₁⟩ := factorBinCoprod true (ib true ≫ b) (fun w ↦ (hfst_eq w.1).symm.trans w.2)
    rw [ha₁, hb₁, ← presheaf_map_comp_apply, ← presheaf_map_comp_apply, hx1]
    refine eq_of_same_prodCover_proj a₁ b₁ (fun w ↦ ?_) x₁.1 x₁.2
    have hEqw := hab w.1
    rw [show a.hom w.1 = ⟨true, a₁.hom w⟩ from ConcreteCategory.congr_hom (congrArg
        InducedCategory.Hom.hom ha₁) w,
      show b.hom w.1 = ⟨true, b₁.hom w⟩ from ConcreteCategory.congr_hom (congrArg
        InducedCategory.Hom.hom hb₁) w, binCoprodCoverProj_true, binCoprodCoverProj_true] at hEqw
    rcases Prod.mk.inj hEqw with ⟨h1, h2⟩; exact Prod.ext (eq_of_heq (Sigma.ext_iff.mp h1).2) h2
  | right =>
    have hri : extrDiscKappaBinCoprodInr c (Wb true) (Wb false) ≫ eW.hom = ib false := by
      apply ObjectProperty.hom_ext; rfl
    change X.val.map (extrDiscKappaBinCoprodInr c _ _).op (X.val.map eW.hom.op _) =
      X.val.map (extrDiscKappaBinCoprodInr c _ _).op (X.val.map eW.hom.op _)
    rw [presheaf_map_comp_apply, presheaf_map_comp_apply,
      presheaf_map_comp_apply, presheaf_map_comp_apply, hri]
    obtain ⟨a₂, ha₂⟩ := factorBinCoprod false (ib false ≫ a) (fun w ↦ w.2)
    obtain ⟨b₂, hb₂⟩ := factorBinCoprod false (ib false ≫ b) (fun w ↦ (hfst_eq w.1).symm.trans w.2)
    rw [ha₂, hb₂, ← presheaf_map_comp_apply, ← presheaf_map_comp_apply, hx2]
    refine eq_of_same_prodCover_proj a₂ b₂ (fun w ↦ ?_) x₂.1 x₂.2
    have hEqw := hab w.1
    rw [show a.hom w.1 = ⟨false, a₂.hom w⟩ from ConcreteCategory.congr_hom (congrArg
        InducedCategory.Hom.hom ha₂) w,
      show b.hom w.1 = ⟨false, b₂.hom w⟩ from ConcreteCategory.congr_hom (congrArg
        InducedCategory.Hom.hom hb₂) w, binCoprodCoverProj_false, binCoprodCoverProj_false] at hEqw
    rcases Prod.mk.inj hEqw with ⟨h1, h2⟩; exact Prod.ext (eq_of_heq (Sigma.ext_iff.mp h1).2) h2

/-- `kappaInternalHomPresheaf c S X` preserves finite products. -/
theorem kappaInternalHomPresheaf_preservesFiniteProducts (c : CutoffCardinal.{u})
    (S : ExtrDiscKappa.{u} c.κ) (X : KappaCondensed.{u} c.κ (Type (u + 1))) :
    PreservesFiniteProducts (kappaInternalHomPresheaf c S X) := by
  have := extrDiscKappa_hasFiniteCoproducts c
  have : HasFiniteProducts (ExtrDiscKappa.{u} c.κ)ᵒᵖ := inferInstance
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (kappaInternalHomPresheaf c S X) := by
    have hTermC := IsInitial.op _ (extrDiscKappaEmptyIsInitial c)
    have : PreservesLimitsOfShape (Discrete.{0} PEmpty) X.val :=
      preservesLimitsOfShape_of_equiv (Discrete.equivalence finZeroEquiv') X.val
    have hEQ : IsEmpty (prodCoverObj c (extrDiscKappaEmpty c) S).obj :=
      ⟨fun u ↦ PEmpty.elim (Profinite.presentation.π (prodProfinite (extrDiscKappaEmpty c) S) u).1⟩
    have hEQ' : IsEmpty (prodCoverRelObj c (extrDiscKappaEmpty c) S).obj :=
      ⟨fun r ↦ hEQ.elim ((prodCoverProj₁ c (extrDiscKappaEmpty c) S).hom r)⟩
    have hXQ := (hTermC.isTerminalObj X.val _).ofIso (X.val.mapIso (extrDiscKappaIsoEmpty _ hEQ).op)
    have hXQ' :=
      (hTermC.isTerminalObj X.val _).ofIso (X.val.mapIso (extrDiscKappaIsoEmpty _ hEQ').op)
    exact preservesEmptyLimits_of_isTerminal _ hTermC ((Types.isTerminalEquivUnique _).symm
      ⟨⟨⟨(Types.isTerminalEquivUnique _ hXQ).default, ((Types.isTerminalEquivUnique _ hXQ').uniq
        _).trans ((Types.isTerminalEquivUnique _ hXQ').uniq _).symm⟩⟩,
        fun a ↦ Subtype.ext ((Types.isTerminalEquivUnique _ hXQ).uniq a.1)⟩)
  have : PreservesLimitsOfShape (Discrete WalkingPair) (kappaInternalHomPresheaf c S X) := by
    refine ⟨fun {K} ↦ ?_⟩
    let T₁ := (K.obj ⟨WalkingPair.left⟩).unop; let T₂ := (K.obj ⟨WalkingPair.right⟩).unop
    let G := kappaInternalHomPresheaf c S X
    have hIsoK : pair (op T₁) (op T₂) ≅ K :=
      Discrete.natIso fun j ↦ by rcases j with ⟨_ | _⟩ <;> exact Iso.refl _
    suffices PreservesLimit (pair (op T₁) (op T₂)) G from preservesLimit_of_iso_diagram G hIsoK
    let T := extrDiscKappaBinCoprod c T₁ T₂
    let inlT := extrDiscKappaBinCoprodInl c T₁ T₂; let inrT := extrDiscKappaBinCoprodInr c T₁ T₂
    refine preservesLimit_of_preserves_limit_cone (extrDiscKappaBinCoprodOpIsLimit c T₁ T₂)
      ((isLimitMapConeBinaryFanEquiv G _ _).symm ?_)
    let Q := prodCoverObj c T S; let Q₁ := prodCoverObj c T₁ S; let Q₂ := prodCoverObj c T₂ S
    let Q12 := extrDiscKappaBinCoprod c Q₁ Q₂
    let inlQ := extrDiscKappaBinCoprodInl c Q₁ Q₂; let inrQ := extrDiscKappaBinCoprodInr c Q₁ Q₂
    let P := prodProfinite T S; let P₁ := prodProfinite T₁ S; let P₂ := prodProfinite T₂ S
    let π12 := binCoprodCoverProj c S T₁ T₂
    have : Epi π12 := by
      rw [Profinite.epi_iff_surjective]; rintro ⟨⟨b, tb⟩, s⟩; cases b with
      | true =>
        obtain ⟨q₁, hq₁⟩ := (Profinite.epi_iff_surjective _).mp
          (Profinite.presentation.epi_π P₁) (tb, s)
        exact ⟨inlQ.hom q₁, by change (inlT.hom (Profinite.presentation.π P₁ q₁).1,
          (Profinite.presentation.π P₁ q₁).2) = (inlT.hom tb, s); rw [hq₁]⟩
      | false =>
        obtain ⟨q₂, hq₂⟩ := (Profinite.epi_iff_surjective _).mp
          (Profinite.presentation.epi_π P₂) (tb, s)
        exact ⟨inrQ.hom q₂, by change (inrT.hom (Profinite.presentation.π P₂ q₂).1,
          (Profinite.presentation.π P₂ q₂).2) = (inrT.hom tb, s); rw [hq₂]⟩
    let l : Q ⟶ Q12 := extrDiscHomOfProfinite (Profinite.lift (Profinite.presentation.π P) π12)
    let r : Q12 ⟶ Q := extrDiscHomOfProfinite (Profinite.lift π12 (Profinite.presentation.π P))
    have hl := Profinite.lift_lifts (Profinite.presentation.π P) π12
    have hr := Profinite.lift_lifts π12 (Profinite.presentation.π P)
    have : PreservesLimitsOfShape (Discrete WalkingPair) X.val :=
      preservesLimitsOfShape_of_equiv (Discrete.equivalence walkingPairEquivFin2.symm) X.val
    have hXbin := isLimitOfPreserves X.val (extrDiscKappaBinCoprodOpIsLimit c Q₁ Q₂)
    let mkX12 : G.obj (op T₁) → G.obj (op T₂) → X.val.obj (op Q12) := fun x₁ x₂ ↦
      (Types.isLimitEquivSections hXbin).symm (mkPairSection X.val x₁.1 x₂.1)
    have hmk1 : ∀ x₁ x₂, X.val.map inlQ.op (mkX12 x₁ x₂) = x₁.1 := fun _ _ ↦ congrFun
      (congrArg Subtype.val ((Types.isLimitEquivSections hXbin).apply_symm_apply _)) ⟨.left⟩
    have hmk2 : ∀ x₁ x₂, X.val.map inrQ.op (mkX12 x₁ x₂) = x₂.1 := fun _ _ ↦ congrFun
      (congrArg Subtype.val ((Types.isLimitEquivSections hXbin).apply_symm_apply _)) ⟨.right⟩
    let back : G.obj (op T₁) × G.obj (op T₂) → G.obj (op T) := fun ⟨x₁, x₂⟩ ↦
      ⟨X.val.map l.op (mkX12 x₁ x₂), by
        rw [presheaf_map_comp_apply, presheaf_map_comp_apply]
        exact eq_on_binCoprod_of_same_proj x₁ x₂ (mkX12 x₁ x₂) (hmk1 x₁ x₂) (hmk2 x₁ x₂)
          (prodCoverProj₁ c T S ≫ l) (prodCoverProj₂ c T S ≫ l) fun w ↦
            (ConcreteCategory.congr_hom hl ((prodCoverProj₁ c T S).hom w)).trans
              ((Profinite.presentation.π (prodCoverRelProfinite T S) w).2.trans
                (ConcreteCategory.congr_hom hl ((prodCoverProj₂ c T S).hom w)).symm)⟩
    refine isLimitBinaryFanOfBijective (G.map inlT.op) (G.map inrT.op)
      (Function.bijective_iff_has_inverse.mpr ⟨back, ?_, ?_⟩)
    · intro y; apply Subtype.ext
      have hx12 : X.val.map r.op y.1 = mkX12 (G.map inlT.op y) (G.map inrT.op y) := by
        apply (Types.isLimitEquivSections hXbin).injective
        rw [(Types.isLimitEquivSections hXbin).apply_symm_apply]; ext ⟨j⟩; cases j with
        | left =>
          change X.val.map inlQ.op _ = _; rw [presheaf_map_comp_apply]
          exact eq_of_same_prodCover_proj (inlQ ≫ r) (prodCoverMap c S inlT)
            (fun _ ↦ by rw [prodCoverMap_proj]; exact ConcreteCategory.congr_hom hr _) y.1 y.2
        | right =>
          change X.val.map inrQ.op _ = _; rw [presheaf_map_comp_apply]
          exact eq_of_same_prodCover_proj (inrQ ≫ r) (prodCoverMap c S inrT)
            (fun _ ↦ by rw [prodCoverMap_proj]; exact ConcreteCategory.congr_hom hr _) y.1 y.2
      change X.val.map l.op (mkX12 _ _) = y.1; rw [← hx12, presheaf_map_comp_apply]
      have hEq := eq_of_same_prodCover_proj (l ≫ r) (𝟙 Q) (fun q ↦
        (ConcreteCategory.congr_hom hr (l.hom q)).trans (ConcreteCategory.congr_hom hl q)) y.1 y.2
      rw [op_id, X.val.map_id] at hEq; exact hEq
    · rintro ⟨x₁, x₂⟩; apply Prod.ext <;> apply Subtype.ext
      · change X.val.map (prodCoverMap c S inlT).op (X.val.map l.op _) = x₁.1
        rw [presheaf_map_comp_apply, ← hmk1 x₁ x₂]
        exact eq_on_binCoprod_of_same_proj x₁ x₂ (mkX12 x₁ x₂) (hmk1 x₁ x₂) (hmk2 x₁ x₂)
          (prodCoverMap c S inlT ≫ l) inlQ fun q₁ ↦
            (ConcreteCategory.congr_hom hl _).trans (prodCoverMap_proj c S inlT q₁)
      · change X.val.map (prodCoverMap c S inrT).op (X.val.map l.op _) = x₂.1
        rw [presheaf_map_comp_apply, ← hmk2 x₁ x₂]
        exact eq_on_binCoprod_of_same_proj x₁ x₂ (mkX12 x₁ x₂) (hmk1 x₁ x₂) (hmk2 x₁ x₂)
          (prodCoverMap c S inrT ≫ l) inrQ fun q₂ ↦
            (ConcreteCategory.congr_hom hl _).trans (prodCoverMap_proj c S inrT q₂)
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-- Internal Hom `[S, X]` of `κ`-condensed sets out of a `κ`-small Stonean space `S`. -/
noncomputable def kappaInternalHom (c : CutoffCardinal.{u})
    (S : ExtrDiscKappa.{u} c.κ) (X : KappaCondensed.{u} c.κ (Type (u + 1))) :
    KappaCondensed.{u} c.κ (Type (u + 1)) :=
  ⟨kappaInternalHomPresheaf c S X, kappaInternalHomPresheaf_preservesFiniteProducts c S X⟩

/-- Restriction along `c.κ ≤ c'.κ` commutes with internal Hom out of `c.κ`-small spaces. -/
noncomputable def cutoffRestrictKappaInternalHomIso {c c' : CutoffCardinal.{u}}
    (h : c.κ ≤ c'.κ) (S : ExtrDiscKappa.{u} c.κ)
    (Y : KappaCondensed.{u} c'.κ (Type (u + 1))) :
    (cutoffRestrict h (Type (u + 1))).obj (kappaInternalHom c' ((extrDiscCutoffIncl h).obj S) Y) ≅
      kappaInternalHom c S ((cutoffRestrict h (Type (u + 1))).obj Y) :=
  KappaCondensed.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by ext; apply Subtype.ext; rfl))

/-- Natural equivalence of sections on `c.κ`-small test objects under left Kan extension. -/
noncomputable def cutoffLeftKanEvalEquiv {c c' : CutoffCardinal.{u}} (h : c.κ ≤ c'.κ)
    (X : KappaCondensed.{u} c.κ (Type (u + 1))) (S : ExtrDiscKappa.{u} c.κ) :
    ((cutoffLeftKan h).obj X).val.obj (op ((extrDiscCutoffIncl h).obj S)) ≃
      X.val.obj (op S) := by
  have := cutoffLeftKanAdjunction_isIso_unit h
  exact ((KappaCondensed.forget c.κ (Type (u + 1))).mapIso
    (asIso ((cutoffLeftKanAdjunction h).unit.app X))).app (op S) |>.toEquiv.symm

/-- Naturality of `cutoffLeftKanEvalEquiv` in morphisms `f : S₁ ⟶ S₂` of `ExtrDiscKappa c.κ`. -/
theorem cutoffLeftKanEvalEquiv_naturality_obj {c c' : CutoffCardinal.{u}} (h : c.κ ≤ c'.κ)
    (X : KappaCondensed.{u} c.κ (Type (u + 1))) {S₁ S₂ : ExtrDiscKappa.{u} c.κ} (f : S₁ ⟶ S₂)
    (x : ((cutoffLeftKan h).obj X).val.obj (op ((extrDiscCutoffIncl h).obj S₂))) :
    cutoffLeftKanEvalEquiv h X S₁
        (((cutoffLeftKan h).obj X).val.map ((extrDiscCutoffIncl h).map f).op x) =
      X.val.map f.op (cutoffLeftKanEvalEquiv h X S₂ x) := by
  have := cutoffLeftKanAdjunction_isIso_unit h
  exact ConcreteCategory.congr_hom
    ((asIso ((cutoffLeftKanAdjunction h).unit.app X)).inv.hom.naturality f.op) x

/-- Internal Hom compatibility with left Kan extension: `[i(S), L_h X](i(T)) ≃ [S, X](T)`. -/
noncomputable def cutoffLeftKanKappaInternalHomEvalEquiv {c c' : CutoffCardinal.{u}}
    (h : c.κ ≤ c'.κ) (S T : ExtrDiscKappa.{u} c.κ)
    (X : KappaCondensed.{u} c.κ (Type (u + 1))) :
    (kappaInternalHom c' ((extrDiscCutoffIncl h).obj S) ((cutoffLeftKan h).obj X)).val.obj
        (op ((extrDiscCutoffIncl h).obj T)) ≃
      (kappaInternalHom c S X).val.obj (op T) := by
  have := cutoffLeftKanAdjunction_isIso_unit h
  let uIso := asIso ((cutoffLeftKanAdjunction h).unit.app X); let Q := prodCoverObj c T S
  let mapSec : ∀ {A B : KappaCondensed.{u} c.κ (Type (u + 1))}, (A ⟶ B) →
      kappaInternalHomObj c S T A → kappaInternalHomObj c S T B := fun η ⟨z, hz⟩ ↦
    ⟨η.hom.app (op Q) z,
      (ConcreteCategory.congr_hom (η.hom.naturality (prodCoverProj₁ c T S).op) z).symm.trans
        ((congrArg (η.hom.app _) hz).trans
          (ConcreteCategory.congr_hom (η.hom.naturality (prodCoverProj₂ c T S).op) z))⟩
  exact ((((KappaCondensed.forget c.κ (Type (u + 1))).mapIso
    (cutoffRestrictKappaInternalHomIso h S ((cutoffLeftKan h).obj X))).app (op T)).toEquiv).trans
    { toFun := mapSec uIso.inv, invFun := mapSec uIso.hom
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (ConcreteCategory.congr_hom
        (show uIso.inv.hom.app (op Q) ≫ uIso.hom.hom.app (op Q) = 𝟙 _ from
          congrArg (fun η ↦ η.hom.app (op Q)) uIso.inv_hom_id) y)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (ConcreteCategory.congr_hom
        (show uIso.hom.hom.app (op Q) ≫ uIso.inv.hom.app (op Q) = 𝟙 _ from
          congrArg (fun η ↦ η.hom.app (op Q)) uIso.hom_inv_id) x) }

/-- Restrict an unfiltered `CondensedSet.{u}` to `ExtrDiscKappa c.κ`. -/
noncomputable def condensedSetRestrictKappa (c : CutoffCardinal.{u}) (X : CondensedSet.{u}) :
    KappaCondensed.{u} c.κ (Type (u + 1)) :=
  ⟨(extrDiscKappaForget c.κ).op ⋙ Stonean.toCompHaus.op ⋙ X.obj, by
    let sh : Sheaf (coherentTopology Stonean.{u}) (Type (u + 1)) :=
      ⟨Stonean.toCompHaus.op ⋙ X.obj, Condensed.isSheafStonean X⟩
    have : PreservesFiniteProducts (Stonean.toCompHaus.op ⋙ X.obj) :=
      Condensed.instPreservesFiniteProductsOppositeStoneanObjFunctorIsSheafCoherentTopology sh
    have := extrDiscKappaForget_preservesFiniteCoproducts c
    have := preservesFiniteProducts_op (extrDiscKappaForget c.κ); exact ⟨fun _ ↦ inferInstance⟩⟩

/-- Compatibility of `condensedSetRestrictKappa` across cutoffs `c₁.κ ≤ c₂.κ`. -/
noncomputable def condensedSetRestrictKappaCompat {c₁ c₂ : CutoffCardinal.{u}}
    (h : c₁.κ ≤ c₂.κ) (X : CondensedSet.{u}) :
    (cutoffRestrict h (Type (u + 1))).obj (condensedSetRestrictKappa c₂ X) ≅
      condensedSetRestrictKappa c₁ X :=
  KappaCondensed.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; rfl))

/-- **Filtered Cutoff Colimit & Pyknotic Stabilization Theorem**:
1. Along any chain `c₀.κ ≤ c₁.κ ≤ c₂.κ`, left Kan extensions satisfy transitivity coherence and
   stabilize uniformly on every `c₀.κ`-small space `S`.
2. Every `Y : CondensedSet.{u}` restricts compatibly across cutoffs, and every `S : Stonean.{u}`
   is covered by an uncountable strong-limit cutoff recovering `Y(S)`. -/
theorem filteredCutoffColimit_pyknoticStabilization :
    (∀ {c₀ c₁ c₂ : CutoffCardinal.{u}} (h₀₁ : c₀.κ ≤ c₁.κ) (h₁₂ : c₁.κ ≤ c₂.κ)
        (X : KappaCondensed.{u} c₀.κ (Type (u + 1))) (S : ExtrDiscKappa.{u} c₀.κ),
        Nonempty (((cutoffLeftKan h₁₂).obj ((cutoffLeftKan h₀₁).obj X)) ≅
          (cutoffLeftKan (h₀₁.trans h₁₂)).obj X) ∧
        Nonempty (((cutoffLeftKan h₀₁).obj X).val.obj (op ((extrDiscCutoffIncl h₀₁).obj S)) ≃
          X.val.obj (op S)) ∧
        Nonempty (((cutoffLeftKan (h₀₁.trans h₁₂)).obj X).val.obj
          (op ((extrDiscCutoffIncl (h₀₁.trans h₁₂)).obj S)) ≃ X.val.obj (op S))) ∧
    (∀ (Y : CondensedSet.{u}),
        (∀ {c₁ c₂ : CutoffCardinal.{u}} (h : c₁.κ ≤ c₂.κ),
          Nonempty ((cutoffRestrict h (Type (u + 1))).obj (condensedSetRestrictKappa c₂ Y) ≅
            condensedSetRestrictKappa c₁ Y)) ∧
        (∀ (S : Stonean.{u}), ∃ (c : CutoffCardinal.{u}) (hS : #S < c.κ),
          ℵ₀ < c.κ ∧
          (condensedSetRestrictKappa c Y).val.obj (op ⟨S, hS⟩) =
            Y.obj.obj (op (Stonean.toCompHaus.obj S)))) :=
  ⟨fun h₀₁ h₁₂ X S ↦ ⟨⟨(cutoffLeftKanCompIso h₀₁ h₁₂).app X⟩,
      ⟨cutoffLeftKanEvalEquiv h₀₁ X S⟩, ⟨cutoffLeftKanEvalEquiv (h₀₁.trans h₁₂) X S⟩⟩,
   fun Y ↦ ⟨fun h ↦ ⟨condensedSetRestrictKappaCompat h Y⟩,
      fun S ↦ ⟨cutoffAbove #S, lt_cutoffAbove #S, cutoffAbove_uncountable #S, rfl⟩⟩⟩

/-! ### Section 6: Concrete non-vacuity and separation witnesses -/

/-- The two-point discrete Stonean space `Fin 2` inside `ExtrDiscKappa c.κ`. -/
def extrDiscKappaFin2 (c : CutoffCardinal.{u}) : ExtrDiscKappa.{u} c.κ :=
  extrDiscKappaFinite c (ULift.{u} (Fin 2))

/-- The representable `κ`-condensed set `S ↦ ULift (S ⟶ Fin 2)` of clopen partitions. -/
def kappaCondensedBool (c : CutoffCardinal.{u}) : KappaCondensed.{u} c.κ (Type (u + 1)) :=
  ⟨yoneda.obj (extrDiscKappaFin2 c) ⋙ uliftFunctor.{u + 1, u}, by
    have := extrDiscKappa_hasFiniteCoproducts c
    have : PreservesLimits (yoneda.obj (extrDiscKappaFin2 c)) := inferInstance
    have : PreservesLimits uliftFunctor.{u + 1, u} := inferInstance
    exact ⟨fun _ ↦ inferInstance⟩⟩

/-- `kappaCondensedBool c` is nontrivial at the one-point space. -/
theorem kappaCondensedBool_unit_nontrivial (c : CutoffCardinal.{u}) :
    Nontrivial ((kappaCondensedBool c).val.obj (op (extrDiscKappaUnit c))) :=
  ⟨⟨ULift.up (extrDiscHom (fun _ ↦ ULift.up (0 : Fin 2)) continuous_const),
    ULift.up (extrDiscHom (fun _ ↦ ULift.up (1 : Fin 2)) continuous_const),
    fun hEq ↦ Fin.zero_ne_one (congrArg ULift.down
      (ConcreteCategory.congr_hom (congrArg (fun u ↦ u.down.hom) hEq) PUnit.unit))⟩⟩

/-- Non-vacuity witness on `cutoffAleph0 < cutoffBethOmega` and `kappaCondensedBool`. -/
private theorem kappaCondensed_cutoffComparison_nonvacuous :
    let h := le_of_lt cutoffAleph0_lt_cutoffBethOmega.{u}
    cutoffAleph0.{u}.κ < cutoffBethOmega.{u}.κ ∧
      Nonempty (cutoffLeftKan h).FullyFaithful ∧
      PreservesFiniteLimits (cutoffLeftKan h) ∧
      Nontrivial (((cutoffLeftKan h).obj (kappaCondensedBool cutoffAleph0.{u})).val.obj
        (op ((extrDiscCutoffIncl h).obj (extrDiscKappaUnit cutoffAleph0.{u})))) := by
  let h := le_of_lt cutoffAleph0_lt_cutoffBethOmega.{u}
  have hMain := kappaCondensed_leftKanExtension_fullyFaithful h
  have eUnit := cutoffLeftKanEvalEquiv h (kappaCondensedBool cutoffAleph0.{u})
    (extrDiscKappaUnit cutoffAleph0.{u})
  obtain ⟨x, y, hxy⟩ := kappaCondensedBool_unit_nontrivial cutoffAleph0.{u}
  exact ⟨cutoffAleph0_lt_cutoffBethOmega, hMain.1, hMain.2.2,
    ⟨⟨eUnit.symm x, eUnit.symm y, fun hEq ↦ hxy (eUnit.symm.injective hEq)⟩⟩⟩

/-- The Stone--Čech compactification `β ℕ` as a `Stonean.{u}` space. -/
noncomputable def stoneanBetaNat : Stonean.{u} :=
  (CompHaus.of (Ultrafilter (ULift.{u} ℕ))).toStonean

/-- Negative separation witness: `β ℕ` does NOT lie in `ExtrDiscKappa ℵ₀`. -/
theorem stoneanBetaNat_not_mem_aleph0 :
    ¬ extrDiscKappaProp cutoffAleph0.{u}.κ stoneanBetaNat.{u} := by
  change ¬ #(Ultrafilter (ULift.{u} ℕ)) < ℵ₀
  rw [Cardinal.mk_ultrafilter_of_infinite]; simp only [Cardinal.mk_denumerable, not_lt]
  exact le_of_lt ((Cardinal.cantor ℵ₀).trans (Cardinal.cantor _))

/-- Positive separation witness: `β ℕ` DOES lie in `ExtrDiscKappa (ℶ_ ω)`. -/
theorem stoneanBetaNat_mem_bethOmega :
    extrDiscKappaProp cutoffBethOmega.{u}.κ stoneanBetaNat.{u} := by
  change #(Ultrafilter (ULift.{u} ℕ)) < ℶ_ (ω : Ordinal.{u})
  rw [Cardinal.mk_ultrafilter_of_infinite]; simp only [Cardinal.mk_denumerable]
  have h1 : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u})) =
      ℶ_ (2 : Ordinal.{u}) := by
    have h0 : (2 : Ordinal.{u}) = (0 + 1) + 1 := by norm_num
    rw [h0, Cardinal.beth_add_one, Cardinal.beth_add_one, Cardinal.beth_zero]
  rw [h1]; exact Cardinal.beth_lt_beth.mpr (Ordinal.natCast_lt_omega0 2)

end PaperLib.Condensed.NuclearPyknoticSixFunc
