/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.Condensed.Discrete.Colimit
public import Mathlib.SetTheory.Cardinal.Regular
public import TauCeti.CategoryTheory.Topos.LocallyWeaklyContractible

import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.EffectiveEpi.Extensive
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.FinallySmall
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.CategoryTheory.Sites.Coherent.CoherentTopology
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveColimits
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveTopology
import Mathlib.CategoryTheory.Sites.Coherent.LocallySurjective
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.Point.OfIsCofiltered
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Univ
import Mathlib.Topology.Category.CompHausLike.EffectiveEpi
import Mathlib.Topology.Category.CompHausLike.Limits
import Mathlib.Topology.Category.Profinite.AsLimit
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Closeds

/-!
# Pyknotic Sets, Stonean Projective Generators, Conservative Points, and Universe Change

Foundational site- and topos-theoretic machinery for `κ`-small pyknotic sheaves over an infinite
strong limit cardinal `κ : Cardinal.{u}`, established under standard Lean axioms.

## Main definitions

* `PaperLib.Condensed.QcqsLightPyknotic.KappaCompHaus`,
  `PaperLib.Condensed.QcqsLightPyknotic.KappaProfinite`,
  `PaperLib.Condensed.QcqsLightPyknotic.KappaStonean`: `κ`-small compact Hausdorff, profinite,
  and extremally disconnected sites.
* `PaperLib.Condensed.QcqsLightPyknotic.Pyknotic`,
  `PaperLib.Condensed.QcqsLightPyknotic.PykSet`: categories of `κ`-pyknotic objects and sets.
* `PaperLib.Condensed.QcqsLightPyknotic.pykCompHausYoneda`,
  `PaperLib.Condensed.QcqsLightPyknotic.pykStoneanYoneda`: sheafified Yoneda embeddings into
  `PykSet κ`.
* `PaperLib.Condensed.QcqsLightPyknotic.ClopenNbhd`,
  `PaperLib.Condensed.QcqsLightPyknotic.pyknoticUltrafilterPoint`,
  `PaperLib.Condensed.QcqsLightPyknotic.pyknoticUltrafilterPoints`: clopen-neighborhood poset and
  `(u + 1)`-small family of ultrafilter-germ points on `KappaCompHaus κ`.
* `PaperLib.Condensed.QcqsLightPyknotic.pyknoticExtension`,
  `PaperLib.Condensed.QcqsLightPyknotic.pyknoticRestriction`,
  `PaperLib.Condensed.QcqsLightPyknotic.pyknoticRan`: universe-change adjoint triple along
  `κ ≤ κ'`.

## Main results

* `PaperLib.Condensed.QcqsLightPyknotic.extrDisc_finitarySite_projectiveGenerators`: site
  equivalences across compact Hausdorff, profinite, and Stonean sites, finite-product sheaf
  criterion, and locally weakly contractible projective generators `pykStoneanYoneda.obj S`.
* `PaperLib.Condensed.QcqsLightPyknotic.pyknoticTopos_conservativePoints_ultrafilter`: Deligne's
  enough-points theorem showing `pyknoticUltrafilterPoints κ` is a `(u + 1)`-small conservative
  family of points.
* `PaperLib.Condensed.QcqsLightPyknotic.pyknoticRestriction_preserves_finiteLimitsColim`: exactness
  of `pyknoticRestriction` and `pyknoticExtension`, and full faithfulness of `pyknoticRan`.
* `PaperLib.Condensed.QcqsLightPyknotic.kappaProfinite_asLimit_discrete`,
  `PaperLib.Condensed.QcqsLightPyknotic.kappaProfinite_of_cofilteredLimit_finite`: pro-discrete
  limits and `< κ`-indexed cofiltered limit representability.

## References

* P. Scholze, *Lectures on Condensed Mathematics*, 2019, Lectures 1–2.
* M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale
  des schémas (SGA 4), Tome 1*, Lecture Notes in Math. 269, Springer, 1972,
  `doi:10.1007/bfb0081551`.
* C. Barwick and P. Haine, *Pyknotic objects, I. Basic notions*, `arXiv:1904.09966`, 2019.
-/

public section

universe u v w

open CategoryTheory Limits Opposite CompHausLike Topology TopologicalSpace Cardinal

namespace PaperLib.Condensed.QcqsLightPyknotic

/-! ### 1. Cardinal-Bounded Compact Hausdorff, Profinite, and Stonean Sites -/

section Sites

/-- Cardinality bound predicate selecting `u`-small spaces of cardinality `< κ`. -/
@[expose] def KappaSmall (κ : Cardinal.{u}) : TopCat.{u} → Prop := fun X ↦ #X < κ

lemma kappaSmall_def (κ : Cardinal.{u}) : KappaSmall κ = fun X : TopCat.{u} ↦ #X < κ := rfl
@[simp] lemma kappaSmall_iff (κ : Cardinal.{u}) (X : TopCat.{u}) : KappaSmall κ X ↔ #X < κ :=
  Iff.rfl

/-- Compact Hausdorff spaces of cardinality `< κ`. -/
abbrev KappaCompHaus (κ : Cardinal.{u}) := CompHausLike.{u} (KappaSmall κ)
/-- Profinite spaces of cardinality `< κ`. -/
abbrev KappaProfinite (κ : Cardinal.{u}) :=
  CompHausLike.{u} (fun X : TopCat.{u} ↦ TotallyDisconnectedSpace X ∧ #X < κ)
/-- Extremally disconnected compact Hausdorff spaces of cardinality `< κ`. -/
abbrev KappaStonean (κ : Cardinal.{u}) :=
  CompHausLike.{u} (fun X : TopCat.{u} ↦ ExtremallyDisconnected X ∧ #X < κ)

variable {κ : Cardinal.{u}}

lemma KappaCompHaus.card_lt (X : KappaCompHaus.{u} κ) : #X < κ := X.prop
lemma KappaProfinite.card_lt (X : KappaProfinite.{u} κ) : #X < κ := X.prop.2
lemma KappaStonean.card_lt (X : KappaStonean.{u} κ) : #X < κ := X.prop.2
scoped instance (X : KappaProfinite.{u} κ) : TotallyDisconnectedSpace X := X.prop.1
scoped instance (X : KappaStonean.{u} κ) : ExtremallyDisconnected X := X.prop.1

/-- Constructor for `KappaCompHaus κ` from a compact Hausdorff space with `#X < κ`. -/
@[expose] def KappaCompHaus.of (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (hX : #X < κ) : KappaCompHaus.{u} κ := ⟨TopCat.of X, hX⟩
/-- Constructor for `KappaProfinite κ` from a profinite space with `#X < κ`. -/
@[expose] def KappaProfinite.of (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] (hX : #X < κ) :
    KappaProfinite.{u} κ := ⟨TopCat.of X, inferInstance, hX⟩
/-- Constructor for `KappaStonean κ` from an extremally disconnected space with `#X < κ`. -/
@[expose] def KappaStonean.of (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ExtremallyDisconnected X] (hX : #X < κ) :
    KappaStonean.{u} κ := ⟨TopCat.of X, inferInstance, hX⟩

/-- Canonical fully faithful inclusion `KappaCompHaus κ ⥤ CompHaus`. -/
abbrev kappaCompHausToCompHaus (κ : Cardinal.{u}) : KappaCompHaus.{u} κ ⥤ CompHaus.{u} :=
  compHausLikeToCompHaus _
/-- Canonical fully faithful inclusion `KappaProfinite κ ⥤ Profinite`. -/
abbrev kappaProfiniteToProfinite (κ : Cardinal.{u}) : KappaProfinite.{u} κ ⥤ Profinite.{u} :=
  CompHausLike.toCompHausLike (fun _ h ↦ h.1)
/-- Canonical fully faithful inclusion `KappaProfinite κ ⥤ KappaCompHaus κ`. -/
abbrev kappaProfiniteToCompHaus (κ : Cardinal.{u}) :
    KappaProfinite.{u} κ ⥤ KappaCompHaus.{u} κ := CompHausLike.toCompHausLike (fun _ h ↦ h.2)
/-- Canonical fully faithful inclusion `KappaStonean κ ⥤ Stonean`. -/
abbrev kappaStoneanToStonean (κ : Cardinal.{u}) : KappaStonean.{u} κ ⥤ Stonean.{u} :=
  CompHausLike.toCompHausLike (fun _ h ↦ h.1)
/-- Canonical fully faithful inclusion `KappaStonean κ ⥤ KappaProfinite κ`. -/
abbrev kappaStoneanToProfinite (κ : Cardinal.{u}) :
    KappaStonean.{u} κ ⥤ KappaProfinite.{u} κ :=
  CompHausLike.toCompHausLike fun X h ↦ ⟨let : ExtremallyDisconnected X.toTop := h.1;
    inferInstance, h.2⟩
/-- Canonical fully faithful inclusion `KappaStonean κ ⥤ KappaCompHaus κ`. -/
abbrev kappaStoneanToCompHaus (κ : Cardinal.{u}) : KappaStonean.{u} κ ⥤ KappaCompHaus.{u} κ :=
  CompHausLike.toCompHausLike (fun _ h ↦ h.2)

private abbrev ffComp {P P' : TopCat.{u} → Prop} (h : ∀ X : CompHausLike.{u} P, P X.toTop →
    P' X.toTop) := CompHausLike.fullyFaithfulToCompHausLike h
instance : (kappaCompHausToCompHaus κ).Full := (ffComp _).full
instance : (kappaCompHausToCompHaus κ).Faithful := (ffComp _).faithful
instance : (kappaProfiniteToProfinite κ).Full := (ffComp _).full
instance : (kappaProfiniteToProfinite κ).Faithful := (ffComp _).faithful
instance : (kappaProfiniteToCompHaus κ).Full := (ffComp _).full
instance : (kappaProfiniteToCompHaus κ).Faithful := (ffComp _).faithful
instance : (kappaStoneanToStonean κ).Full := (ffComp _).full
instance : (kappaStoneanToStonean κ).Faithful := (ffComp _).faithful
instance : (kappaStoneanToProfinite κ).Full := (ffComp _).full
instance : (kappaStoneanToProfinite κ).Faithful := (ffComp _).faithful
instance : (kappaStoneanToCompHaus κ).Full := (ffComp _).full
instance : (kappaStoneanToCompHaus κ).Faithful := (ffComp _).faithful

/-- Underlying `KappaCompHaus κ` of a `KappaStonean κ` object. -/
abbrev KappaStonean.toCompHaus (S : KappaStonean.{u} κ) : KappaCompHaus.{u} κ :=
  (kappaStoneanToCompHaus κ).obj S
/-- Underlying `KappaProfinite κ` of a `KappaStonean κ` object. -/
abbrev KappaStonean.toProfinite (S : KappaStonean.{u} κ) : KappaProfinite.{u} κ :=
  (kappaStoneanToProfinite κ).obj S

section InfiniteKappa
variable [hκ : Fact (ℵ₀ ≤ κ)]
private lemma card_punit_lt : #(PUnit.{u + 1}) < κ := by
  simpa using (natCast_lt_aleph0 (n := 1)).trans_le hκ.out

private lemma card_sigma_fin_lt {n : ℕ} (X : Fin n → Type u) (hX : ∀ i, #(X i) < κ) :
    #(Σ i, X i) < κ := by
  induction n with
  | zero => simpa [Cardinal.mk_eq_zero] using aleph0_pos.trans_le hκ.out
  | succ n ih =>
    have e : (Σ i : Fin (n + 1), X i) ≃ X 0 ⊕ (Σ i : Fin n, X i.succ) :=
      ⟨fun | ⟨⟨0, _⟩, x⟩ => Sum.inl x
           | ⟨⟨k + 1, hk⟩, x⟩ => Sum.inr ⟨⟨k, Nat.succ_lt_succ_iff.mp hk⟩, x⟩,
       fun | Sum.inl x => ⟨0, x⟩ | Sum.inr ⟨i, x⟩ => ⟨i.succ, x⟩,
       fun ⟨⟨k, _⟩, _⟩ ↦ by cases k <;> rfl, fun | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl⟩
    rw [Cardinal.mk_congr e, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hκ.out (hX 0) (ih _ fun i ↦ hX i.succ)

private lemma card_sigma_lt_u {α : Type u} [Finite α] (X : α → Type u) (hX : ∀ a, #(X a) < κ) :
    #(Σ a, X a) < κ := by
  have := Fintype.ofFinite α; rw [← Cardinal.mk_congr (Equiv.sigmaCongrLeft
    (Fintype.equivFin α).symm)]; exact card_sigma_fin_lt _ fun _ ↦ hX _

private lemma card_sigma_lt_zero {α : Type} [Finite α] (X : α → Type u) (hX : ∀ a, #(X a) < κ) :
    #(Σ a, X a) < κ := by
  have := Fintype.ofFinite α; rw [← Cardinal.mk_congr (Equiv.sigmaCongrLeft
    (Fintype.equivFin α).symm)]; exact card_sigma_fin_lt _ fun _ ↦ hX _

instance : HasExplicitFiniteCoproducts.{0, u} (KappaSmall κ) :=
  ⟨fun X ↦ ⟨card_sigma_lt_zero (fun a ↦ X a) (fun a ↦ (X a).prop)⟩⟩
instance : HasExplicitFiniteCoproducts.{u, u} (KappaSmall κ) :=
  ⟨fun X ↦ ⟨card_sigma_lt_u (fun a ↦ X a) (fun a ↦ (X a).prop)⟩⟩
scoped instance : HasExplicitFiniteCoproducts.{0, u}
    (fun X : TopCat.{u} ↦ TotallyDisconnectedSpace X ∧ #X < κ) :=
  ⟨fun X ↦ ⟨⟨inferInstance, card_sigma_lt_zero (fun a ↦ X a) (fun a ↦ (X a).prop.2)⟩⟩⟩
scoped instance : HasExplicitFiniteCoproducts.{u, u}
    (fun X : TopCat.{u} ↦ TotallyDisconnectedSpace X ∧ #X < κ) :=
  ⟨fun X ↦ ⟨⟨inferInstance, card_sigma_lt_u (fun a ↦ X a) (fun a ↦ (X a).prop.2)⟩⟩⟩
scoped instance : HasExplicitFiniteCoproducts.{0, u}
    (fun X : TopCat.{u} ↦ ExtremallyDisconnected X ∧ #X < κ) :=
  ⟨fun X ↦ ⟨⟨inferInstance, card_sigma_lt_zero (fun a ↦ X a) (fun a ↦ (X a).prop.2)⟩⟩⟩
scoped instance : HasExplicitFiniteCoproducts.{u, u}
    (fun X : TopCat.{u} ↦ ExtremallyDisconnected X ∧ #X < κ) :=
  ⟨fun X ↦ ⟨⟨inferInstance, card_sigma_lt_u (fun a ↦ X a) (fun a ↦ (X a).prop.2)⟩⟩⟩

private lemma card_pullback_lt {X Y : Type u} (hX : #X < κ) (hY : #Y < κ) (p : X × Y → Prop) :
    #{xy : X × Y | p xy} < κ :=
  (Cardinal.mk_subtype_le _).trans_lt
    (by simpa [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mul_lt_of_lt hκ.out hX hY)

instance : HasExplicitPullbacks (KappaSmall κ) :=
  ⟨fun {X Y _} _ _ ↦ ⟨card_pullback_lt X.prop Y.prop _⟩⟩
scoped instance : HasExplicitPullbacks (fun X : TopCat.{u} ↦ TotallyDisconnectedSpace X ∧ #X < κ) :=
  ⟨fun {X Y _} _ _ ↦ ⟨⟨inferInstance, card_pullback_lt X.prop.2 Y.prop.2 _⟩⟩⟩

private lemma extremallyDisconnected_of_isClopen {X : Type*} [TopologicalSpace X]
    [ExtremallyDisconnected X] {C : Set X} (hC : IsClopen C) : ExtremallyDisconnected C :=
  { open_closure := fun U hU ↦ by
      rw [← (closure U).preimage_image_eq Subtype.coe_injective,
        ← hC.1.isClosedEmbedding_subtypeVal.closure_image_eq U]
      exact isOpen_induced (ExtremallyDisconnected.open_closure _
        (hC.2.isOpenEmbedding_subtypeVal.isOpenMap U hU)) }

private lemma extremallyDisconnected_pullback_open {X Y Z : Stonean.{u}} {f : X ⟶ Z}
    (i : Y ⟶ Z) (hi : IsOpenEmbedding f) : ExtremallyDisconnected {xy : X × Y | f xy.1 = i xy.2} :=
  have : ExtremallyDisconnected (i ⁻¹' (Set.range f)) := extremallyDisconnected_of_isClopen
    ⟨IsClosed.preimage i.hom.hom.continuous (isCompact_range f.hom.hom.continuous).isClosed,
      IsOpen.preimage i.hom.hom.continuous hi.isOpen_range⟩
  extremallyDisconnected_of_homeo ((TopCat.pullbackHomeoPreimage i (by fun_prop) f
    hi.isEmbedding).symm.trans (TopCat.homeoOfIso ((TopCat.pullbackIsoProdSubtype f.hom i.hom).symm
      ≪≫ pullbackSymmetry _ _ ≪≫ (TopCat.pullbackIsoProdSubtype i.hom f.hom))).symm)

scoped instance : HasExplicitPullbacksOfInclusions
    (fun X : TopCat.{u} ↦ ExtremallyDisconnected X ∧ #X < κ) :=
  CompHausLike.hasPullbacksOfInclusions fun {X Y B} f g hi ↦ ⟨⟨extremallyDisconnected_pullback_open
    (f := (ConcreteCategory.ofHom f.hom.hom : Stonean.of X ⟶ Stonean.of B))
    (ConcreteCategory.ofHom g.hom.hom : Stonean.of Y ⟶ Stonean.of B) hi,
    card_pullback_lt X.prop.2 Y.prop.2 _⟩⟩

instance : HasProp (KappaSmall κ) PUnit.{u + 1} := ⟨card_punit_lt⟩
scoped instance :
    HasProp (fun Y : TopCat.{u} ↦ TotallyDisconnectedSpace Y ∧ #Y < κ) PUnit.{u + 1} :=
  ⟨⟨inferInstance, card_punit_lt⟩⟩
scoped instance :
    HasProp (fun Y : TopCat.{u} ↦ ExtremallyDisconnected Y ∧ #Y < κ) PUnit.{u + 1} :=
  ⟨⟨inferInstance, card_punit_lt⟩⟩

end InfiniteKappa

private lemma card_ulift_fin_lt {κ : Cardinal.{u}} [hκ : Fact (ℵ₀ ≤ κ)] (n : ℕ) :
    #(ULift.{u} (Fin n)) < κ := by
  simpa using (natCast_lt_aleph0 (n := n)).trans_le hκ.out

/-- A one-element space is terminal in `KappaCompHaus κ`. -/
def KappaCompHaus.isTerminalPUnit (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] :
    IsTerminal (CompHausLike.of (KappaSmall κ) PUnit.{u + 1}) :=
  CompHausLike.isTerminalPUnit
/-- A one-element space is terminal in `KappaProfinite κ`. -/
def KappaProfinite.isTerminalPUnit (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] : IsTerminal
    (CompHausLike.of (fun Y : TopCat.{u} ↦ TotallyDisconnectedSpace Y ∧ #Y < κ) PUnit.{u + 1}) :=
  CompHausLike.isTerminalPUnit
/-- A one-element space is terminal in `KappaStonean κ`. -/
def KappaStonean.isTerminalPUnit (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] : IsTerminal
    (CompHausLike.of (fun Y : TopCat.{u} ↦ ExtremallyDisconnected Y ∧ #Y < κ) PUnit.{u + 1}) :=
  CompHausLike.isTerminalPUnit

private def closedRelSetoid {Y : Type u} (C : Set Y) : Setoid Y :=
  ⟨fun a b ↦ a = b ∨ (a ∈ C ∧ b ∈ C), ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun e ↦ Or.inl e.symm) fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩,
    fun | Or.inl e, h => e ▸ h | h, Or.inl e => e ▸ h | .inr ⟨a, _⟩, .inr ⟨_, c⟩ => .inr ⟨a, c⟩⟩⟩

private lemma qmk_sep {Y : Type u} [TopologicalSpace Y] (s : Setoid Y) {U V : Set Y}
    {y₁ y₂ : Y} (hUo : IsOpen U) (hVo : IsOpen V) (hUV : Disjoint U V) (hy₁ : y₁ ∈ U)
    (hy₂ : y₂ ∈ V) (hUs : Quotient.mk s ⁻¹' (Quotient.mk s '' U) = U)
    (hVs : Quotient.mk s ⁻¹' (Quotient.mk s '' V) = V) :
    ∃ U' V' : Set (Quotient s), IsOpen U' ∧ IsOpen V' ∧
      Quotient.mk s y₁ ∈ U' ∧ Quotient.mk s y₂ ∈ V' ∧ Disjoint U' V' :=
  ⟨Quotient.mk s '' U, Quotient.mk s '' V, isOpen_coinduced.mpr (hUs.symm ▸ hUo),
    isOpen_coinduced.mpr (hVs.symm ▸ hVo), ⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, rfl⟩,
    Set.disjoint_iff.mpr fun _ ⟨⟨_, ha, hqa⟩, ⟨b, hb, hqb⟩⟩ ↦
      Set.disjoint_left.mp hUV ha (hVs ▸ ⟨b, hb, hqb.trans hqa.symm⟩)⟩

private lemma closed_quotient_sep_mem {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {C : Set Y} (hC : IsClosed C) {y₁ y₂ : Y} (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∉ C) :
    ∃ U V : Set (Quotient (closedRelSetoid C)),
      IsOpen U ∧ IsOpen V ∧ Quotient.mk _ y₁ ∈ U ∧ Quotient.mk _ y₂ ∈ V ∧ Disjoint U V := by
  obtain ⟨U, V, hUo, hVo, hCU, hy₂V, hUV⟩ :=
    normal_separation hC isClosed_singleton (Set.disjoint_singleton_right.mpr hy₂)
  refine qmk_sep _ hUo hVo hUV (hCU hy₁) (hy₂V rfl) ?_ ?_ <;>
    exact Set.Subset.antisymm (fun _ ⟨_, w, q⟩ ↦ (Quotient.exact q).elim (· ▸ w) fun h ↦ by
      first | exact hCU h.2 | exact (Set.disjoint_left.mp hUV (hCU h.1) w).elim)
      (Set.subset_preimage_image _ _)

private lemma closed_quotient_t2 {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {C : Set Y} (hC : IsClosed C) : T2Space (Quotient (closedRelSetoid C)) := by
  let s := closedRelSetoid C; refine ⟨fun {q₁ q₂} hq ↦ ?_⟩
  induction q₁ using Quotient.ind with | _ y₁; induction q₂ using Quotient.ind with | _ y₂
  have hrel : ¬ s.r y₁ y₂ := fun h ↦ hq (Quotient.sound h)
  by_cases h₁ : y₁ ∈ C
  · exact closed_quotient_sep_mem hC h₁ fun hc ↦ hrel (Or.inr ⟨h₁, hc⟩)
  · by_cases h₂ : y₂ ∈ C
    · obtain ⟨U, V, hU, hV, hy₂, hy₁, hUV⟩ := closed_quotient_sep_mem hC h₂ h₁
      exact ⟨V, U, hV, hU, hy₁, hy₂, hUV.symm⟩
    · obtain ⟨U, V, hUo, hVo, hy₁U, hy₂V, hUV⟩ := t2_separation fun h ↦ hrel (Or.inl h)
      have hsat {W : Set Y} (hW : W ⊆ Cᶜ) : Quotient.mk s ⁻¹' (Quotient.mk s '' W) = W :=
        Set.Subset.antisymm (fun _ ⟨_, w, q⟩ ↦ (Quotient.exact q).elim (· ▸ w)
          fun h ↦ (hW w h.1).elim) (Set.subset_preimage_image _ _)
      exact qmk_sep s (hUo.inter hC.isOpen_compl) (hVo.inter hC.isOpen_compl)
        (hUV.mono Set.inter_subset_left Set.inter_subset_left) ⟨hy₁U, h₁⟩ ⟨hy₂V, h₂⟩
        (hsat Set.inter_subset_right) (hsat Set.inter_subset_right)

/-- Epimorphisms in `KappaCompHaus κ` are precisely continuous surjections. -/
theorem KappaCompHaus.epi_iff_surjective (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    {X Y : KappaCompHaus.{u} κ} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  refine ⟨fun hf ↦ ?_, fun h ↦ CompHausLike.epi_of_surjective f h⟩
  by_contra hns; simp only [Function.Surjective, not_forall] at hns; obtain ⟨y, hy⟩ := hns
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne; let s := closedRelSetoid (Set.range f)
    have : CompactSpace (Quotient s) := Quotient.compactSpace
    have : T2Space (Quotient s) :=
      closed_quotient_t2 (isCompact_range f.hom.hom.continuous).isClosed
    let Q := KappaCompHaus.of κ (Quotient s) ((Cardinal.mk_quotient_le).trans_lt Y.prop)
    have H : (ConcreteCategory.ofHom ⟨Quotient.mk s, continuous_quotient_mk'⟩ : Y ⟶ Q) =
        ConcreteCategory.ofHom ⟨fun _ ↦ Quotient.mk s (f x₀), continuous_const⟩ := by
      rw [← cancel_epi f]; ext x; exact Quotient.sound (Or.inr ⟨⟨x, rfl⟩, ⟨x₀, rfl⟩⟩)
    rcases Quotient.exact (congrArg (fun φ : Y ⟶ Q ↦ φ y) H) with he | ⟨⟨x, hx⟩, _⟩
    exacts [hy ⟨x₀, he.symm⟩, hy ⟨x, hx⟩]
  · have : IsEmpty X := not_nonempty_iff.mp hne
    let Z := KappaCompHaus.of κ (ULift.{u} (Fin 2)) (card_ulift_fin_lt 2)
    have H : (ConcreteCategory.ofHom ⟨fun _ ↦ ⟨0⟩, continuous_const⟩ : Y ⟶ Z) =
        ConcreteCategory.ofHom ⟨fun _ ↦ ⟨1⟩, continuous_const⟩ := by
      rw [← cancel_epi f]; ext x; exact (IsEmpty.false x).elim
    exact Fin.zero_ne_one (congrArg ULift.down (congrArg (fun φ : Y ⟶ Z ↦ φ y) H))

private lemma compHausLike_epi_iff_surjective_of_totDisc (P : TopCat.{u} → Prop)
    [∀ X : CompHausLike.{u} P, TotallyDisconnectedSpace X]
    [HasProp P (ULift.{u} (Fin 2))] {X Y : CompHausLike.{u} P} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  refine ⟨?_, fun h ↦ CompHausLike.epi_of_surjective f h⟩
  dsimp [Function.Surjective]; contrapose!; rintro ⟨y, hy⟩ hf
  obtain ⟨V, hV, hyV, hVU⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    ((isCompact_range f.hom.hom.continuous).isClosed.compl_mem_nhds fun ⟨x, hx⟩ ↦ hy x hx)
  classical
  let Z : CompHausLike.{u} P := CompHausLike.of P (ULift.{u} (Fin 2))
  let g : Y ⟶ Z := ConcreteCategory.ofHom
    ⟨(LocallyConstant.ofIsClopen hV).map ULift.up, LocallyConstant.continuous _⟩
  have H : (ConcreteCategory.ofHom ⟨fun _ ↦ ⟨1⟩, continuous_const⟩ : Y ⟶ Z) = g := by
    rw [← cancel_epi f]; apply ConcreteCategory.hom_ext; intro x; apply ULift.ext
    change (1 : Fin 2) = LocallyConstant.ofIsClopen hV (f x)
    have hfx : f x ∈ LocallyConstant.ofIsClopen hV ⁻¹' ({1} : Set (Fin 2)) := by
      rw [LocallyConstant.ofIsClopen_fiber_one]; exact fun hxV ↦ hVU hxV ⟨x, rfl⟩
    exact (Set.mem_singleton_iff.mp hfx).symm
  have hy0 : y ∈ LocallyConstant.ofIsClopen hV ⁻¹' ({0} : Set (Fin 2)) := by
    rw [LocallyConstant.ofIsClopen_fiber_zero]; exact hyV
  exact one_ne_zero ((congrArg (fun φ : Y ⟶ Z ↦ (φ y).down) H).trans (Set.mem_singleton_iff.mp hy0))

/-- Epimorphisms in `KappaProfinite κ` are precisely continuous surjections. -/
theorem KappaProfinite.epi_iff_surjective (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    {X Y : KappaProfinite.{u} κ} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f :=
  have : HasProp (fun X : TopCat.{u} ↦ TotallyDisconnectedSpace X ∧ #X < κ) (ULift.{u} (Fin 2)) :=
    ⟨⟨inferInstance, card_ulift_fin_lt 2⟩⟩
  compHausLike_epi_iff_surjective_of_totDisc _ f

/-- Epimorphisms in `KappaStonean κ` are precisely continuous surjections. -/
theorem KappaStonean.epi_iff_surjective (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    {X Y : KappaStonean.{u} κ} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f :=
  have : ExtremallyDisconnected (ULift.{u} (Fin 2)) := ⟨fun U _ ↦ isOpen_discrete (closure U)⟩
  have : HasProp (fun X : TopCat.{u} ↦ ExtremallyDisconnected X ∧ #X < κ) (ULift.{u} (Fin 2)) :=
    ⟨⟨inferInstance, card_ulift_fin_lt 2⟩⟩
  have : ∀ X : KappaStonean.{u} κ, TotallyDisconnectedSpace X := fun _ ↦ inferInstance
  compHausLike_epi_iff_surjective_of_totDisc _ f

open List in
private lemma compHausLike_effectiveEpi_tfae {P : TopCat.{u} → Prop}
    (hepi : ∀ {B X : CompHausLike.{u} P} (π : X ⟶ B), Epi π ↔ Function.Surjective π)
    {B X : CompHausLike.{u} P} (π : X ⟶ B) :
    TFAE [EffectiveEpi π, Epi π, Function.Surjective π] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance; tfae_have 2 ↔ 3 := hepi π
  tfae_have 3 → 1 := fun hπ ↦ ⟨⟨CompHausLike.effectiveEpiStruct π hπ⟩⟩; tfae_finish

theorem KappaCompHaus.effectiveEpi_tfae (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    {B X : KappaCompHaus.{u} κ} (π : X ⟶ B) :
    List.TFAE [EffectiveEpi π, Epi π, Function.Surjective π] :=
  compHausLike_effectiveEpi_tfae (KappaCompHaus.epi_iff_surjective κ) π
theorem KappaProfinite.effectiveEpi_tfae (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    {B X : KappaProfinite.{u} κ} (π : X ⟶ B) :
    List.TFAE [EffectiveEpi π, Epi π, Function.Surjective π] :=
  compHausLike_effectiveEpi_tfae (KappaProfinite.epi_iff_surjective κ) π
theorem KappaStonean.effectiveEpi_tfae (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    {B X : KappaStonean.{u} κ} (π : X ⟶ B) :
    List.TFAE [EffectiveEpi π, Epi π, Function.Surjective π] :=
  compHausLike_effectiveEpi_tfae (KappaStonean.epi_iff_surjective κ) π

section
variable [Fact (ℵ₀ ≤ κ)]

instance : Preregular (KappaCompHaus.{u} κ) :=
  CompHausLike.preregular fun _ _ _ ↦ ((KappaCompHaus.effectiveEpi_tfae κ _).out 1 3).mp
instance : Preregular (KappaProfinite.{u} κ) :=
  CompHausLike.preregular fun _ _ _ ↦ ((KappaProfinite.effectiveEpi_tfae κ _).out 1 3).mp

private lemma compHausLike_projective_of_extrDisc {P : TopCat.{u} → Prop}
    (hepi : ∀ {B C : CompHausLike.{u} P} (f : B ⟶ C), Epi f → Function.Surjective f)
    (S : CompHausLike.{u} P) (hS : ExtremallyDisconnected S.toTop) : Projective S where
  factors {B C} φ f hf := by
    obtain ⟨f', h⟩ := CompactT2.ExtremallyDisconnected.projective φ.hom.hom.continuous
      f.hom.hom.continuous (hepi f hf)
    exact ⟨ConcreteCategory.ofHom ⟨f', h.left⟩, by ext t; exact congrFun h.right t⟩

/-- Every `S : KappaStonean κ` is projective in `KappaCompHaus κ`. -/
instance (S : KappaStonean.{u} κ) : Projective S.toCompHaus :=
  compHausLike_projective_of_extrDisc (fun _ h ↦ (KappaCompHaus.epi_iff_surjective κ _).mp h)
    S.toCompHaus S.prop.1
/-- Every `S : KappaStonean κ` is projective in `KappaProfinite κ`. -/
instance (S : KappaStonean.{u} κ) : Projective S.toProfinite :=
  compHausLike_projective_of_extrDisc (fun _ h ↦ (KappaProfinite.epi_iff_surjective κ _).mp h)
    S.toProfinite S.prop.1
/-- Every `S : KappaStonean κ` is projective in `KappaStonean κ`. -/
instance (S : KappaStonean.{u} κ) : Projective S :=
  compHausLike_projective_of_extrDisc (fun _ h ↦ (KappaStonean.epi_iff_surjective κ _).mp h)
    S S.prop.1

instance : Preregular (KappaStonean.{u} κ) where
  exists_fac {X _Y _Z} f g _ :=
    let ⟨i, hi⟩ := Projective.factors f g; ⟨X, 𝟙 X, inferInstance, i,
      hi.trans (Category.id_comp f).symm⟩

end

open List in
private lemma compHausLike_effectiveEpiFamily_tfae (P : TopCat.{u} → Prop)
    [HasExplicitFiniteCoproducts.{0, u} P] [FinitaryExtensive (CompHausLike.{u} P)]
    (hepi : ∀ {X Y : CompHausLike.{u} P} (f : X ⟶ Y), Epi f ↔ Function.Surjective f)
    {α : Type} [Finite α] {B : CompHausLike.{u} P} (X : α → CompHausLike.{u} P)
    (π : (a : α) → (X a ⟶ B)) :
    TFAE [EffectiveEpiFamily X π, Epi (Sigma.desc π), ∀ b : B, ∃ (a : α) (x : X a), π a x = b] := by
  tfae_have 2 → 1 := fun _ ↦ (effectiveEpi_desc_iff_effectiveEpiFamily X π).mp
    ⟨⟨CompHausLike.effectiveEpiStruct _ ((hepi (Sigma.desc π)).mp inferInstance)⟩⟩
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 3 → 2 := fun e ↦ (hepi _).mpr fun b ↦
    let ⟨t, x, h⟩ := e b; ⟨Sigma.ι X t x, by simpa [Sigma.ι_comp_desc] using h⟩
  tfae_have 2 → 3 := fun e ↦ by
    rw [hepi] at e
    let i : ∐ X ≅ CompHausLike.finiteCoproduct X :=
      (colimit.isColimit _).coconePointUniqueUpToIso (CompHausLike.finiteCoproduct.isColimit X)
    have hdesc : i.inv ≫ Sigma.desc π = CompHausLike.finiteCoproduct.desc X π := by
      rw [Iso.inv_comp_eq]; apply colimit.hom_ext; rintro ⟨a⟩
      rw [Sigma.ι_comp_desc, ← Category.assoc, show Sigma.ι X a ≫ i.hom =
        CompHausLike.finiteCoproduct.ι X a from colimit.comp_coconePointUniqueUpToIso_hom _
          (⟨a⟩ : Discrete α), CompHausLike.finiteCoproduct.ι_desc]
    intro b; obtain ⟨t, rfl⟩ := e b; let q := i.hom t; refine ⟨q.1, q.2, ?_⟩
    have ht : t = i.inv (i.hom t) := show t = (i.hom ≫ i.inv) t by rw [i.hom_inv_id]; rfl
    rw [ht]; change _ = (i.inv ≫ Sigma.desc π) (i.hom t); rw [hdesc]; rfl
  tfae_finish

theorem KappaCompHaus.effectiveEpiFamily_tfae (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    {α : Type} [Finite α] {B : KappaCompHaus.{u} κ} (X : α → KappaCompHaus.{u} κ)
    (π : (a : α) → (X a ⟶ B)) :
    List.TFAE [EffectiveEpiFamily X π, Epi (Sigma.desc π), ∀ b : B, ∃ a x, π a x = b] :=
  compHausLike_effectiveEpiFamily_tfae _ (KappaCompHaus.epi_iff_surjective κ) X π
theorem KappaProfinite.effectiveEpiFamily_tfae (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    {α : Type} [Finite α] {B : KappaProfinite.{u} κ} (X : α → KappaProfinite.{u} κ)
    (π : (a : α) → (X a ⟶ B)) :
    List.TFAE [EffectiveEpiFamily X π, Epi (Sigma.desc π), ∀ b : B, ∃ a x, π a x = b] :=
  compHausLike_effectiveEpiFamily_tfae _ (KappaProfinite.epi_iff_surjective κ) X π
theorem KappaStonean.effectiveEpiFamily_tfae (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    {α : Type} [Finite α] {B : KappaStonean.{u} κ} (X : α → KappaStonean.{u} κ)
    (π : (a : α) → (X a ⟶ B)) :
    List.TFAE [EffectiveEpiFamily X π, Epi (Sigma.desc π), ∀ b : B, ∃ a x, π a x = b] :=
  compHausLike_effectiveEpiFamily_tfae _ (KappaStonean.epi_iff_surjective κ) X π

private abbrev e13 {P : TopCat.{u} → Prop} (T : ∀ {B X : CompHausLike.{u} P} (π : X ⟶ B),
    List.TFAE [EffectiveEpi π, Epi π, Function.Surjective π])
    {B X : CompHausLike.{u} P} {π : X ⟶ B} : EffectiveEpi π → Function.Surjective π :=
  ((T π).out 1 3).mp
private abbrev s31 {P : TopCat.{u} → Prop} (T : ∀ {B X : CompHausLike.{u} P} (π : X ⟶ B),
    List.TFAE [EffectiveEpi π, Epi π, Function.Surjective π])
    {B X : CompHausLike.{u} P} {π : X ⟶ B} : Function.Surjective π → EffectiveEpi π :=
  ((T π).out 3 1).mp

section
variable [Fact (ℵ₀ ≤ κ)]

instance : (kappaStoneanToCompHaus κ).PreservesEffectiveEpis :=
  ⟨fun _ h ↦ s31 (KappaCompHaus.effectiveEpi_tfae κ) (e13 (KappaStonean.effectiveEpi_tfae κ) h)⟩
instance : (kappaStoneanToCompHaus κ).ReflectsEffectiveEpis :=
  ⟨fun _ h ↦ s31 (KappaStonean.effectiveEpi_tfae κ) (e13 (KappaCompHaus.effectiveEpi_tfae κ) h)⟩
instance : (kappaStoneanToProfinite κ).PreservesEffectiveEpis :=
  ⟨fun _ h ↦ s31 (KappaProfinite.effectiveEpi_tfae κ) (e13 (KappaStonean.effectiveEpi_tfae κ) h)⟩
instance : (kappaStoneanToProfinite κ).ReflectsEffectiveEpis :=
  ⟨fun _ h ↦ s31 (KappaStonean.effectiveEpi_tfae κ) (e13 (KappaProfinite.effectiveEpi_tfae κ) h)⟩
instance : (kappaProfiniteToCompHaus κ).PreservesEffectiveEpis :=
  ⟨fun _ h ↦ s31 (KappaCompHaus.effectiveEpi_tfae κ) (e13 (KappaProfinite.effectiveEpi_tfae κ) h)⟩
instance : (kappaProfiniteToCompHaus κ).ReflectsEffectiveEpis :=
  ⟨fun _ h ↦ s31 (KappaProfinite.effectiveEpi_tfae κ) (e13 (KappaCompHaus.effectiveEpi_tfae κ) h)⟩

end

/-- Sheaves on `KappaCompHaus.{u} κ` for the coherent topology with values in `A`. -/
abbrev Pyknotic (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] (A : Type w) [Category.{v} A] :=
  Sheaf (coherentTopology (KappaCompHaus.{u} κ)) A
/-- The topos of `κ`-pyknotic sets in `Type (u + 1)`. -/
abbrev PykSet (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] := Pyknotic.{u} κ (Type (u + 1))

noncomputable instance instHasColimitsOfShapeDiscretePykSet (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    {ι : Type w} [UnivLE.{w, u + 1}] : HasColimitsOfShape (Discrete ι) (PykSet.{u} κ) :=
  ⟨fun _ ↦ HasColimit.mk ⟨Sheaf.sheafifyCocone (colimit.cocone _),
    Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩

section StrongLimitKappa

/-- For a strong limit cardinal `κ`, `#(Ultrafilter X) < κ` whenever `#X < κ`. -/
theorem card_ultrafilter_lt (κ : Cardinal.{u}) [hκs : Fact κ.IsStrongLimit]
    (X : Type u) (hX : #X < κ) :
    #(Ultrafilter X) < κ := by
  have hinj : Function.Injective (fun u : Ultrafilter X ↦ (u : Filter X).sets) := fun u v huv ↦
    Ultrafilter.ext fun s ↦ iff_of_eq (congrArg (fun S : Set (Set X) ↦ s ∈ S) huv)
  calc #(Ultrafilter X) ≤ #(Set (Set X)) := Cardinal.mk_le_of_injective hinj
    _ = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #X) := by simp [Cardinal.mk_set]
    _ < κ := hκs.out.isStrongPrelimit (hκs.out.isStrongPrelimit hX)

private lemma extremallyDisconnected_ultrafilter (X : Type u) :
    ExtremallyDisconnected (Ultrafilter X) :=
  (CompHaus.Gleason (CompHaus.of (Ultrafilter X))).mp (CompHaus.projective_ultrafilter X)

/-- Ultrafilter Stonean presentation of any `X : KappaCompHaus κ`. -/
noncomputable def KappaCompHaus.presentation (X : KappaCompHaus.{u} κ)
    [Fact κ.IsStrongLimit] : KappaStonean.{u} κ :=
  have := extremallyDisconnected_ultrafilter X
  KappaStonean.of κ (Ultrafilter X) (card_ultrafilter_lt κ X X.prop)
/-- The canonical surjection `Ultrafilter X ⟶ X` in `KappaCompHaus κ`. -/
noncomputable def KappaCompHaus.presentationPi (X : KappaCompHaus.{u} κ)
    [Fact κ.IsStrongLimit] : X.presentation.toCompHaus ⟶ X :=
  ConcreteCategory.ofHom ⟨Ultrafilter.extend id, continuous_ultrafilter_extend id⟩
lemma KappaCompHaus.presentationPi_surjective (X : KappaCompHaus.{u} κ)
    [Fact κ.IsStrongLimit] : Function.Surjective X.presentationPi := fun x ↦
  ⟨(pure x : Ultrafilter X), congr_fun (ultrafilter_extend_extends id) x⟩
instance [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit] (X : KappaCompHaus.{u} κ) :
    EffectiveEpi X.presentationPi :=
  s31 (KappaCompHaus.effectiveEpi_tfae κ) (KappaCompHaus.presentationPi_surjective X)
instance [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit] :
    (kappaStoneanToCompHaus κ).EffectivelyEnough :=
  ⟨fun X ↦ ⟨⟨X.presentation, X.presentationPi, inferInstance⟩⟩⟩

/-- Ultrafilter Stonean presentation of any `X : KappaProfinite κ`. -/
noncomputable def KappaProfinite.presentation (X : KappaProfinite.{u} κ)
    [Fact κ.IsStrongLimit] : KappaStonean.{u} κ :=
  have := extremallyDisconnected_ultrafilter X
  KappaStonean.of κ (Ultrafilter X) (card_ultrafilter_lt κ X X.prop.2)
/-- The canonical surjection `Ultrafilter X ⟶ X` in `KappaProfinite κ`. -/
noncomputable def KappaProfinite.presentationPi (X : KappaProfinite.{u} κ)
    [Fact κ.IsStrongLimit] : X.presentation.toProfinite ⟶ X :=
  ConcreteCategory.ofHom ⟨Ultrafilter.extend id, continuous_ultrafilter_extend id⟩
lemma KappaProfinite.presentationPi_surjective (X : KappaProfinite.{u} κ)
    [Fact κ.IsStrongLimit] : Function.Surjective X.presentationPi := fun x ↦
  ⟨(pure x : Ultrafilter X), congr_fun (ultrafilter_extend_extends id) x⟩
instance [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit] (X : KappaProfinite.{u} κ) :
    EffectiveEpi X.presentationPi :=
  s31 (KappaProfinite.effectiveEpi_tfae κ) (KappaProfinite.presentationPi_surjective X)
instance [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit] :
    (kappaStoneanToProfinite κ).EffectivelyEnough :=
  ⟨fun X ↦ ⟨⟨X.presentation, X.presentationPi, inferInstance⟩⟩⟩
instance [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit] :
    (kappaProfiniteToCompHaus κ).EffectivelyEnough :=
  ⟨fun X ↦ ⟨⟨X.presentation.toProfinite, ConcreteCategory.ofHom X.presentationPi.hom.hom,
    s31 (KappaCompHaus.effectiveEpi_tfae κ) (KappaCompHaus.presentationPi_surjective X)⟩⟩⟩

end StrongLimitKappa

end Sites

/-! ### 2. Site Equivalences, Projective Generators, and Locally Weakly Contractible Topos -/

section ProjectiveGenerators
section Equivalences
private lemma toCompHausLike_preservesFiniteCoproducts {P P' : TopCat.{u} → Prop}
    [HasExplicitFiniteCoproducts.{0, u} P]
    (h : ∀ X : CompHausLike.{u} P, P X.toTop → P' X.toTop) :
    PreservesFiniteCoproducts (CompHausLike.toCompHausLike h) :=
  have : PreservesFiniteCoproducts (CompHausLike.toCompHausLike h ⋙ compHausLikeToTop P') :=
    inferInstanceAs (PreservesFiniteCoproducts (compHausLikeToTop P))
  preservesFiniteCoproducts_of_reflects_of_preserves _ (compHausLikeToTop P')

noncomputable instance (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] :
    PreservesFiniteCoproducts (kappaStoneanToCompHaus κ) :=
  toCompHausLike_preservesFiniteCoproducts _
noncomputable instance (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] :
    PreservesFiniteCoproducts (kappaProfiniteToCompHaus κ) :=
  toCompHausLike_preservesFiniteCoproducts _

variable (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit]

/-- Site equivalence `Sheaf (coherentTopology (KappaStonean κ)) A ≌ Pyknotic κ A`. -/
noncomputable def pykStoneanEquivCompHaus (A : Type w) [Category.{v} A]
    [∀ X, HasLimitsOfShape (StructuredArrow X (kappaStoneanToCompHaus κ).op) A] :
    Sheaf (coherentTopology (KappaStonean.{u} κ)) A ≌ Pyknotic.{u} κ A :=
  coherentTopology.equivalence' (kappaStoneanToCompHaus κ) A
/-- Site equivalence between Stonean and profinite `κ`-pyknotic sheaves. -/
noncomputable def pykStoneanEquivProfinite (A : Type w) [Category.{v} A]
    [∀ X, HasLimitsOfShape (StructuredArrow X (kappaStoneanToProfinite κ).op) A] :
    Sheaf (coherentTopology (KappaStonean.{u} κ)) A ≌
      Sheaf (coherentTopology (KappaProfinite.{u} κ)) A :=
  coherentTopology.equivalence' (kappaStoneanToProfinite κ) A
/-- Site equivalence between profinite and compact Hausdorff `κ`-pyknotic sheaves. -/
noncomputable def pykProfiniteEquivCompHaus (A : Type w) [Category.{v} A]
    [∀ X, HasLimitsOfShape (StructuredArrow X (kappaProfiniteToCompHaus κ).op) A] :
    Sheaf (coherentTopology (KappaProfinite.{u} κ)) A ≌ Pyknotic.{u} κ A :=
  coherentTopology.equivalence' (kappaProfiniteToCompHaus κ) A
/-- Equivalence between coherent and extensive sheaves on `KappaStonean κ`. -/
noncomputable def pykStoneanCoherentExtensiveEquiv (A : Type w) [Category.{v} A] :
    Sheaf (coherentTopology (KappaStonean.{u} κ)) A ≌
      Sheaf (extensiveTopology (KappaStonean.{u} κ)) A :=
  Presheaf.coherentExtensiveEquivalence (C := KappaStonean.{u} κ) (A := A)
end Equivalences

section YonedaAndGenerators
variable (κ : Cardinal.{u}) [hκ : Fact (ℵ₀ ≤ κ)]

/-- The Yoneda embedding `KappaCompHaus κ ⥤ PykSet κ`. -/
@[expose] noncomputable def pykCompHausYoneda : KappaCompHaus.{u} κ ⥤ PykSet.{u} κ :=
  (coherentTopology (KappaCompHaus.{u} κ)).uliftYoneda.{u + 1}
/-- The Yoneda embedding restricted to `KappaStonean κ ⥤ PykSet κ`. -/
@[expose] noncomputable def pykStoneanYoneda : KappaStonean.{u} κ ⥤ PykSet.{u} κ :=
  kappaStoneanToCompHaus κ ⋙ pykCompHausYoneda κ
lemma pykStoneanYoneda_def :
    pykStoneanYoneda κ = kappaStoneanToCompHaus κ ⋙ pykCompHausYoneda κ := rfl

noncomputable instance {J : Type*} [Category* J] : PreservesLimitsOfShape J (pykCompHausYoneda κ) :=
  inferInstanceAs (PreservesLimitsOfShape J ((coherentTopology _).uliftYoneda.{u + 1}))
instance : (pykCompHausYoneda κ).Full :=
  inferInstanceAs (((coherentTopology _).uliftYoneda.{u + 1}).Full)
instance : (pykCompHausYoneda κ).Faithful :=
  inferInstanceAs (((coherentTopology _).uliftYoneda.{u + 1}).Faithful)
instance : (pykStoneanYoneda κ).Full :=
  inferInstanceAs (kappaStoneanToCompHaus κ ⋙ pykCompHausYoneda κ).Full
instance : (pykStoneanYoneda κ).Faithful :=
  inferInstanceAs (kappaStoneanToCompHaus κ ⋙ pykCompHausYoneda κ).Faithful
noncomputable instance : PreservesFiniteCoproducts (pykCompHausYoneda κ) :=
  inferInstanceAs (PreservesFiniteCoproducts ((coherentTopology _).uliftYoneda.{u + 1}))
noncomputable instance : PreservesFiniteCoproducts (pykStoneanYoneda κ) :=
  inferInstanceAs (PreservesFiniteCoproducts (kappaStoneanToCompHaus κ ⋙ pykCompHausYoneda κ))

/-- Equivalence `(pykStoneanYoneda κ |>.obj S ⟶ X) ≃ X.obj.obj (op S.toCompHaus)`. -/
@[expose] noncomputable def pykStoneanYonedaEquiv {S : KappaStonean.{u} κ} {X : PykSet.{u} κ} :
    ((pykStoneanYoneda κ).obj S ⟶ X) ≃ X.obj.obj (op S.toCompHaus) :=
  (coherentTopology (KappaCompHaus.{u} κ)).uliftYonedaEquiv.{u + 1}

@[simp] lemma pykStoneanYonedaEquiv_comp {S : KappaStonean.{u} κ} {X Y : PykSet.{u} κ}
    (α : (pykStoneanYoneda κ).obj S ⟶ X) (β : X ⟶ Y) :
    pykStoneanYonedaEquiv κ (α ≫ β) = β.hom.app _ (pykStoneanYonedaEquiv κ α) :=
  (coherentTopology (KappaCompHaus.{u} κ)).uliftYonedaEquiv_comp α β

@[simp] lemma pykStoneanYonedaEquiv_symm_app_id {S : KappaStonean.{u} κ} {X : PykSet.{u} κ}
    (x : X.obj.obj (op S.toCompHaus)) :
    ((pykStoneanYonedaEquiv κ).symm x).hom.app (op S.toCompHaus) ⟨𝟙 S.toCompHaus⟩ = x :=
  (GrothendieckTopology.uliftYonedaEquiv_apply.{u + 1, u, u + 1}
    (coherentTopology (KappaCompHaus.{u} κ)) ((pykStoneanYonedaEquiv κ).symm x)).symm.trans
    ((coherentTopology (KappaCompHaus.{u} κ)).uliftYonedaEquiv.{u + 1, u, u + 1}.apply_symm_apply x)

variable [hκs : Fact κ.IsStrongLimit]

private noncomputable abbrev pykToExtensive :
    PykSet.{u} κ ≌ Sheaf (extensiveTopology (KappaStonean.{u} κ)) (Type (u + 1)) :=
  (coherentTopology.equivalence' (kappaStoneanToCompHaus κ) (Type (u + 1))).symm.trans
    Presheaf.coherentExtensiveEquivalence

/-- A morphism in `PykSet κ` is an epimorphism iff surjective on every `S : KappaStonean κ`. -/
theorem epi_iff_surjective_on_kappaStonean {X Y : PykSet.{u} κ} (f : X ⟶ Y) :
    Epi f ↔ ∀ (S : KappaStonean.{u} κ), Function.Surjective (f.hom.app (op S.toCompHaus)) := by
  rw [← (pykToExtensive κ).functor.epi_map_iff_epi, ← Sheaf.isLocallySurjective_iff_epi']
  exact extensiveTopology.isLocallySurjective_iff (D := Type (u + 1)) _

/-- Every representable sheaf on `S : KappaStonean κ` is projective in `PykSet κ`. -/
instance pykStoneanYoneda_projective (S : KappaStonean.{u} κ) :
    Projective ((pykStoneanYoneda κ).obj S) where
  factors {X Y} f e _ := by
    obtain ⟨x, hx⟩ := (epi_iff_surjective_on_kappaStonean κ e).mp inferInstance S
      (pykStoneanYonedaEquiv κ f)
    refine ⟨(pykStoneanYonedaEquiv κ).symm x, (pykStoneanYonedaEquiv κ).injective ?_⟩
    rw [pykStoneanYonedaEquiv_comp, Equiv.apply_symm_apply, hx]

private noncomputable def stoneanSheafEffectiveEpiFamilyStruct {α : Type*}
    {B : Sheaf (extensiveTopology (KappaStonean.{u} κ)) (Type (u + 1))}
    (X : α → Sheaf (extensiveTopology (KappaStonean.{u} κ)) (Type (u + 1)))
    (π : (a : α) → X a ⟶ B) (hπ : ∀ (S : KappaStonean.{u} κ) (y : B.obj.obj (op S)),
      ∃ (a : α) (x : (X a).obj.obj (op S)), (π a).hom.app (op S) x = y) :
    EffectiveEpiFamilyStruct X π := by
  classical
  let J := extensiveTopology (KappaStonean.{u} κ)
  have descApp {W : Sheaf J (Type (u + 1))} (e : (a : α) → X a ⟶ W)
      (h : ∀ {Z : Sheaf J (Type (u + 1))} (a₁ a₂ : α) (g₁ : Z ⟶ X a₁) (g₂ : Z ⟶ X a₂),
        g₁ ≫ π a₁ = g₂ ≫ π a₂ → g₁ ≫ e a₁ = g₂ ≫ e a₂) {S : KappaStonean.{u} κ}
      {a₁ a₂ : α} {x₁ : (X a₁).obj.obj (op S)} {x₂ : (X a₂).obj.obj (op S)}
      (hx : (π a₁).hom.app (op S) x₁ = (π a₂).hom.app (op S) x₂) :
      (e a₁).hom.app (op S) x₁ = (e a₂).hom.app (op S) x₂ := by
    let eqv {Z : Sheaf J (Type (u + 1))} := J.uliftYonedaEquiv.{u + 1} (X := S) (F := Z)
    have hge := congrArg eqv (h a₁ a₂ (eqv.symm x₁) (eqv.symm x₂) (eqv.injective (by
      rw [J.uliftYonedaEquiv_comp, J.uliftYonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hx])))
    rwa [J.uliftYonedaEquiv_comp, J.uliftYonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at hge
  refine ⟨fun {W} e h ↦ ⟨⟨fun ⟨S⟩ ↦ TypeCat.ofHom fun y ↦
        (e (hπ S y).choose).hom.app (op S) (hπ S y).choose_spec.choose, ?_⟩⟩,
    fun e h a ↦ by ext ⟨S⟩ x; exact descApp e h (hπ S _).choose_spec.choose_spec,
    fun e h m hm ↦ by
      ext ⟨S⟩ y; obtain ⟨a, x, rfl⟩ := hπ S y
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) (hm a))
        (op S)) x).trans (descApp e h (hπ S _).choose_spec.choose_spec).symm⟩
  rintro ⟨S⟩ ⟨T⟩ ⟨(φ : T ⟶ S)⟩; ext y; dsimp
  refine ((ConcreteCategory.congr_hom ((e _).hom.naturality φ.op) _).symm.trans
    (descApp e h ?_)).symm
  rw [(hπ T (B.obj.map φ.op y)).choose_spec.choose_spec]
  exact (ConcreteCategory.congr_hom ((π _).hom.naturality φ.op) _).trans
    (congrArg (B.obj.map φ.op) (hπ S y).choose_spec.choose_spec)

private noncomputable def effectiveEpiFamilyStructOfEquiv {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) {α : Type*} {B : C} (X : α → C) (π : (a : α) → X a ⟶ B)
    (H : EffectiveEpiFamilyStruct (fun a ↦ E.functor.obj (X a))
      (fun a ↦ E.functor.map (π a))) : EffectiveEpiFamilyStruct X π where
  desc {W} e h := E.functor.preimage (H.desc (fun a ↦ E.functor.map (e a))
    fun {Z} a₁ a₂ g₁ g₂ hg ↦ (cancel_epi (E.counitIso.app Z).hom).mp (by
      have he := congrArg E.functor.map (h a₁ a₂ (E.functor.preimage ((E.counitIso.app Z).hom ≫
        g₁)) (E.functor.preimage ((E.counitIso.app Z).hom ≫ g₂))
        (E.functor.map_injective (by simp [hg])))
      simp only [Functor.map_comp, E.functor.map_preimage, Category.assoc] at he; exact he))
  fac _ _ a := E.functor.map_injective (by simp [H.fac])
  uniq _ _ m hm := E.functor.map_injective
    (by rw [E.functor.map_preimage]; exact H.uniq _ _ _ fun a ↦ by rw [← Functor.map_comp, hm a])

/-- In `PykSet κ`, every epimorphism is an effective epimorphism. -/
theorem pykSet_effectiveEpi_iff_epi {X Y : PykSet.{u} κ} (f : X ⟶ Y) :
    EffectiveEpi f ↔ Epi f := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have hsurj := (epi_iff_surjective_on_kappaStonean κ f).mp inferInstance
  let E := pykToExtensive κ
  have hs' := effectiveEpiFamilyStructOfEquiv E (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)
    (stoneanSheafEffectiveEpiFamilyStruct κ (fun _ : PUnit.{1} ↦ E.functor.obj X)
      (fun _ ↦ E.functor.map f) fun S y ↦ let ⟨x, hx⟩ := hsurj S y; ⟨PUnit.unit, x, hx⟩)
  exact ⟨⟨⟨fun e h ↦ hs'.desc (fun _ ↦ e) (fun _ _ g₁ g₂ hg ↦ h g₁ g₂ hg),
    fun _ _ ↦ hs'.fac _ _ PUnit.unit, fun _ _ m hm ↦ hs'.uniq _ _ m fun _ ↦ hm⟩⟩⟩

/-- Every `X : PykSet κ` is covered by a coproduct of `KappaStonean κ` representables. -/
theorem pykSet_exists_stonean_cover (X : PykSet.{u} κ) :
    ∃ (ι : Type (u + 1)) (S : ι → KappaStonean.{u} κ)
      (π : (i : ι) → (pykStoneanYoneda κ).obj (S i) ⟶ X),
      EffectiveEpiFamily (fun i ↦ (pykStoneanYoneda κ).obj (S i)) π ∧
        EffectiveEpi (Sigma.desc π) := by
  let ι : Type (u + 1) := Σ (S : KappaStonean.{u} κ), X.obj.obj (op S.toCompHaus)
  let π : (i : ι) → (pykStoneanYoneda κ).obj i.1 ⟶ X := fun i ↦ (pykStoneanYonedaEquiv κ).symm i.2
  have hepi : Epi (Sigma.desc π) := by
    rw [epi_iff_surjective_on_kappaStonean]; intro T x
    refine ⟨(Sigma.ι (fun j : ι ↦ (pykStoneanYoneda κ).obj j.1) ⟨T, x⟩).hom.app
      (op T.toCompHaus) ⟨𝟙 T.toCompHaus⟩, (congrArg (fun φ : (pykStoneanYoneda κ).obj T ⟶ X ↦
        φ.hom.app (op T.toCompHaus) ⟨𝟙 T.toCompHaus⟩)
      (Sigma.ι_comp_desc π ⟨T, x⟩)).trans (pykStoneanYonedaEquiv_symm_app_id κ x)⟩
  let E := pykToExtensive κ
  have hs := stoneanSheafEffectiveEpiFamilyStruct κ
    (fun i : ι ↦ E.functor.obj ((pykStoneanYoneda κ).obj i.1)) (fun i ↦ E.functor.map (π i))
    fun T y ↦ ⟨⟨T, y⟩, ⟨𝟙 T.toCompHaus⟩, pykStoneanYonedaEquiv_symm_app_id κ y⟩
  exact ⟨ι, Sigma.fst, π, ⟨⟨effectiveEpiFamilyStructOfEquiv E _ π hs⟩⟩,
    (pykSet_effectiveEpi_iff_epi κ _).mpr hepi⟩

private noncomputable abbrev finsetSubdiagram {C : Type*} [Category* C] {ι : Type*}
    (Y : ι → C) [∀ s : Finset ι, HasCoproduct (fun i : s ↦ Y i.1)] : Finset ι ⥤ C where
  obj s := ∐ (fun i : s ↦ Y i.1)
  map {s t} f := Sigma.desc (fun i : s ↦ Sigma.ι (fun j : t ↦ Y j.1) ⟨i.1, f.le i.2⟩)
  map_id _ := colimit.hom_ext fun ⟨_⟩ ↦ by simp
  map_comp _ _ := colimit.hom_ext fun ⟨_⟩ ↦ by dsimp; simp

private noncomputable def finsetSubcoproductIsColimit {C : Type*} [Category* C] {ι : Type*}
    (Y : ι → C) [HasCoproduct Y] [∀ s : Finset ι, HasCoproduct (fun i : s ↦ Y i.1)] :
    IsColimit ({ pt := ∐ Y
                 ι := { app := fun s ↦ Sigma.desc (fun i : s ↦ Sigma.ι Y i.1)
                        naturality := fun {s t} _ ↦ colimit.hom_ext fun ⟨_⟩ ↦ by
                          dsimp [finsetSubdiagram]; simp } } : Cocone (finsetSubdiagram Y)) where
  desc c := Sigma.desc fun i ↦
    Sigma.ι (fun j : ({i} : Finset ι) ↦ Y j.1) ⟨i, Finset.mem_singleton_self i⟩ ≫ c.ι.app {i}
  fac c s := colimit.hom_ext fun ⟨i⟩ ↦ by
    dsimp [finsetSubdiagram]; simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    rw [← c.w (homOfLE (Finset.singleton_subset_iff.mpr i.2)), ← Category.assoc, Sigma.ι_comp_desc]
  uniq c m hm := colimit.hom_ext fun ⟨i⟩ ↦ by
    have h1 := Sigma.ι (fun j : ({i} : Finset ι) ↦ Y j.1)
      ⟨i, Finset.mem_singleton_self i⟩ ≫= hm {i}
    dsimp at h1; rw [← Category.assoc, Sigma.ι_comp_desc] at h1
    simpa [Sigma.ι_comp_desc] using h1

private lemma factorThru_finset_subcoproduct {S : KappaStonean.{u} κ} {ι : Type (u + 1)}
    (Y : ι → PykSet.{u} κ) (g : (pykStoneanYoneda κ).obj S ⟶ ∐ Y) :
    ∃ (s : Finset ι) (g_s : (pykStoneanYoneda κ).obj S ⟶ ∐ (fun i : s ↦ Y i.1)),
      g_s ≫ Sigma.desc (fun i : s ↦ Sigma.ι Y i.1) = g := by
  classical
  let E := pykToExtensive κ
  have : PreservesFiniteLimits (colim : (Finset ι ⥤ Type (u + 1)) ⥤ Type (u + 1)) :=
    filtered_colim_preservesFiniteLimits_of_types
  have hcEval := isColimitOfPreserves ((evaluation _ _).obj (op S)) (isColimitOfPreserves
    (sheafToPresheaf _ _) (isColimitOfPreserves E.functor (finsetSubcoproductIsColimit Y)))
  obtain ⟨s, y, hy⟩ := Types.jointly_surjective_of_isColimit hcEval
    (pykStoneanYonedaEquiv κ g : (E.functor.obj (∐ Y)).obj.obj (op S))
  let y' : (∐ fun i : s ↦ Y i.1).obj.obj (op S.toCompHaus) := y
  refine ⟨s, (pykStoneanYonedaEquiv κ).symm y', (pykStoneanYonedaEquiv κ).injective ?_⟩
  rw [pykStoneanYonedaEquiv_comp, Equiv.apply_symm_apply]; exact hy

private lemma epi_sigma_desc_reindex {C : Type*} [Category* C] {α β : Type*} (e : β ≃ α)
    {F : α → C} {X : C} (π : (a : α) → F a ⟶ X) [HasCoproduct F]
    [HasCoproduct fun j ↦ F (e j)] [Epi (Sigma.desc π)] : Epi (Sigma.desc fun j ↦ π (e j)) :=
  have hpi : Sigma.desc (fun a ↦ eqToHom (congrArg F (e.apply_symm_apply a).symm) ≫
      Sigma.ι (fun j ↦ F (e j)) (e.symm a)) ≫ Sigma.desc (fun j ↦ π (e j)) = Sigma.desc π :=
    colimit.hom_ext fun ⟨b⟩ ↦ by
      simp only [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc]
      generalize e (e.symm b) = c, e.apply_symm_apply b = he; cases he; simp
  epi_of_epi_fac hpi

private lemma isQuasicompact_of_stonean_epi {S : KappaStonean.{u} κ} {X : PykSet.{u} κ}
    (q : (pykStoneanYoneda κ).obj S ⟶ X) [Epi q] : TauCeti.Topos.IsQuasicompact X := by
  classical
  rw [TauCeti.Topos.isQuasicompact_iff]; intro ι Y π _
  have : EffectiveEpi (Sigma.desc π) := inferInstance
  obtain ⟨g, hg⟩ := Projective.factors q (Sigma.desc π)
  obtain ⟨s, g_s, hgs⟩ := factorThru_finset_subcoproduct κ Y g
  have hfac : g_s ≫ Sigma.desc (fun i : s ↦ π i.1) = q := by
    rw [show Sigma.desc (fun i : s ↦ π i.1) = Sigma.desc (fun i : s ↦ Sigma.ι Y i.1) ≫
      Sigma.desc π from colimit.hom_ext fun ⟨i⟩ ↦ by simp, ← Category.assoc, hgs, hg]
  have : Epi (Sigma.desc (fun i : s ↦ π i.1)) := epi_of_epi_fac hfac
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  have := (effectiveEpi_desc_iff_effectiveEpiFamily
    (fun j : Fin (Fintype.card s) ↦ Y (e j).1) (fun j ↦ π (e j).1)).mp
      ((pykSet_effectiveEpi_iff_epi κ _).mpr (epi_sigma_desc_reindex e (fun i : s ↦ π i.1)))
  exact ⟨s, ⟨⟨EffectiveEpiFamilyStruct.reindex _ _ e (EffectiveEpiFamily.getStruct _ _)⟩⟩⟩

/-- Every representable sheaf on `S : KappaStonean κ` is quasicompact in `PykSet κ`. -/
theorem isQuasicompact_pykStoneanYoneda (S : KappaStonean.{u} κ) :
    TauCeti.Topos.IsQuasicompact ((pykStoneanYoneda κ).obj S) :=
  isQuasicompact_of_stonean_epi κ (𝟙 _)

private lemma exists_stonean_epi_of_isQuasicompact {X : PykSet.{u} κ}
    (hX : TauCeti.Topos.IsQuasicompact X) :
    ∃ (S : KappaStonean.{u} κ) (q : (pykStoneanYoneda κ).obj S ⟶ X), Epi q := by
  rw [TauCeti.Topos.isQuasicompact_iff] at hX
  obtain ⟨ι, S, π, hfam, _⟩ := pykSet_exists_stonean_cover κ X
  obtain ⟨s, hs⟩ := hX (fun i ↦ (pykStoneanYoneda κ).obj (S i)) π hfam
  have : EffectiveEpiFamily (fun i : s ↦ (pykStoneanYoneda κ).obj (S i.1)) (fun i : s ↦ π i.1) := hs
  let e := Fintype.equivFin s; let T := fun j ↦ S (e.symm j).1
  have := epi_sigma_desc_reindex e.symm (fun i : s ↦ π i.1)
  exact ⟨∐ T, (PreservesCoproduct.iso (pykStoneanYoneda κ) T).hom ≫
    Sigma.desc (fun j ↦ π (e.symm j).1), inferInstance⟩

/-- Every representable sheaf on `S : KappaStonean κ` is quasiseparated in `PykSet κ`. -/
theorem isQuasiseparated_pykStoneanYoneda (S : KappaStonean.{u} κ) :
    TauCeti.Topos.IsQuasiseparated ((pykStoneanYoneda κ).obj S) := by
  rw [TauCeti.Topos.isQuasiseparated_iff]; intro Y Z W f g fst snd sq hY hZ
  obtain ⟨SY, pY, _⟩ := exists_stonean_epi_of_isQuasicompact κ hY
  obtain ⟨SZ, pZ, _⟩ := exists_stonean_epi_of_isQuasicompact κ hZ
  let yY := pykCompHausYoneda κ
  let pY' : yY.obj SY.toCompHaus ⟶ Y := pY; let pZ' : yY.obj SZ.toCompHaus ⟶ Z := pZ
  let f₀ : Y ⟶ yY.obj S.toCompHaus := f; let g₀ : Z ⟶ yY.obj S.toCompHaus := g
  let f' := yY.preimage (pY' ≫ f₀); let g' := yY.preimage (pZ' ≫ g₀)
  let P : KappaCompHaus.{u} κ := Limits.pullback f' g'
  let q₀ : yY.obj P ⟶ W := sq.lift (yY.map (Limits.pullback.fst f' g') ≫ pY')
    (yY.map (Limits.pullback.snd f' g') ≫ pZ') (by
      change yY.map (Limits.pullback.fst f' g') ≫ pY' ≫ f₀ =
        yY.map (Limits.pullback.snd f' g') ≫ pZ' ≫ g₀
      rw [← yY.map_preimage (pY' ≫ f₀), ← yY.map_preimage (pZ' ≫ g₀),
        ← Functor.map_comp, ← Functor.map_comp, Limits.pullback.condition])
  have hq₀ : Epi q₀ := by
    rw [epi_iff_surjective_on_kappaStonean]; intro T w
    obtain ⟨y', hy'⟩ := (epi_iff_surjective_on_kappaStonean κ pY).mp inferInstance T
      (fst.hom.app (op T.toCompHaus) w)
    obtain ⟨z', hz'⟩ := (epi_iff_surjective_on_kappaStonean κ pZ).mp inferInstance T
      (snd.hom.app (op T.toCompHaus) w)
    have h3 : (yY.map f').hom.app (op T.toCompHaus) y' =
        (yY.map g').hom.app (op T.toCompHaus) z' := by
      rw [yY.map_preimage, yY.map_preimage]
      change f.hom.app _ (pY.hom.app _ y') = g.hom.app _ (pZ.hom.app _ z'); rw [hy', hz']
      exact congrArg (fun φ : W ⟶ (pykStoneanYoneda κ).obj S ↦
        φ.hom.app (op T.toCompHaus) w) sq.w
    have hcomm : y'.down ≫ f' = z'.down ≫ g' := congrArg ULift.down h3
    let u' : (yY.obj P).obj.obj (op T.toCompHaus) := ⟨Limits.pullback.lift y'.down z'.down hcomm⟩
    have hsqEval := sq.map (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op T.toCompHaus))
    refine ⟨u', ((Limits.Types.isPullback_iff _ _ _ _).mp hsqEval).2.1 _ _
      ⟨(congrArg (fun φ : yY.obj P ⟶ Y ↦ φ.hom.app (op T.toCompHaus) u') (sq.lift_fst _ _ _)).trans
        ((congrArg (pY.hom.app _) (ULift.ext (Limits.pullback.lift_fst _ _ hcomm))).trans hy'),
       (congrArg (fun φ : yY.obj P ⟶ Z ↦ φ.hom.app (op T.toCompHaus) u') (sq.lift_snd _ _ _)).trans
        ((congrArg (pZ.hom.app _) (ULift.ext (Limits.pullback.lift_snd _ _ hcomm))).trans hz')⟩⟩
  have hpi : Epi (yY.map P.presentationPi) := by
    rw [epi_iff_surjective_on_kappaStonean]; intro T ⟨φ⟩
    obtain ⟨φ', hφ'⟩ := Projective.factors φ P.presentationPi; exact ⟨⟨φ'⟩, congrArg ULift.up hφ'⟩
  exact @isQuasicompact_of_stonean_epi _ _ _ P.presentation W (yY.map P.presentationPi ≫ q₀)
    (@epi_comp _ _ _ _ _ _ hpi q₀ hq₀)

/-- `PykSet κ` is a locally weakly contractible topos generated by coherent projective
representables on `KappaStonean κ`. -/
instance isLocallyWeaklyContractible_pykSet :
    TauCeti.Topos.IsLocallyWeaklyContractible (PykSet.{u} κ) where
  exists_effectiveEpiFamily X := by
    obtain ⟨ι, S, π, hfam, _⟩ := pykSet_exists_stonean_cover κ X
    exact ⟨ι, fun i ↦ (pykStoneanYoneda κ).obj (S i), π, hfam, fun i ↦
      ⟨isQuasicompact_pykStoneanYoneda κ (S i), isQuasiseparated_pykStoneanYoneda κ (S i),
        inferInstance⟩⟩

/-- **Stonean Finitary Site Equivalences and Projective Generators**:
`Pyknotic κ A` is equivalent to coherent `KappaProfinite κ`, coherent `KappaStonean κ`, and
extensive `KappaStonean κ` sheaves (finite-product preserving presheaves), with locally weakly
contractible projective generators `pykStoneanYoneda.obj S` in `PykSet κ`. -/
theorem extrDisc_finitarySite_projectiveGenerators
    (A : Type w) [Category.{v} A] [HasLimitsOfSize.{u, u + 1} A]
    (F : (KappaStonean.{u} κ)ᵒᵖ ⥤ A) :
    (Nonempty (Pyknotic.{u} κ A ≌ Sheaf (coherentTopology (KappaProfinite.{u} κ)) A) ∧
     Nonempty (Sheaf (coherentTopology (KappaProfinite.{u} κ)) A ≌
       Sheaf (coherentTopology (KappaStonean.{u} κ)) A) ∧
     Nonempty (Sheaf (coherentTopology (KappaStonean.{u} κ)) A ≌
       Sheaf (extensiveTopology (KappaStonean.{u} κ)) A)) ∧
    (Presheaf.IsSheaf (coherentTopology (KappaStonean.{u} κ)) F ↔
      PreservesFiniteProducts F) ∧
    ((∀ S : KappaStonean.{u} κ, Projective ((pykStoneanYoneda κ).obj S)) ∧
     (∀ {X Y : PykSet.{u} κ} (f : X ⟶ Y),
       Epi f ↔ ∀ S : KappaStonean.{u} κ, Function.Surjective (f.hom.app (op S.toCompHaus))) ∧
     (∀ X : PykSet.{u} κ, ∃ (ι : Type (u + 1)) (S : ι → KappaStonean.{u} κ)
       (π : (i : ι) → (pykStoneanYoneda κ).obj (S i) ⟶ X), EffectiveEpi (Sigma.desc π)) ∧
     TauCeti.Topos.IsLocallyWeaklyContractible (PykSet.{u} κ)) :=
  ⟨⟨⟨(pykProfiniteEquivCompHaus κ A).symm⟩, ⟨(pykStoneanEquivProfinite κ A).symm⟩,
      ⟨pykStoneanCoherentExtensiveEquiv κ A⟩⟩,
    Presheaf.isSheaf_iff_preservesFiniteProducts_of_projective F,
    ⟨fun _ ↦ inferInstance, fun f ↦ epi_iff_surjective_on_kappaStonean κ f, fun X ↦
      let ⟨ι, S, π, _, heff⟩ := pykSet_exists_stonean_cover κ X; ⟨ι, S, π, heff⟩, inferInstance⟩⟩

end YonedaAndGenerators

end ProjectiveGenerators

private lemma isClopen_preimage_coproduct_iota {κ : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)]
    {S : KappaCompHaus.{u} κ} {α : Type} [Finite α] {Y : α → KappaCompHaus.{u} κ}
    (g : S ⟶ (∐ Y : KappaCompHaus.{u} κ)) (a : α) : IsClopen (g ⁻¹' Set.range (Sigma.ι Y a)) :=
  have e := CompHausLike.Sigma.isOpenEmbedding_ι Y a
  ⟨(isCompact_range e.continuous).isClosed.preimage g.hom.hom.continuous,
    e.isOpen_range.preimage g.hom.hom.continuous⟩

private noncomputable def clopenFactorMap {κ : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)]
    {S : KappaCompHaus.{u} κ} {α : Type} [Finite α] {Y : α → KappaCompHaus.{u} κ}
    (g : S ⟶ (∐ Y : KappaCompHaus.{u} κ)) (a : α) (V : KappaCompHaus.{u} κ)
    (ιV : V ⟶ S) (hV : ∀ v : V, g (ιV v) ∈ Set.range (Sigma.ι Y a)) :
    {h : V ⟶ Y a // h ≫ Sigma.ι Y a = ιV ≫ g} := by
  classical
  let e := CompHausLike.Sigma.isOpenEmbedding_ι Y a
  have hcomp : Sigma.ι Y a ∘ (fun v ↦ (hV v).choose) = fun v ↦ g (ιV v) :=
    funext (hV · |>.choose_spec)
  exact ⟨ConcreteCategory.ofHom ⟨fun v ↦ (hV v).choose, e.isEmbedding.continuous_iff.mpr
    (hcomp.symm ▸ g.hom.hom.continuous.comp ιV.hom.hom.continuous)⟩,
      by ext v; exact (hV v).choose_spec⟩

private lemma exists_coproduct_component {P : TopCat.{u} → Prop}
    [HasExplicitFiniteCoproducts.{0, u} P] {α : Type} [Finite α] (Y : α → CompHausLike.{u} P)
    (z : (∐ Y : CompHausLike.{u} P)) : ∃ a : α, z ∈ Set.range (Sigma.ι Y a) := by
  let i : (∐ Y : CompHausLike.{u} P) ≅ CompHausLike.finiteCoproduct Y :=
    (colimit.isColimit _).coconePointUniqueUpToIso (CompHausLike.finiteCoproduct.isColimit _)
  obtain ⟨a, y, hy⟩ := CompHausLike.finiteCoproduct.ι_jointly_surjective Y (i.hom z)
  have hι : Sigma.ι Y a ≫ i.hom = CompHausLike.finiteCoproduct.ι Y a :=
    colimit.comp_coconePointUniqueUpToIso_hom _ (⟨a⟩ : Discrete α)
  have hinv := congrArg i.inv <| show i.hom (Sigma.ι Y a y) = i.hom z by
    change (Sigma.ι Y a ≫ i.hom) y = i.hom z; rw [hι, ← hy]
  change (i.hom ≫ i.inv) (Sigma.ι Y a y) = (i.hom ≫ i.inv) z at hinv
  exact ⟨a, y, by rwa [i.hom_inv_id] at hinv⟩

/-! ### 3. Conservative Ultrafilter-Germ Points and Deligne's Enough Points Theorem -/

section ConservativePoints
variable {κ : Cardinal.{u}}

/-- The cofiltered poset of clopen neighborhoods of a point `s : S` in `S : KappaStonean κ`. -/
@[expose] def ClopenNbhd (S : KappaStonean.{u} κ) (s : S) : Type u :=
  {U : TopologicalSpace.Clopens S // s ∈ U}

namespace ClopenNbhd
instance (S : KappaStonean.{u} κ) (s : S) : PartialOrder (ClopenNbhd S s) := Subtype.partialOrder _
instance (S : KappaStonean.{u} κ) (s : S) : Top (ClopenNbhd S s) := ⟨⟨⊤, Set.mem_univ s⟩⟩
instance (S : KappaStonean.{u} κ) (s : S) : OrderTop (ClopenNbhd S s) :=
  ⟨fun _ _ _ ↦ Set.mem_univ _⟩
instance (S : KappaStonean.{u} κ) (s : S) : Nonempty (ClopenNbhd S s) := ⟨⊤⟩
instance (S : KappaStonean.{u} κ) (s : S) : IsCofiltered (ClopenNbhd S s) where
  cone_objs U V := ⟨⟨U.1 ⊓ V.1, ⟨U.2, V.2⟩⟩, homOfLE (show U.1 ⊓ V.1 ≤ U.1 from inf_le_left),
    homOfLE (show U.1 ⊓ V.1 ≤ V.1 from inf_le_right), trivial⟩
  cone_maps U _ _ _ := ⟨U, 𝟙 U, Subsingleton.elim _ _⟩
  nonempty := inferInstance
instance (S : KappaStonean.{u} κ) (s : S) : InitiallySmall.{u + 1} (ClopenNbhd S s) :=
  @initiallySmall_of_essentiallySmall.{u + 1} (ClopenNbhd S s) _ _
end ClopenNbhd

private noncomputable def clopenNbhdObj {S : KappaStonean.{u} κ} {s : S}
    (U : ClopenNbhd S s) : KappaStonean.{u} κ :=
  have : CompactSpace U.1 := isCompact_iff_compactSpace.mp U.1.isClopen.isClosed.isCompact
  have : ExtremallyDisconnected U.1 := extremallyDisconnected_of_isClopen U.1.isClopen
  KappaStonean.of κ U.1 ((Cardinal.mk_subtype_le _).trans_lt S.prop.2)

/-- Functor sending a clopen neighborhood `U ∈ ClopenNbhd S s` to `KappaCompHaus κ`. -/
noncomputable def clopenNbhdFunctor (κ : Cardinal.{u}) (S : KappaStonean.{u} κ) (s : S) :
    ClopenNbhd S s ⥤ KappaCompHaus.{u} κ where
  obj U := (clopenNbhdObj (s := s) U).toCompHaus
  map {_ _} f := ConcreteCategory.ofHom ⟨Set.inclusion f.le, continuous_inclusion f.le⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private lemma clopenNbhdFunctor_cover (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    (S : KappaStonean.{u} κ) (s : S) :
    ∀ ⦃X : KappaCompHaus.{u} κ⦄, ∀ R ∈ coherentTopology (KappaCompHaus.{u} κ) X,
      ∀ ⦃U : ClopenNbhd S s⦄ (f : (clopenNbhdFunctor κ S s).obj U ⟶ X),
      ∃ (Y : KappaCompHaus.{u} κ) (g : Y ⟶ X) (_ : R.arrows g) (V : ClopenNbhd S s) (q : V ⟶ U)
        (a : (clopenNbhdFunctor κ S s).obj V ⟶ Y), a ≫ g = (clopenNbhdFunctor κ S s).map q ≫ f := by
  intro X R hR U f
  obtain ⟨α, _, Y, π, _, hπR⟩ := (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily R).mp hR
  have : EffectiveEpi (Sigma.desc π) := inferInstance
  have : Projective ((clopenNbhdFunctor κ S s).obj U) :=
    inferInstanceAs (Projective (clopenNbhdObj U).toCompHaus)
  obtain ⟨g, hg⟩ := Projective.factors f (Sigma.desc π)
  obtain ⟨a, ha⟩ := exists_coproduct_component Y (g ⟨s, U.2⟩)
  have hW₀ := isClopen_preimage_coproduct_iota g a
  let V : ClopenNbhd S s := ⟨⟨_, ⟨U.1.isClopen.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
    hW₀.1, U.1.isClopen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hW₀.2⟩⟩, ⟨⟨s, U.2⟩, ha, rfl⟩⟩
  let q : V ⟶ U := homOfLE fun _ ⟨w, _, hw⟩ ↦ hw ▸ w.2
  obtain ⟨h, hh⟩ := clopenFactorMap g a _ ((clopenNbhdFunctor κ S s).map q) fun ⟨_, _, hw, rfl⟩ ↦ hw
  exact ⟨Y a, π a, hπR a, V, q, h,
    by rw [← Sigma.ι_comp_desc π a, ← Category.assoc, hh, Category.assoc, hg]⟩

/-- The ultrafilter-germ point of `coherentTopology (KappaCompHaus κ)` associated to `s : S`. -/
noncomputable def pyknoticUltrafilterPoint (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    (S : KappaStonean.{u} κ) (s : S) :
    GrothendieckTopology.Point.{u + 1} (coherentTopology (KappaCompHaus.{u} κ)) :=
  GrothendieckTopology.Point.ofIsCofiltered.{u + 1} (clopenNbhdFunctor κ S s)
    (clopenNbhdFunctor_cover κ S s)

/-- The family of all ultrafilter-germ points arising from `(S : KappaStonean κ, s : S)`. -/
@[expose] noncomputable def pyknoticUltrafilterPoints (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] :
    ObjectProperty (GrothendieckTopology.Point.{u + 1} (coherentTopology (KappaCompHaus.{u} κ))) :=
  ObjectProperty.ofObj fun p : Σ S : KappaStonean.{u} κ, S ↦ pyknoticUltrafilterPoint κ p.1 p.2

lemma pyknoticUltrafilterPoints_def (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] :
    pyknoticUltrafilterPoints κ = ObjectProperty.ofObj fun p : Σ S : KappaStonean.{u} κ, S ↦
      pyknoticUltrafilterPoint κ p.1 p.2 := rfl

instance [Fact (ℵ₀ ≤ κ)] : ObjectProperty.Small.{u + 1} (pyknoticUltrafilterPoints κ) := by
  rw [pyknoticUltrafilterPoints_def]; infer_instance

open GrothendieckTopology.Point.ofIsCofiltered in
/-- The `κ`-Stonean ultrafilter-germ points form a conservative family for `KappaCompHaus κ`. -/
theorem pyknoticUltrafilterPoints_isConservative (κ : Cardinal.{u})
    [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit] :
    (pyknoticUltrafilterPoints κ).IsConservativeFamilyOfPoints := by
  classical
  refine ObjectProperty.IsConservativeFamilyOfPoints.mk' fun X R hR ↦ ?_
  let S := X.presentation; let π := X.presentationPi
  have hpt : ∀ s : S, ∃ (V : ClopenNbhd S s) (Y : KappaCompHaus.{u} κ) (g : Y ⟶ X)
      (_ : R.arrows g) (h : (clopenNbhdFunctor κ S s).obj V ⟶ Y),
      h ≫ g = ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtype_val⟩ ≫ π := by
    intro s
    let Φ : (pyknoticUltrafilterPoints κ).FullSubcategory := ⟨pyknoticUltrafilterPoint κ S s,
      (pyknoticUltrafilterPoints_def κ).symm ▸
        ObjectProperty.ofObj.mk (⟨S, s⟩ : Σ T : KappaStonean.{u} κ, T)⟩
    let ιtop : (clopenNbhdFunctor κ S s).obj ⊤ ⟶ S.toCompHaus :=
      ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨Y, g, hg, y, hy⟩ := hR Φ (fiberMk.{u + 1, u, u, u, u + 1} (ιtop ≫ π))
    obtain ⟨U, h, rfl⟩ := fiberMk_jointly_surjective.{u + 1, u, u, u, u + 1} y
    have hy0 : (fiber.{u + 1, u, u, u, u + 1} (clopenNbhdFunctor κ S s)).map g
        (fiberMk.{u + 1, u, u, u, u + 1} h) = fiberMk.{u + 1, u, u, u, u + 1} (ιtop ≫ π) := hy
    rw [fiber_map_fiberMk] at hy0
    have hy' : fiberMk.{u + 1, u, u, u, u + 1} (h ≫ g) = fiberMk.{u + 1, u, u, u, u + 1}
        ((clopenNbhdFunctor κ S s).map (homOfLE (le_top : U ≤ ⊤)) ≫ ιtop ≫ π) := by
      rw [fiberMk_map_comp, hy0]
    obtain ⟨V, q, hq⟩ := exists_of_fiberMk_eq_fiberMk.{u + 1, u, u, u, u + 1} hy'
    exact ⟨V, Y, g, hg, (clopenNbhdFunctor κ S s).map q ≫ h, by rw [Category.assoc, hq]; ext; rfl⟩
  choose V Y g hg h fac using hpt
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun s : S ↦ (V s).1.1)
    (fun s ↦ (V s).1.isClopen.isOpen) (fun s _ ↦ Set.mem_iUnion.mpr ⟨s, (V s).2⟩)
  let e := (Fintype.equivFin F).symm
  refine coherentTopology.mem_sieves_of_hasEffectiveEpiFamily R ⟨Fin (Fintype.card F),
    inferInstance, fun j ↦ (clopenNbhdFunctor κ S (e j).1).obj (V (e j).1),
    fun _ ↦ ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtype_val⟩ ≫ π,
    ((KappaCompHaus.effectiveEpiFamily_tfae κ _ _).out 3 1).mp fun x ↦ ?_,
    fun j ↦ by dsimp; rw [← fac (e j).1]; exact R.downward_closed (hg (e j).1) _⟩
  obtain ⟨s₀, rfl⟩ := X.presentationPi_surjective x
  obtain ⟨s₁, hs₁F, hs₁V⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ s₀))
  refine ⟨e.symm ⟨s₁, hs₁F⟩, ⟨s₀, ?_⟩, rfl⟩
  change s₀ ∈ (V (e (e.symm ⟨s₁, hs₁F⟩)).1).1.1
  rwa [congrArg Subtype.val (e.apply_symm_apply ⟨s₁, hs₁F⟩)]

/-- **Deligne's Enough Points for Pyknotic Toposes**: `pyknoticUltrafilterPoints κ` is a
`(u + 1)`-small conservative family of points of `coherentTopology (KappaCompHaus.{u} κ)`. -/
theorem pyknoticTopos_conservativePoints_ultrafilter (κ : Cardinal.{u})
    [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit] :
    ObjectProperty.Small.{u + 1} (pyknoticUltrafilterPoints κ) ∧
    (pyknoticUltrafilterPoints κ).IsConservativeFamilyOfPoints ∧
    GrothendieckTopology.HasEnoughPoints.{u + 1} (coherentTopology (KappaCompHaus.{u} κ)) ∧
    JointlyReflectIsomorphisms (fun Φ : (pyknoticUltrafilterPoints κ).FullSubcategory ↦
      Φ.obj.sheafFiber (A := Type (u + 1))) ∧
    JointlyReflectMonomorphisms (fun Φ : (pyknoticUltrafilterPoints κ).FullSubcategory ↦
      Φ.obj.sheafFiber (A := Type (u + 1))) ∧
    JointlyReflectEpimorphisms (fun Φ : (pyknoticUltrafilterPoints κ).FullSubcategory ↦
      Φ.obj.sheafFiber (A := Type (u + 1))) ∧
    JointlyFaithful (fun Φ : (pyknoticUltrafilterPoints κ).FullSubcategory ↦
      Φ.obj.sheafFiber (A := Type (u + 1))) :=
  have hc := pyknoticUltrafilterPoints_isConservative κ
  ⟨inferInstance, hc, ⟨pyknoticUltrafilterPoints κ, inferInstance, hc⟩,
    hc.jointlyReflectIsomorphisms _, hc.jointlyReflectMonomorphisms _,
    hc.jointlyReflectEpimorphisms _, hc.jointlyFaithful _⟩

end ConservativePoints

/-! ### 4. Exactness of Restriction and Kan Universe-Change Along `κ ≤ κ'` -/

section UniverseChange
instance (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] : HasTerminal (KappaCompHaus.{u} κ) :=
  (KappaCompHaus.isTerminalPUnit κ).hasTerminal
instance (κ : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] : HasFiniteLimits (KappaCompHaus.{u} κ) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

section KappaIncl
variable {κ κ' : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit] [Fact (ℵ₀ ≤ κ')]

/-- Canonical inclusion functor `KappaCompHaus κ ⥤ KappaCompHaus κ'` for `κ ≤ κ'`. -/
abbrev kappaIncl (hκ : κ ≤ κ') : KappaCompHaus.{u} κ ⥤ KappaCompHaus.{u} κ' :=
  CompHausLike.toCompHausLike fun _ h ↦ lt_of_lt_of_le h hκ

instance (hκ : κ ≤ κ') : (kappaIncl hκ).Full := (CompHausLike.fullyFaithfulToCompHausLike _).full
instance (hκ : κ ≤ κ') : (kappaIncl hκ).Faithful :=
  (CompHausLike.fullyFaithfulToCompHausLike _).faithful

instance (hκ : κ ≤ κ') : PreservesFiniteLimits (kappaIncl hκ) :=
  have : PreservesLimit (Functor.empty (KappaCompHaus.{u} κ)) (kappaIncl hκ) :=
    preservesTerminal_of_iso (kappaIncl hκ) ((kappaIncl hκ).mapIso
      (terminalIsTerminal.uniqueUpToIso (KappaCompHaus.isTerminalPUnit κ)) ≪≫
      (KappaCompHaus.isTerminalPUnit κ').uniqueUpToIso terminalIsTerminal)
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (kappaIncl hκ) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  have : PreservesLimitsOfShape WalkingCospan (kappaIncl hκ) := ⟨fun {F} ↦
    let D := cospan (F.map WalkingCospan.Hom.inl) (F.map WalkingCospan.Hom.inr)
    have : PreservesLimit D (kappaIncl hκ ⋙ compHausLikeToTop (KappaSmall κ')) :=
      inferInstanceAs (PreservesLimit _ (compHausLikeToTop (KappaSmall κ)))
    have : PreservesLimit D (kappaIncl hκ) :=
      preservesLimit_of_reflects_of_preserves (kappaIncl hκ) (compHausLikeToTop (KappaSmall κ'))
    preservesLimit_of_iso_diagram _ (diagramIsoCospan F).symm⟩
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

instance (hκ : κ ≤ κ') : RepresentablyFlat (kappaIncl hκ) := flat_of_preservesFiniteLimits _

instance (hκ : κ ≤ κ') : (kappaIncl hκ).IsContinuous
    (coherentTopology (KappaCompHaus.{u} κ)) (coherentTopology (KappaCompHaus.{u} κ')) := by
  rw [Functor.isContinuous_iff_coverPreserving]; refine ⟨fun {U R} hR ↦ ?_⟩
  obtain ⟨α, _, Y, π, hfam, hπR⟩ :=
    (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily R).mp hR
  have hfam' := ((KappaCompHaus.effectiveEpiFamily_tfae κ' (fun a ↦ (kappaIncl hκ).obj (Y a))
    (fun a ↦ (kappaIncl hκ).map (π a))).out 3 1).mp
      (((KappaCompHaus.effectiveEpiFamily_tfae κ Y π).out 1 3).mp hfam)
  exact coherentTopology.mem_sieves_of_hasEffectiveEpiFamily _
    ⟨α, inferInstance, _, _, hfam', fun a ↦ ⟨Y a, π a, 𝟙 _, hπR a, by simp⟩⟩

instance (hκ : κ ≤ κ') : (kappaIncl hκ).IsCocontinuous
    (coherentTopology (KappaCompHaus.{u} κ)) (coherentTopology (KappaCompHaus.{u} κ')) where
  cover_lift {U S} hS := by
    obtain ⟨α, _, Y, π, _, hπS⟩ :=
      (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily S).mp hS
    have : EffectiveEpi (Sigma.desc π) := inferInstance
    have : Projective ((kappaIncl hκ).obj U.presentation.toCompHaus) :=
      compHausLike_projective_of_extrDisc (fun _ h ↦ (KappaCompHaus.epi_iff_surjective κ' _).mp h)
        _ U.presentation.prop.1
    obtain ⟨g, hg⟩ := Projective.factors ((kappaIncl hκ).map U.presentationPi) (Sigma.desc π)
    let V : α → KappaCompHaus.{u} κ := fun a ↦
      have : CompactSpace (g ⁻¹' Set.range (Sigma.ι Y a)) :=
        isCompact_iff_compactSpace.mp (isClopen_preimage_coproduct_iota g a).1.isCompact
      KappaCompHaus.of κ (g ⁻¹' Set.range (Sigma.ι Y a))
        ((Cardinal.mk_subtype_le _).trans_lt U.presentation.prop.2)
    let ιV : (a : α) → V a ⟶ U.presentation.toCompHaus :=
      fun _ ↦ ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    refine coherentTopology.mem_sieves_of_hasEffectiveEpiFamily _
      ⟨α, inferInstance, V, fun a ↦ ιV a ≫ U.presentationPi,
        ((KappaCompHaus.effectiveEpiFamily_tfae κ V _).out 3 1).mp fun u ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := U.presentationPi_surjective u
      obtain ⟨a, ha⟩ := exists_coproduct_component Y (g z); exact ⟨a, ⟨z, ha⟩, rfl⟩
    · obtain ⟨h, hh⟩ := clopenFactorMap g a ((kappaIncl hκ).obj (V a))
        ((kappaIncl hκ).map (ιV a)) fun ⟨_, hz⟩ ↦ hz
      have hp : (kappaIncl hκ).map (ιV a ≫ U.presentationPi) = h ≫ π a := by
        rw [Functor.map_comp, ← hg, ← Category.assoc, ← hh, Category.assoc, Sigma.ι_comp_desc]
      change S.arrows ((kappaIncl hκ).map (ιV a ≫ U.presentationPi))
      rw [hp]; exact S.downward_closed (hπS a) h

private noncomputable def lanEvaluationIsoColim' {C D E : Type*} [Category* C] [Category* D]
    [Category* E] (F : C ⥤ D) (X : D) [∀ G : C ⥤ E, F.HasPointwiseLeftKanExtension G]
    [∀ G : C ⥤ E, F.HasLeftKanExtension G] [HasColimitsOfShape (CostructuredArrow F X) E] :
    F.lan ⋙ (evaluation D E).obj X ≅
      (Functor.whiskeringLeft _ _ E).obj (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents (fun G ↦ F.leftKanExtensionObjIsoColimit G X) fun {G₁ G₂} φ ↦ by
    apply (F.isPointwiseLeftKanExtensionLeftKanExtensionUnit G₁ X).hom_ext; intro T
    have h₁ (G : C ⥤ E) := F.ι_leftKanExtensionObjIsoColimit_hom G X T
    have h₂ := congr_app (F.lanUnit.naturality φ) T.left
    dsimp at h₁ h₂ ⊢; simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
    calc _ = φ.app T.left ≫ colimit.ι (CostructuredArrow.proj F X ⋙ G₂) T := by
          rw [Category.assoc, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁ G₂]
      _ = colimit.ι (CostructuredArrow.proj F X ⋙ G₁) T ≫ colimMap
            (Functor.whiskerLeft (CostructuredArrow.proj F X) φ) := by rw [ι_colimMap]; rfl
      _ = _ := by rw [← reassoc_of% (h₁ G₁), Category.assoc]

omit [Fact κ.IsStrongLimit] in
private lemma lan_preservesFiniteLimits_kappaIncl (hκ : κ ≤ κ') : PreservesFiniteLimits
    ((kappaIncl hκ).op.lan : _ ⥤ (KappaCompHaus.{u} κ')ᵒᵖ ⥤ Type (u + 1)) := by
  refine preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} _ fun (J : Type) _ _ ↦
    preservesLimitsOfShape_of_evaluation _ J fun K ↦ ?_
  have : PreservesFiniteLimits (kappaIncl hκ) := inferInstance
  have : IsFiltered (CostructuredArrow (kappaIncl hκ).op K) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence (kappaIncl hκ) (unop K))
  have : PreservesFiniteLimits (colim : (CostructuredArrow (kappaIncl hκ).op K ⥤ Type (u + 1)) ⥤
      Type (u + 1)) := filtered_colim_preservesFiniteLimits_of_types.{u, u + 1, u + 1}
  exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColim' (kappaIncl hκ).op K).symm

end KappaIncl

/-- Restriction of `κ'`-pyknotic sets along `κ ≤ κ'`. -/
noncomputable def pyknoticRestriction (κ κ' : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] [Fact (ℵ₀ ≤ κ')]
    (hκ : κ ≤ κ') : PykSet.{u} κ' ⥤ PykSet.{u} κ :=
  (kappaIncl hκ).sheafPushforwardContinuous (Type (u + 1)) _ _
/-- Left Kan / sheafification extension of `κ`-pyknotic sets along `κ ≤ κ'`. -/
noncomputable def pyknoticExtension (κ κ' : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] [Fact (ℵ₀ ≤ κ')]
    (hκ : κ ≤ κ') : PykSet.{u} κ ⥤ PykSet.{u} κ' :=
  (kappaIncl hκ).sheafPullback (Type (u + 1)) _ _
/-- Right Kan extension of `κ`-pyknotic sets along `κ ≤ κ'`. -/
noncomputable def pyknoticRan (κ κ' : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit]
    [Fact (ℵ₀ ≤ κ')] (hκ : κ ≤ κ') : PykSet.{u} κ ⥤ PykSet.{u} κ' :=
  (kappaIncl hκ).sheafPushforwardCocontinuous (Type (u + 1)) _ _
/-- The extension-restriction adjunction
`pyknoticExtension κ κ' hκ ⊣ pyknoticRestriction κ κ' hκ`. -/
noncomputable def pyknoticExtensionRestrictionAdj (κ κ' : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    [Fact (ℵ₀ ≤ κ')] (hκ : κ ≤ κ') :
    pyknoticExtension κ κ' hκ ⊣ pyknoticRestriction κ κ' hκ :=
  (kappaIncl hκ).sheafAdjunctionContinuous (Type (u + 1)) _ _
/-- The restriction-right-Kan adjunction `pyknoticRestriction κ κ' hκ ⊣ pyknoticRan κ κ' hκ`. -/
noncomputable def pyknoticRestrictionRanAdj (κ κ' : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    [Fact κ.IsStrongLimit] [Fact (ℵ₀ ≤ κ')] (hκ : κ ≤ κ') :
    pyknoticRestriction κ κ' hκ ⊣ pyknoticRan κ κ' hκ :=
  (kappaIncl hκ).sheafAdjunctionCocontinuous (Type (u + 1)) _ _
instance {κ κ' : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)] [Fact (ℵ₀ ≤ κ')] (hκ : κ ≤ κ') :
    (pyknoticRestriction κ κ' hκ).IsRightAdjoint :=
  (pyknoticExtensionRestrictionAdj κ κ' hκ).isRightAdjoint
instance {κ κ' : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit] [Fact (ℵ₀ ≤ κ')]
    (hκ : κ ≤ κ') : (pyknoticRestriction κ κ' hκ).IsLeftAdjoint :=
  (pyknoticRestrictionRanAdj κ κ' hκ).isLeftAdjoint
instance {κ κ' : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)] [Fact (ℵ₀ ≤ κ')] (hκ : κ ≤ κ') :
    (pyknoticExtension κ κ' hκ).IsLeftAdjoint :=
  (pyknoticExtensionRestrictionAdj κ κ' hκ).isLeftAdjoint
instance {κ κ' : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit] [Fact (ℵ₀ ≤ κ')]
    (hκ : κ ≤ κ') : (pyknoticRan κ κ' hκ).IsRightAdjoint :=
  (pyknoticRestrictionRanAdj κ κ' hκ).isRightAdjoint
noncomputable instance {κ κ' : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)] [Fact (ℵ₀ ≤ κ')] (hκ : κ ≤ κ') :
    PreservesFiniteLimits (pyknoticExtension κ κ' hκ) :=
  have := lan_preservesFiniteLimits_kappaIncl hκ
  Functor.sheafPullbackConstruction.preservesFiniteLimits (kappaIncl hκ) (Type (u + 1)) _ _

private noncomputable def pyknoticRanFullyFaithful (κ κ' : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    [Fact κ.IsStrongLimit] [Fact (ℵ₀ ≤ κ')] (hκ : κ ≤ κ') :
    (pyknoticRan κ κ' hκ).FullyFaithful :=
  have : IsIso (pyknoticRestrictionRanAdj κ κ' hκ).counit :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun F ↦
      have : IsIso ((sheafToPresheaf (coherentTopology (KappaCompHaus.{u} κ))
          (Type (u + 1))).map ((pyknoticRestrictionRanAdj κ κ' hκ).counit.app F)) := by
        change IsIso (((pyknoticRestrictionRanAdj κ κ' hκ).counit.app F).hom)
        dsimp [pyknoticRestrictionRanAdj]; rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom]
        exact (inferInstance :
          IsIso (((kappaIncl hκ).op.ranAdjunction (Type (u + 1))).counit.app F.obj))
      isIso_of_reflects_iso ((pyknoticRestrictionRanAdj κ κ' hκ).counit.app F) (sheafToPresheaf _ _)
  Adjunction.fullyFaithfulROfIsIsoCounit (pyknoticRestrictionRanAdj κ κ' hκ)

instance {κ κ' : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit] [Fact (ℵ₀ ≤ κ')]
    (hκ : κ ≤ κ') : (pyknoticRan κ κ' hκ).Full := (pyknoticRanFullyFaithful κ κ' hκ).full
instance {κ κ' : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)] [Fact κ.IsStrongLimit] [Fact (ℵ₀ ≤ κ')]
    (hκ : κ ≤ κ') : (pyknoticRan κ κ' hκ).Faithful := (pyknoticRanFullyFaithful κ κ' hκ).faithful

/-- **Exactness of Pyknotic Universe-Change Functors**:
Adjoint triple `pyknoticExtension κ κ' hκ ⊣ pyknoticRestriction κ κ' hκ ⊣ pyknoticRan κ κ' hκ`,
exactness of restriction and extension, and full faithfulness of `pyknoticRan κ κ' hκ`. -/
theorem pyknoticRestriction_preserves_finiteLimitsColim (κ κ' : Cardinal.{u}) [Fact (ℵ₀ ≤ κ)]
    [Fact κ.IsStrongLimit] [Fact (ℵ₀ ≤ κ')] (hκ : κ ≤ κ') :
    (Nonempty (pyknoticExtension κ κ' hκ ⊣ pyknoticRestriction κ κ' hκ) ∧
     Nonempty (pyknoticRestriction κ κ' hκ ⊣ pyknoticRan κ κ' hκ)) ∧
    (PreservesLimitsOfSize.{u, u + 1} (pyknoticRestriction κ κ' hκ) ∧
     PreservesFiniteLimits (pyknoticRestriction κ κ' hκ) ∧
     PreservesColimitsOfSize.{u, u + 1} (pyknoticRestriction κ κ' hκ) ∧
     PreservesFiniteColimits (pyknoticRestriction κ κ' hκ)) ∧
    (PreservesColimitsOfSize.{u, u + 1} (pyknoticExtension κ κ' hκ) ∧
     PreservesFiniteColimits (pyknoticExtension κ κ' hκ) ∧
       PreservesFiniteLimits (pyknoticExtension κ κ' hκ)) ∧
    (PreservesLimitsOfSize.{u, u + 1} (pyknoticRan κ κ' hκ) ∧
     PreservesFiniteLimits (pyknoticRan κ κ' hκ) ∧
     (pyknoticRan κ κ' hκ).Full ∧ (pyknoticRan κ κ' hκ).Faithful) :=
  have h1 := pyknoticExtensionRestrictionAdj κ κ' hκ
  have h2 := pyknoticRestrictionRanAdj κ κ' hκ
  ⟨⟨⟨h1⟩, ⟨h2⟩⟩, ⟨h1.rightAdjoint_preservesLimits,
    preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} _ fun _ _ _ ↦ inferInstance,
    h2.leftAdjoint_preservesColimits,
    preservesFiniteColimits_of_preservesFiniteColimitsOfSize.{0} _ fun _ _ _ ↦ inferInstance⟩,
    ⟨h1.leftAdjoint_preservesColimits, preservesFiniteColimits_of_preservesFiniteColimitsOfSize.{0}
      _ fun _ _ _ ↦ inferInstance, inferInstance⟩, ⟨h2.rightAdjoint_preservesLimits,
    preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} _ fun _ _ _ ↦ inferInstance,
    inferInstance, inferInstance⟩⟩
end UniverseChange

/-! ### 5. Pro-Discrete Limits and Concrete Zero-Axiom Witnesses -/

section ProDiscreteAndWitnesses
/-- The `κ`-pyknotic set represented by a finite discrete space `X : Type u`. -/
noncomputable def pykDiscrete (κ : Cardinal.{u}) [hκ : Fact (ℵ₀ ≤ κ)] (X : Type u) [Finite X] :
    PykSet.{u} κ :=
  let : TopologicalSpace X := ⊥; have : DiscreteTopology X := ⟨rfl⟩
  (pykCompHausYoneda κ).obj (KappaCompHaus.of κ X
    ((Cardinal.lt_aleph0_of_finite X).trans_le hκ.out))

/-- Every `S : KappaProfinite κ` is the cofiltered limit of its finite discrete quotients. -/
theorem kappaProfinite_asLimit_discrete (κ : Cardinal.{u}) [hκ : Fact (ℵ₀ ≤ κ)]
    (S : KappaProfinite.{u} κ) :
    let S_p : Profinite.{u} := (kappaProfiniteToProfinite κ).obj S
    ∃ (D : DiscreteQuotient S_p ⥤ KappaCompHaus.{u} κ)
      (_ : ∀ d, ((D.obj d).toTop : Type u) = S_p.fintypeDiagram.obj d),
      Nonempty ((pykCompHausYoneda κ).obj ((kappaProfiniteToCompHaus κ).obj S) ≅
        limit (D ⋙ pykCompHausYoneda κ)) := by
  intro S_p
  let D : DiscreteQuotient S_p ⥤ KappaCompHaus.{u} κ :=
    { obj := fun d ↦ ⟨(profiniteToCompHaus.obj (S_p.diagram.obj d)).toTop,
        (Cardinal.lt_aleph0_of_finite (S_p.fintypeDiagram.obj d)).trans_le hκ.out⟩
      map := fun f ↦ ConcreteCategory.ofHom (profiniteToCompHaus.map (S_p.diagram.map f)).hom.hom
      map_id := fun d ↦ by
        ext x; exact congrArg (fun φ : S_p.diagram.obj d ⟶ _ ↦ φ x) (S_p.diagram.map_id d)
      map_comp := fun f g ↦ by
        ext x; exact congrArg (fun φ : S_p.diagram.obj _ ⟶ _ ↦ φ x) (S_p.diagram.map_comp f g) }
  let c : Cone D := ⟨(kappaProfiniteToCompHaus κ).obj S,
    ⟨fun d ↦ ConcreteCategory.ofHom (profiniteToCompHaus.map (S_p.asLimitCone.π.app d)).hom.hom,
     fun {d₁ d₂} f ↦ by
       have hn := congrArg (fun φ : S_p.asLimitCone.pt ⟶ S_p.diagram.obj d₂ ↦ φ.hom)
         (S_p.asLimitCone.π.naturality f)
       ext x; exact congrFun (congrArg (·.hom.toFun) hn) x⟩⟩
  have hc : IsLimit c := isLimitOfReflects (kappaCompHausToCompHaus κ)
    (isLimitOfPreserves profiniteToCompHaus S_p.asLimit)
  exact ⟨D, fun _ ↦ rfl, ⟨(isLimitOfPreserves (pykCompHausYoneda κ) hc).conePointUniqueUpToIso
    (limit.isLimit _)⟩⟩

/-- For strong limit `κ > ℵ₀`, any `< κ`-indexed cofiltered limit of finite discrete objects is
represented in `PykSet κ` by a `KappaProfinite κ` object. -/
theorem kappaProfinite_of_cofilteredLimit_finite (κ : Cardinal.{u})
    [hκ : Fact (ℵ₀ < κ)] [hκs : Fact κ.IsStrongLimit]
    {J : Type u} [SmallCategory J] [IsCofiltered J] (hJ : #J < κ)
    (D : J ⥤ KappaProfinite.{u} κ) [hDfin : ∀ j, Finite (D.obj j)] :
    ∃ S : KappaProfinite.{u} κ,
      Nonempty ((@pykCompHausYoneda.{u} κ ⟨hκ.out.le⟩).obj ((kappaProfiniteToCompHaus κ).obj S) ≅
        limit (D ⋙ kappaProfiniteToCompHaus κ ⋙ @pykCompHausYoneda.{u} κ ⟨hκ.out.le⟩)) := by
  have hle : Fact (ℵ₀ ≤ κ) := ⟨hκ.out.le⟩
  let D_p : J ⥤ Profinite.{u} := D ⋙ kappaProfiniteToProfinite κ; let L := Profinite.limitCone D_p
  have hL : #(L.pt) < κ := by
    have hprod : #(∀ j : J, (D_p.obj j)) ≤ (max ℵ₀ #J) ^ #J := by
      rw [Cardinal.mk_pi]; exact (Cardinal.prod_le_prod _ _ fun j ↦ have := hDfin j
        (Cardinal.lt_aleph0_of_finite (D.obj j)).le.trans (le_max_left _ _)).trans_eq
        (by rw [Cardinal.prod_const, Cardinal.lift_id, Cardinal.lift_id])
    exact (Cardinal.mk_le_of_injective (fun _ _ h ↦ Subtype.ext h)).trans_lt <|
      hprod.trans_lt (((Cardinal.power_le_power_left (aleph0_pos.trans_le (le_max_left _ _)).ne'
        (le_max_right _ _)).trans_eq (Cardinal.power_self_eq (le_max_left _ _))).trans_lt
        (hκs.out.isStrongPrelimit (max_lt hκ.out hJ)))
  let S : KappaProfinite.{u} κ := ⟨L.pt.toTop, inferInstance, hL⟩
  let c : Cone (D ⋙ kappaProfiniteToCompHaus κ) := ⟨(kappaProfiniteToCompHaus κ).obj S,
    ⟨fun j ↦ ConcreteCategory.ofHom (profiniteToCompHaus.map (L.π.app j)).hom.hom,
     fun {j₁ j₂} f ↦ by
       have hn := congrArg (fun φ : L.pt ⟶ D_p.obj j₂ ↦ φ.hom) (L.π.naturality f)
       ext x; exact congrFun (congrArg (·.hom.toFun) hn) x⟩⟩
  have hc : IsLimit c := isLimitOfReflects (kappaCompHausToCompHaus κ)
    (isLimitOfPreserves profiniteToCompHaus (Profinite.limitConeIsLimit D_p))
  exact ⟨S, ⟨(isLimitOfPreserves (@pykCompHausYoneda.{u} κ hle) hc).conePointUniqueUpToIso
    (limit.isLimit _)⟩⟩

/-- Concrete zero-axiom witness: `ℶ_ω` is a strong limit cardinal strictly greater than `ℵ₀`. -/
theorem beth_omega_spec : (ℶ_ (Ordinal.omega0 : Ordinal.{u})).IsStrongLimit ∧
    ℵ₀ < (ℶ_ (Ordinal.omega0 : Ordinal.{u})) :=
  ⟨Cardinal.isStrongLimit_beth.mpr (Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (dvd_refl _)),
    Cardinal.beth_zero.symm.trans_lt (Cardinal.beth_strictMono Ordinal.omega0_pos)⟩
/-- Concrete zero-axiom witness: `Cardinal.univ.{u, u + 1}` is inaccessible. -/
theorem univ_inaccessible_spec : (Cardinal.univ.{u, u + 1}).IsInaccessible ∧
    ℵ₀ ≤ Cardinal.univ.{u, u + 1} ∧ (Cardinal.univ.{u, u + 1}).IsStrongLimit :=
  ⟨Cardinal.IsInaccessible.univ, Cardinal.IsInaccessible.univ.isRegular.aleph0_le,
    Cardinal.IsInaccessible.univ.isStrongLimit⟩
/-- Concrete zero-axiom strict inclusion witness `univ.{u, u + 2} < univ.{u + 1, u + 2}`. -/
theorem univ_strict_lt_spec : Cardinal.univ.{u, u + 2} < Cardinal.univ.{u + 1, u + 2} := by
  simpa [Cardinal.lift_univ] using Cardinal.lift_lt_univ'.{u + 1, u + 2} (Cardinal.univ.{u, u + 1})
/-- Nontrivial `KappaStonean` witness: `ULift.{u} Bool` for any `κ ≥ ℵ₀`. -/
noncomputable def witnessKappaStoneanUliftBool (κ : Cardinal.{u}) [hκ : Fact (ℵ₀ ≤ κ)] :
    KappaStonean.{u} κ :=
  let : TopologicalSpace (ULift.{u} Bool) := ⊥; have : DiscreteTopology (ULift.{u} Bool) := ⟨rfl⟩
  have : ExtremallyDisconnected (ULift.{u} Bool) := ⟨fun _ _ ↦ isOpen_discrete _⟩
  KappaStonean.of κ (ULift.{u} Bool) ((Cardinal.lt_aleph0_of_finite _).trans_le hκ.out)
/-- Nontrivial infinite `KappaStonean` witness: `Ultrafilter (ULift.{u} ℕ)` for `κ = ℶ_ω`. -/
noncomputable def witnessKappaStoneanUltrafilterNat :
    KappaStonean.{u} (ℶ_ (Ordinal.omega0 : Ordinal.{u})) :=
  have : Fact (ℵ₀ ≤ (ℶ_ (Ordinal.omega0 : Ordinal.{u}))) := ⟨beth_omega_spec.2.le⟩
  have : Fact (ℶ_ (Ordinal.omega0 : Ordinal.{u})).IsStrongLimit := ⟨beth_omega_spec.1⟩
  have := extremallyDisconnected_ultrafilter (ULift.{u} ℕ)
  KappaStonean.of (ℶ_ (Ordinal.omega0 : Ordinal.{u})) (Ultrafilter (ULift.{u} ℕ))
    (card_ultrafilter_lt _ _ (by simpa using beth_omega_spec.2))
end ProDiscreteAndWitnesses
end PaperLib.Condensed.QcqsLightPyknotic
