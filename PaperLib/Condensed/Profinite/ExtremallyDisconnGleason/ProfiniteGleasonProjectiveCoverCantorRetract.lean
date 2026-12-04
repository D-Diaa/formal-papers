/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.Compactification.GleasonCover.Basic
public import Mathlib.Condensed.Equivalence
public import Mathlib.Topology.Category.LightProfinite.Basic

import PaperLib.Order.BooleanAlgebra.StoneCategory
import Mathlib.Topology.Category.LightProfinite.AsLimit
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Stone–Gleason Projective Covers, Coherent Condensed Sheaves, and Cantor Retracts

This module develops four foundational pillars connecting extremally disconnected compact
Hausdorff (`Stonean`) spaces, coherent sheaves on compact Hausdorff and profinite sites,
retracts of closed subsets of Cantor space, and sequential finite-quotient presentations of
light profinite sets, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.Condensed.Profinite.gleasonStonean`,
  `PaperLib.Condensed.Profinite.gleasonCoverCompHausHom`,
  `PaperLib.Condensed.Profinite.gleasonCoverProfiniteHom`: canonical irreducible Gleason
  projective covers of compact Hausdorff and profinite spaces built from the Stone spectrum of
  regular open sets.
- `PaperLib.Condensed.Profinite.gleasonCompHausProjectivePresentation`,
  `PaperLib.Condensed.Profinite.gleasonProfiniteProjectivePresentation`: canonical projective
  presentations in `CompHaus` and `Profinite`.

## Main results

- `PaperLib.Condensed.Profinite.gleasonCover_iso_of_irreducible_stonean`,
  `PaperLib.Condensed.Profinite.gleasonCover_hom_unique_of_irreducible`: uniqueness and rigidity
  of minimal irreducible projective covers.
- `PaperLib.Condensed.Profinite.compHaus_extremallyDisconnected_iff_gleasonCover_isIso`,
  `PaperLib.Condensed.Profinite.profinite_extremallyDisconnected_iff_gleasonCover_isIso`,
  `PaperLib.Condensed.Profinite.profinite_extremallyDisconnected_iff_clopens_complete`:
  characterizations of extremally disconnected spaces via Gleason covers and Stone duality.
- `PaperLib.Condensed.Profinite.extremallyDisconnected_iff_clopens_surjective_regularOpen`
  (regular-open surjectivity criterion, with profinite specialization
  `profinite_extremallyDisconnected_iff_clopens_surjective_regularOpen`).
- `PaperLib.Condensed.Profinite.extremallyDisconnected_projectiveSurjection_lift`,
  `PaperLib.Condensed.Profinite.extremallyDisconnected_iff_forall_surjection_split`:
  universe-polymorphic Gleason projectivity and splitting characterization.
- `PaperLib.Condensed.Profinite.profinite_finiteCoprod_extremallyDisconnected`,
  `PaperLib.Condensed.Profinite.compHaus_finiteCoprod_effectiveEpiFamily_iff`,
  `PaperLib.Condensed.Profinite.profinite_finiteCoprod_effectiveEpiFamily_iff`:
  finite coproduct stability and universe-polymorphic effective epimorphic families.
- `PaperLib.Condensed.Profinite.finiteCoprodEffectiveEpi_condensedSheaf_iff`,
  `PaperLib.Condensed.Profinite.condensedSheaf_iff_stonean_preservesFiniteProducts`:
  explicit sheaf characterization for `coherentTopology CompHaus` and equivalence with
  finite-product-preserving presheaves on `Stonean`.
- `PaperLib.Condensed.Profinite.cantorClosedSubset_exists_retract`,
  `PaperLib.Condensed.Profinite.uliftCantorClosedSubset_exists_retract`,
  `PaperLib.Condensed.Profinite.not_extremallyDisconnected_cantorSpace`:
  retraction theorem for nonempty closed subsets of Cantor space and non-extremal
  disconnectedness of `ℕ → Bool`.
- `PaperLib.Condensed.Profinite.lightProfinite_exists_sequential_finiteQuotient`:
  sequential finite-quotient limit presentations of light profinite spaces.

## References

- Andrew M. Gleason, *Projective topological spaces*, Illinois J. Math. **2** (1958), 482–489,
  MR121775.
- Ryszard Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics **6**,
  Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4, MR1039321.
- Michael Artin, Alexander Grothendieck, and Jean-Louis Verdier (eds.), *Séminaire de géométrie
  algébrique du Bois-Marie 1963–1964: Théorie des topos et cohomologie étale des schémas (SGA 4),
  Tome 1*, Lecture Notes in Mathematics **269**, Springer, 1972, doi:10.1007/BFb0081551.
- Peter Johnstone, *Sketches of an Elephant – A Topos Theory Compendium*, Oxford University
  Press, 2002.
- Peter Scholze, *Lectures on Condensed Mathematics*, 2019,
  https://www.math.uni-bonn.de/people/scholze/Condensed.pdf.

## Tags

condensed mathematics, profinite, Stonean, extremally disconnected, Gleason cover, Cantor retract
-/

public section

namespace PaperLib.Condensed.Profinite

open CategoryTheory Limits Topology TopologicalSpace

universe u v w

/-! ### Private topological and categorical helpers -/

private lemma extremallyDisconnected_of_retract {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [ExtremallyDisconnected Y]
    (g : C(Y, X)) (s : C(X, Y)) (hgs : g.comp s = ContinuousMap.id X) :
    ExtremallyDisconnected X := by
  refine ⟨fun U hU ↦ ?_⟩
  have hW : IsOpen (closure (g ⁻¹' U)) :=
    ExtremallyDisconnected.open_closure (g ⁻¹' U) (hU.preimage g.continuous)
  have hcl : closure U = s ⁻¹' closure (g ⁻¹' U) := by
    apply Set.Subset.antisymm
    · refine closure_minimal (fun x hx ↦ subset_closure ?_) (isClosed_closure.preimage s.continuous)
      change g (s x) ∈ U
      have hgx : g (s x) = x := DFunLike.congr_fun hgs x
      rwa [hgx]
    · intro x hx
      have hgx : g (s x) = x := DFunLike.congr_fun hgs x
      have himg : g (s x) ∈ g '' closure (g ⁻¹' U) := ⟨s x, hx, rfl⟩
      rw [hgx] at himg
      exact (image_closure_subset_closure_image g.continuous) himg |>
        closure_mono (Set.image_preimage_subset g U)
  rw [hcl]
  exact hW.preimage s.continuous

private lemma sigma_desc_reindex {C : Type*} [Category* C] {α : Type w} {β : Type}
    {B : C} (X : α → C) (π : (a : α) → (X a ⟶ B)) (e : α ≃ β)
    [HasCoproduct X] [HasCoproduct (X ∘ e.symm)] [HasCoproduct fun b ↦ X (e.symm b)] :
    (Sigma.reindex e.symm X).hom ≫ Sigma.desc π =
      Sigma.desc (fun b ↦ π (e.symm b)) := by
  apply colimit.hom_ext
  rintro ⟨b⟩
  change Sigma.ι (fun b ↦ X (e.symm b)) b ≫ (Sigma.reindex e.symm X).hom ≫ Sigma.desc π =
    Sigma.ι (fun b ↦ X (e.symm b)) b ≫ Sigma.desc (fun b ↦ π (e.symm b))
  have h1 : Sigma.ι (X ∘ e.symm) b ≫ (Sigma.reindex e.symm X).hom = Sigma.ι X (e.symm b) := by
    simp [Sigma.reindex]
  calc Sigma.ι (fun b ↦ X (e.symm b)) b ≫ (Sigma.reindex e.symm X).hom ≫ Sigma.desc π
      = (Sigma.ι (X ∘ e.symm) b ≫ (Sigma.reindex e.symm X).hom) ≫ Sigma.desc π := by
          rw [Category.assoc]; rfl
    _ = Sigma.ι X (e.symm b) ≫ Sigma.desc π := by rw [h1]
    _ = π (e.symm b) := Sigma.ι_comp_desc π (e.symm b)
    _ = Sigma.ι (fun b ↦ X (e.symm b)) b ≫ Sigma.desc (fun b ↦ π (e.symm b)) :=
          (Sigma.ι_comp_desc (fun b ↦ π (e.symm b)) b).symm

private lemma effectiveEpi_sigma_desc_iff_reindex {C : Type*} [Category* C]
    {α : Type w} {β : Type} {B : C} (X : α → C) (π : (a : α) → (X a ⟶ B)) (e : α ≃ β)
    [HasCoproduct X] [HasCoproduct (X ∘ e.symm)] [HasCoproduct fun b ↦ X (e.symm b)] :
    EffectiveEpi (Sigma.desc π) ↔ EffectiveEpi (Sigma.desc fun b ↦ π (e.symm b)) := by
  have hcomp := sigma_desc_reindex X π e
  rw [← hcomp]
  constructor
  · intro _
    infer_instance
  · intro _
    have hcomp' :
        Sigma.desc π =
          (Sigma.reindex e.symm X).inv ≫ ((Sigma.reindex e.symm X).hom ≫ Sigma.desc π) := by
      simp
    rw [hcomp']
    infer_instance

private lemma jointly_surjective_iff_equiv {α : Type w} {β : Type} {B : Type u}
    {X : α → Type u} (π : (a : α) → X a → B) (e : α ≃ β) :
    (∀ b : B, ∃ (a : α) (x : X a), π a x = b) ↔
      (∀ b : B, ∃ (i : β) (x : X (e.symm i)), π (e.symm i) x = b) := by
  constructor
  · intro h b
    obtain ⟨a, x, hax⟩ := h b
    obtain ⟨i, rfl⟩ := e.symm.surjective a
    exact ⟨i, x, hax⟩
  · intro h b
    obtain ⟨i, x, hix⟩ := h b
    exact ⟨e.symm i, x, hix⟩

/-! ### Section 1: Stone–Gleason Projective Covers and Rigidity -/

/-- The Stone–Gleason projective cover of a compact Hausdorff space `X`, realized as an object
of `Stonean` via the Stone spectrum of the complete Boolean algebra of regular open sets. -/
@[expose] noncomputable def gleasonStonean (X : CompHaus.{u}) : Stonean.{u} :=
  Stonean.of (GleasonCover X)

/-- The canonical Gleason cover morphism `(gleasonStonean X).compHaus ⟶ X` in `CompHaus`. -/
noncomputable def gleasonCoverCompHausHom (X : CompHaus.{u}) :
    (gleasonStonean X).compHaus ⟶ X :=
  CompHausLike.ofHom _ ⟨gleasonCoverMap X, continuous_gleasonCoverMap⟩

@[simp, grind =]
theorem gleasonCoverCompHausHom_apply (X : CompHaus.{u}) (p : GleasonCover X) :
    gleasonCoverCompHausHom X p = gleasonCoverMap X p := by
  rfl

/-- The Gleason cover morphism in `CompHaus` is surjective. -/
theorem gleasonCoverCompHausHom_surjective (X : CompHaus.{u}) :
    Function.Surjective (gleasonCoverCompHausHom X) :=
  surjective_gleasonCoverMap (X := X)

/-- The Gleason cover morphism in `CompHaus` is an epimorphism. -/
theorem gleasonCoverCompHausHom_epi (X : CompHaus.{u}) :
    Epi (gleasonCoverCompHausHom X) :=
  (CompHaus.epi_iff_surjective _).mpr (gleasonCoverCompHausHom_surjective X)

/-- The Gleason cover morphism in `CompHaus` is an effective epimorphism. -/
theorem gleasonCoverCompHausHom_effectiveEpi (X : CompHaus.{u}) :
    EffectiveEpi (gleasonCoverCompHausHom X) :=
  ((CompHaus.effectiveEpi_tfae _).out 3 1).mp (gleasonCoverCompHausHom_surjective X)

/-- The Gleason cover morphism in `CompHaus` is an irreducible continuous map. -/
theorem gleasonCoverCompHausHom_isIrreducibleMap (X : CompHaus.{u}) :
    IsIrreducibleMap (gleasonCoverCompHausHom X) :=
  isIrreducibleMap_gleasonCoverMap (X := X)

/-- The canonical projective presentation of a compact Hausdorff space via its Gleason cover. -/
@[expose] noncomputable def gleasonCompHausProjectivePresentation (X : CompHaus.{u}) :
    ProjectivePresentation X where
  p := (gleasonStonean X).compHaus
  f := gleasonCoverCompHausHom X
  projective := inferInstance
  epi := gleasonCoverCompHausHom_epi X

/-- The projective object of `gleasonCompHausProjectivePresentation X` is
`(gleasonStonean X).compHaus`. -/
@[simp]
theorem gleasonCompHausProjectivePresentation_p (X : CompHaus.{u}) :
    (gleasonCompHausProjectivePresentation X).p = (gleasonStonean X).compHaus := rfl

/-- The presentation morphism of `gleasonCompHausProjectivePresentation X` is
`gleasonCoverCompHausHom X`. -/
@[simp]
theorem gleasonCompHausProjectivePresentation_f (X : CompHaus.{u}) :
    (gleasonCompHausProjectivePresentation X).f = gleasonCoverCompHausHom X := rfl

/-- The canonical Gleason cover morphism of a profinite space `X` in `Profinite`. -/
noncomputable def gleasonCoverProfiniteHom (X : Profinite.{u}) :
    Stonean.toProfinite.obj (gleasonStonean (profiniteToCompHaus.obj X)) ⟶ X :=
  CompHausLike.ofHom _ ⟨gleasonCoverMap X, continuous_gleasonCoverMap⟩

@[simp, grind =]
theorem gleasonCoverProfiniteHom_apply (X : Profinite.{u}) (p : GleasonCover X) :
    gleasonCoverProfiniteHom X p = gleasonCoverMap X p := by
  rfl

/-- The Gleason cover morphism in `Profinite` is surjective. -/
theorem gleasonCoverProfiniteHom_surjective (X : Profinite.{u}) :
    Function.Surjective (gleasonCoverProfiniteHom X) :=
  surjective_gleasonCoverMap (X := X)

/-- The Gleason cover morphism in `Profinite` is an epimorphism. -/
theorem gleasonCoverProfiniteHom_epi (X : Profinite.{u}) :
    Epi (gleasonCoverProfiniteHom X) :=
  (Profinite.epi_iff_surjective _).mpr (gleasonCoverProfiniteHom_surjective X)

/-- The Gleason cover morphism in `Profinite` is an effective epimorphism. -/
theorem gleasonCoverProfiniteHom_effectiveEpi (X : Profinite.{u}) :
    EffectiveEpi (gleasonCoverProfiniteHom X) :=
  ((Profinite.effectiveEpi_tfae _).out 3 1).mp (gleasonCoverProfiniteHom_surjective X)

/-- The Gleason cover morphism in `Profinite` is an irreducible continuous map. -/
theorem gleasonCoverProfiniteHom_isIrreducibleMap (X : Profinite.{u}) :
    IsIrreducibleMap (gleasonCoverProfiniteHom X) :=
  isIrreducibleMap_gleasonCoverMap (X := X)

/-- The canonical projective presentation of a profinite space via its Gleason cover. -/
@[expose] noncomputable def gleasonProfiniteProjectivePresentation (X : Profinite.{u}) :
    ProjectivePresentation X where
  p := Stonean.toProfinite.obj (gleasonStonean (profiniteToCompHaus.obj X))
  f := gleasonCoverProfiniteHom X
  projective := inferInstance
  epi := gleasonCoverProfiniteHom_epi X

/-- The projective object of `gleasonProfiniteProjectivePresentation X` is the profinite Gleason
cover of `X`. -/
@[simp]
theorem gleasonProfiniteProjectivePresentation_p (X : Profinite.{u}) :
    (gleasonProfiniteProjectivePresentation X).p =
      Stonean.toProfinite.obj (gleasonStonean (profiniteToCompHaus.obj X)) := rfl

/-- The presentation morphism of `gleasonProfiniteProjectivePresentation X` is
`gleasonCoverProfiniteHom X`. -/
@[simp]
theorem gleasonProfiniteProjectivePresentation_f (X : Profinite.{u}) :
    (gleasonProfiniteProjectivePresentation X).f = gleasonCoverProfiniteHom X := rfl

/-- Minimal projective cover rigidity: any extremally disconnected compact Hausdorff space `P`
equipped with an irreducible continuous surjection `π : P.compHaus ⟶ X` is isomorphic in
`Stonean` to `gleasonStonean X` over `X`. -/
theorem gleasonCover_iso_of_irreducible_stonean {X : CompHaus.{u}} {P : Stonean.{u}}
    (π : P.compHaus ⟶ X) (hπ : IsIrreducibleMap π) :
    ∃ e : P ≅ gleasonStonean X,
      Stonean.toCompHaus.map e.hom ≫ gleasonCoverCompHausHom X = π := by
  let eP : GleasonCover P.compHaus ≃ₜ P.compHaus :=
    gleasonCoverHomeomorphOfExtremallyDisconnected
  let eTop : P ≃ₜ GleasonCover X := eP.symm.trans hπ.gleasonCoverHomeomorph
  refine ⟨CompHausLike.isoOfHomeo eTop, ?_⟩
  ext p
  change gleasonCoverMap X (hπ.gleasonCoverHomeomorph (eP.symm p)) = π p
  rw [hπ.gleasonCoverMap_gleasonCoverHomeomorph (eP.symm p)]
  have hp : gleasonCoverMap P.compHaus (eP.symm p) = p := by
    rw [← gleasonCoverHomeomorphOfExtremallyDisconnected_apply]
    exact eP.apply_symm_apply p
  rw [hp]

/-- Uniqueness of morphisms from a `Stonean` space to `gleasonStonean X` over an irreducible
continuous surjection `π : P.compHaus ⟶ X`. -/
theorem gleasonCover_hom_unique_of_irreducible {X : CompHaus.{u}} {P : Stonean.{u}}
    (π : P.compHaus ⟶ X) (hπ : IsIrreducibleMap π) (f₁ f₂ : P ⟶ gleasonStonean X)
    (hf₁ : Stonean.toCompHaus.map f₁ ≫ gleasonCoverCompHausHom X = π)
    (hf₂ : Stonean.toCompHaus.map f₂ ≫ gleasonCoverCompHausHom X = π) :
    f₁ = f₂ := by
  obtain ⟨e, he⟩ := gleasonCover_iso_of_irreducible_stonean π hπ
  have hcomp : ∀ (f : P ⟶ gleasonStonean X),
      Stonean.toCompHaus.map f ≫ gleasonCoverCompHausHom X = π →
      (fun q : GleasonCover X ↦ (e.inv ≫ f) q) =
        (isIrreducibleMap_gleasonCoverMap (X := X)).gleasonCoverLift := by
    intro f hf
    apply (isIrreducibleMap_gleasonCoverMap (X := X)).eq_gleasonCoverLift_of_comp
    · exact (e.inv ≫ f).hom.hom.continuous
    · intro q
      have h1 := ConcreteCategory.congr_hom hf (e.inv q)
      have h2 := ConcreteCategory.congr_hom he (e.inv q)
      have h3 : e.hom (e.inv q) = q := ConcreteCategory.congr_hom e.inv_hom_id q
      change gleasonCoverMap X (f (e.inv q)) = gleasonCoverMap X q
      calc gleasonCoverMap X (f (e.inv q))
          = π (e.inv q) := h1
        _ = gleasonCoverMap X (e.hom (e.inv q)) := h2.symm
        _ = gleasonCoverMap X q := by rw [h3]
  have h1 := hcomp f₁ hf₁
  have h2 := hcomp f₂ hf₂
  have h12 : e.inv ≫ f₁ = e.inv ≫ f₂ := by
    ext q
    exact congrFun (h1.trans h2.symm) q
  exact (cancel_epi e.inv).mp h12

/-- A compact Hausdorff space is extremally disconnected if and only if its Gleason cover
morphism is an isomorphism in `CompHaus`. -/
theorem compHaus_extremallyDisconnected_iff_gleasonCover_isIso (X : CompHaus.{u}) :
    ExtremallyDisconnected X ↔ IsIso (gleasonCoverCompHausHom X) := by
  constructor
  · intro hX
    let e : (gleasonStonean X).compHaus ≅ X :=
      CompHausLike.isoOfHomeo (gleasonCoverHomeomorphOfExtremallyDisconnected (X := X))
    have he : e.hom = gleasonCoverCompHausHom X := by
      ext p
      exact gleasonCoverHomeomorphOfExtremallyDisconnected_apply p
    rw [← he]
    infer_instance
  · intro hIso
    let e : GleasonCover X ≃ₜ X :=
      CompHausLike.homeoOfIso (asIso (gleasonCoverCompHausHom X))
    exact extremallyDisconnected_of_homeo e

/-- A profinite space is extremally disconnected if and only if its Gleason cover morphism
is an isomorphism in `Profinite`. -/
theorem profinite_extremallyDisconnected_iff_gleasonCover_isIso (X : Profinite.{u}) :
    ExtremallyDisconnected X ↔ IsIso (gleasonCoverProfiniteHom X) := by
  constructor
  · intro hX
    have : ExtremallyDisconnected (profiniteToCompHaus.obj X) := hX
    let e : Stonean.toProfinite.obj (gleasonStonean (profiniteToCompHaus.obj X)) ≅ X :=
      CompHausLike.isoOfHomeo (gleasonCoverHomeomorphOfExtremallyDisconnected (X := X))
    have he : e.hom = gleasonCoverProfiniteHom X := by
      ext p
      exact gleasonCoverHomeomorphOfExtremallyDisconnected_apply p
    rw [← he]
    infer_instance
  · intro hIso
    let e : GleasonCover X ≃ₜ X :=
      CompHausLike.homeoOfIso (asIso (gleasonCoverProfiniteHom X))
    exact extremallyDisconnected_of_homeo e

/-- Stone-duality characterization of extremal disconnectedness for profinite spaces:
`X` is extremally disconnected if and only if the canonical embedding
`Clopens.toRegularOpen X : Clopens X → RegularOpen X` is surjective. -/
theorem profinite_extremallyDisconnected_iff_clopens_surjective_regularOpen
    (X : Profinite.{u}) :
    ExtremallyDisconnected X ↔ Function.Surjective (Clopens.toRegularOpen X) := by
  constructor
  · intro hX U
    have hopen : IsOpen (closure (U : Set X)) :=
      ExtremallyDisconnected.open_closure (U : Set X) U.isOpen
    have heq : closure (U : Set X) = (U : Set X) := by
      have hreg : interior (closure (U : Set X)) = (U : Set X) := U.interior_closure_coe
      rw [hopen.interior_eq] at hreg
      exact hreg
    have hcl : IsClosed (U : Set X) := by
      rw [← heq]
      exact isClosed_closure
    refine ⟨⟨(U : Set X), ⟨hcl, U.isOpen⟩⟩, ?_⟩
    apply SetLike.coe_injective
    exact Clopens.coe_toRegularOpen _
  · intro hsurj
    refine ⟨fun O hO ↦ ?_⟩
    obtain ⟨C, hC⟩ := hsurj (RegularOpen.ofSet O)
    have hset : (C : Set X) = interior (closure O) := by
      have h1 := congrArg (fun U : RegularOpen X ↦ (U : Set X)) hC
      rw [Clopens.coe_toRegularOpen, RegularOpen.coe_ofSet] at h1
      exact h1
    have hcl_int : IsClosed (interior (closure O)) := by
      rw [← hset]
      exact C.isClopen.isClosed
    have hsub : O ⊆ interior (closure O) :=
      interior_maximal subset_closure hO
    have heq : closure O = interior (closure O) :=
      Set.Subset.antisymm (closure_minimal hsub hcl_int) interior_subset
    rw [heq]
    exact isOpen_interior

/-- A profinite space is extremally disconnected if and only if its Stone-dual Boolean
algebra of clopen sets has all suprema (is complete). -/
theorem profinite_extremallyDisconnected_iff_clopens_complete (X : Profinite.{u}) :
    ExtremallyDisconnected X ↔
      ∀ S : Set (Clopens X), ∃ c : Clopens X, IsLUB S c := by
  let e : StoneSpectrum (Clopens X) ≃ₜ X :=
    CompHausLike.homeoOfIso (BoolAlg.stoneDualityCounitIso.app X)
  rw [← StoneSpectrum.extremallyDisconnected_iff_isLUB]
  exact ⟨fun _ ↦ extremallyDisconnected_of_homeo e.symm,
    fun _ ↦ extremallyDisconnected_of_homeo e⟩

/-- Universe-polymorphic Gleason projectivity: any continuous map from an extremally
disconnected compact Hausdorff space `P : Type u` to a compact Hausdorff space `Z : Type w`
lifts along any continuous surjection `g : C(Y, Z)` from a compact Hausdorff space `Y : Type v`,
for completely independent universes `u, v, w`. -/
theorem extremallyDisconnected_projectiveSurjection_lift
    {P : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [ExtremallyDisconnected P]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (f : C(P, Z)) (g : C(Y, Z)) (hg : Function.Surjective g) :
    ∃ h : C(P, Y), g.comp h = f := by
  let eP : ULift.{max v w, u} P ≃ₜ P := Homeomorph.ulift
  let eY : ULift.{max u w, v} Y ≃ₜ Y := Homeomorph.ulift
  let eZ : ULift.{max u v, w} Z ≃ₜ Z := Homeomorph.ulift
  have : ExtremallyDisconnected (ULift.{max v w, u} P) :=
    extremallyDisconnected_of_homeo eP.symm
  let f' : ULift.{max v w, u} P → ULift.{max u v, w} Z := eZ.symm ∘ f ∘ eP
  let g' : ULift.{max u w, v} Y → ULift.{max u v, w} Z := eZ.symm ∘ g ∘ eY
  have hf' : Continuous f' := eZ.symm.continuous.comp (f.continuous.comp eP.continuous)
  have hg' : Continuous g' := eZ.symm.continuous.comp (g.continuous.comp eY.continuous)
  have hgsurj' : Function.Surjective g' :=
    eZ.symm.surjective.comp (hg.comp eY.surjective)
  obtain ⟨h', hh'cont, hh'comp⟩ :=
    CompactT2.ExtremallyDisconnected.projective (A := ULift.{max v w, u} P)
      (Y := ULift.{max u w, v} Y) (Z := ULift.{max u v, w} Z) hf' hg' hgsurj'
  refine ⟨⟨fun p ↦ eY (h' (eP.symm p)),
    eY.continuous.comp (hh'cont.comp eP.symm.continuous)⟩, ?_⟩
  ext p
  have h1 := congrFun hh'comp (eP.symm p)
  change g (eY (h' (eP.symm p))) = f p
  have h2 : eZ.symm (g (eY (h' (eP.symm p)))) = eZ.symm (f (eP (eP.symm p))) := h1
  rw [eP.apply_symm_apply] at h2
  exact eZ.symm.injective h2

/-- A compact Hausdorff space is extremally disconnected if and only if every continuous
surjection onto it from a compact Hausdorff space admits a continuous section. -/
theorem extremallyDisconnected_iff_forall_surjection_split {P : Type u}
    [TopologicalSpace P] [CompactSpace P] [T2Space P] :
    ExtremallyDisconnected P ↔
      ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
        (g : C(Y, P)), Function.Surjective g → ∃ s : C(P, Y), g.comp s = ContinuousMap.id P := by
  constructor
  · intro _ Y _ _ _ g hg
    exact extremallyDisconnected_projectiveSurjection_lift (ContinuousMap.id P) g hg
  · intro hsplit
    let g : C(GleasonCover P, P) := ⟨gleasonCoverMap P, continuous_gleasonCoverMap⟩
    obtain ⟨s, hs⟩ := hsplit (GleasonCover P) g (surjective_gleasonCoverMap (X := P))
    exact extremallyDisconnected_of_retract g s hs

/-! ### Section 2: Finite Disjoint Union Stability and Coherent Condensed Sheaves -/

/-- Stability of extremal disconnectedness under finite coproducts in `Profinite`:
a finite coproduct in `Profinite` of extremally disconnected profinite spaces is again
extremally disconnected. -/
theorem profinite_finiteCoprod_extremallyDisconnected {α : Type w} [Finite α]
    (X : α → Profinite.{max u w}) [∀ a, ExtremallyDisconnected (X a)] :
    ExtremallyDisconnected (∐ X : Profinite.{max u w}) := by
  let iso : (∐ X : Profinite.{max u w}) ≅ CompHausLike.finiteCoproduct X :=
    (colimit.isColimit _).coconePointUniqueUpToIso (CompHausLike.finiteCoproduct.isColimit X)
  exact extremallyDisconnected_of_homeo (CompHausLike.homeoOfIso iso).symm

/-- Universe-polymorphic characterization of finite effective epimorphic families in `CompHaus`:
for any finite index type `α : Type w`, `EffectiveEpiFamily X π`, `EffectiveEpi (Sigma.desc π)`,
and joint surjectivity are equivalent. -/
theorem compHaus_finiteCoprod_effectiveEpiFamily_iff {α : Type w} [Finite α]
    {B : CompHaus.{max u w}} (X : α → CompHaus.{max u w}) (π : (a : α) → (X a ⟶ B)) :
    (EffectiveEpiFamily X π ↔ EffectiveEpi (Sigma.desc π)) ∧
      (EffectiveEpi (Sigma.desc π) ↔ ∀ b : B, ∃ (a : α) (x : X a), π a x = b) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let X' : Fin n → CompHaus.{max u w} := fun i ↦ X (e.symm i)
  let π' : (i : Fin n) → (X' i ⟶ B) := fun i ↦ π (e.symm i)
  have hepi_iso : EffectiveEpi (Sigma.desc π) ↔ EffectiveEpi (Sigma.desc π') :=
    effectiveEpi_sigma_desc_iff_reindex X π e
  have hsurj : (∀ b : B, ∃ (a : α) (x : X a), π a x = b) ↔
      (∀ b : B, ∃ (i : Fin n) (x : X' i), π' i x = b) :=
    jointly_surjective_iff_equiv (fun a x ↦ π a x) e
  have htfae := CompHaus.effectiveEpiFamily_tfae X' π'
  have h12 : EffectiveEpiFamily X' π' ↔ Epi (Sigma.desc π') := htfae.out 1 2
  have h23 : Epi (Sigma.desc π') ↔ ∀ b : B, ∃ (i : Fin n) (x : X' i), π' i x = b :=
    htfae.out 2 3
  have heff : EffectiveEpi (Sigma.desc π') ↔ Epi (Sigma.desc π') :=
    (CompHaus.effectiveEpi_tfae (Sigma.desc π')).out 1 2
  constructor
  · constructor
    · intro _
      infer_instance
    · intro h
      have h' : EffectiveEpiFamily X' π' := h12.mpr (heff.mp (hepi_iso.mp h))
      exact EffectiveEpiFamily.reindex X π e.symm h'
  · rw [hepi_iso, heff, h23, hsurj]

/-- Universe-polymorphic characterization of finite effective epimorphic families in `Profinite`:
for any finite index type `α : Type w`, `EffectiveEpiFamily X π`, `EffectiveEpi (Sigma.desc π)`,
and joint surjectivity are equivalent. -/
theorem profinite_finiteCoprod_effectiveEpiFamily_iff {α : Type w} [Finite α]
    {B : Profinite.{max u w}} (X : α → Profinite.{max u w}) (π : (a : α) → (X a ⟶ B)) :
    (EffectiveEpiFamily X π ↔ EffectiveEpi (Sigma.desc π)) ∧
      (EffectiveEpi (Sigma.desc π) ↔ ∀ b : B, ∃ (a : α) (x : X a), π a x = b) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let X' : Fin n → Profinite.{max u w} := fun i ↦ X (e.symm i)
  let π' : (i : Fin n) → (X' i ⟶ B) := fun i ↦ π (e.symm i)
  have hepi_iso : EffectiveEpi (Sigma.desc π) ↔ EffectiveEpi (Sigma.desc π') :=
    effectiveEpi_sigma_desc_iff_reindex X π e
  have hsurj : (∀ b : B, ∃ (a : α) (x : X a), π a x = b) ↔
      (∀ b : B, ∃ (i : Fin n) (x : X' i), π' i x = b) :=
    jointly_surjective_iff_equiv (fun a x ↦ π a x) e
  have htfae := Profinite.effectiveEpiFamily_tfae X' π'
  have h12 : EffectiveEpiFamily X' π' ↔ Epi (Sigma.desc π') := htfae.out 1 2
  have h23 : Epi (Sigma.desc π') ↔ ∀ b : B, ∃ (i : Fin n) (x : X' i), π' i x = b :=
    htfae.out 2 3
  have heff : EffectiveEpi (Sigma.desc π') ↔ Epi (Sigma.desc π') :=
    (Profinite.effectiveEpi_tfae (Sigma.desc π')).out 1 2
  constructor
  · constructor
    · intro _
      infer_instance
    · intro h
      have h' : EffectiveEpiFamily X' π' := h12.mpr (heff.mp (hepi_iso.mp h))
      exact EffectiveEpiFamily.reindex X π e.symm h'
  · rw [hepi_iso, heff, h23, hsurj]

private lemma preservesFiniteProducts_iff_coproductCofan_op
    {A : Type w} [Category.{v} A] (F : CompHaus.{u}ᵒᵖ ⥤ A) :
    PreservesFiniteProducts F ↔
      ∀ (α : Type) [Finite α] (X : α → CompHaus.{u}),
        Nonempty (IsLimit (F.mapCone (Cocone.op (Limits.Cofan.mk (∐ X) (Sigma.ι X))))) := by
  constructor
  · intro hF α _ X
    have : PreservesFiniteProducts F := hF
    have : PreservesLimitsOfShape (Discrete α) F := inferInstance
    have : PreservesLimitsOfShape (Discrete α)ᵒᵖ F :=
      preservesLimitsOfShape_of_equiv (Discrete.opposite α).symm F
    exact ⟨isLimitOfPreserves F (Limits.coproductIsCoproduct X).op⟩
  · intro hlim
    refine ⟨fun n ↦ ?_⟩
    have : PreservesLimitsOfShape (Discrete (Fin n))ᵒᵖ F := by
      refine ⟨fun {K} ↦ ?_⟩
      let X : Fin n → CompHaus.{u} := fun i ↦ (K.obj (Opposite.op ⟨i⟩)).unop
      have eK : (Discrete.functor X).op ≅ K :=
        NatIso.ofComponents
          (fun _ ↦ Iso.refl _)
          (fun {j k} f ↦ by
            rcases j with ⟨⟨a⟩⟩
            rcases k with ⟨⟨b⟩⟩
            obtain rfl := Discrete.eq_of_hom f.unop
            obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
            simp)
      have hpres : PreservesLimit (Discrete.functor X).op F :=
        preservesLimit_of_preserves_limit_cone (Limits.coproductIsCoproduct X).op
          (hlim (Fin n) X).some
      exact preservesLimit_of_iso_diagram F eK
    exact preservesLimitsOfShape_of_equiv (Discrete.opposite (Fin n)) F

/-- Explicit sheaf characterization for the coherent Grothendieck topology on `CompHaus`:
a presheaf `F : CompHaus.{u}ᵒᵖ ⥤ A` is a coherent sheaf if and only if it turns finite
coproduct cocones in `CompHaus` into limit product cones in `A` and satisfies the
single-equalizer condition along every continuous surjection `π : S' ⟶ S`. -/
theorem finiteCoprodEffectiveEpi_condensedSheaf_iff
    {A : Type w} [Category.{v} A] (F : CompHaus.{u}ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (coherentTopology CompHaus.{u}) F ↔
      (∀ (α : Type) [Finite α] (X : α → CompHaus.{u}),
          Nonempty (IsLimit (F.mapCone (Cocone.op (Limits.Cofan.mk (∐ X) (Sigma.ι X)))))) ∧
        (∀ ⦃S' S : CompHaus.{u}⦄ (π : S' ⟶ S),
          Function.Surjective π → regularTopology.SingleEqualizerCondition F π) := by
  rw [Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition]
  rw [preservesFiniteProducts_iff_coproductCofan_op]
  refine and_congr Iff.rfl ?_
  constructor
  · intro hEq S' S π hsurj
    have : EffectiveEpi π := ((CompHaus.effectiveEpi_tfae π).out 3 1).mp hsurj
    exact hEq π
  · intro hSurj S' S π hEpi
    exact hSurj π (((CompHaus.effectiveEpi_tfae π).out 1 3).mp hEpi)

/-- Equivalence between finite-product-preserving presheaves on `Stonean` and condensed
objects in `A` (via `Condensed.StoneanCompHaus.equivalence`): a presheaf `F : Stonean.{u}ᵒᵖ ⥤ A`
preserves finite products if and only if it is the restriction of a condensed object
`G : Condensed.{u} A` along `Stonean.toCompHaus.op`. -/
theorem condensedSheaf_iff_stonean_preservesFiniteProducts
    {A : Type w} [Category.{v} A]
    [∀ X, HasLimitsOfShape (StructuredArrow X Stonean.toCompHaus.{u}.op) A]
    (F : Stonean.{u}ᵒᵖ ⥤ A) :
    PreservesFiniteProducts F ↔
      ∃ G : Condensed.{u} A, Nonempty (Stonean.toCompHaus.{u}.op ⋙ G.obj ≅ F) := by
  constructor
  · intro hF
    have hSh : Presheaf.IsSheaf (coherentTopology Stonean.{u}) F :=
      (Presheaf.isSheaf_iff_preservesFiniteProducts_of_projective F).mpr hF
    let S : Sheaf (coherentTopology Stonean.{u}) A := ⟨F, hSh⟩
    let eqv := Condensed.StoneanCompHaus.equivalence.{u} A
    refine ⟨eqv.functor.obj S, ⟨?_⟩⟩
    exact (sheafToPresheaf (coherentTopology Stonean.{u}) A).mapIso
      (eqv.unitIso.symm.app S)
  · rintro ⟨G, ⟨e⟩⟩
    have hShG : Presheaf.IsSheaf (coherentTopology Stonean.{u})
        (Stonean.toCompHaus.{u}.op ⋙ G.obj) :=
      Condensed.isSheafStonean G
    have hShF : Presheaf.IsSheaf (coherentTopology Stonean.{u}) F :=
      Presheaf.isSheaf_of_iso_iff e |>.mp hShG
    exact (Presheaf.isSheaf_iff_preservesFiniteProducts_of_projective F).mp hShF

/-! ### Section 3: Cantor Retract Theorem for Closed Subsets of `ℕ → Bool` -/

/-- Every nonempty closed subset `K` of Cantor space `ℕ → Bool` is a continuous retract of
`ℕ → Bool`. -/
theorem cantorClosedSubset_exists_retract {K : Set (ℕ → Bool)}
    (hK : IsClosed K) (hKne : K.Nonempty) :
    ∃ r : C(ℕ → Bool, K), ∀ k : K, r k = k := by
  obtain ⟨f, hf, -, hfcont⟩ := PiNat.exists_retraction_subtype_of_isClosed hK hKne
  exact ⟨⟨f, hfcont⟩, hf⟩

/-- Universe-polymorphic Cantor retract theorem on `ULift.{u} (ℕ → Bool)`. -/
theorem uliftCantorClosedSubset_exists_retract {K : Set (ULift.{u} (ℕ → Bool))}
    (hK : IsClosed K) (hKne : K.Nonempty) :
    ∃ r : C(ULift.{u} (ℕ → Bool), K), ∀ k : K, r k = k := by
  let e : ULift.{u} (ℕ → Bool) ≃ₜ (ℕ → Bool) := Homeomorph.ulift
  let K' : Set (ℕ → Bool) := e '' K
  have hK' : IsClosed K' := e.isClosed_image.mpr hK
  have hK'ne : K'.Nonempty := hKne.image e
  obtain ⟨r', hr'⟩ := cantorClosedSubset_exists_retract hK' hK'ne
  have hmem : ∀ x : ULift.{u} (ℕ → Bool), e.symm (r' (e x) : ℕ → Bool) ∈ K := by
    intro x
    obtain ⟨k, hkK, hke⟩ := (r' (e x)).2
    rw [← hke, e.symm_apply_apply]
    exact hkK
  refine ⟨⟨fun x ↦ ⟨e.symm (r' (e x) : ℕ → Bool), hmem x⟩, ?_⟩, ?_⟩
  · exact Continuous.subtype_mk
      (e.symm.continuous.comp (continuous_subtype_val.comp (r'.continuous.comp e.continuous))) _
  · intro k
    apply Subtype.ext
    have hk' : e k.1 ∈ K' := ⟨k.1, k.2, rfl⟩
    have hfix := congrArg Subtype.val (hr' ⟨e k.1, hk'⟩)
    change e.symm (r' (e k.1) : ℕ → Bool) = k.1
    rw [hfix, e.symm_apply_apply]

private lemma exists_cylinder_subset_of_mem_nhds {x : ℕ → Bool} {U : Set (ℕ → Bool)}
    (hU : U ∈ 𝓝 x) : ∃ n : ℕ, PiNat.cylinder x n ⊆ U := by
  obtain ⟨_, ⟨y, n, rfl⟩, hxy, hyU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ ↦ Bool)).mem_nhds_iff.mp hU
  rw [← PiNat.mem_cylinder_iff_eq.mp hxy] at hyU
  exact ⟨n, hyU⟩

/-- Cantor space `ℕ → Bool` is not extremally disconnected. -/
theorem not_extremallyDisconnected_cantorSpace :
    ¬ ExtremallyDisconnected (ℕ → Bool) := by
  intro hED
  -- Step 1: Define the open union `U` of cylinders whose first `true` coordinate is even.
  let z : ℕ → Bool := fun _ ↦ false
  let c : ℕ → ℕ → Bool := fun n i ↦ decide (i = 2 * n)
  let U : Set (ℕ → Bool) := ⋃ n : ℕ, PiNat.cylinder (c n) (2 * n + 1)
  have hU_open : IsOpen U :=
    isOpen_iUnion fun n ↦ PiNat.isOpen_cylinder (fun _ ↦ Bool) (c n) (2 * n + 1)
  -- Step 2: Show the all-false sequence `z` lies in `closure U`.
  have hz_cl : z ∈ closure U := by
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨N, hN⟩ := exists_cylinder_subset_of_mem_nhds hV
    refine ⟨c N, hN ?_, Set.mem_iUnion.mpr ⟨N, PiNat.self_mem_cylinder _ _⟩⟩
    intro i hi
    have hne : i ≠ 2 * N := by omega
    simp [c, z, hne]
  -- Step 3: Openness of `closure U` forces an odd-indexed witness `y ∈ closure U` outside `U`.
  have hcl_open : IsOpen (closure U) := ExtremallyDisconnected.open_closure U hU_open
  obtain ⟨N, hN⟩ := exists_cylinder_subset_of_mem_nhds (hcl_open.mem_nhds hz_cl)
  let y : ℕ → Bool := fun i ↦ decide (i = 2 * N + 1)
  have hy_cl : y ∈ closure U := hN fun i hi ↦ by
    have hne : i ≠ 2 * N + 1 := by omega
    simp [y, z, hne]
  have hdisj : (PiNat.cylinder y (2 * N + 2) ∩ U) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxV hxU
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxU
    rw [PiNat.mem_cylinder_iff] at hxV hn
    by_cases hle : n ≤ N
    · have h2n : x (2 * n) = false := by
        rw [hxV (2 * n) (by omega)]
        simp [y, show 2 * n ≠ 2 * N + 1 by omega]
      have h2n' : x (2 * n) = true := by
        simpa [c] using hn (2 * n) (by omega)
      exact Bool.false_ne_true (h2n.symm.trans h2n')
    · have h2N1 : x (2 * N + 1) = true := by
        simpa [y] using hxV (2 * N + 1) (by omega)
      have h2N1' : x (2 * N + 1) = false := by
        have hlt : 2 * N + 1 < 2 * n + 1 := by omega
        have hne : 2 * N + 1 ≠ 2 * n := by omega
        simpa [c, hne] using hn (2 * N + 1) hlt
      exact Bool.false_ne_true (h2N1'.symm.trans h2N1)
  have hne : (PiNat.cylinder y (2 * N + 2) ∩ U).Nonempty :=
    mem_closure_iff_nhds.mp hy_cl (PiNat.cylinder y (2 * N + 2))
      ((PiNat.isOpen_cylinder (fun _ ↦ Bool) y (2 * N + 2)).mem_nhds (PiNat.self_mem_cylinder _ _))
  rw [hdisj] at hne
  exact Set.not_nonempty_empty hne

/-! ### Section 4: Sequential Finite-Quotient Presentations and Sharpness Witnesses -/

/-- Every light profinite space `S : LightProfinite.{u}` is isomorphic in `Profinite.{u}` to
the sequential inverse limit of a functor `D : ℕᵒᵖ ⥤ FintypeCat.{u}` with surjective
transition maps and surjective limit projections. -/
theorem lightProfinite_exists_sequential_finiteQuotient (S : LightProfinite.{u}) :
    ∃ (D : ℕᵒᵖ ⥤ FintypeCat.{u})
      (e : lightToProfinite.obj S ≅ Limits.limit (D ⋙ FintypeCat.toProfinite.{u})),
      (∀ n : ℕ, Function.Surjective
        ((D ⋙ FintypeCat.toProfinite.{u}).map ⟨homOfLE (Nat.le_succ n)⟩)) ∧
      (∀ n : ℕ, Function.Surjective
        (e.hom ≫ Limits.limit.π (D ⋙ FintypeCat.toProfinite.{u}) ⟨n⟩)) := by
  let D : ℕᵒᵖ ⥤ FintypeCat.{u} := S.fintypeDiagram
  have hc_isLim : IsLimit (lightToProfinite.mapCone S.asLimitCone) :=
    isLimitOfPreserves lightToProfinite S.asLimit
  let e : lightToProfinite.obj S ≅ Limits.limit (D ⋙ FintypeCat.toProfinite.{u}) :=
    hc_isLim.conePointUniqueUpToIso (Limits.limit.isLimit _)
  refine ⟨D, e, ?_, ?_⟩
  · intro n
    exact S.surjective_transitionMap n
  · intro n
    have hfac :
        e.hom ≫ Limits.limit.π (D ⋙ FintypeCat.toProfinite.{u}) ⟨n⟩ =
          lightToProfinite.map (S.proj n) :=
      hc_isLim.conePointUniqueUpToIso_hom_comp (Limits.limit.isLimit _) ⟨n⟩
    rw [hfac]
    exact S.proj_surjective n

-- Sharpness and non-vacuity witnesses on `unitInterval` and Cantor space `ℕ → Bool`.
example :
    Nontrivial (gleasonStonean (CompHaus.of unitInterval)) ∧
    ExtremallyDisconnected (gleasonStonean (CompHaus.of unitInterval)) ∧
    ¬ ExtremallyDisconnected unitInterval ∧
    IsEmpty (gleasonStonean (CompHaus.of unitInterval) ≃ₜ unitInterval) := by
  have hnotED : ¬ ExtremallyDisconnected unitInterval := by
    intro hED
    let U : Set unitInterval := {x | (x : ℝ) < 1 / 2}
    have hUopen : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
    have hclopen : IsClopen (closure U) :=
      ⟨isClosed_closure, ExtremallyDisconnected.open_closure U hUopen⟩
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · have h0 : (0 : unitInterval) ∈ closure U := subset_closure (by norm_num [U])
      rw [hemp] at h0
      exact h0
    · have h1 : (1 : unitInterval) ∈ closure U := by rw [huniv]; trivial
      let V : Set unitInterval := {x | (1 / 2 : ℝ) < (x : ℝ)}
      have hVopen : IsOpen V := isOpen_lt continuous_const continuous_subtype_val
      have h1V : (1 : unitInterval) ∈ V := by norm_num [V]
      obtain ⟨y, hyV, hyU⟩ := mem_closure_iff_nhds.mp h1 V (hVopen.mem_nhds h1V)
      linarith [show (1 / 2 : ℝ) < (y : ℝ) from hyV, show (y : ℝ) < 1 / 2 from hyU]
  have hnt : Nontrivial (gleasonStonean (CompHaus.of unitInterval)) := by
    obtain ⟨p₀, hp₀⟩ := gleasonCoverCompHausHom_surjective (CompHaus.of unitInterval) 0
    obtain ⟨p₁, hp₁⟩ := gleasonCoverCompHausHom_surjective (CompHaus.of unitInterval) 1
    refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
    have h01 : (0 : unitInterval) = 1 := by
      rw [← hp₀, ← hp₁, h]
    have h01' : (0 : ℝ) = 1 := congrArg Subtype.val h01
    norm_num at h01'
  refine ⟨hnt, inferInstance, hnotED, ⟨fun e ↦ hnotED (extremallyDisconnected_of_homeo e)⟩⟩

example :
    Nonempty (gleasonStonean (CompHaus.of (ℕ → Bool))) ∧
    Nontrivial (gleasonStonean (CompHaus.of (ℕ → Bool))) ∧
    Function.Surjective (gleasonCoverCompHausHom (CompHaus.of (ℕ → Bool))) ∧
    ¬ IsIso (gleasonCoverCompHausHom (CompHaus.of (ℕ → Bool))) := by
  have hsurj := gleasonCoverCompHausHom_surjective (CompHaus.of (ℕ → Bool))
  obtain ⟨p₀, hp₀⟩ := hsurj (fun _ ↦ false)
  obtain ⟨p₁, hp₁⟩ := hsurj (fun _ ↦ true)
  have hne : p₀ ≠ p₁ := by
    intro h
    have hft : (fun _ : ℕ ↦ false) = (fun _ : ℕ ↦ true) := by
      rw [← hp₀, ← hp₁, h]
    exact Bool.false_ne_true (congrFun hft 0)
  have hnotIso : ¬ IsIso (gleasonCoverCompHausHom (CompHaus.of (ℕ → Bool))) := by
    intro hIso
    exact not_extremallyDisconnected_cantorSpace
      ((compHaus_extremallyDisconnected_iff_gleasonCover_isIso _).mpr hIso)
  exact ⟨⟨p₀⟩, ⟨⟨p₀, p₁, hne⟩⟩, hsurj, hnotIso⟩

end PaperLib.Condensed.Profinite
