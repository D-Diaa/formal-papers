/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Groupoid
import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Inner Horns, Quasi-Categories, Boardman–Vogt Homotopy, and Nerve Characterization

This module develops foundational simplicial results for Joyal quasi-categories
(`SSet.Quasicategory`), unique inner horn fillers
(`PaperLib.CategoryTheory.HigherCategory.HasUniqueInnerHornFillers`),
the Boardman–Vogt homotopy category (`SSet.Truncated.HomotopyCategory₂`), Grothendieck's
characterization of nerves of small categories, and groupoid homotopy categories of Kan complexes.

## Main definitions

* `PaperLib.CategoryTheory.HigherCategory.HasUniqueInnerHornFillers`: predicate asserting that
  every inner horn `Λ[n + 2, i] ⟶ X` (`0 < i < Fin.last (n + 2)`) extends uniquely to a simplex
  `Δ[n + 2] ⟶ X`.
* `PaperLib.CategoryTheory.HigherCategory.isoNerveBoardmanVogtOfUniqueInnerHornFillers`: canonical
  isomorphism `X ≅ nerve (SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X))` for any
  simplicial set `X` with unique inner horn fillers.
* `PaperLib.CategoryTheory.HigherCategory.isoNerveBoardmanVogtOfIsStrictSegal`: specialization of
  the canonical nerve isomorphism to strict Segal simplicial sets.

## Main results

* `PaperLib.CategoryTheory.HigherCategory.quasicategory_iff`,
  `PaperLib.CategoryTheory.HigherCategory.quasicategory_of_iso`,
  `PaperLib.CategoryTheory.HigherCategory.quasicategory_iff_of_iso`: explicit inner horn-filling
  characterization and isomorphism invariance for `SSet.Quasicategory`.
* `PaperLib.CategoryTheory.HigherCategory.HasUniqueInnerHornFillers.quasicategory`,
  `PaperLib.CategoryTheory.HigherCategory.HasUniqueInnerHornFillers.hom_ext_of_innerHorn`,
  `PaperLib.CategoryTheory.HigherCategory.hasUniqueInnerHornFillers_of_iso`,
  `PaperLib.CategoryTheory.HigherCategory.hasUniqueInnerHornFillers_of_isStrictSegal`,
  `PaperLib.CategoryTheory.HigherCategory.hasUniqueInnerHornFillers_stdSimplex`,
  `PaperLib.CategoryTheory.HigherCategory.nerve_hasUniqueInnerHornFillers`: basic API, isomorphism
  invariance, and strict Segal / standard simplex / nerve instances for unique inner horn fillers.
* `PaperLib.CategoryTheory.HigherCategory.homMk_surjective_homotopyCategory`,
  `PaperLib.CategoryTheory.HigherCategory.quasicategory_boardmanVogt_homotopyCategory`: single-edge
  representation of morphisms in `X.HomotopyCategory` and the Boardman–Vogt homotopy category
  theorem for quasi-categories.
* `PaperLib.CategoryTheory.HigherCategory.homotopicL_iff_eq_of_uniqueInnerHornFillers`,
  `PaperLib.CategoryTheory.HigherCategory.homMk_bijective_of_uniqueInnerHornFillers`,
  `PaperLib.CategoryTheory.HigherCategory.hasUniqueInnerHornFillers_iff_isStrictSegal`,
  `PaperLib.CategoryTheory.HigherCategory.isStrictSegal_iff_exists_iso_nerve`,
  `PaperLib.CategoryTheory.HigherCategory.nerveOfCategory_uniqueInnerHornFiller`: Grothendieck's
  nerve characterization theorem and equivalence with strict Segal simplicial sets.
* `PaperLib.CategoryTheory.HigherCategory.kanComplex_boardmanVogt_isGroupoid`,
  `PaperLib.CategoryTheory.HigherCategory.kanComplex_homotopyCategory_isGroupoid`: the homotopy
  categories of any Kan complex are groupoids.
* `PaperLib.CategoryTheory.HigherCategory.not_quasicategory_horn₂₁`: the inner horn `Λ[2, 1]` is
  not a quasi-category.

## References

* J. M. Boardman and R. M. Vogt, *Homotopy Invariant Algebraic Structures on Topological Spaces*,
  Lecture Notes in Mathematics **347**, Springer-Verlag, Berlin–New York, 1973.
* [P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*][goerss-jardine-2009], Modern
  Birkhäuser Classics, Birkhäuser Verlag, Basel, 2009, Chapter I, ISBN 978-3-0346-0188-7,
  doi:10.1007/978-3-0346-0189-4, MR2840650.
* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra **175** (2002), 207–222.
* [J. Lurie, *Higher Topos Theory*][LurieHTT], Princeton University Press, 2009,
  Sections 1.1.2 and 1.2.3–1.2.5.
* [E. Riehl and D. Verity, *Elements of ∞-Category Theory*][RiehlVerity2022], Cambridge Studies in
  Advanced Mathematics, Cambridge University Press, 2022, Chapters 1 and 2,
  doi:10.1017/9781108936880.

## Tags

quasi-category, inner horn, Boardman-Vogt homotopy category, strict Segal, nerve, Kan complex
-/

public section

universe u v

open CategoryTheory Opposite Simplicial SimplexCategory
open scoped SimplexCategory.Truncated SimplicialObject.Truncated

namespace PaperLib.CategoryTheory.HigherCategory

/-! ## Section 1: Quasi-Categories and Unique Inner Horn Fillers -/

/-- Explicit horn-filling characterization of `SSet.Quasicategory`. -/
theorem quasicategory_iff (X : SSet.{u}) :
    SSet.Quasicategory X ↔
      ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 3)⦄ (_h0 : 0 < i) (_hn : i < Fin.last (n + 2))
        (σ₀ : (Λ[n + 2, i] : SSet.{u}) ⟶ X),
        ∃ σ : Δ[n + 2] ⟶ X, σ₀ = Λ[n + 2, i].ι ≫ σ :=
  ⟨fun _ _ _ h0 hn σ₀ ↦ SSet.Quasicategory.hornFilling h0 hn σ₀,
    fun h ↦ ⟨fun {_ _} σ₀ h0 hn ↦ h h0 hn σ₀⟩⟩

/-- Being a quasi-category is invariant under isomorphism of simplicial sets. -/
theorem quasicategory_of_iso {X Y : SSet.{u}} (e : X ≅ Y)
    (hX : SSet.Quasicategory X) : SSet.Quasicategory Y := by
  rw [quasicategory_iff]
  intro n i h0 hn σ₀
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ e.inv)
  refine ⟨σ ≫ e.hom, ?_⟩
  rw [← Category.assoc, ← hσ, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Isomorphic simplicial sets are quasi-categories simultaneously. -/
theorem quasicategory_iff_of_iso {X Y : SSet.{u}} (e : X ≅ Y) :
    SSet.Quasicategory X ↔ SSet.Quasicategory Y :=
  ⟨quasicategory_of_iso e, quasicategory_of_iso e.symm⟩

/-- A simplicial set `X` has unique inner horn fillers if every inner horn `Λ[n + 2, i] ⟶ X`
(`0 < i < n + 2`) extends uniquely to a simplex `Δ[n + 2] ⟶ X`. -/
def HasUniqueInnerHornFillers (X : SSet.{u}) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 3)⦄ (_h0 : 0 < i) (_hn : i < Fin.last (n + 2))
    (σ₀ : (Λ[n + 2, i] : SSet.{u}) ⟶ X),
    ∃! σ : Δ[n + 2] ⟶ X, σ₀ = Λ[n + 2, i].ι ≫ σ

/-- Characterization of `HasUniqueInnerHornFillers` by unique inner horn extensions. -/
theorem hasUniqueInnerHornFillers_iff (X : SSet.{u}) :
    HasUniqueInnerHornFillers X ↔
      ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 3)⦄ (_h0 : 0 < i) (_hn : i < Fin.last (n + 2))
        (σ₀ : (Λ[n + 2, i] : SSet.{u}) ⟶ X),
        ∃! σ : Δ[n + 2] ⟶ X, σ₀ = Λ[n + 2, i].ι ≫ σ :=
  Iff.rfl

/-- Any simplicial set with unique inner horn fillers is a quasi-category. -/
theorem HasUniqueInnerHornFillers.quasicategory {X : SSet.{u}}
    (hX : HasUniqueInnerHornFillers X) : SSet.Quasicategory X := by
  rw [quasicategory_iff]
  intro n i h0 hn σ₀
  obtain ⟨σ, hσ, _⟩ := (hasUniqueInnerHornFillers_iff X).mp hX h0 hn σ₀
  exact ⟨σ, hσ⟩

/-- In a simplicial set with unique inner horn fillers, two `(n + 2)`-simplices agreeing on an
inner horn are equal. -/
theorem HasUniqueInnerHornFillers.hom_ext_of_innerHorn {X : SSet.{u}}
    (hX : HasUniqueInnerHornFillers X) {n : ℕ} {i : Fin (n + 3)}
    (h0 : 0 < i) (hn : i < Fin.last (n + 2)) {f g : Δ[n + 2] ⟶ X}
    (h : Λ[n + 2, i].ι ≫ f = Λ[n + 2, i].ι ≫ g) : f = g := by
  obtain ⟨_, _, huniq⟩ := (hasUniqueInnerHornFillers_iff X).mp hX h0 hn (Λ[n + 2, i].ι ≫ f)
  exact (huniq f rfl).trans (huniq g h).symm

/-- Unique inner horn filling is invariant under isomorphism of simplicial sets. -/
theorem hasUniqueInnerHornFillers_of_iso {X Y : SSet.{u}} (e : X ≅ Y)
    (hX : HasUniqueInnerHornFillers X) : HasUniqueInnerHornFillers Y := by
  rw [hasUniqueInnerHornFillers_iff] at hX ⊢
  intro n i h0 hn σ₀
  obtain ⟨σ, hσ, huniq⟩ := hX h0 hn (σ₀ ≫ e.inv)
  refine ⟨σ ≫ e.hom, ?_, ?_⟩
  · dsimp only
    rw [← Category.assoc, ← hσ, Category.assoc, e.inv_hom_id, Category.comp_id]
  · intro τ hτ
    have heq : τ ≫ e.inv = σ :=
      huniq (τ ≫ e.inv) (by dsimp only at hτ ⊢; rw [← Category.assoc, ← hτ])
    calc
      τ = (τ ≫ e.inv) ≫ e.hom := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
      _ = σ ≫ e.hom := by rw [heq]

/-- Isomorphic simplicial sets have unique inner horn fillers simultaneously. -/
theorem hasUniqueInnerHornFillers_iff_of_iso {X Y : SSet.{u}} (e : X ≅ Y) :
    HasUniqueInnerHornFillers X ↔ HasUniqueInnerHornFillers Y :=
  ⟨hasUniqueInnerHornFillers_of_iso e, hasUniqueInnerHornFillers_of_iso e.symm⟩

/-- Every strict Segal simplicial set has unique inner horn fillers. -/
theorem hasUniqueInnerHornFillers_of_isStrictSegal (X : SSet.{u}) [X.IsStrictSegal] :
    HasUniqueInnerHornFillers X := by
  rw [hasUniqueInnerHornFillers_iff]
  intro n i h0 hn σ₀
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling h0 hn σ₀
  exact ⟨σ, hσ, fun τ hτ ↦ SSet.IsStrictSegal.hom_ext_of_innerHorn h0 hn (hτ.symm.trans hσ)⟩

/-- Standard simplices have unique inner horn fillers. -/
@[simp]
theorem hasUniqueInnerHornFillers_stdSimplex (n : ℕ) :
    HasUniqueInnerHornFillers (Δ[n] : SSet.{u}) :=
  hasUniqueInnerHornFillers_of_isStrictSegal (Δ[n] : SSet.{u})

/-- The nerve of any category has unique inner horn fillers. -/
@[simp]
theorem nerve_hasUniqueInnerHornFillers (C : Type u) [Category.{v} C] :
    HasUniqueInnerHornFillers (nerve C) :=
  hasUniqueInnerHornFillers_of_isStrictSegal (nerve C)

/-! ## Section 2: Boardman–Vogt Homotopy Category of a Quasi-Category -/

/-- In a quasi-category `X`, every morphism in `X.HomotopyCategory` is represented by a single
`1`-simplex of `X` (rather than merely a formal path of edges). -/
theorem homMk_surjective_homotopyCategory (X : SSet.{u}) [SSet.Quasicategory X]
    {x y : X _⦋0⦌} (u : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    ∃ e : X.Edge x y, SSet.HomotopyCategory.homMk e = u := by
  let X₂ := (SSet.truncation 2).obj X
  let G := SSet.Truncated.HomotopyCategory.toHomotopyCategory₂ X₂
  have hfaith : G.Faithful := by
    have hinv := (SSet.Truncated.HomotopyCategory₂.equivalence X₂).fullyFaithfulInverse.faithful
    rwa [SSet.Truncated.HomotopyCategory₂.equivalence_inverse] at hinv
  obtain ⟨e, he⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
    (eqToHom (SSet.Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ x).symm ≫
      G.map u ≫ eqToHom (SSet.Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ y))
  refine ⟨SSet.Edge.ofTruncated e, hfaith.map_injective ?_⟩
  change G.map (SSet.Truncated.HomotopyCategory.homMk e) = G.map u
  rw [SSet.Truncated.HomotopyCategory.toHomotopyCategory₂_map_homMk, he]
  simp [G, X₂]

/-- **Boardman–Vogt Homotopy Category Theorem for Quasi-Categories**: for every Joyal
quasi-category `X`, left and right homotopy on `1`-simplices coincide, every morphism in
`X.HomotopyCategory` is represented by a single `1`-simplex, and
`SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X)` is canonically equivalent to
`X.HomotopyCategory`. -/
theorem quasicategory_boardmanVogt_homotopyCategory (X : SSet.{u})
    [SSet.Quasicategory X] :
    (∀ {x y : ((SSet.truncation 2).obj X) _⦋0⦌₂}
        (f g : SSet.Truncated.Edge x y),
        SSet.Truncated.HomotopicL f g ↔ SSet.Truncated.HomotopicR f g) ∧
    (∀ {x y : X _⦋0⦌}
        (u : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y),
        ∃ e : X.Edge x y, SSet.HomotopyCategory.homMk e = u) ∧
    Nonempty (SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X) ≌ X.HomotopyCategory) :=
  ⟨fun _ _ ↦ SSet.Truncated.homotopicL_iff_homotopicR,
    fun u ↦ homMk_surjective_homotopyCategory X u,
    ⟨SSet.Truncated.HomotopyCategory₂.equivalence ((SSet.truncation 2).obj X)⟩⟩

/-! ## Section 3: Grothendieck's Nerve Characterization Theorem -/

/-- In a simplicial set with unique `Λ[2, 1]`-fillers (in particular, with unique inner horn
fillers), two `1`-simplices are left homotopic if and only if they are equal. -/
theorem homotopicL_iff_eq_of_uniqueInnerHornFillers {X : SSet.{u}}
    (hX : HasUniqueInnerHornFillers X)
    {x y : ((SSet.truncation 2).obj X) _⦋0⦌₂} (f g : SSet.Truncated.Edge x y) :
    SSet.Truncated.HomotopicL f g ↔ f = g := by
  constructor
  · rintro ⟨h⟩
    have hcomp : SSet.Truncated.Edge.CompStruct f (.id y) f := .compId f
    have heq : (SSet.yonedaEquiv (X := X)).symm h.simplex =
        (SSet.yonedaEquiv (X := X)).symm hcomp.simplex := by
      refine hX.hom_ext_of_innerHorn (n := 0) (i := 1) (by decide) (by decide) ?_
      refine SSet.horn.hom_ext' fun j hj ↦ ?_
      rw [← Category.assoc, ← Category.assoc, SSet.horn.ι_ι]
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      fin_cases j
      · exact h.d₀.trans hcomp.d₀.symm
      · exact (hj rfl).elim
      · exact h.d₂.trans hcomp.d₂.symm
    have hsimp : h.simplex = hcomp.simplex := SSet.yonedaEquiv.symm.injective heq
    ext
    exact h.d₁.symm.trans ((congr_arg (X.δ 1) hsimp).trans hcomp.d₁) |>.symm
  · rintro rfl
    exact SSet.Truncated.HomotopicL.refl

/-- In a simplicial set with unique inner horn fillers, the map `homMk` from `1`-simplices to
morphisms of `SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X)` is bijective. -/
theorem homMk_bijective_of_uniqueInnerHornFillers {X : SSet.{u}}
    (hX : HasUniqueInnerHornFillers X)
    (x y : ((SSet.truncation 2).obj X) _⦋0⦌₂) :
    have : SSet.Quasicategory X := hX.quasicategory
    Function.Bijective
      (SSet.Truncated.HomotopyCategory₂.homMk (X := (SSet.truncation 2).obj X)
        (x₀ := x) (x₁ := y)) :=
  have : SSet.Quasicategory X := hX.quasicategory
  ⟨fun f g hfg ↦ by
    rw [SSet.Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL,
      homotopicL_iff_eq_of_uniqueInnerHornFillers hX] at hfg
    exact hfg, SSet.Truncated.HomotopyCategory₂.homMk_surjective⟩

section NerveCharacterizationHelpers

private noncomputable def toNerveBoardmanVogt (X : SSet.{u}) [SSet.Quasicategory X] :
    X ⟶ nerve (SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X)) :=
  let X₂ := (SSet.truncation 2).obj X
  let C := SSet.Truncated.HomotopyCategory₂ X₂
  ((SSet.coskAdj 2).homEquiv X ((SSet.truncation 2).obj (nerve C))
    (SSet.Truncated.HomotopyCategory.homToNerveMk
      (SSet.Truncated.HomotopyCategory.toHomotopyCategory₂ X₂))) ≫
    ((nerve C).isoCoskOfIsCoskeletal 2).inv

private lemma truncation_map_toNerveBoardmanVogt (X : SSet.{u}) [SSet.Quasicategory X] :
    (SSet.truncation 2).map (toNerveBoardmanVogt X) =
      SSet.Truncated.HomotopyCategory.homToNerveMk
        (SSet.Truncated.HomotopyCategory.toHomotopyCategory₂ ((SSet.truncation 2).obj X)) := by
  let X₂ := (SSet.truncation 2).obj X
  let C := SSet.Truncated.HomotopyCategory₂ X₂
  let f := SSet.Truncated.HomotopyCategory.homToNerveMk
    (SSet.Truncated.HomotopyCategory.toHomotopyCategory₂ X₂)
  have htri : (SSet.truncation 2).map ((SSet.coskAdj 2).unit.app (nerve C)) ≫
      (SSet.coskAdj 2).counit.app ((SSet.truncation 2).obj (nerve C)) = 𝟙 _ :=
    (SSet.coskAdj 2).left_triangle_components (nerve C)
  have hcomp : (SSet.truncation 2).map (toNerveBoardmanVogt X) ≫
      (SSet.truncation 2).map ((SSet.coskAdj 2).unit.app (nerve C)) =
      (SSet.truncation 2).map ((SSet.coskAdj 2).homEquiv X _ f) := by
    rw [← Functor.map_comp, toNerveBoardmanVogt, Category.assoc]
    change (SSet.truncation 2).map (_ ≫ ((nerve C).isoCoskOfIsCoskeletal 2).inv ≫
      ((nerve C).isoCoskOfIsCoskeletal 2).hom) = _
    rw [Iso.inv_hom_id, Category.comp_id]
  have hfc : (SSet.truncation 2).map ((SSet.coskAdj 2).homEquiv X _ f) ≫
      (SSet.coskAdj 2).counit.app ((SSet.truncation 2).obj (nerve C)) = f := by
    have hs := ((SSet.coskAdj 2).homEquiv X _).symm_apply_apply f
    rw [Adjunction.homEquiv_counit] at hs
    simpa using hs
  calc (SSet.truncation 2).map (toNerveBoardmanVogt X)
      = (SSet.truncation 2).map (toNerveBoardmanVogt X) ≫
          ((SSet.truncation 2).map ((SSet.coskAdj 2).unit.app (nerve C)) ≫
            (SSet.coskAdj 2).counit.app ((SSet.truncation 2).obj (nerve C))) := by
          dsimp only [Functor.comp_obj, Functor.id_obj] at htri ⊢
          rw [htri, Category.comp_id]
    _ = ((SSet.truncation 2).map (toNerveBoardmanVogt X) ≫
          (SSet.truncation 2).map ((SSet.coskAdj 2).unit.app (nerve C))) ≫
          (SSet.coskAdj 2).counit.app ((SSet.truncation 2).obj (nerve C)) := by
          rw [Category.assoc]
    _ = f := by rw [hcomp, hfc]

private lemma toNerveBoardmanVogt_app_zero (X : SSet.{u}) [SSet.Quasicategory X]
    (x : X _⦋0⦌) :
    (toNerveBoardmanVogt X).app (op ⦋0⦌) x =
      nerveEquiv.symm (SSet.Truncated.HomotopyCategory₂.mk
        (X := (SSet.truncation 2).obj X) x) := by
  let X₂ := (SSet.truncation 2).obj X
  let x₂ : X₂ _⦋0⦌₂ := x
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (truncation_map_toNerveBoardmanVogt X) (op ⦋0⦌₂)) x₂
  have h0 : (SSet.Truncated.HomotopyCategory.homToNerveMk
      (SSet.Truncated.HomotopyCategory.toHomotopyCategory₂ X₂)).app (op ⦋0⦌₂) x₂ =
      nerveEquiv.symm ((SSet.Truncated.HomotopyCategory.toHomotopyCategory₂ X₂).obj
        (SSet.Truncated.HomotopyCategory.mk x₂)) := rfl
  exact h.trans (h0.trans (congrArg nerveEquiv.symm
    (SSet.Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ x₂)))

private lemma toNerveBoardmanVogt_app_edge (X : SSet.{u}) [SSet.Quasicategory X]
    {x y : ((SSet.truncation 2).obj X) _⦋0⦌₂} (e : SSet.Truncated.Edge x y) :
    (toNerveBoardmanVogt X).app (op ⦋1⦌) e.edge =
      ComposableArrows.mk₁ (SSet.Truncated.HomotopyCategory₂.homMk e) := by
  let X₂ := (SSet.truncation 2).obj X
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (truncation_map_toNerveBoardmanVogt X) (op ⦋1⦌₂)) e.edge
  refine h.trans ?_
  rw [SSet.Truncated.HomotopyCategory.homToNerveMk_app_edge,
    SSet.Truncated.HomotopyCategory.toHomotopyCategory₂_map_homMk]
  refine ComposableArrows.ext₁
    (SSet.Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ x)
    (SSet.Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ y) ?_
  simp [ComposableArrows.mk₁]

private lemma toNerveBoardmanVogt_bijective_zero (X : SSet.{u}) [SSet.Quasicategory X] :
    Function.Bijective ((toNerveBoardmanVogt X).app (op ⦋0⦌)) := by
  constructor
  · intro x y hxy
    rw [toNerveBoardmanVogt_app_zero, toNerveBoardmanVogt_app_zero] at hxy
    exact congr_arg SSet.Truncated.HomotopyCategory₂.pt (nerveEquiv.symm.injective hxy)
  · intro z
    obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective z
    obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory₂.mk_surjective c
    exact ⟨x, toNerveBoardmanVogt_app_zero X x⟩

private lemma toNerveBoardmanVogt_bijective_one {X : SSet.{u}}
    (hX : HasUniqueInnerHornFillers X) [SSet.Quasicategory X] :
    Function.Bijective ((toNerveBoardmanVogt X).app (op ⦋1⦌)) := by
  constructor
  · intro s₁ s₂ hs
    have hsrc : X.δ 1 s₁ = X.δ 1 s₂ := (toNerveBoardmanVogt_bijective_zero X).injective <| by
      rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, hs]
    have htgt : X.δ 0 s₁ = X.δ 0 s₂ := (toNerveBoardmanVogt_bijective_zero X).injective <| by
      rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, hs]
    let e₁ : SSet.Truncated.Edge (X := (SSet.truncation 2).obj X) (X.δ 1 s₁) (X.δ 0 s₁) :=
      { edge := s₁, src_eq := rfl, tgt_eq := rfl }
    let e₂ : SSet.Truncated.Edge (X := (SSet.truncation 2).obj X) (X.δ 1 s₁) (X.δ 0 s₁) :=
      { edge := s₂, src_eq := hsrc.symm, tgt_eq := htgt.symm }
    have heq : ComposableArrows.mk₁ (SSet.Truncated.HomotopyCategory₂.homMk e₁) =
        ComposableArrows.mk₁ (SSet.Truncated.HomotopyCategory₂.homMk e₂) := by
      rw [← toNerveBoardmanVogt_app_edge X e₁, ← toNerveBoardmanVogt_app_edge X e₂, hs]
    have hhom : SSet.Truncated.HomotopyCategory₂.homMk e₁ =
        SSet.Truncated.HomotopyCategory₂.homMk e₂ :=
      (Arrow.mk_inj _ _).mp (by simpa using congr_arg ComposableArrows.arrowEquiv heq)
    exact congr_arg SSet.Truncated.Edge.edge
      ((homMk_bijective_of_uniqueInnerHornFillers hX _ _).injective hhom)
  · intro a
    obtain ⟨c₀, c₁, u, rfl⟩ := ComposableArrows.mk₁_surjective a
    obtain ⟨x₀, rfl⟩ := SSet.Truncated.HomotopyCategory₂.mk_surjective c₀
    obtain ⟨x₁, rfl⟩ := SSet.Truncated.HomotopyCategory₂.mk_surjective c₁
    obtain ⟨e, rfl⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective u
    exact ⟨e.edge, toNerveBoardmanVogt_app_edge X e⟩

private lemma toNerveBoardmanVogt_horn_isCompatible {X : SSet.{u}} [SSet.Quasicategory X]
    {n : ℕ} (ih_n : Function.Bijective ((toNerveBoardmanVogt X).app (op ⦋n⦌)))
    {f : ∀ (j : Fin (n + 3)) (_ : j ≠ 1), Δ[n + 1] ⟶ X}
    {t : (nerve (SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X))) _⦋n + 2⦌}
    (hf_nat : ∀ (j : Fin (n + 3)) (hj : j ≠ 1),
      f j hj ≫ toNerveBoardmanVogt X = SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm t) :
    SSet.horn.IsCompatible f := by
  rw [SSet.horn.isCompatible_iff]
  intro j k hj hk hjk
  apply SSet.yonedaEquiv.injective
  apply ih_n.injective
  have hcompat := SSet.horn.IsCompatible.of_hom
    (Λ[n + 2, (1 : Fin (n + 3))].ι ≫ SSet.yonedaEquiv.symm t)
  have hrel := hcompat.δ_pred_comp j k hj hk hjk
  simp only [← Category.assoc, SSet.horn.ι_ι] at hrel
  have hL : (toNerveBoardmanVogt X).app (op ⦋n⦌) (SSet.yonedaEquiv
      (SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j hj)) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫
        SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm t) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hf_nat j hj]
  have hR : (toNerveBoardmanVogt X).app (op ⦋n⦌) (SSet.yonedaEquiv
      (SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k hk)) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫
        SSet.stdSimplex.δ k ≫ SSet.yonedaEquiv.symm t) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hf_nat k hk]
  rw [hL, hR]
  simpa only [Category.assoc] using congr_arg SSet.yonedaEquiv hrel

private lemma toNerveBoardmanVogt_surj_step {X : SSet.{u}}
    (hX : HasUniqueInnerHornFillers X) [SSet.Quasicategory X]
    {n : ℕ}
    (ih_n : Function.Bijective ((toNerveBoardmanVogt X).app (op ⦋n⦌)))
    (ih_succ : Function.Bijective ((toNerveBoardmanVogt X).app (op ⦋n + 1⦌))) :
    Function.Surjective ((toNerveBoardmanVogt X).app (op ⦋n + 2⦌)) := by
  let φ := toNerveBoardmanVogt X
  have h01 : (0 : Fin (n + 3)) < 1 :=
    Fin.lt_def.mpr (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)])
  have h1last : (1 : Fin (n + 3)) < Fin.last (n + 2) :=
    Fin.lt_def.mpr (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)])
  intro t
  let eSucc : X _⦋n + 1⦌ ≃
      (nerve (SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X))) _⦋n + 1⦌ :=
    Equiv.ofBijective _ ih_succ
  let f : ∀ (j : Fin (n + 3)) (_ : j ≠ 1), Δ[n + 1] ⟶ X :=
    fun j _ ↦ SSet.yonedaEquiv.symm (eSucc.symm ((nerve _).δ j t))
  have hf_nat (j : Fin (n + 3)) (hj : j ≠ 1) :
      f j hj ≫ φ = SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm t := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact eSucc.apply_symm_apply _
  have hcomp : SSet.horn.IsCompatible f :=
    toNerveBoardmanVogt_horn_isCompatible ih_n hf_nat
  obtain ⟨σ, hσ, _⟩ := (hasUniqueInnerHornFillers_iff X).mp hX h01 h1last hcomp.desc
  refine ⟨SSet.yonedaEquiv σ, ?_⟩
  have hσφ : σ ≫ φ = SSet.yonedaEquiv.symm t := by
    refine SSet.IsStrictSegal.hom_ext_of_innerHorn h01 h1last
      (SSet.horn.hom_ext' fun j hj ↦ ?_)
    calc SSet.horn.ι 1 j hj ≫ Λ[n + 2, 1].ι ≫ σ ≫ φ
        = SSet.horn.ι 1 j hj ≫ (Λ[n + 2, 1].ι ≫ σ) ≫ φ := by simp only [Category.assoc]
      _ = (SSet.horn.ι 1 j hj ≫ hcomp.desc) ≫ φ := by rw [← hσ, Category.assoc]
      _ = f j hj ≫ φ := by rw [SSet.horn.IsCompatible.ι_desc]
      _ = SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm t := hf_nat j hj
      _ = SSet.horn.ι 1 j hj ≫ Λ[n + 2, 1].ι ≫ SSet.yonedaEquiv.symm t := by
            rw [← SSet.horn.ι_ι_assoc]
  simpa [SSet.yonedaEquiv_comp] using congr_arg SSet.yonedaEquiv hσφ

private lemma toNerveBoardmanVogt_bijective_all {X : SSet.{u}}
    (hX : HasUniqueInnerHornFillers X) [SSet.Quasicategory X] :
    ∀ m : ℕ, Function.Bijective ((toNerveBoardmanVogt X).app (op ⦋m⦌)) := by
  let φ := toNerveBoardmanVogt X
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => exact toNerveBoardmanVogt_bijective_zero X
    | 1 => exact toNerveBoardmanVogt_bijective_one hX
    | n + 2 =>
      have ih_n : Function.Bijective (φ.app (op ⦋n⦌)) := ih n (by omega)
      have ih_succ : Function.Bijective (φ.app (op ⦋n + 1⦌)) := ih (n + 1) (by omega)
      have h01 : (0 : Fin (n + 3)) < 1 :=
        Fin.lt_def.mpr (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)])
      have h1last : (1 : Fin (n + 3)) < Fin.last (n + 2) :=
        Fin.lt_def.mpr (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)])
      refine ⟨fun s₁ s₂ hs ↦ ?_, toNerveBoardmanVogt_surj_step hX ih_n ih_succ⟩
      apply SSet.yonedaEquiv.symm.injective
      refine hX.hom_ext_of_innerHorn h01 h1last (SSet.horn.hom_ext' fun j hj ↦ ?_)
      rw [← Category.assoc, ← Category.assoc, SSet.horn.ι_ι]
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ih_succ.injective (by rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, hs])

end NerveCharacterizationHelpers

/-- If `X` has unique inner horn fillers, then `X` is canonically isomorphic to the nerve of its
Boardman–Vogt homotopy category `SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X)`. -/
noncomputable def isoNerveBoardmanVogtOfUniqueInnerHornFillers {X : SSet.{u}}
    (hX : HasUniqueInnerHornFillers X) :
    have : SSet.Quasicategory X := hX.quasicategory
    X ≅ nerve (SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X)) := by
  have : SSet.Quasicategory X := hX.quasicategory
  have : IsIso (toNerveBoardmanVogt X) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro ⟨m⟩
    induction m using SimplexCategory.rec with | _ m
    rw [isIso_iff_bijective]
    exact toNerveBoardmanVogt_bijective_all hX m
  exact asIso (toNerveBoardmanVogt X)

/-- Action of `isoNerveBoardmanVogtOfUniqueInnerHornFillers` on `0`-simplices. -/
theorem isoNerveBoardmanVogtOfUniqueInnerHornFillers_hom_app_zero {X : SSet.{u}}
    (hX : HasUniqueInnerHornFillers X) (x : X _⦋0⦌) :
    have : SSet.Quasicategory X := hX.quasicategory
    (isoNerveBoardmanVogtOfUniqueInnerHornFillers hX).hom.app (op ⦋0⦌) x =
      nerveEquiv.symm (SSet.Truncated.HomotopyCategory₂.mk
        (X := (SSet.truncation 2).obj X) x) := by
  have : SSet.Quasicategory X := hX.quasicategory
  exact toNerveBoardmanVogt_app_zero X x

/-- Action of `isoNerveBoardmanVogtOfUniqueInnerHornFillers` on `1`-simplices of an edge. -/
theorem isoNerveBoardmanVogtOfUniqueInnerHornFillers_hom_app_edge {X : SSet.{u}}
    (hX : HasUniqueInnerHornFillers X) {x y : ((SSet.truncation 2).obj X) _⦋0⦌₂}
    (e : SSet.Truncated.Edge x y) :
    have : SSet.Quasicategory X := hX.quasicategory
    (isoNerveBoardmanVogtOfUniqueInnerHornFillers hX).hom.app (op ⦋1⦌) e.edge =
      ComposableArrows.mk₁ (SSet.Truncated.HomotopyCategory₂.homMk e) := by
  have : SSet.Quasicategory X := hX.quasicategory
  exact toNerveBoardmanVogt_app_edge X e

/-- A simplicial set has unique inner horn fillers if and only if it is strict Segal. -/
theorem hasUniqueInnerHornFillers_iff_isStrictSegal (X : SSet.{u}) :
    HasUniqueInnerHornFillers X ↔ X.IsStrictSegal := by
  constructor
  · intro hX
    have : SSet.Quasicategory X := hX.quasicategory
    exact SSet.IsStrictSegal.of_iso (isoNerveBoardmanVogtOfUniqueInnerHornFillers hX).symm
  · intro _
    exact hasUniqueInnerHornFillers_of_isStrictSegal X

/-- A simplicial set is strict Segal if and only if it is isomorphic to the nerve of a small
category. -/
theorem isStrictSegal_iff_exists_iso_nerve (X : SSet.{u}) :
    X.IsStrictSegal ↔ ∃ (C : Type u) (_ : SmallCategory C), Nonempty (X ≅ nerve C) := by
  constructor
  · intro _
    have hU : HasUniqueInnerHornFillers X := hasUniqueInnerHornFillers_of_isStrictSegal X
    have : SSet.Quasicategory X := hU.quasicategory
    exact ⟨SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X), inferInstance,
      ⟨isoNerveBoardmanVogtOfUniqueInnerHornFillers hU⟩⟩
  · rintro ⟨C, _, ⟨e⟩⟩
    exact SSet.IsStrictSegal.of_iso e.symm

/-- **Grothendieck's Nerve Characterization Theorem**: a simplicial set `X : SSet.{u}` is
isomorphic to the nerve of a small category if and only if every inner horn `Λ[n + 2, i] ⟶ X`
(`0 < i < n + 2`) admits a unique filler `Δ[n + 2] ⟶ X`. -/
theorem nerveOfCategory_uniqueInnerHornFiller (X : SSet.{u}) :
    (∃ (C : Type u) (_ : SmallCategory C), Nonempty (X ≅ nerve C)) ↔
      HasUniqueInnerHornFillers X :=
  (isStrictSegal_iff_exists_iso_nerve X).symm.trans
    (hasUniqueInnerHornFillers_iff_isStrictSegal X).symm

/-- Any strict Segal simplicial set is canonically isomorphic to the nerve of its Boardman–Vogt
homotopy category. -/
@[expose] noncomputable def isoNerveBoardmanVogtOfIsStrictSegal (X : SSet.{u}) [X.IsStrictSegal] :
    have : SSet.Quasicategory X := (hasUniqueInnerHornFillers_of_isStrictSegal X).quasicategory
    X ≅ nerve (SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X)) :=
  isoNerveBoardmanVogtOfUniqueInnerHornFillers (hasUniqueInnerHornFillers_of_isStrictSegal X)

/-- Definitional identification of `isoNerveBoardmanVogtOfIsStrictSegal` with
`isoNerveBoardmanVogtOfUniqueInnerHornFillers`. -/
theorem isoNerveBoardmanVogtOfIsStrictSegal_eq (X : SSet.{u}) [X.IsStrictSegal] :
    isoNerveBoardmanVogtOfIsStrictSegal X =
      isoNerveBoardmanVogtOfUniqueInnerHornFillers (hasUniqueInnerHornFillers_of_isStrictSegal X) :=
  rfl

/-- Action of `isoNerveBoardmanVogtOfIsStrictSegal` on `0`-simplices. -/
theorem isoNerveBoardmanVogtOfIsStrictSegal_hom_app_zero (X : SSet.{u}) [X.IsStrictSegal]
    (x : X _⦋0⦌) :
    have : SSet.Quasicategory X := (hasUniqueInnerHornFillers_of_isStrictSegal X).quasicategory
    (isoNerveBoardmanVogtOfIsStrictSegal X).hom.app (op ⦋0⦌) x =
      nerveEquiv.symm (SSet.Truncated.HomotopyCategory₂.mk
        (X := (SSet.truncation 2).obj X) x) :=
  isoNerveBoardmanVogtOfUniqueInnerHornFillers_hom_app_zero
    (hasUniqueInnerHornFillers_of_isStrictSegal X) x

/-- Action of `isoNerveBoardmanVogtOfIsStrictSegal` on `1`-simplices of an edge. -/
theorem isoNerveBoardmanVogtOfIsStrictSegal_hom_app_edge (X : SSet.{u}) [X.IsStrictSegal]
    {x y : ((SSet.truncation 2).obj X) _⦋0⦌₂} (e : SSet.Truncated.Edge x y) :
    have : SSet.Quasicategory X := (hasUniqueInnerHornFillers_of_isStrictSegal X).quasicategory
    (isoNerveBoardmanVogtOfIsStrictSegal X).hom.app (op ⦋1⦌) e.edge =
      ComposableArrows.mk₁ (SSet.Truncated.HomotopyCategory₂.homMk e) :=
  isoNerveBoardmanVogtOfUniqueInnerHornFillers_hom_app_edge
    (hasUniqueInnerHornFillers_of_isStrictSegal X) e

/-! ## Section 4: Kan Complexes and Groupoid Homotopy Categories -/

/-- The Boardman–Vogt homotopy category
`SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X)` of any Kan complex `X` is a
groupoid. -/
theorem kanComplex_boardmanVogt_isGroupoid (X : SSet.{u}) [SSet.KanComplex X] :
    IsGroupoid (SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X)) where
  all_isIso {x y} f := by
    obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory₂.mk_surjective x
    obtain ⟨y, rfl⟩ := SSet.Truncated.HomotopyCategory₂.mk_surjective y
    obtain ⟨e, rfl⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective f
    exact (SSet.Edge.isEquivalence_iff_isIso _).1
      (SSet.Edge.isEquivalence_of_kanComplex (SSet.Edge.ofTruncated e))

/-- The homotopy category `X.HomotopyCategory` of any Kan complex `X` is a groupoid. -/
theorem kanComplex_homotopyCategory_isGroupoid (X : SSet.{u}) [SSet.KanComplex X] :
    IsGroupoid X.HomotopyCategory := by
  have : IsGroupoid (SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X)) :=
    kanComplex_boardmanVogt_isGroupoid X
  exact isGroupoid_of_reflects_iso
    (SSet.Truncated.HomotopyCategory₂.equivalence ((SSet.truncation 2).obj X)).inverse

/-! ## Section 5: Counterexample and Non-Vacuity Checks -/

/-- The inner horn `Λ[2, 1]` is not a Joyal quasi-category, since the identity morphism
`𝟙 Λ[2, 1]` admits no filler `Δ[2] ⟶ Λ[2, 1]`. -/
theorem not_quasicategory_horn₂₁ :
    ¬ SSet.Quasicategory (Λ[2, 1] : SSet.{u}) := by
  intro hQ
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling (n := 2) (i := 1)
    (by decide) (by decide) (𝟙 (Λ[2, 1] : SSet.{u}))
  let s : (Λ[2, 1] : SSet.{u}) _⦋2⦌ := SSet.yonedaEquiv σ
  have hmem : s.val ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋2⦌) := s.property
  rw [SSet.mem_horn_iff] at hmem
  apply hmem
  rw [Set.eq_univ_iff_forall]
  intro k
  left
  refine ⟨k, ?_⟩
  have hk_mem : SSet.stdSimplex.obj₀Equiv.{u}.symm k ∈
      (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.horn_obj_zero]; trivial
  have hnat := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hσk := ConcreteCategory.congr_hom
    (congr_arg (fun φ : (Λ[2, 1] : SSet.{u}) ⟶ Λ[2, 1] ↦ φ.app (op ⦋0⦌)) hσ)
    ⟨SSet.stdSimplex.obj₀Equiv.symm k, hk_mem⟩
  have hv : (SSet.stdSimplex.asOrderHom s.val) k =
      ((Λ[2, 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op s).val 0 := rfl
  have hs_eq : s = σ.app (op ⦋2⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) := rfl
  have hconst : (Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) =
      Λ[2, 1].ι.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm k, hk_mem⟩ := by
    ext z : 1; fin_cases z; rfl
  rw [hv, hs_eq, ← hnat, hconst]
  exact congr_arg (fun x : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ x.val 0) hσk.symm

-- Non-vacuity and separation check 1: `nerve (Fin 3)` is a quasi-category with unique inner horn
-- fillers, yet is not a Kan complex.
example :
    SSet.Quasicategory (nerve (Fin 3)) ∧
    HasUniqueInnerHornFillers (nerve (Fin 3)) ∧
    ¬ SSet.KanComplex (nerve (Fin 3)) := by
  refine ⟨inferInstance, nerve_hasUniqueInnerHornFillers (Fin 3), ?_⟩
  rw [CategoryTheory.nerve.kanComplex_iff]
  intro hGrp
  let f : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
  have : IsIso f := hGrp.all_isIso f
  exact (by decide : ¬ ((1 : Fin 3) ≤ 0)) (leOfHom (inv f))

-- Non-vacuity check 2: `nerve (SingleObj (Equiv.Perm (Fin 3)))` is a Kan complex whose
-- Boardman–Vogt homotopy category is a groupoid with at least two distinct automorphisms.
example :
    SSet.KanComplex (nerve (SingleObj (Equiv.Perm (Fin 3)))) ∧
    IsGroupoid (SSet.Truncated.HomotopyCategory₂
      ((SSet.truncation 2).obj (nerve (SingleObj (Equiv.Perm (Fin 3)))))) ∧
    ∃ (x : SSet.Truncated.HomotopyCategory₂
        ((SSet.truncation 2).obj (nerve (SingleObj (Equiv.Perm (Fin 3))))))
      (f g : x ⟶ x), f ≠ g := by
  let C := SingleObj (Equiv.Perm (Fin 3))
  let v : (nerve C) _⦋0⦌ := nerveEquiv.symm (SingleObj.star (Equiv.Perm (Fin 3)))
  let m₁ : SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star (Equiv.Perm (Fin 3)) := 𝟙 _
  let m₂ : SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star (Equiv.Perm (Fin 3)) :=
    Equiv.swap (0 : Fin 3) 1
  let e₁ : (nerve C).Edge v v := nerve.edgeMk m₁
  let e₂ : (nerve C).Edge v v := nerve.edgeMk m₂
  refine ⟨inferInstance, kanComplex_boardmanVogt_isGroupoid _,
    SSet.Truncated.HomotopyCategory₂.mk v,
    SSet.Truncated.HomotopyCategory₂.homMk e₁.toTruncated,
    SSet.Truncated.HomotopyCategory₂.homMk e₂.toTruncated, ?_⟩
  intro heq
  have hbij := homMk_bijective_of_uniqueInnerHornFillers (nerve_hasUniqueInnerHornFillers C) v v
  have hedge : e₁.toTruncated = e₂.toTruncated := hbij.injective heq
  have h2 : ComposableArrows.mk₁ m₁ = ComposableArrows.mk₁ m₂ :=
    congr_arg (fun e ↦ (SSet.Edge.ofTruncated e).edge) hedge
  have hperm : (1 : Equiv.Perm (Fin 3)) = Equiv.swap (0 : Fin 3) 1 := by
    have hm := (Arrow.mk_inj _ _).mp (by simpa using congr_arg ComposableArrows.arrowEquiv h2)
    simpa [m₁, m₂, SingleObj.id_as_one] using hm
  have h0 := Equiv.congr_fun hperm (0 : Fin 3)
  simp at h0

end PaperLib.CategoryTheory.HigherCategory
