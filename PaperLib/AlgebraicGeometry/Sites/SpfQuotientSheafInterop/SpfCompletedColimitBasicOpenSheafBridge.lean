/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Basic

import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Sheaves.Limits
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicRing.Basic
import TauCeti.RingTheory.Huber.Padic.Basic

/-!
# Formal-Spectrum Quotient Sheaves, Inverse Limits, and Completed Neighbourhood Functoriality

This module establishes the interoperability bridge between the formal spectrum structure sheaf
`TauCeti.FormalScheme.Spf.structureSheaf`, its infinitesimal thickening quotient sheaves
`TauCeti.FormalScheme.Spf.quotientSheaf`, finite-product adic topologies `Ideal.pi`, and the
functoriality of completed neighbourhood colimits
`TauCeti.FormalScheme.Spf.completedNeighbourhoodDiagram` and stalks of `TauCeti.FormalScheme.Spf`.

All results are proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms.

## Main definitions

* `AlgebraicGeometry.SpfAdicNakayamaInterop.quotientSheafGlobalSectionsDiagram`: the inverse
  system `n ↦ Γ(Spf A, O_{I^{n+1}})` in `CommRingCat`.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.quotientSheafGlobalSectionsDiagramIso`: the natural
  isomorphism from `quotientSheafGlobalSectionsDiagram` to `Ideal.quotientPowSuccDiagram`.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.quotientSheafGlobalSectionsCone`: the cone of global
  section projections from `Γ(Spf A, O_{Spf A})` to `Γ(Spf A, O_{I^{n+1}})`.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.quotientSheafGlobalSectionsAdicCone`: the cone with
  apex `CommRingCat.of A` over `quotientSheafGlobalSectionsDiagram`.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.quotientPiEvalHom` and
  `AlgebraicGeometry.SpfAdicNakayamaInterop.quotientPiEquivPiQuotient`: coordinate evaluation and
  the canonical ring isomorphism `(∀ j, A j) ⧸ Ideal.pi I ≃+* ∀ i, A i ⧸ I i`.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.basicNeighbourhoodMap`: contravariant pullback of
  basic open neighbourhoods along a continuous ring homomorphism `φ : B →+* A`.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.completedAwayMap`: functorial map of completed
  localisations `CompletedAway B b →+* CompletedAway A a` induced by a continuous homomorphism.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.completedNeighbourhoodColimitMap` and
  `AlgebraicGeometry.SpfAdicNakayamaInterop.completedNeighbourhoodStalkMap`: induced maps on
  completed neighbourhood colimits and formal-spectrum stalks.

## Main results

* `AlgebraicGeometry.SpfAdicNakayamaInterop.quotientTransition_app_top_surjective`,
  `AlgebraicGeometry.SpfAdicNakayamaInterop.quotientTransition_thickening_basicOpen_surjective`,
  and `AlgebraicGeometry.SpfAdicNakayamaInterop.quotientTransition_thickening_top_surjective`:
  Mittag-Leffler surjectivity of thickening transition morphisms on basic opens and global
  sections.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.quotientSheaf_inverseLimit_globalSections`: for an
  `I`-adically complete ring `A`, `CommRingCat.of A` is the inverse limit of the global sections
  of the thickening quotient sheaves `O_{I^{n+1}}`.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.quotientSheaf_basicOpen_eq_iff` and
  `AlgebraicGeometry.SpfAdicNakayamaInterop.quotientSheaf_globalSections_eq_iff`: sections of
  `O_{Spf A}` over basic opens and global sections are uniquely determined by their images in all
  infinitesimal thickenings.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.isAdic_pi_of_forall`,
  `AlgebraicGeometry.SpfAdicNakayamaInterop.isAdic_pi_pow_eq`, and
  `AlgebraicGeometry.SpfAdicNakayamaInterop.isAdic_pi_quotientTransition_compat`: finite-product
  adic ideal characterizations and compatibility of quotient-sheaf global-section transitions on
  finite products with coordinate projections.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.completedNeighbourhood_colimit_functorial` and
  `AlgebraicGeometry.SpfAdicNakayamaInterop.completedNeighbourhoodStalkMap_comp`: composition
  functoriality of completed neighbourhood colimits and stalks of `Spf`.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.witness_sheaf_colimit_padicInt_inverseLimit` and
  `AlgebraicGeometry.SpfAdicNakayamaInterop.witness_sheaf_colimit_pi_padicInt`: concrete
  non-vacuity witnesses on `ℤ_[2]` and `Fin 2 → ℤ_[2]`.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti TauCeti.FormalScheme

namespace AlgebraicGeometry.SpfAdicNakayamaInterop

/-! ### Section 1: Basic-Open Presheaf Restriction and Mittag-Leffler Surjectivity -/

section BasicOpenAndSurjectivity

variable {A : Type u} [CommRing A] [TopologicalSpace A] {J K L : Ideal A}

/-- On sections over any open `U`, the self-transition morphism of a quotient sheaf is the
identity. -/
theorem quotientTransition_hom_app_self (hJ : IsAdic J) (U : (Opens (Spf.carrier A))ᵒᵖ) :
    (Spf.quotientTransition hJ hJ le_rfl).hom.app U = 𝟙 _ := by
  rw [Spf.quotientTransition_self]
  rfl

/-- On sections over any open `U`, quotient-sheaf transition morphisms compose functorially. -/
theorem quotientTransition_hom_app_comp (hJ : IsAdic J) (hK : IsAdic K) (hL : IsAdic L)
    (hJK : J ≤ K) (hKL : K ≤ L) (U : (Opens (Spf.carrier A))ᵒᵖ) :
    (Spf.quotientTransition hJ hK hJK).hom.app U ≫
        (Spf.quotientTransition hK hL hKL).hom.app U =
      (Spf.quotientTransition hJ hL (hJK.trans hKL)).hom.app U := by
  have h := congrArg (fun φ ↦ φ.hom.app U) (Spf.quotientTransition_comp hJ hK hL hJK hKL)
  exact h

/-- For ideals of definition `J ≤ K`, the transition map `O_J → O_K` is surjective on global
sections. -/
theorem quotientTransition_app_top_surjective (hJ : IsAdic J) (hK : IsAdic K) (hJK : J ≤ K) :
    Function.Surjective ((Spf.quotientTransition hJ hK hJK).hom.app (op ⊤)) := by
  have h : Function.Surjective ((Spf.quotientSheafGlobalSectionsIso hJ).hom ≫
      CommRingCat.ofHom (Ideal.Quotient.factor hJK)) :=
    (Ideal.Quotient.factor_surjective hJK).comp
      (ConcreteCategory.bijective_of_isIso (Spf.quotientSheafGlobalSectionsIso hJ).hom).surjective
  rw [← Spf.quotientTransition_comp_quotientSheafGlobalSectionsIso_hom hJ hK hJK] at h
  intro s
  obtain ⟨x, hx⟩ := h ((Spf.quotientSheafGlobalSectionsIso hK).hom s)
  exact ⟨x, (ConcreteCategory.bijective_of_isIso
    (Spf.quotientSheafGlobalSectionsIso hK).hom).injective hx⟩

/-- Mittag-Leffler surjectivity of thickening transition morphisms `O_{I^{n+1}} → O_{I^{m+1}}`
for `m ≤ n` on every basic open `D(f)`. -/
theorem quotientTransition_thickening_basicOpen_surjective [IsTopologicalRing A] {I : Ideal A}
    (hI : IsAdic I) {m n : ℕ} (hmn : m ≤ n) (f : A) :
    Function.Surjective ((Spf.quotientTransition
      (is_ideal_adic_pow hI n.succ_pos) (is_ideal_adic_pow hI m.succ_pos)
      (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))).hom.app (op (Spf.basicOpen f))) :=
  Spf.quotientTransition_app_basicOpen_surjective
    (is_ideal_adic_pow hI n.succ_pos) (is_ideal_adic_pow hI m.succ_pos)
    (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn)) f

/-- Mittag-Leffler surjectivity of thickening transition morphisms `O_{I^{n+1}} → O_{I^{m+1}}`
for `m ≤ n` on global sections. -/
theorem quotientTransition_thickening_top_surjective [IsTopologicalRing A] {I : Ideal A}
    (hI : IsAdic I) {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective ((Spf.quotientTransition
      (is_ideal_adic_pow hI n.succ_pos) (is_ideal_adic_pow hI m.succ_pos)
      (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))).hom.app (op ⊤)) :=
  quotientTransition_app_top_surjective
    (is_ideal_adic_pow hI n.succ_pos) (is_ideal_adic_pow hI m.succ_pos)
    (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))

/-- For an `I`-adically complete ring `A`, the projection `O_{Spf A} → O_{I^{n+1}}` is surjective
on global sections. -/
theorem quotientProjection_app_top_surjective [IsTopologicalRing A] {I : Ideal A}
    [IsAdicComplete I A] (hI : IsAdic I) (n : ℕ) :
    Function.Surjective ((Spf.quotientProjection hI n).hom.app (op ⊤)) := by
  have h : Function.Surjective ((Spf.globalSectionsIso hI).inv ≫
      (Spf.quotientProjection hI n).hom.app (op ⊤)) := by
    rw [Spf.globalSectionsIso_inv_comp_quotientProjection hI n]
    exact (ConcreteCategory.bijective_of_isIso
      (Spf.quotientSheafGlobalSectionsIso (is_ideal_adic_pow hI n.succ_pos)).inv).surjective.comp
      Ideal.Quotient.mk_surjective
  exact Function.Surjective.of_comp (g := (Spf.globalSectionsIso hI).inv) h

/-- For an `I`-adically complete ring `A` and any ideal of definition `K`, the projection
`O_{Spf A} → O_K` is surjective on global sections. -/
theorem toQuotientSheaf_app_top_surjective [IsTopologicalRing A] {I : Ideal A}
    [IsAdicComplete I A] (hI : IsAdic I) (hK : IsAdic K) :
    Function.Surjective ((Spf.toQuotientSheaf hI hK).hom.app (op ⊤)) := by
  have h : Function.Surjective ((Spf.globalSectionsIso hI).inv ≫
      (Spf.toQuotientSheaf hI hK).hom.app (op ⊤)) := by
    rw [Spf.globalSectionsIso_inv_comp_toQuotientSheaf hI hK]
    exact (ConcreteCategory.bijective_of_isIso
      (Spf.quotientSheafGlobalSectionsIso hK).inv).surjective.comp Ideal.Quotient.mk_surjective
  exact Function.Surjective.of_comp (g := (Spf.globalSectionsIso hI).inv) h

/-- Restricting a section of `O_{Spf A}` from `D(f)` to itself is the identity map. -/
theorem structureSheaf_basicOpen_map_id [IsTopologicalRing A] {I : Ideal A} (hI : IsAdic I)
    (f : A) :
    (Spf.structureSheaf hI).obj.map
        (homOfLE (le_rfl : Spf.basicOpen f ≤ Spf.basicOpen f)).op =
      𝟙 _ := by
  exact (Spf.structureSheaf hI).obj.map_id (op (Spf.basicOpen f))

/-- Restriction maps of `O_{Spf A}` across nested basic opens `D(k) ⊆ D(g) ⊆ D(f)` compose
functorially. -/
@[simp]
theorem structureSheaf_basicOpen_map_comp [IsTopologicalRing A] {I : Ideal A} (hI : IsAdic I)
    {f g k : A} (hfg : Spf.basicOpen g ≤ Spf.basicOpen f)
    (hgk : Spf.basicOpen k ≤ Spf.basicOpen g) :
    (Spf.structureSheaf hI).obj.map (homOfLE hfg).op ≫
        (Spf.structureSheaf hI).obj.map (homOfLE hgk).op =
      (Spf.structureSheaf hI).obj.map (homOfLE (hgk.trans hfg)).op := by
  rw [← Functor.map_comp]
  rfl

/-- For a complete adic ring `A`, the basic-open restriction maps of `(Spf A).presheaf` agree with
`CompletedAway.restrict` under `basicOpenSectionsIso`. -/
@[reassoc]
theorem spf_presheaf_basicOpen_restriction_compat [IsTopologicalRing A] [IsAdicRing A]
    {f g : A} (h : Spf.basicOpen g ≤ Spf.basicOpen f) :
    (Spf A).presheaf.map (homOfLE h).op ≫
        (Spf.basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1
          (IsAdicRing.ideal_spec A).1 g).hom =
      (Spf.basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1
          (IsAdicRing.ideal_spec A).1 f).hom ≫
        CommRingCat.ofHom (AdicRing.CompletedAway.restrict
          ((Spf.basicOpen_le_basicOpen_iff (IsAdicRing.ideal_spec A).2.1).mp h) :
            AdicRing.CompletedAway A f →+* AdicRing.CompletedAway A g) :=
  Spf.map_comp_basicOpenSectionsIso_hom (IsAdicRing.ideal_spec A).2.1
    (IsAdicRing.ideal_spec A).1 h

/-- For a complete adic ring `A`, restricting a global section of `(Spf A).presheaf` to `D(f)`
matches the canonical algebra map `A → CompletedAway A f`. -/
@[reassoc]
theorem spf_presheaf_basicOpen_global_compat [IsTopologicalRing A] [IsAdicRing A] (f : A) :
    have := (IsAdicRing.ideal_spec A).2.1.isAdicComplete
    (Spf.globalSectionsIso (IsAdicRing.ideal_spec A).2.1).inv ≫
        (Spf A).presheaf.map (homOfLE (le_top : Spf.basicOpen f ≤ ⊤)).op ≫
        (Spf.basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1
          (IsAdicRing.ideal_spec A).1 f).hom =
      CommRingCat.ofHom (algebraMap A (AdicRing.CompletedAway A f)) :=
  Spf.globalSectionsIso_inv_comp_basicOpenSectionsIso_hom
    (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f

/-- Evaluating a section of `O_{Spf A}` over `D(f)` through `basicOpenSectionsIso`,
`CompletedAway.idealEquiv`, and `AdicCompletion.evalₐ` agrees with projecting to the `n`-th
thickening sheaf `O_{I^{n+1}}`. -/
@[reassoc]
theorem structureSheaf_basicOpen_eval_compat [IsTopologicalRing A] [IsAdicRing A]
    {I : Ideal A} (hI : IsAdic I) (hIfg : I.FG) (f : A) (n : ℕ) :
    (Spf.basicOpenSectionsIso hI hIfg f).hom ≫
        CommRingCat.ofHom (AdicRing.CompletedAway.idealEquiv f I hI hIfg : _ →+* _) ≫
        CommRingCat.ofHom
          (AdicCompletion.evalₐ (I.map (algebraMap A (Localization.Away f))) (n + 1)).toRingHom =
      (Spf.quotientProjection hI n).hom.app (op (Spf.basicOpen f)) ≫
        (Spf.quotientSheafBasicOpenIso (is_ideal_adic_pow hI n.succ_pos) f).hom ≫
        CommRingCat.ofHom (Ideal.quotEquivOfEq (Ideal.map_pow _ I (n + 1))).toRingHom := by
  rw [Spf.basicOpenSectionsIso_hom_comp_idealEquiv_assoc]
  exact Spf.basicOpenSectionsAdicCompletionIso_hom_comp_evalₐ hI f n

/-- Ideal-independence transport `structureSheafIso hI hJ` commutes with basic-open restriction
maps. -/
@[reassoc]
theorem structureSheafIso_basicOpen_compat [IsTopologicalRing A] {I : Ideal A}
    (hI : IsAdic I) (hJ : IsAdic J) {f g : A} (h : Spf.basicOpen g ≤ Spf.basicOpen f) :
    (Spf.structureSheaf hI).obj.map (homOfLE h).op ≫
        (Spf.structureSheafIso hI hJ).hom.hom.app (op (Spf.basicOpen g)) =
      (Spf.structureSheafIso hI hJ).hom.hom.app (op (Spf.basicOpen f)) ≫
        (Spf.structureSheaf hJ).obj.map (homOfLE h).op :=
  (Spf.structureSheafIso hI hJ).hom.hom.naturality (homOfLE h).op

/-- Ideal-independence transport `structureSheafIso hI hJ` intertwines the completed-localisation
identifications `basicOpenSectionsIso hI hIfg f` and `basicOpenSectionsIso hJ hJfg f`. -/
@[reassoc]
theorem structureSheafIso_basicOpenSectionsIso_compat [IsTopologicalRing A] [IsAdicRing A]
    {I : Ideal A} (hI : IsAdic I) (hIfg : I.FG) (hJ : IsAdic J) (hJfg : J.FG) (f : A) :
    (Spf.structureSheafIso hI hJ).hom.hom.app (op (Spf.basicOpen f)) ≫
        (Spf.basicOpenSectionsIso hJ hJfg f).hom =
      (Spf.basicOpenSectionsIso hI hIfg f).hom := by
  have := hI.isAdicComplete
  have := hJ.isAdicComplete
  rw [← cancel_epi (Spf.basicOpenSectionsIso hI hIfg f).inv, Iso.inv_hom_id]
  have hA : CommRingCat.ofHom (algebraMap A (AdicRing.CompletedAway A f)) ≫
      (Spf.basicOpenSectionsIso hI hIfg f).inv ≫
        (Spf.structureSheafIso hI hJ).hom.hom.app (op (Spf.basicOpen f)) ≫
        (Spf.basicOpenSectionsIso hJ hJfg f).hom =
      CommRingCat.ofHom (algebraMap A (AdicRing.CompletedAway A f)) := by
    conv_lhs => rw [← Spf.globalSectionsIso_inv_comp_basicOpenSectionsIso_hom hI hIfg f]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      (Spf.structureSheafIso hI hJ).hom.hom.naturality_assoc
        (homOfLE (le_top : Spf.basicOpen f ≤ ⊤)).op,
      Spf.globalSectionsIso_inv_comp_structureSheafIso_hom_assoc hI hJ]
    exact Spf.globalSectionsIso_inv_comp_basicOpenSectionsIso_hom hJ hJfg f
  replace hA := congrArg CommRingCat.Hom.hom hA
  rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hA
  ext1
  refine AdicRing.CompletedAway.ringHom_ext A f ?_ continuous_id (hA.trans rfl)
  refine IsAdic.continuous_of_map_le_radical (AdicRing.CompletedAway.isAdic A f)
    (AdicRing.CompletedAway.isAdic A f) ((IsAdicRing.ideal_spec A).1.map _) ?_
  rw [Ideal.map_map, hA]
  exact Ideal.le_radical

end BasicOpenAndSurjectivity

/-! ### Section 2: Inverse Limit of Quotient-Sheaf Global Sections and Basic-Open Sections -/

section InverseLimitGlobalSections

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {I : Ideal A}

/-- The inverse system `n ↦ Γ(Spf A, O_{I^{n+1}})` of global sections of the thickening quotient
sheaves in `CommRingCat`. -/
@[expose] noncomputable def quotientSheafGlobalSectionsDiagram (hI : IsAdic I) :
    ℕᵒᵖ ⥤ CommRingCat.{u} where
  obj n := (Spf.quotientSheaf (is_ideal_adic_pow hI n.unop.succ_pos)).obj.obj (op ⊤)
  map {m n} f := (Spf.quotientTransition (is_ideal_adic_pow hI m.unop.succ_pos)
    (is_ideal_adic_pow hI n.unop.succ_pos)
    (Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom f.unop)))).hom.app (op ⊤)
  map_id n := quotientTransition_hom_app_self (is_ideal_adic_pow hI n.unop.succ_pos) (op ⊤)
  map_comp {m n k} f g := (quotientTransition_hom_app_comp
    (is_ideal_adic_pow hI m.unop.succ_pos) (is_ideal_adic_pow hI n.unop.succ_pos)
    (is_ideal_adic_pow hI k.unop.succ_pos)
    (Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom f.unop)))
    (Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom g.unop))) (op ⊤)).symm

/-- The objects of `quotientSheafGlobalSectionsDiagram` are the global sections of the thickening
quotient sheaves `O_{I^{n+1}}`. -/
theorem quotientSheafGlobalSectionsDiagram_obj (hI : IsAdic I) (n : ℕᵒᵖ) :
    (quotientSheafGlobalSectionsDiagram hI).obj n =
      (Spf.quotientSheaf (is_ideal_adic_pow hI n.unop.succ_pos)).obj.obj (op ⊤) :=
  rfl

/-- The transition morphisms of `quotientSheafGlobalSectionsDiagram` are the global-section
components of `Spf.quotientTransition`. -/
@[simp]
theorem quotientSheafGlobalSectionsDiagram_map (hI : IsAdic I) {m n : ℕᵒᵖ} (f : m ⟶ n) :
    (quotientSheafGlobalSectionsDiagram hI).map f =
      (Spf.quotientTransition (is_ideal_adic_pow hI m.unop.succ_pos)
        (is_ideal_adic_pow hI n.unop.succ_pos)
        (Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom f.unop)))).hom.app (op ⊤) :=
  rfl

/-- The natural isomorphism identifying the inverse system of global sections of the thickening
quotient sheaves `O_{I^{n+1}}` with `Ideal.quotientPowSuccDiagram I`. -/
noncomputable def quotientSheafGlobalSectionsDiagramIso (hI : IsAdic I) :
    quotientSheafGlobalSectionsDiagram hI ≅ Ideal.quotientPowSuccDiagram I :=
  NatIso.ofComponents
    (fun n ↦ Spf.quotientSheafGlobalSectionsIso (is_ideal_adic_pow hI n.unop.succ_pos))
    fun _ ↦ Spf.quotientTransition_comp_quotientSheafGlobalSectionsIso_hom _ _ _

/-- The forward component of `quotientSheafGlobalSectionsDiagramIso` at `n` is
`Spf.quotientSheafGlobalSectionsIso`. -/
@[simp]
theorem quotientSheafGlobalSectionsDiagramIso_hom_app (hI : IsAdic I) (n : ℕᵒᵖ) :
    (quotientSheafGlobalSectionsDiagramIso hI).hom.app n =
      (Spf.quotientSheafGlobalSectionsIso (is_ideal_adic_pow hI n.unop.succ_pos)).hom := by
  unfold quotientSheafGlobalSectionsDiagramIso
  rfl

/-- The inverse component of `quotientSheafGlobalSectionsDiagramIso` at `n` is
`(Spf.quotientSheafGlobalSectionsIso _).inv`. -/
@[simp]
theorem quotientSheafGlobalSectionsDiagramIso_inv_app (hI : IsAdic I) (n : ℕᵒᵖ) :
    (quotientSheafGlobalSectionsDiagramIso hI).inv.app n =
      (Spf.quotientSheafGlobalSectionsIso (is_ideal_adic_pow hI n.unop.succ_pos)).inv := by
  unfold quotientSheafGlobalSectionsDiagramIso
  rfl

/-- The cone over `quotientSheafGlobalSectionsDiagram` with apex `Γ(Spf A, O_{Spf A})` and
projections given by `Spf.quotientProjection`. -/
@[expose] noncomputable def quotientSheafGlobalSectionsCone (hI : IsAdic I) :
    Cone (quotientSheafGlobalSectionsDiagram hI) where
  pt := (Spf.structureSheaf hI).obj.obj (op ⊤)
  π :=
    { app n := (Spf.quotientProjection hI n.unop).hom.app (op ⊤)
      naturality _ _ f := by
        have h := congrArg (fun φ ↦ φ.hom.app (op ⊤))
          (Spf.quotientProjection_comp_quotientTransition hI (leOfHom f.unop))
        exact (Category.id_comp _).trans h.symm }

/-- The apex of `quotientSheafGlobalSectionsCone` is the ring of global sections of
`Spf.structureSheaf hI`. -/
@[simp]
theorem quotientSheafGlobalSectionsCone_pt (hI : IsAdic I) :
    (quotientSheafGlobalSectionsCone hI).pt = (Spf.structureSheaf hI).obj.obj (op ⊤) :=
  rfl

/-- The `n`-th projection of `quotientSheafGlobalSectionsCone` is the global-section component of
`Spf.quotientProjection`. -/
@[simp]
theorem quotientSheafGlobalSectionsCone_π_app (hI : IsAdic I) (n : ℕᵒᵖ) :
    (quotientSheafGlobalSectionsCone hI).π.app n =
      (Spf.quotientProjection hI n.unop).hom.app (op ⊤) :=
  rfl

/-- The cone over `quotientSheafGlobalSectionsDiagram` with apex `CommRingCat.of A`, whose `n`-th
projection sends `a ∈ A` to the global section of `O_{I^{n+1}}` corresponding to
`a mod I^{n+1}`. -/
@[expose] noncomputable def quotientSheafGlobalSectionsAdicCone (hI : IsAdic I) :
    Cone (quotientSheafGlobalSectionsDiagram hI) where
  pt := CommRingCat.of A
  π :=
    { app n := CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n.unop.succ)) ≫
        (Spf.quotientSheafGlobalSectionsIso (is_ideal_adic_pow hI n.unop.succ_pos)).inv
      naturality _ _ _ :=
        (Category.id_comp _).trans <|
          ((Category.assoc _ _ _).trans <|
            (congrArg (CommRingCat.ofHom _ ≫ ·)
              (Spf.quotientSheafGlobalSectionsIso_inv_comp_quotientTransition _ _ _)).trans <|
            (Category.assoc _ _ _).symm.trans <|
              congrArg (· ≫ (Spf.quotientSheafGlobalSectionsIso _).inv) <|
                (CommRingCat.ofHom_comp _ _).symm.trans
                  (congrArg CommRingCat.ofHom (Ideal.Quotient.factor_comp_mk _))).symm }

/-- The apex of `quotientSheafGlobalSectionsAdicCone` is `CommRingCat.of A`. -/
@[simp]
theorem quotientSheafGlobalSectionsAdicCone_pt (hI : IsAdic I) :
    (quotientSheafGlobalSectionsAdicCone hI).pt = CommRingCat.of A :=
  rfl

/-- The `n`-th projection of `quotientSheafGlobalSectionsAdicCone` factors through
`Ideal.Quotient.mk` and `(Spf.quotientSheafGlobalSectionsIso _).inv`. -/
@[simp]
theorem quotientSheafGlobalSectionsAdicCone_π_app (hI : IsAdic I) (n : ℕᵒᵖ) :
    (quotientSheafGlobalSectionsAdicCone hI).π.app n =
      CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n.unop.succ)) ≫
        (Spf.quotientSheafGlobalSectionsIso (is_ideal_adic_pow hI n.unop.succ_pos)).inv :=
  rfl

/-- If `A` is `I`-adically complete, `CommRingCat.of A` with its projections to
`Γ(Spf A, O_{I^{n+1}})` is a limit cone over the inverse system of global sections of the
thickening quotient sheaves. -/
noncomputable def quotientSheafInverseLimitGlobalSections [IsAdicComplete I A] (hI : IsAdic I) :
    IsLimit (quotientSheafGlobalSectionsAdicCone hI) :=
  (IsLimit.postcomposeHomEquiv (quotientSheafGlobalSectionsDiagramIso hI) _).toFun <|
    (IsAdicComplete.isLimitQuotientPowSuccCone I).ofIsoLimit <|
      Cone.ext (Iso.refl (CommRingCat.of A)) fun _ ↦
        ((Category.id_comp _).trans <|
          (Category.assoc _ _ _).trans <|
          (congrArg (CommRingCat.ofHom _ ≫ ·) (Iso.inv_hom_id _)).trans
            (Category.comp_id _)).symm

/-- **Inverse limit of quotient-sheaf global sections**: if `A` is `I`-adically complete,
`CommRingCat.of A` with its projections to `Γ(Spf A, O_{I^{n+1}})` forms a limit cone over the
inverse system of global sections of the thickening quotient sheaves. -/
theorem quotientSheaf_inverseLimit_globalSections [IsAdicComplete I A] (hI : IsAdic I) :
    Nonempty (IsLimit (quotientSheafGlobalSectionsAdicCone hI)) :=
  ⟨quotientSheafInverseLimitGlobalSections hI⟩

/-- If `A` is `I`-adically complete, `Γ(Spf A, O_{Spf A})` with the projections
`Spf.quotientProjection` is a limit cone over `quotientSheafGlobalSectionsDiagram`. -/
noncomputable def quotientSheafStructureSheafIsLimitGlobalSections [IsAdicComplete I A]
    (hI : IsAdic I) :
    IsLimit (quotientSheafGlobalSectionsCone hI) :=
  (quotientSheafInverseLimitGlobalSections hI).ofIsoLimit <|
    Cone.ext (Spf.globalSectionsIso hI).symm fun n ↦ by
      dsimp
      exact (Spf.globalSectionsIso_inv_comp_quotientProjection hI n.unop).symm

/-- Two sections of `O_{Spf A}` over a basic open `D(f)` are equal if and only if their images
under every thickening projection `O_{Spf A} → O_{I^{n+1}}` agree on `D(f)`. -/
theorem quotientSheaf_basicOpen_eq_iff (hI : IsAdic I) (f : A)
    {s t : (Spf.structureSheaf hI).obj.obj (op (Spf.basicOpen f))} :
    s = t ↔ ∀ n : ℕ,
      (Spf.quotientProjection hI n).hom.app (op (Spf.basicOpen f)) s =
        (Spf.quotientProjection hI n).hom.app (op (Spf.basicOpen f)) t := by
  refine ⟨fun h n ↦ h ▸ rfl, fun h ↦ ?_⟩
  apply (ConcreteCategory.bijective_of_isIso
    (Spf.basicOpenSectionsAdicCompletionIso hI f).hom).injective
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  have heq : AdicCompletion.evalₐ (I.map (algebraMap A (Localization.Away f))) (n + 1)
        ((Spf.basicOpenSectionsAdicCompletionIso hI f).hom s) =
      AdicCompletion.evalₐ (I.map (algebraMap A (Localization.Away f))) (n + 1)
        ((Spf.basicOpenSectionsAdicCompletionIso hI f).hom t) := by
    have hs := DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom
        (Spf.basicOpenSectionsAdicCompletionIso_hom_comp_evalₐ hI f n)) s
    have ht := DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom
        (Spf.basicOpenSectionsAdicCompletionIso_hom_comp_evalₐ hI f n)) t
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      RingHom.coe_coe] at hs ht
    rw [hs, ht, h n]
  have hfac := congrArg (Ideal.Quotient.factor
    (Ideal.pow_le_pow_right (I := I.map (algebraMap A (Localization.Away f))) n.le_succ)) heq
  exact (AdicCompletion.factor_evalₐ n.le_succ _).symm.trans
    (hfac.trans (AdicCompletion.factor_evalₐ n.le_succ _))

/-- Two global sections of `O_{Spf A}` are equal if and only if their images under every
thickening projection `O_{Spf A} → O_{I^{n+1}}` agree on `⊤`. -/
theorem quotientSheaf_globalSections_eq_iff (hI : IsAdic I)
    {s t : (Spf.structureSheaf hI).obj.obj (op ⊤)} :
    s = t ↔ ∀ n : ℕ,
      (Spf.quotientProjection hI n).hom.app (op ⊤) s =
        (Spf.quotientProjection hI n).hom.app (op ⊤) t := by
  have h1 : (⊤ : Opens (Spf.carrier A)) = Spf.basicOpen 1 := Spf.basicOpen_one.symm
  generalize hU : (⊤ : Opens (Spf.carrier A)) = U at s t ⊢
  rw [h1] at hU
  subst hU
  exact quotientSheaf_basicOpen_eq_iff hI 1

end InverseLimitGlobalSections

/-! ### Section 3: Finite-Product Adic Topologies and Quotient-Transition Compatibility -/

section FiniteProductQuotientTransition

/-- Monotonicity of `Ideal.pi` with respect to coordinatewise ideal inclusions. -/
theorem quotientPi_ideal_mono {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    {I J : ∀ i, Ideal (A i)} (hIJ : ∀ i, I i ≤ J i) :
    Ideal.pi I ≤ Ideal.pi J :=
  fun _ hx j ↦ hIJ j (hx j)

/-- Coordinate evaluation ring homomorphism from `(∀ j, A j) ⧸ Ideal.pi I` to `A i ⧸ I i`. -/
def quotientPiEvalHom {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    (I : ∀ i, Ideal (A i)) (i : ι) :
    ((∀ j, A j) ⧸ Ideal.pi I) →+* A i ⧸ I i :=
  Ideal.Quotient.lift (Ideal.pi I)
    ((Ideal.Quotient.mk (I i)).comp (Pi.evalRingHom A i))
    (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hx i))

/-- On cosets, `quotientPiEvalHom I i` evaluates at coordinate `i` modulo `I i`. -/
@[simp]
theorem quotientPiEvalHom_mk {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    (I : ∀ i, Ideal (A i)) (i : ι) (x : ∀ j, A j) :
    quotientPiEvalHom I i (Ideal.Quotient.mk (Ideal.pi I) x) =
      Ideal.Quotient.mk (I i) (x i) := by
  unfold quotientPiEvalHom
  rfl

/-- Coordinate evaluation `quotientPiEvalHom I i` is surjective. -/
theorem quotientPiEvalHom_surjective {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    (I : ∀ i, Ideal (A i)) (i : ι) :
    Function.Surjective (quotientPiEvalHom I i) := by
  classical
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨Ideal.Quotient.mk (Ideal.pi I) (Pi.single i a), ?_⟩
  simp

/-- Coordinate evaluation on a product quotient commutes with ideal-inclusion reduction maps. -/
theorem quotientPiEvalHom_comp_factor {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    {I J : ∀ i, Ideal (A i)} (hIJ : ∀ i, I i ≤ J i) (i : ι) :
    (quotientPiEvalHom J i).comp (Ideal.Quotient.factor (quotientPi_ideal_mono hIJ)) =
      (Ideal.Quotient.factor (hIJ i)).comp (quotientPiEvalHom I i) := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
  rfl

/-- The canonical ring isomorphism `(∀ j, A j) ⧸ Ideal.pi I ≃+* ∀ i, A i ⧸ I i`. -/
noncomputable def quotientPiEquivPiQuotient {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    (I : ∀ i, Ideal (A i)) :
    ((∀ j, A j) ⧸ Ideal.pi I) ≃+* ∀ i, A i ⧸ I i :=
  RingEquiv.ofBijective (RingHom.pi (quotientPiEvalHom I))
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Ideal.Quotient.eq_zero_iff_mem]
      intro i
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hq i),
    by
      intro y
      choose x hx using fun i ↦ Ideal.Quotient.mk_surjective (y i)
      refine ⟨Ideal.Quotient.mk (Ideal.pi I) x, funext fun i ↦ hx i⟩⟩

/-- On cosets, `quotientPiEquivPiQuotient` applies `Ideal.Quotient.mk (I i)` coordinatewise. -/
@[simp]
theorem quotientPiEquivPiQuotient_mk {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    (I : ∀ i, Ideal (A i)) (x : ∀ j, A j) (i : ι) :
    quotientPiEquivPiQuotient I (Ideal.Quotient.mk (Ideal.pi I) x) i =
      Ideal.Quotient.mk (I i) (x i) := by
  unfold quotientPiEquivPiQuotient
  rfl

/-- Evaluating `quotientPiEquivPiQuotient` at coordinate `i` recovers `quotientPiEvalHom`. -/
theorem quotientPiEquivPiQuotient_apply_eval {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    (I : ∀ i, Ideal (A i)) (q : (∀ j, A j) ⧸ Ideal.pi I) (i : ι) :
    quotientPiEquivPiQuotient I q i = quotientPiEvalHom I i q := by
  unfold quotientPiEquivPiQuotient
  rfl

private theorem ideal_pi_mul_pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, CommRing (A i)]
    (I J : ∀ i, Ideal (A i)) :
    Ideal.pi I * Ideal.pi J = Ideal.pi fun i ↦ I i * J i := by
  refine le_antisymm (Ideal.mul_le.mpr fun x hx y hy i ↦
    Ideal.mul_mem_mul (hx i) (hy i)) fun x hx ↦ ?_
  classical
  have := Fintype.ofFinite ι
  rw [show x = ∑ i : ι, Pi.single i (x i) by ext j; simp [Finset.sum_apply]]
  refine Ideal.sum_mem _ fun i _ ↦ Submodule.mul_induction_on
    (C := fun z ↦ Pi.single i z ∈ Ideal.pi I * Ideal.pi J) (hx i) (fun a ha b hb ↦ ?_)
    (fun u v hu hv ↦ by rw [Pi.single_add]; exact add_mem hu hv)
  rw [show (Pi.single i (a * b) : ∀ j, A j) = Pi.single i a * Pi.single i b by
    ext j; by_cases hij : j = i <;> [subst hij; skip] <;> simp [*]]
  exact Ideal.mul_mem_mul (Ideal.single_mem_pi ha) (Ideal.single_mem_pi hb)

/-- Powers of a product ideal `Ideal.pi I` in a finite product are computed coordinatewise. -/
theorem isAdic_pi_pow_eq {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] (I : ∀ i, Ideal (A i)) (n : ℕ) :
    Ideal.pi I ^ n = Ideal.pi fun i ↦ I i ^ n := by
  induction n with
  | zero => ext x; simp [Ideal.mem_pi, Ideal.one_eq_top]
  | succ n ih => rw [pow_succ, ih, ideal_pi_mul_pi]; simp_rw [← pow_succ]

/-- On a finite product `∀ i, A i`, `Ideal.pi I` is an ideal of definition whenever each `I i` is
an ideal of definition on `A i`. -/
theorem isAdic_pi_of_forall {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    {I : ∀ i, Ideal (A i)} (hI : ∀ i, IsAdic (I i)) :
    IsAdic (Ideal.pi I) := by
  have : ∀ i, IsTopologicalRing (A i) := fun i ↦ hI i ▸ (I i).nonarchimedean.toIsTopologicalRing
  refine isAdic_iff.mpr ⟨fun n ↦ ?_, fun U hU ↦ ?_⟩
  · rw [isAdic_pi_pow_eq]
    have hset : ((Ideal.pi (fun i ↦ I i ^ n) : Ideal (∀ i, A i)) : Set (∀ i, A i)) =
        Set.univ.pi fun i ↦ ((I i ^ n : Ideal (A i)) : Set (A i)) := by
      ext x; simp [Ideal.mem_pi]
    rw [hset]
    exact isOpen_set_pi Set.finite_univ fun i _ ↦ (hI i).isOpen_pow n
  · rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨F, hF, V, hV, hFV⟩ := hU
    classical
    choose m hm using fun i : ι ↦
      ((hI i).hasBasis_nhds_zero.mem_iff.mp (hV i)).imp fun _ hn ↦ hn.2
    refine ⟨hF.toFinset.sup m, fun x hx ↦ hFV fun i hi ↦ ?_⟩
    rw [SetLike.mem_coe, isAdic_pi_pow_eq, Ideal.mem_pi] at hx
    exact hm i (Ideal.pow_le_pow_right (Finset.le_sup (hF.mem_toFinset.mpr hi)) (hx i))

/-- Compatibility of global-section quotient-sheaf transition morphisms on a finite product
`∀ i, A i` with coordinate projections to the factor quotient sheaves on `A i`. -/
theorem isAdic_pi_quotientTransition_compat {ι : Type u} [Finite ι] {A : ι → Type u}
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    {I J : ∀ i, Ideal (A i)} (hI : ∀ i, IsAdic (I i)) (hJ : ∀ i, IsAdic (J i))
    (hIJ : ∀ i, I i ≤ J i) (i : ι) :
    (Spf.quotientTransition (isAdic_pi_of_forall hI) (isAdic_pi_of_forall hJ)
        (quotientPi_ideal_mono hIJ)).hom.app (op ⊤) ≫
      (Spf.quotientSheafGlobalSectionsIso (isAdic_pi_of_forall hJ)).hom ≫
      CommRingCat.ofHom (quotientPiEvalHom J i) =
    (Spf.quotientSheafGlobalSectionsIso (isAdic_pi_of_forall hI)).hom ≫
      CommRingCat.ofHom (quotientPiEvalHom I i) ≫
      (Spf.quotientSheafGlobalSectionsIso (hI i)).inv ≫
      (Spf.quotientTransition (hI i) (hJ i) (hIJ i)).hom.app (op ⊤) ≫
      (Spf.quotientSheafGlobalSectionsIso (hJ i)).hom := by
  rw [Spf.quotientTransition_comp_quotientSheafGlobalSectionsIso_hom_assoc,
    Spf.quotientTransition_comp_quotientSheafGlobalSectionsIso_hom, Iso.inv_hom_id_assoc]
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, quotientPiEvalHom_comp_factor]

/-- Global sections of the quotient sheaf for `Ideal.pi I` on a finite product identify with the
product of the coordinate quotient rings `∀ i, A i ⧸ I i`. -/
noncomputable def isAdicPiQuotientSheafGlobalSectionsIso {ι : Type*} [Finite ι]
    {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    {I : ∀ i, Ideal (A i)} (hI : ∀ i, IsAdic (I i)) :
    (Spf.quotientSheaf (isAdic_pi_of_forall hI)).obj.obj (op ⊤) ≅
      CommRingCat.of (∀ i, A i ⧸ I i) :=
  Spf.quotientSheafGlobalSectionsIso (isAdic_pi_of_forall hI) ≪≫
    (quotientPiEquivPiQuotient I).toCommRingCatIso

/-- Under `isAdicPiQuotientSheafGlobalSectionsIso`, the global-section transition map for
`Ideal.pi I ≤ Ideal.pi J` acts coordinatewise by `Ideal.Quotient.factor (hIJ i)`. -/
theorem isAdic_pi_quotientSheaf_globalSectionsIso_transition {ι : Type*} [Finite ι]
    {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    {I J : ∀ i, Ideal (A i)} (hI : ∀ i, IsAdic (I i)) (hJ : ∀ i, IsAdic (J i))
    (hIJ : ∀ i, I i ≤ J i) :
    (Spf.quotientTransition (isAdic_pi_of_forall hI) (isAdic_pi_of_forall hJ)
        (quotientPi_ideal_mono hIJ)).hom.app (op ⊤) ≫
      (isAdicPiQuotientSheafGlobalSectionsIso hJ).hom =
    (isAdicPiQuotientSheafGlobalSectionsIso hI).hom ≫
      CommRingCat.ofHom
        (RingHom.pi fun i ↦ (Ideal.Quotient.factor (hIJ i)).comp
          (Pi.evalRingHom (fun j ↦ A j ⧸ I j) i)) := by
  dsimp only [isAdicPiQuotientSheafGlobalSectionsIso, Iso.trans_hom]
  rw [Spf.quotientTransition_comp_quotientSheafGlobalSectionsIso_hom_assoc, Category.assoc]
  congr 1
  ext x i
  rfl

/-- Compatibility of thickening-power global-section transitions `(Ideal.pi I)^{n+1} ≤
(Ideal.pi I)^{m+1}` on a finite product with the coordinate thickening transitions
`(I i)^{n+1} ≤ (I i)^{m+1}`. -/
theorem isAdic_pi_pow_quotientTransition_compat {ι : Type u} [Finite ι] {A : ι → Type u}
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, IsTopologicalRing (A i)]
    {I : ∀ i, Ideal (A i)} (hI : ∀ i, IsAdic (I i)) {m n : ℕ} (hmn : m ≤ n) (i : ι) :
    (Spf.quotientTransition
        (is_ideal_adic_pow (isAdic_pi_of_forall hI) n.succ_pos)
        (is_ideal_adic_pow (isAdic_pi_of_forall hI) m.succ_pos)
        (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))).hom.app (op ⊤) ≫
      (Spf.quotientSheafGlobalSectionsIso
        (is_ideal_adic_pow (isAdic_pi_of_forall hI) m.succ_pos)).hom ≫
      CommRingCat.ofHom (Ideal.quotEquivOfEq (isAdic_pi_pow_eq I (m + 1))).toRingHom ≫
      CommRingCat.ofHom (quotientPiEvalHom (fun j ↦ I j ^ (m + 1)) i) =
    (Spf.quotientSheafGlobalSectionsIso
        (is_ideal_adic_pow (isAdic_pi_of_forall hI) n.succ_pos)).hom ≫
      CommRingCat.ofHom (Ideal.quotEquivOfEq (isAdic_pi_pow_eq I (n + 1))).toRingHom ≫
      CommRingCat.ofHom (quotientPiEvalHom (fun j ↦ I j ^ (n + 1)) i) ≫
      (Spf.quotientSheafGlobalSectionsIso (is_ideal_adic_pow (hI i) n.succ_pos)).inv ≫
      (Spf.quotientTransition
        (is_ideal_adic_pow (hI i) n.succ_pos)
        (is_ideal_adic_pow (hI i) m.succ_pos)
        (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))).hom.app (op ⊤) ≫
      (Spf.quotientSheafGlobalSectionsIso (is_ideal_adic_pow (hI i) m.succ_pos)).hom := by
  rw [Spf.quotientTransition_comp_quotientSheafGlobalSectionsIso_hom_assoc,
    Spf.quotientTransition_comp_quotientSheafGlobalSectionsIso_hom, Iso.inv_hom_id_assoc]
  congr 1
  ext x
  rfl

end FiniteProductQuotientTransition

/-! ### Section 4: Functoriality of Completed Neighbourhood Colimits and Stalk Morphisms -/

section BasicNeighbourhoodFunctoriality

variable {A B C : Type u}
  [CommRing A] [TopologicalSpace A]
  [CommRing B] [TopologicalSpace B]
  [CommRing C] [TopologicalSpace C]

/-- Pullback of basic open neighbourhoods along a continuous ring homomorphism `φ : B →+* A`,
sending `f ∉ φ⁻¹(p)` to `φ(f) ∉ p`. -/
@[expose] def basicNeighbourhoodMap (φ : B →+* A) (hφ : Continuous φ) (p : Spf.carrier A) :
    Spf.BasicNeighbourhood (Spf.comap φ hφ p) ⥤ Spf.BasicNeighbourhood p where
  obj f := ⟨φ f.elem, by simpa [Spf.coe_comap_apply, PrimeSpectrum.comap] using f.notMem⟩
  map {f g} h := homOfLE <| by
    rw [Spf.BasicNeighbourhood.le_def, ← Spf.comap_basicOpen φ hφ g.elem,
      ← Spf.comap_basicOpen φ hφ f.elem]
    exact fun x hx ↦ h.le hx

/-- The underlying ring element of `(basicNeighbourhoodMap φ hφ p).obj f` is `φ f.elem`. -/
@[simp]
theorem basicNeighbourhoodMap_obj_elem (φ : B →+* A) (hφ : Continuous φ) (p : Spf.carrier A)
    (f : Spf.BasicNeighbourhood (Spf.comap φ hφ p)) :
    ((basicNeighbourhoodMap φ hφ p).obj f).elem = φ f.elem :=
  rfl

/-- Identity law for `basicNeighbourhoodMap` on basic open neighbourhoods. -/
theorem basicNeighbourhoodMap_id (p : Spf.carrier A)
    (f : Spf.BasicNeighbourhood (Spf.comap (RingHom.id A) continuous_id p)) :
    (basicNeighbourhoodMap (RingHom.id A) continuous_id p).obj f =
      ⟨f.elem, by simpa [Spf.comap_id] using f.notMem⟩ :=
  rfl

/-- Composition law for `basicNeighbourhoodMap` on basic open neighbourhoods. -/
theorem basicNeighbourhoodMap_comp (φ : B →+* A) (hφ : Continuous φ)
    (ψ : C →+* B) (hψ : Continuous ψ) (p : Spf.carrier A)
    (f : Spf.BasicNeighbourhood (Spf.comap (φ.comp ψ) (hφ.comp hψ) p)) :
    (basicNeighbourhoodMap (φ.comp ψ) (hφ.comp hψ) p).obj f =
      (basicNeighbourhoodMap φ hφ p).obj
        ((basicNeighbourhoodMap ψ hψ (Spf.comap φ hφ p)).obj
          ⟨f.elem, by simpa [Spf.comap_comp] using f.notMem⟩) :=
  rfl

end BasicNeighbourhoodFunctoriality

section CompletedNeighbourhoodFunctoriality

variable {A B C : Type u}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C]

/-- Functorial map `CompletedAway B b →+* CompletedAway A a` induced by a continuous ring
homomorphism `φ : B →+* A` satisfying `φ b = a`. -/
noncomputable def completedAwayMap (φ : B →+* A) (hφ : Continuous φ)
    {b : B} {a : A} (hba : φ b = a) :
    AdicRing.CompletedAway B b →+* AdicRing.CompletedAway A a :=
  AdicRing.CompletedAway.lift ((algebraMap A (AdicRing.CompletedAway A a)).comp φ)
    ((AdicRing.CompletedAway.continuous_algebraMap A a).comp hφ)
    (by simpa [hba] using AdicRing.CompletedAway.isUnit_algebraMap_self A a)

/-- `completedAwayMap φ hφ hba` extends `φ` on the canonical image of `B`. -/
@[simp]
theorem completedAwayMap_algebraMap (φ : B →+* A) (hφ : Continuous φ)
    {b : B} {a : A} (hba : φ b = a) (x : B) :
    completedAwayMap φ hφ hba (algebraMap B (AdicRing.CompletedAway B b) x) =
      algebraMap A (AdicRing.CompletedAway A a) (φ x) :=
  AdicRing.CompletedAway.lift_algebraMap _ _ _ x

/-- `completedAwayMap` is continuous for the completed-localisation adic topologies. -/
theorem continuous_completedAwayMap (φ : B →+* A) (hφ : Continuous φ)
    {b : B} {a : A} (hba : φ b = a) :
    Continuous (completedAwayMap φ hφ hba) :=
  AdicRing.CompletedAway.continuous_lift _ _ _

/-- `completedAwayMap` commutes with completed-localisation restriction maps. -/
theorem completedAwayMap_restrict_compat (φ : B →+* A) (hφ : Continuous φ)
    {b₁ b₂ : B} {a₁ a₂ : A} (h₁ : φ b₁ = a₁) (h₂ : φ b₂ = a₂)
    (hb : b₂ ∈ (Ideal.span {b₁} ⊔ IsAdicRing.ideal B).radical)
    (ha : a₂ ∈ (Ideal.span {a₁} ⊔ IsAdicRing.ideal A).radical) :
    (completedAwayMap φ hφ h₂).comp (AdicRing.CompletedAway.restrict hb).toRingHom =
      (AdicRing.CompletedAway.restrict ha).toRingHom.comp (completedAwayMap φ hφ h₁) := by
  refine AdicRing.CompletedAway.ringHom_ext B b₁
    ((continuous_completedAwayMap φ hφ h₂).comp (AdicRing.CompletedAway.continuous_restrict hb))
    ((AdicRing.CompletedAway.continuous_restrict ha).comp (continuous_completedAwayMap φ hφ h₁)) ?_
  ext x
  simp

/-- `completedAwayMap` for the identity ring homomorphism is the identity. -/
@[simp]
theorem completedAwayMap_id (a : A) :
    completedAwayMap (RingHom.id A) continuous_id (rfl : RingHom.id A a = a) = RingHom.id _ := by
  refine AdicRing.CompletedAway.ringHom_ext A a (continuous_completedAwayMap _ _ _)
    continuous_id ?_
  ext x
  simp

/-- `completedAwayMap` preserves composition of continuous ring homomorphisms. -/
theorem completedAwayMap_comp (φ : B →+* A) (hφ : Continuous φ)
    (ψ : C →+* B) (hψ : Continuous ψ) {c : C} {b : B} {a : A}
    (hcb : ψ c = b) (hba : φ b = a) :
    completedAwayMap (φ.comp ψ) (hφ.comp hψ) (show (φ.comp ψ) c = a by simp [hcb, hba]) =
      (completedAwayMap φ hφ hba).comp (completedAwayMap ψ hψ hcb) := by
  refine AdicRing.CompletedAway.ringHom_ext C c (continuous_completedAwayMap _ _ _)
    ((continuous_completedAwayMap φ hφ hba).comp (continuous_completedAwayMap ψ hψ hcb)) ?_
  ext x
  simp

/-- The natural transformation of completed neighbourhood diagrams induced by a continuous ring
homomorphism `φ : B →+* A` at `p : Spf.carrier A`. -/
noncomputable def completedNeighbourhoodDiagramMap (φ : B →+* A) (hφ : Continuous φ)
    (p : Spf.carrier A) :
    Spf.completedNeighbourhoodDiagram (Spf.comap φ hφ p) ⟶
      basicNeighbourhoodMap φ hφ p ⋙ Spf.completedNeighbourhoodDiagram p where
  app f := CommRingCat.ofHom (completedAwayMap φ hφ
    (rfl : φ f.elem = ((basicNeighbourhoodMap φ hφ p).obj f).elem))
  naturality _ _ _ := by
    ext x
    exact DFunLike.congr_fun
      (completedAwayMap_restrict_compat φ hφ rfl rfl _ _) x

/-- The component of `completedNeighbourhoodDiagramMap` at `f` is `completedAwayMap`. -/
@[simp]
theorem completedNeighbourhoodDiagramMap_app (φ : B →+* A) (hφ : Continuous φ)
    (p : Spf.carrier A) (f : Spf.BasicNeighbourhood (Spf.comap φ hφ p)) :
    (completedNeighbourhoodDiagramMap φ hφ p).app f =
      CommRingCat.ofHom (completedAwayMap φ hφ
        (rfl : φ f.elem = ((basicNeighbourhoodMap φ hφ p).obj f).elem)) := by
  unfold completedNeighbourhoodDiagramMap
  rfl

/-- The morphism of completed neighbourhood colimits induced by a continuous ring homomorphism
`φ : B →+* A` at `p : Spf.carrier A`. -/
noncomputable def completedNeighbourhoodColimitMap (φ : B →+* A) (hφ : Continuous φ)
    (p : Spf.carrier A) :
    colimit (Spf.completedNeighbourhoodDiagram (Spf.comap φ hφ p)) ⟶
      colimit (Spf.completedNeighbourhoodDiagram p) :=
  colimit.desc (Spf.completedNeighbourhoodDiagram (Spf.comap φ hφ p))
    { pt := colimit (Spf.completedNeighbourhoodDiagram p)
      ι := completedNeighbourhoodDiagramMap φ hφ p ≫
        Functor.whiskerLeft (basicNeighbourhoodMap φ hφ p)
          (colimit.cocone (Spf.completedNeighbourhoodDiagram p)).ι }

/-- Compatibility of `completedNeighbourhoodColimitMap` with the canonical colimit inclusions
`colimit.ι`. -/
@[reassoc (attr := simp)]
theorem completedNeighbourhoodColimitMap_ι (φ : B →+* A) (hφ : Continuous φ)
    (p : Spf.carrier A) (f : Spf.BasicNeighbourhood (Spf.comap φ hφ p)) :
    colimit.ι (Spf.completedNeighbourhoodDiagram (Spf.comap φ hφ p)) f ≫
        completedNeighbourhoodColimitMap φ hφ p =
      CommRingCat.ofHom (completedAwayMap φ hφ
          (rfl : φ f.elem = ((basicNeighbourhoodMap φ hφ p).obj f).elem)) ≫
        colimit.ι (Spf.completedNeighbourhoodDiagram p) ((basicNeighbourhoodMap φ hφ p).obj f) :=
  colimit.ι_desc _ f

/-- On elements coming from `B`, `completedNeighbourhoodColimitMap φ hφ p` applies `φ`. -/
@[simp]
theorem completedNeighbourhoodColimitMap_algebraMap (φ : B →+* A) (hφ : Continuous φ)
    (p : Spf.carrier A) (f : Spf.BasicNeighbourhood (Spf.comap φ hφ p)) (b : B) :
    completedNeighbourhoodColimitMap φ hφ p
        (colimit.ι (Spf.completedNeighbourhoodDiagram (Spf.comap φ hφ p)) f
          (algebraMap B (AdicRing.CompletedAway B f.elem) b)) =
      colimit.ι (Spf.completedNeighbourhoodDiagram p) ((basicNeighbourhoodMap φ hφ p).obj f)
        (algebraMap A (AdicRing.CompletedAway A (φ f.elem)) (φ b)) :=
  (ConcreteCategory.congr_hom (completedNeighbourhoodColimitMap_ι φ hφ p f)
      (algebraMap B (AdicRing.CompletedAway B f.elem) b)).trans
    (congrArg (colimit.ι (Spf.completedNeighbourhoodDiagram p)
      ((basicNeighbourhoodMap φ hφ p).obj f)) (completedAwayMap_algebraMap φ hφ rfl b))

/-- Transporting a colimit inclusion along an equality of points in `Spf.carrier A`. -/
private theorem eqToHom_colimit_ι {p q : Spf.carrier A} (hpq : p = q)
    (f : Spf.BasicNeighbourhood p) :
    colimit.ι (Spf.completedNeighbourhoodDiagram p) f ≫
        eqToHom (congrArg (fun x ↦ colimit (Spf.completedNeighbourhoodDiagram x)) hpq) =
      colimit.ι (Spf.completedNeighbourhoodDiagram q)
        ⟨f.elem, hpq ▸ f.notMem⟩ := by
  subst hpq
  simp

/-- Identity functoriality of `completedNeighbourhoodColimitMap`. -/
theorem completedNeighbourhoodColimitMap_id (p : Spf.carrier A) :
    completedNeighbourhoodColimitMap (RingHom.id A) continuous_id p =
      eqToHom (by rw [Spf.comap_id]; rfl) := by
  refine colimit.hom_ext fun f ↦ ?_
  rw [completedNeighbourhoodColimitMap_ι, completedAwayMap_id]
  have hp : Spf.comap (RingHom.id A) continuous_id p = p := by
    rw [Spf.comap_id]; rfl
  have h := (eqToHom_colimit_ι hp f).symm
  dsimp only [Spf.completedNeighbourhoodDiagram, basicNeighbourhoodMap] at h ⊢
  rw [CommRingCat.ofHom_id, Category.id_comp]
  exact h

/-- Composition functoriality of completed neighbourhood colimits: for continuous ring
homomorphisms `ψ : C →+* B` and `φ : B →+* A`, the colimit map induced by `φ.comp ψ` equals the
composite of the colimit maps induced by `ψ` and `φ`. -/
theorem completedNeighbourhood_colimit_functorial
    (φ : B →+* A) (hφ : Continuous φ) (ψ : C →+* B) (hψ : Continuous ψ)
    (p : Spf.carrier A) :
    completedNeighbourhoodColimitMap (φ.comp ψ) (hφ.comp hψ) p =
      eqToHom (by rw [Spf.comap_comp]; rfl) ≫
        completedNeighbourhoodColimitMap ψ hψ (Spf.comap φ hφ p) ≫
        completedNeighbourhoodColimitMap φ hφ p := by
  refine colimit.hom_ext fun f ↦ ?_
  have hp : Spf.comap (φ.comp ψ) (hφ.comp hψ) p = Spf.comap ψ hψ (Spf.comap φ hφ p) := by
    rw [Spf.comap_comp]; rfl
  have h1 := completedNeighbourhoodColimitMap_ι (φ.comp ψ) (hφ.comp hψ) p f
  have h2 := eqToHom_colimit_ι hp f
  have h3 := completedNeighbourhoodColimitMap_ι ψ hψ (Spf.comap φ hφ p) ⟨f.elem, hp ▸ f.notMem⟩
  have h4 := completedNeighbourhoodColimitMap_ι φ hφ p
    ((basicNeighbourhoodMap ψ hψ (Spf.comap φ hφ p)).obj ⟨f.elem, hp ▸ f.notMem⟩)
  have h5 : CommRingCat.ofHom (completedAwayMap (φ.comp ψ) (hφ.comp hψ)
      (rfl : (φ.comp ψ) f.elem = _)) =
      CommRingCat.ofHom (completedAwayMap ψ hψ (rfl : ψ f.elem = _)) ≫
      CommRingCat.ofHom (completedAwayMap φ hφ (rfl : φ (ψ f.elem) = _)) := by
    rw [← CommRingCat.ofHom_comp, completedAwayMap_comp φ hφ ψ hψ rfl rfl]
  refine h1.trans ?_
  refine (congrArg (· ≫ colimit.ι (Spf.completedNeighbourhoodDiagram p)
      ((basicNeighbourhoodMap (φ.comp ψ) (hφ.comp hψ) p).obj f)) h5).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (CommRingCat.ofHom (completedAwayMap ψ hψ rfl) ≫ ·) h4.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ completedNeighbourhoodColimitMap φ hφ p)
    (h3.symm.trans (congrArg (· ≫ completedNeighbourhoodColimitMap ψ hψ (Spf.comap φ hφ p))
      h2.symm))).trans ?_
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

/-- The stalk morphism `(Spf B).presheaf.stalk (comap φ p) ⟶ (Spf A).presheaf.stalk p` obtained
by transporting `completedNeighbourhoodColimitMap` along `Spf.completedNeighbourhoodColimitIso`. -/
noncomputable def completedNeighbourhoodStalkMap (φ : B →+* A) (hφ : Continuous φ)
    (p : Spf.carrier A) :
    (Spf B).presheaf.stalk (Spf.comap φ hφ p) ⟶ (Spf A).presheaf.stalk p :=
  (Spf.completedNeighbourhoodColimitIso (Spf.comap φ hφ p)
      (IsAdicRing.ideal_spec B).2.1 (IsAdicRing.ideal_spec B).1).inv ≫
    completedNeighbourhoodColimitMap φ hφ p ≫
    (Spf.completedNeighbourhoodColimitIso p
      (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1).hom

/-- Compatibility of `completedNeighbourhoodStalkMap` with presheaf germs on basic open
neighbourhoods. -/
theorem completedNeighbourhoodStalkMap_germ_compat (φ : B →+* A) (hφ : Continuous φ)
    (p : Spf.carrier A) (f : Spf.BasicNeighbourhood (Spf.comap φ hφ p)) :
    (Spf.basicOpenSectionsIso (IsAdicRing.ideal_spec B).2.1
        (IsAdicRing.ideal_spec B).1 f.elem).inv ≫
      (Spf B).presheaf.germ (Spf.basicOpen f.elem) (Spf.comap φ hφ p)
        (Spf.mem_basicOpen.mpr f.notMem) ≫
      completedNeighbourhoodStalkMap φ hφ p =
    CommRingCat.ofHom (completedAwayMap φ hφ
        (rfl : φ f.elem = ((basicNeighbourhoodMap φ hφ p).obj f).elem)) ≫
      (Spf.basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1
        (IsAdicRing.ideal_spec A).1 (φ f.elem)).inv ≫
      (Spf A).presheaf.germ (Spf.basicOpen (φ f.elem)) p
        (Spf.mem_basicOpen.mpr ((basicNeighbourhoodMap φ hφ p).obj f).notMem) := by
  have hB := Spf.completedNeighbourhoodColimitIso_germ (Spf.comap φ hφ p)
    (IsAdicRing.ideal_spec B).2.1 (IsAdicRing.ideal_spec B).1 f
  have hA := Spf.completedNeighbourhoodColimitIso_germ p
    (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 ((basicNeighbourhoodMap φ hφ p).obj f)
  have hι := completedNeighbourhoodColimitMap_ι φ hφ p f
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ completedNeighbourhoodStalkMap φ hφ p) hB.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (colimit.ι _ f ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (Spf.completedNeighbourhoodColimitIso p _ _).hom) hι).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (CommRingCat.ofHom (completedAwayMap φ hφ rfl) ≫ ·) hA

/-- Transporting a conjugated colimit morphism along an equality of points in `Spf.carrier`. -/
private theorem stalkMap_eq_of_colimitMap_eq
    {p₁ q₁ : Spf.carrier B} {p₂ : Spf.carrier A} (hq : p₁ = q₁)
    (f : colimit (Spf.completedNeighbourhoodDiagram p₁) ⟶
      colimit (Spf.completedNeighbourhoodDiagram p₂))
    (g : colimit (Spf.completedNeighbourhoodDiagram q₁) ⟶
      colimit (Spf.completedNeighbourhoodDiagram p₂))
    (hfg : f = eqToHom (congrArg (fun x ↦ colimit (Spf.completedNeighbourhoodDiagram x)) hq) ≫ g) :
    ((Spf.completedNeighbourhoodColimitIso p₁
        (IsAdicRing.ideal_spec B).2.1 (IsAdicRing.ideal_spec B).1).inv ≫
      f ≫
      (Spf.completedNeighbourhoodColimitIso p₂
        (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1).hom :
      (Spf B).presheaf.stalk p₁ ⟶ (Spf A).presheaf.stalk p₂) =
    eqToHom (congrArg (fun x ↦ (Spf B).presheaf.stalk x) hq) ≫
      ((Spf.completedNeighbourhoodColimitIso q₁
          (IsAdicRing.ideal_spec B).2.1 (IsAdicRing.ideal_spec B).1).inv ≫
        g ≫
        (Spf.completedNeighbourhoodColimitIso p₂
          (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1).hom) := by
  subst hq
  rw [hfg]
  simp only [eqToHom_refl, Category.id_comp]
  rfl

/-- Identity functoriality for `completedNeighbourhoodStalkMap`. -/
theorem completedNeighbourhoodStalkMap_id (p : Spf.carrier A) :
    completedNeighbourhoodStalkMap (RingHom.id A) continuous_id p =
      eqToHom (by rw [Spf.comap_id]; rfl) := by
  have hp : Spf.comap (RingHom.id A) continuous_id p = p := by
    rw [Spf.comap_id]; rfl
  have h := stalkMap_eq_of_colimitMap_eq (A := A) (B := A) (p₂ := p) hp
    (completedNeighbourhoodColimitMap (RingHom.id A) continuous_id p)
    (𝟙 _) (by rw [completedNeighbourhoodColimitMap_id, Category.comp_id])
  have hid :
      (Spf.completedNeighbourhoodColimitIso p
          (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1).inv ≫
        𝟙 _ ≫
        (Spf.completedNeighbourhoodColimitIso p
          (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1).hom =
      𝟙 ((Spf A).presheaf.stalk p) := by
    rw [Category.id_comp, Iso.inv_hom_id]
    rfl
  exact h.trans ((congrArg (eqToHom _ ≫ ·) hid).trans (Category.comp_id _))

/-- Composition functoriality for `completedNeighbourhoodStalkMap`. -/
theorem completedNeighbourhoodStalkMap_comp (φ : B →+* A) (hφ : Continuous φ)
    (ψ : C →+* B) (hψ : Continuous ψ) (p : Spf.carrier A) :
    completedNeighbourhoodStalkMap (φ.comp ψ) (hφ.comp hψ) p =
      eqToHom (by rw [Spf.comap_comp]; rfl) ≫
        completedNeighbourhoodStalkMap ψ hψ (Spf.comap φ hφ p) ≫
        completedNeighbourhoodStalkMap φ hφ p := by
  have hp : Spf.comap (φ.comp ψ) (hφ.comp hψ) p = Spf.comap ψ hψ (Spf.comap φ hφ p) := by
    rw [Spf.comap_comp]; rfl
  have h := stalkMap_eq_of_colimitMap_eq (A := A) (B := C) (p₂ := p) hp
    (completedNeighbourhoodColimitMap (φ.comp ψ) (hφ.comp hψ) p)
    (completedNeighbourhoodColimitMap ψ hψ (Spf.comap φ hφ p) ≫
      completedNeighbourhoodColimitMap φ hφ p)
    (completedNeighbourhood_colimit_functorial φ hφ ψ hψ p)
  have hmid :
      (Spf.completedNeighbourhoodColimitIso (Spf.comap ψ hψ (Spf.comap φ hφ p))
          (IsAdicRing.ideal_spec C).2.1 (IsAdicRing.ideal_spec C).1).inv ≫
        (completedNeighbourhoodColimitMap ψ hψ (Spf.comap φ hφ p) ≫
          completedNeighbourhoodColimitMap φ hφ p) ≫
        (Spf.completedNeighbourhoodColimitIso p
          (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1).hom =
      completedNeighbourhoodStalkMap ψ hψ (Spf.comap φ hφ p) ≫
        completedNeighbourhoodStalkMap φ hφ p := by
    unfold completedNeighbourhoodStalkMap
    symm
    refine (Category.assoc _ _ _).trans ?_
    refine congrArg _ ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg _ (Iso.hom_inv_id_assoc _ _)).trans ?_
    exact (Category.assoc _ _ _).symm
  exact h.trans (congrArg _ hmid)

end CompletedNeighbourhoodFunctoriality

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

private theorem ideal_fg_pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, CommRing (A i)]
    {I : ∀ i, Ideal (A i)} (h : ∀ i, (I i).FG) : (Ideal.pi I).FG := by
  classical
  have := Fintype.ofFinite ι
  choose G hG using h
  let S : Finset (∀ i, A i) := Finset.univ.biUnion fun i ↦ (G i).image (Pi.single i)
  refine ⟨S, le_antisymm (Ideal.span_le.mpr fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxi
    exact Ideal.single_mem_pi ((hG i) ▸ Ideal.subset_span hr)
  · rw [show x = ∑ i : ι, Pi.single i (x i) by ext j; simp [Finset.sum_apply]]
    refine Ideal.sum_mem _ fun i _ ↦ Submodule.span_induction
      (p := fun z _ ↦ Pi.single i z ∈ Ideal.span (S : Set (∀ j, A j)))
      (fun a ha ↦ Ideal.subset_span <| Finset.mem_coe.mpr <|
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ ha⟩)
      (by rw [Pi.single_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [Pi.single_add]; exact add_mem hu hv)
      (fun c u _ hu ↦ by
        rw [show (Pi.single i (c • u) : ∀ j, A j) = Pi.single i c * Pi.single i u by
          ext j; by_cases hij : j = i <;> [subst hij; skip] <;> simp [*]]
        exact Ideal.mul_mem_left _ _ hu) ((hG i).symm ▸ hx i)

private theorem isAdicComplete_pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, CommRing (A i)]
    {I : ∀ i, Ideal (A i)} (h : ∀ i, IsAdicComplete (I i) (A i)) :
    IsAdicComplete (Ideal.pi I) (∀ i, A i) := by
  rw [isAdicComplete_iff]
  refine ⟨?_, ?_⟩
  · simp only [isHausdorff_iff, SModEq.zero, smul_eq_mul, Ideal.mul_top, isAdic_pi_pow_eq]
    intro x hx
    exact funext fun i ↦ (isHausdorff_iff.mp (h i).toIsHausdorff) (x i) fun n ↦ by
      simpa [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx n i
  · simp only [isPrecomplete_iff, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, isAdic_pi_pow_eq]
    intro f hf
    choose L hL using fun i ↦
      (isPrecomplete_iff.mp (h i).toIsPrecomplete) (fun n ↦ f n i) fun hmn ↦ by
        simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hf hmn i
    exact ⟨L, fun n i ↦ by simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hL i n⟩

/-- Concrete non-vacuity witness on `ℤ_[2]`, verifying `quotientSheaf_inverseLimit_globalSections`
and Mittag-Leffler surjectivity across thickening transitions `m ≤ n` on `basicOpen 1` and `⊤`. -/
theorem witness_sheaf_colimit_padicInt_inverseLimit :
    ∃ (A : Type) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
      (_ : Nontrivial A) (I : Ideal A) (hI : IsAdic I) (_ : IsAdicComplete I A),
      I ≠ ⊥ ∧ I ≠ ⊤ ∧
      Nonempty (IsLimit (quotientSheafGlobalSectionsAdicCone hI)) ∧
      (∀ {m n : ℕ} (hmn : m ≤ n),
        Function.Surjective ((Spf.quotientTransition
          (is_ideal_adic_pow hI n.succ_pos) (is_ideal_adic_pow hI m.succ_pos)
          (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))).hom.app (op (Spf.basicOpen (1 : A)))) ∧
        Function.Surjective ((Spf.quotientTransition
          (is_ideal_adic_pow hI n.succ_pos) (is_ideal_adic_pow hI m.succ_pos)
          (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))).hom.app (op ⊤))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, inferInstance,
    IsLocalRing.maximalIdeal ℤ_[2], TauCeti.Huber.PadicInt.isAdic_maximalIdeal,
    inferInstance, ?_, (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).ne_top,
    quotientSheaf_inverseLimit_globalSections TauCeti.Huber.PadicInt.isAdic_maximalIdeal,
    fun hmn ↦ ⟨quotientTransition_thickening_basicOpen_surjective
        TauCeti.Huber.PadicInt.isAdic_maximalIdeal hmn 1,
      quotientTransition_thickening_top_surjective
        TauCeti.Huber.PadicInt.isAdic_maximalIdeal hmn⟩⟩
  intro hbot
  have h2 : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span rfl
  rw [hbot, Ideal.mem_bot] at h2
  exact (show (2 : ℤ_[2]) ≠ 0 by norm_num) h2

/-- Concrete non-vacuity witness on `Fin 2 → ℤ_[2]`, verifying `isAdic_pi_quotientTransition_compat`
and `completedNeighbourhood_colimit_functorial` along the coordinate projection
`Pi.evalRingHom (fun _ : Fin 2 ↦ ℤ_[2]) 0` composed with `RingHom.id`. -/
theorem witness_sheaf_colimit_pi_padicInt :
    ∃ (ι : Type) (_ : Finite ι) (i₀ : ι) (A : ι → Type)
      (_ : ∀ i, CommRing (A i)) (_ : ∀ i, TopologicalSpace (A i))
      (_ : ∀ i, IsTopologicalRing (A i)) (_ : ∀ i, IsAdicRing (A i))
      (_ : IsAdicRing (∀ i, A i)) (_ : ∀ i, Nontrivial (A i))
      (I J : ∀ i, Ideal (A i)) (hI : ∀ i, IsAdic (I i)) (hJ : ∀ i, IsAdic (J i))
      (hIJ : ∀ i, I i ≤ J i) (p : Spf.carrier (A i₀)),
      ((Spf.quotientTransition (isAdic_pi_of_forall hI) (isAdic_pi_of_forall hJ)
          (quotientPi_ideal_mono hIJ)).hom.app (op ⊤) ≫
        (Spf.quotientSheafGlobalSectionsIso (isAdic_pi_of_forall hJ)).hom ≫
        CommRingCat.ofHom (quotientPiEvalHom J i₀) =
        (Spf.quotientSheafGlobalSectionsIso (isAdic_pi_of_forall hI)).hom ≫
        CommRingCat.ofHom (quotientPiEvalHom I i₀) ≫
        (Spf.quotientSheafGlobalSectionsIso (hI i₀)).inv ≫
        (Spf.quotientTransition (hI i₀) (hJ i₀) (hIJ i₀)).hom.app (op ⊤) ≫
        (Spf.quotientSheafGlobalSectionsIso (hJ i₀)).hom) ∧
      (completedNeighbourhoodColimitMap
          ((Pi.evalRingHom A i₀).comp (RingHom.id (∀ i, A i)))
          ((continuous_apply i₀).comp continuous_id) p =
        eqToHom (by rw [Spf.comap_comp]; rfl) ≫
          completedNeighbourhoodColimitMap (RingHom.id (∀ i, A i)) continuous_id
            (Spf.comap (Pi.evalRingHom A i₀) (continuous_apply i₀) p) ≫
          completedNeighbourhoodColimitMap (Pi.evalRingHom A i₀) (continuous_apply i₀) p) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmax : IsAdic (IsLocalRing.maximalIdeal ℤ_[2]) :=
    TauCeti.Huber.PadicInt.isAdic_maximalIdeal
  have hfgMax : (IsLocalRing.maximalIdeal ℤ_[2]).FG := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Submodule.fg_span_singleton _
  let hPadic : IsAdicRing ℤ_[2] := ⟨IsLocalRing.maximalIdeal ℤ_[2], hfgMax, hmax, inferInstance⟩
  let hPiPadic : IsAdicRing (Fin 2 → ℤ_[2]) :=
    ⟨Ideal.pi fun _ : Fin 2 ↦ IsLocalRing.maximalIdeal ℤ_[2],
      ideal_fg_pi fun _ ↦ hfgMax,
      isAdic_pi_of_forall fun _ ↦ hmax,
      isAdicComplete_pi fun _ ↦ inferInstance⟩
  have hpow : IsAdic (IsLocalRing.maximalIdeal ℤ_[2] ^ 2) :=
    is_ideal_adic_pow hmax (by decide)
  obtain ⟨p, hp⟩ := Spf.carrier_nonempty hmax
  refine ⟨Fin 2, inferInstance, 0, fun _ ↦ ℤ_[2],
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ hPadic, hPiPadic, fun _ ↦ inferInstance,
    fun _ ↦ IsLocalRing.maximalIdeal ℤ_[2] ^ 2,
    fun _ ↦ IsLocalRing.maximalIdeal ℤ_[2],
    fun _ ↦ hpow, fun _ ↦ hmax, fun _ ↦ Ideal.pow_le_self (by decide), ⟨p, hp⟩,
    isAdic_pi_quotientTransition_compat (fun _ ↦ hpow) (fun _ ↦ hmax)
      (fun _ ↦ Ideal.pow_le_self (by decide)) 0,
    completedNeighbourhood_colimit_functorial
      (Pi.evalRingHom (fun _ : Fin 2 ↦ ℤ_[2]) 0) (continuous_apply 0)
      (RingHom.id (Fin 2 → ℤ_[2])) continuous_id ⟨p, hp⟩⟩

end ConcreteWitnesses

end AlgebraicGeometry.SpfAdicNakayamaInterop
