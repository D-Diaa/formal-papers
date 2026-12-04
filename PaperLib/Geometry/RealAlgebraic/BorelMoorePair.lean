/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.RegularNeighborhood
public import PaperLib.Geometry.RealAlgebraic.BorelMooreEuler

import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Subcomplex
import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.AlgebraicTopology.Singular.Twisted.ConstantNaturality
import TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Tower

/-!
# Compact-Pair Borel–Moore Comparison and Closed–Open Additivity

This module establishes the compact-pair complement Borel–Moore homology comparison theorem via
fiber-preserving neighborhood deformation retracts (`FiberPreservingNDR`) and derives finiteness,
high-degree vanishing, coefficient-ring independence, and closed–open additivity of
`RealAlgebraic.borelMooreEulerChar` on locally closed semialgebraic sets via stereographic
compactification:

1. **Compact-pair complement comparison**: isomorphism between constant-coefficient Borel–Moore
   homology of `Yᶜ` (when `Y ⊆ X` is closed and admits a `FiberPreservingNDR` in compact `X`)
   and relative singular homology of `(X, Y)`, plus specialization to complements of subcomplexes
   of finite simplicial realizations.
2. **Stereographic compactification and closed–open additivity**: compactification of locally
   closed semialgebraic `A ⊆ Fin n → ℝ` inside `unitSphereLocus n`, degreewise finiteness and
   high-degree vanishing of Borel–Moore homology, division-ring independence, closed–open
   additivity `borelMooreEulerChar k A = borelMooreEulerChar k Z +
   borelMooreEulerChar k ↥(A \ Z)`, and concrete witnesses on `Fin 0 → ℝ` and `Fin 1 → ℝ`.

## Main declarations

- `RealAlgebraic.constBorelMooreHomology_compl_iso_singularHomology_pair`,
  `RealAlgebraic.fiberPreservingNDRSubcomplex`,
  `RealAlgebraic.finite_constBorelMooreHomology_realization_compl`,
  `RealAlgebraic.eventually_isZero_constBorelMooreHomology_realization_compl`,
  `RealAlgebraic.borelMooreEulerChar_realization_compl`,
  `RealAlgebraic.borelMooreEulerChar_realization_compl_eq_sub`.
- `RealAlgebraic.stereographicCompactification_spec`,
  `RealAlgebraic.borelMooreEulerChar_sdiff_of_isCompact_isClosed_isSemialgebraic`,
  `RealAlgebraic.finite_constBorelMooreHomology_of_isLocallyClosed_isSemialgebraic`,
  `RealAlgebraic.eventually_isZero_constBorelMooreHomology_of_isLocallyClosed_isSemialgebraic`,
  `RealAlgebraic.borelMooreEulerChar_eq_of_divisionRing`,
  `RealAlgebraic.borelMooreEulerChar_eq_add_sdiff`,
  `RealAlgebraic.borelMooreEulerChar_fin_zero_univ`,
  `RealAlgebraic.borelMooreEulerChar_fin_one_univ`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TauCeti TauCeti.SetLike Topology
open AbstractSimplicialComplex
  (preimage_barycentricSubdivisionRealizationHomeomorph_setOf_support_mem)

universe u v w

namespace RealAlgebraic

/-! ## 1. Compact-Pair Complement Borel–Moore Homology Comparison -/

section CompactPairComparison

private def ndrCompactExhaustion {X : Type w} [TopologicalSpace X] [CompactSpace X]
    {Y : Set X} (d : AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR X Y) :
    CompactExhaustion ↥Yᶜ where
  toFun m := {u : ↥Yᶜ | 1 / ((m : ℝ) + 2) ≤ (d.s u.1 : ℝ)}
  isCompact' m := by
    have hval : (Subtype.val '' {u : ↥Yᶜ | 1 / ((m : ℝ) + 2) ≤ (d.s u.1 : ℝ)}) =
        (d.sublevel (1 / ((m : ℝ) + 2)))ᶜ := by
      ext x; simp only [mem_image, mem_compl_iff,
        AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR.mem_sublevel, not_lt]
      refine ⟨fun ⟨⟨u, _⟩, hle, hux⟩ ↦ hux ▸ hle, fun hle ↦ ⟨⟨x, fun hxY ↦ ?_⟩, hle, rfl⟩⟩
      have h0 : (d.s x : ℝ) = 0 := by rw [(d.s_eq_zero_iff x).mpr hxY]; rfl
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, hval]
    exact (d.isOpen_sublevel (1 / ((m : ℝ) + 2))).isClosed_compl.isCompact
  subset_interior_succ' m := by
    let W : Set ↥Yᶜ := {u : ↥Yᶜ | 1 / (((m + 1 : ℕ) : ℝ) + 2) < (d.s u.1 : ℝ)}
    have hW_open : IsOpen W := isOpen_lt continuous_const
      (continuous_subtype_val.comp (d.s.continuous.comp continuous_subtype_val))
    have hKW : {u : ↥Yᶜ | 1 / ((m : ℝ) + 2) ≤ (d.s u.1 : ℝ)} ⊆ W := fun u hu ↦ by
      have hlt : 1 / (((m + 1 : ℕ) : ℝ) + 2) < 1 / ((m : ℝ) + 2) :=
        one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
      exact lt_of_lt_of_le hlt hu
    exact hKW.trans (interior_maximal (fun _ (hu : _ < _) ↦ hu.le) hW_open)
  iUnion_eq' := eq_univ_of_forall fun u ↦ by
    have hs0 : d.s u.1 ≠ 0 := fun h0 ↦ u.2 ((d.s_eq_zero_iff u.1).mp h0)
    have hs_pos : 0 < (d.s u.1 : ℝ) :=
      lt_of_le_of_ne (d.s u.1).2.1 (fun h ↦ hs0 (Subtype.ext h.symm))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hs_pos
    exact mem_iUnion.mpr ⟨m,
      (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hm.le⟩

private def mySublevelHomotopyEquiv {X : Type w} [TopologicalSpace X] {Y : Set X}
    (d : AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR X Y)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ContinuousMap.HomotopyEquiv Y (d.sublevel c) where
  toFun := ⟨fun h ↦ ⟨h.1, d.subset_sublevel hc0 h.2⟩, continuous_subtype_val.subtype_mk _⟩
  invFun := ⟨fun x ↦ d.r ⟨x.1, d.sublevel_subset_lt_one hc1 x.2⟩,
    d.r.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  left_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id Y)
    ext h
    exact d.r_of_mem h.1 (d.sublevel_subset_lt_one hc1 (d.subset_sublevel hc0 h.2)) h.2
  right_inv := by
    refine ⟨ContinuousMap.Homotopy.symm ?_⟩
    exact
      { toFun := fun p ↦
          ⟨(d.R (p.1, ⟨p.2.1, d.sublevel_subset_lt_one hc1 p.2.2⟩) : X),
            (d.mem_sublevel c _).2
              (lt_of_le_of_lt (Subtype.coe_le_coe.mpr (d.s_R_le p.1 _))
                ((d.mem_sublevel c _).1 p.2.2))⟩
        continuous_toFun :=
          (continuous_subtype_val.comp <| d.R.continuous.comp <|
            continuous_fst.prodMk <|
              (continuous_subtype_val.comp continuous_snd).subtype_mk _).subtype_mk _
        map_zero_left := fun x ↦ Subtype.ext <| by
          change (d.R (0, ⟨x.1, _⟩) : X) = x.1; rw [d.R_zero]
        map_one_left := fun x ↦ Subtype.ext <| by
          change (d.R (1, ⟨x.1, _⟩) : X) = (d.r ⟨x.1, _⟩ : X); exact d.R_one _ }

private lemma isIso_singularHomologyMap_sublevel_incl {R : Type u} [Ring R]
    (M : ModuleCat.{w} R) {X : Type w} [TopologicalSpace X] {Y : Set X}
    (d : AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR X Y)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (i : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (B := Y) (B' := d.sublevel c)
        fun _ hx ↦ d.subset_sublevel hc0 hx) M i) := by
  let f := TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (B := Y) (B' := d.sublevel c)
    (fun _ hx ↦ d.subset_sublevel hc0 hx)
  let e := mySublevelHomotopyEquiv d hc0 hc1
  have hfst_iso : ∀ k, IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) M k) := by
    intro k
    rw [← TauCeti.singularHomologyFunctor_obj_map]
    have hfst : TopPair.Hom.fst f = 𝟙 (TopCat.of X) := TopPair.ofSubsetMap_fst _ _
    have _ : IsIso (TopPair.Hom.fst f) :=
      ⟨⟨𝟙 _, by ext x; exact congrArg (fun g : TopCat.of X ⟶ TopCat.of X ↦ g x) hfst,
        by ext x; exact congrArg (fun g : TopCat.of X ⟶ TopCat.of X ↦ g x) hfst⟩⟩
    exact Functor.map_isIso _ _
  have hsnd_iso : ∀ k, IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) M k) := by
    intro k
    have heq : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) k).obj M).map
          (TopPair.Hom.snd f) =
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) k).obj M).map
          (TopCat.ofHom e.toFun) := by
      congr 1; ext x; exact Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ x)
    rw [← TauCeti.singularHomologyFunctor_obj_map, heq,
      ← ContinuousMap.HomotopyEquiv.singularHomologyIso_hom e M k]
    exact ⟨⟨(e.singularHomologyIso M k).inv, Iso.hom_inv_id _, Iso.inv_hom_id _⟩⟩
  exact TopPair.isIso_singularHomologyMap_of_isIso M f i
    (hfst_iso i) (hsnd_iso i) (fun m _ ↦ hfst_iso m) (fun m _ ↦ hsnd_iso m)

private lemma singularHomologyMap_ofSubsetMap_isIso_congr {X : TopCat.{w}} {R : Type u} [Ring R]
    (M : ModuleCat.{w} R) {B₁ B₂ B₁' B₂' : Set X} (h1 : B₁ = B₁') (h2 : B₂ = B₂')
    (h12 : Set.MapsTo (𝟙 X) B₁ B₂) (h12' : Set.MapsTo (𝟙 X) B₁' B₂') (i : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) h12) M i) ↔
      IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) h12') M i) := by
  subst h1 h2; rfl

private def ofSubset_congr_iso {X : TopCat.{w}} {B B' : Set X} (h : B = B') :
    TopPair.ofSubset B ≅ TopPair.ofSubset B' :=
  eqToIso (congrArg TopPair.ofSubset h)

private def topPairIsoSingularHomologyIso {R : Type u} [Ring R] (M : ModuleCat.{w} R)
    {P Q : TopPair.{w}} (e : P ≅ Q) (i : ℕ) :
    P.singularHomology M i ≅ Q.singularHomology M i where
  hom := TopPair.singularHomologyMap e.hom M i
  inv := TopPair.singularHomologyMap e.inv M i
  hom_inv_id := by
    rw [← TopPair.singularHomologyMap_comp, e.hom_inv_id, TopPair.singularHomologyMap_id]
  inv_hom_id := by
    rw [← TopPair.singularHomologyMap_comp, e.inv_hom_id, TopPair.singularHomologyMap_id]

private lemma ndr_exhaustion_val_image {X : Type w} [TopologicalSpace X] [CompactSpace X]
    {Y : Set X} (d : AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR X Y) (n : ℕ) :
    (Subtype.val '' (ndrCompactExhaustion d) n) = (d.sublevel (1 / ((n : ℝ) + 2)))ᶜ := by
  dsimp only [ndrCompactExhaustion]
  ext x
  simp only [mem_image, mem_compl_iff,
    AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR.mem_sublevel, not_lt]
  refine ⟨fun ⟨u, hle, hux⟩ ↦ hux ▸ hle, fun hle ↦ ⟨⟨x, fun hxY ↦ ?_⟩, hle, rfl⟩⟩
  have h0 : (d.s x : ℝ) = 0 := by rw [(d.s_eq_zero_iff x).mpr hxY]; rfl
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

private lemma ndr_exhaustion_preimage {X : Type w} [TopologicalSpace X] {Y : Set X}
    (K : CompactExhaustion ↥Yᶜ) (m : ℕ) :
    (Subtype.val : ↥Yᶜ → X) ⁻¹' (Subtype.val '' K m)ᶜ = (K m)ᶜ := by
  ext u
  simp only [mem_preimage, mem_compl_iff, mem_image]
  refine not_congr ⟨?_, fun hu ↦ ⟨u, hu, rfl⟩⟩
  rintro ⟨v, hv, hvu⟩
  exact (Subtype.ext hvu) ▸ hv

private lemma isIso_singularHomologyMap_sublevel_step {R : Type u} [Ring R]
    (M : ModuleCat.{w} R) {X : Type w} [TopologicalSpace X] {Y : Set X}
    (d : AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR X Y)
    {c₁ c₀ : ℝ} (h1 : 0 < c₁) (h0 : 0 < c₀) (h01 : c₀ ≤ 1) (h10 : c₁ < c₀) (i : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (B := d.sublevel c₁) (B' := d.sublevel c₀)
        fun x hx ↦ (d.mem_sublevel c₀ x).2 (lt_trans ((d.mem_sublevel c₁ x).1 hx) h10))
      M i) := by
  let g₁ := TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (B := Y) (B' := d.sublevel c₁)
    (fun _ hx ↦ d.subset_sublevel h1 hx)
  let g₂ := TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (B := d.sublevel c₁) (B' := d.sublevel c₀)
    (fun x hx ↦ (d.mem_sublevel c₀ x).2 (lt_trans ((d.mem_sublevel c₁ x).1 hx) h10))
  let g₀ := TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (B := Y) (B' := d.sublevel c₀)
    (fun _ hx ↦ d.subset_sublevel h0 hx)
  have h1_iso := isIso_singularHomologyMap_sublevel_incl M d h1 (h10.le.trans h01) i
  have h0_iso := isIso_singularHomologyMap_sublevel_incl M d h0 h01 i
  have hcomp : g₁ ≫ g₂ = g₀ := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp]
    exact (congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst _ _) (TopPair.ofSubsetMap_fst _ _)).trans
      ((Category.id_comp _).trans (TopPair.ofSubsetMap_fst _ _).symm)
  have _ : IsIso (TopPair.singularHomologyMap g₁ M i ≫ TopPair.singularHomologyMap g₂ M i) := by
    rw [← TopPair.singularHomologyMap_comp, hcomp]
    exact h0_iso
  exact IsIso.of_isIso_comp_left (TopPair.singularHomologyMap g₁ M i) _

private lemma isIso_homologyMap_totalToOuter_of_isIso {R : Type u} [Ring R]
    (M : ModuleCat.{w} R) (T : TopTriple.{w}) (i : ℕ)
    (hiso : IsIso ((TopTriple.totalPair.obj T).singularHomologyMap
      (TopTriple.totalToOuter.app T) M i)) :
    IsIso (HomologicalComplex.homologyMap (T.twistedChainComplexTotalToOuter
      ((LocalCoefficientSystem.constantFunctor.{u, w, w} T.fst).obj M)) i) := by
  have _ : HasCoproducts.{w} (ModuleCat.{w} R) := inferInstance
  let L := (LocalCoefficientSystem.constantFunctor.{u, w, w} T.fst).obj M
  let f := TopTriple.totalToOuter.app T
  have hchain : T.twistedChainComplexTotalToOuter L ≫
        (@TopPair.twistedChainComplexConstantIso.{u, w, w} R _
          (TopTriple.outerPair.obj T) M).hom =
      (@TopPair.twistedChainComplexConstantIso.{u, w, w} R _
          (TopTriple.totalPair.obj T) M).hom ≫
        TopPair.singularChainComplexMap f M := by
    apply @TopPair.twistedChainComplex_hom_ext.{u, w, w} R _ (TopTriple.totalPair.obj T) L
    calc (TopTriple.totalPair.obj T).twistedChainComplexπ L ≫
          T.twistedChainComplexTotalToOuter L ≫
            ((TopTriple.outerPair.obj T).twistedChainComplexConstantIso M).hom
        = (TopTriple.outerPair.obj T).twistedChainComplexπ L ≫
            ((TopTriple.outerPair.obj T).twistedChainComplexConstantIso M).hom := by
          rw [← Category.assoc]
          erw [T.twistedChainComplexπ_comp_totalToOuter L]
      _ = (LocalCoefficientSystem.twistedChainComplexConstantIso
            (TopTriple.outerPair.obj T).fst M).hom ≫
            (TopTriple.outerPair.obj T).singularChainComplexπ M :=
          (TopTriple.outerPair.obj T).twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom
            M
      _ = (LocalCoefficientSystem.twistedChainComplexConstantIso
            (TopTriple.totalPair.obj T).fst M).hom ≫
            (TopTriple.totalPair.obj T).singularChainComplexπ M ≫
            TopPair.singularChainComplexMap f M := by
          have hπ_eq : (TopTriple.outerPair.obj T).singularChainComplexπ M =
              (TopTriple.totalPair.obj T).singularChainComplexπ M ≫
                TopPair.singularChainComplexMap f M := by
            rw [← TopPair.singularChainComplexπ_pair_naturality f M]
            have hfst : TopPair.Hom.fst f = 𝟙 T.fst := TopTriple.totalToOuter_app_fst
            have hid : SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) M =
                𝟙 ((TopPair.toSSetPair.obj (TopTriple.outerPair.obj T)).right.chainComplex M) := by
              refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
              apply SSet.chainComplex_hom_ext
              intro σ
              erw [HomologicalComplex.id_f, Category.comp_id, SSet.ι_chainComplexMap_f]
              have hσ : (TopCat.toSSet.map (TopPair.Hom.fst f)).app _ σ = σ := by
                erw [hfst, TopCat.toSSet.map_id]; rfl
              rw [hσ]
            erw [hid, Category.id_comp]
          erw [← hπ_eq]
      _ = (TopTriple.totalPair.obj T).twistedChainComplexπ L ≫
            ((TopTriple.totalPair.obj T).twistedChainComplexConstantIso M).hom ≫
            TopPair.singularChainComplexMap f M := by
          rw [← Category.assoc]
          exact congrArg (· ≫ TopPair.singularChainComplexMap f M)
            ((TopTriple.totalPair.obj T)
              |>.twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom M).symm
  have h_comp_eq : HomologicalComplex.homologyMap (T.twistedChainComplexTotalToOuter L) i ≫
        (@TopPair.twistedHomologyConstantIso.{u, w, w} R _
          (TopTriple.outerPair.obj T) M i).hom =
      (@TopPair.twistedHomologyConstantIso.{u, w, w} R _
          (TopTriple.totalPair.obj T) M i).hom ≫
        (TopTriple.totalPair.obj T).singularHomologyMap f M i := by
    have h := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ i) hchain
    have h₁ : HomologicalComplex.homologyMap (T.twistedChainComplexTotalToOuter L ≫
          (@TopPair.twistedChainComplexConstantIso.{u, w, w} R _
            (TopTriple.outerPair.obj T) M).hom) i =
        HomologicalComplex.homologyMap (T.twistedChainComplexTotalToOuter L) i ≫
          (@TopPair.twistedHomologyConstantIso.{u, w, w} R _
            (TopTriple.outerPair.obj T) M i).hom := by
      rw [TopPair.twistedHomologyConstantIso_hom]; exact HomologicalComplex.homologyMap_comp _ _ i
    have h₂ : HomologicalComplex.homologyMap
          ((@TopPair.twistedChainComplexConstantIso.{u, w, w} R _
            (TopTriple.totalPair.obj T) M).hom ≫ TopPair.singularChainComplexMap f M) i =
        (@TopPair.twistedHomologyConstantIso.{u, w, w} R _
          (TopTriple.totalPair.obj T) M i).hom ≫
          (TopTriple.totalPair.obj T).singularHomologyMap f M i := by
      rw [TopPair.twistedHomologyConstantIso_hom]; exact HomologicalComplex.homologyMap_comp _ _ i
    exact h₁.symm.trans (h.trans h₂)
  let eTot : HomologicalComplex.homology
      ((TopTriple.totalPair.obj T).twistedChainComplex L) i ≅
      (TopTriple.totalPair.obj T).singularHomology M i :=
    @TopPair.twistedHomologyConstantIso.{u, w, w} R _ (TopTriple.totalPair.obj T) M i
  let eOut : HomologicalComplex.homology
      ((TopTriple.outerPair.obj T).twistedChainComplex L) i ≅
      (TopTriple.outerPair.obj T).singularHomology M i :=
    @TopPair.twistedHomologyConstantIso.{u, w, w} R _ (TopTriple.outerPair.obj T) M i
  have h_eq : HomologicalComplex.homologyMap (T.twistedChainComplexTotalToOuter L) i =
      (eTot.hom ≫ (TopTriple.totalPair.obj T).singularHomologyMap f M i) ≫ eOut.inv :=
    (Iso.eq_comp_inv eOut).2 h_comp_eq
  have _ : IsIso ((eTot.hom ≫ (TopTriple.totalPair.obj T).singularHomologyMap f M i) ≫
      eOut.inv) := inferInstance
  exact (congrArg IsIso h_eq).mpr inferInstance

private lemma isIso_tower_transition_of_ndr {R : Type u} [Ring R] (M : ModuleCat.{w} R)
    {X : Type w} [TopologicalSpace X] [CompactSpace X] {Y : Set X} (hY : IsClosed Y)
    (d : AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR X Y) (i m : ℕ) :
    let K := ndrCompactExhaustion d
    let L := (LocalCoefficientSystem.constantFunctor (TopCat.of ↥Yᶜ)).obj M
    let F := LocalCoefficientSystem.relativeChainComplexTower L K
    IsIso (HomologicalComplex.homologyMap (F.map (homOfLE (Nat.le_succ m)).op) i) := by
  intro K L F
  let c : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by positivity
  have hc_le_one : ∀ n, c n ≤ 1 := fun n ↦ by
    dsimp only [c]; rw [div_le_one (by positivity)]; linarith
  have hc_anti : ∀ n, c (n + 1) < c n := fun n ↦ by
    dsimp only [c]; exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  let Z : ℕ → Set X := fun n ↦ Subtype.val '' K n
  have hZ_sub : ∀ n, Z n ⊆ Yᶜ := by rintro n _ ⟨u, _, rfl⟩; exact u.2
  have hZ_compl : ∀ n, (Z n)ᶜ = d.sublevel (c n) := fun n ↦ by
    change (Subtype.val '' (ndrCompactExhaustion d) n)ᶜ = _
    rw [ndr_exhaustion_val_image d n, compl_compl]
  have hZ_closed : ∀ n, IsClosed (Z n) := fun n ↦ by
    change IsClosed (Subtype.val '' (ndrCompactExhaustion d) n)
    rw [ndr_exhaustion_val_image d n]
    exact (d.isOpen_sublevel (c n)).isClosed_compl
  have hZ_mono : Z m ⊆ Z (m + 1) := image_mono (K.subset_succ m)
  have hK_step : Set.MapsTo (𝟙 (TopCat.of ↥Yᶜ)) (K (m + 1))ᶜ (K m)ᶜ :=
    fun _ hx hmem ↦ hx (K.subset_succ m hmem)
  have h_step_U : IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of ↥Yᶜ)) (B := (K (m + 1))ᶜ) (B' := (K m)ᶜ)
        hK_step) M i) := by
    rw [singularHomologyMap_ofSubsetMap_isIso_congr M
      (ndr_exhaustion_preimage K (m + 1)).symm (ndr_exhaustion_preimage K m).symm
      hK_step (fun _ hz ↦ Set.compl_subset_compl.2 hZ_mono hz)]
    refine (TopPair.isIso_singularHomologyMap_ofSubsetMap_compl_iff (X := TopCat.of X) M
      (U := Yᶜ) (L₁ := Z (m + 1)) (L₂ := Z m) hY.isOpen_compl
      ((hZ_closed (m + 1)).closure_eq.symm ▸ hZ_sub (m + 1)) hZ_mono i).mpr ?_
    rw [singularHomologyMap_ofSubsetMap_isIso_congr M (hZ_compl (m + 1)) (hZ_compl m)
      (Set.compl_subset_compl.2 hZ_mono)
      (fun x hx ↦ (d.mem_sublevel (c m) x).2
        (lt_trans ((d.mem_sublevel (c (m + 1)) x).1 hx) (hc_anti m)))]
    exact isIso_singularHomologyMap_sublevel_step M d (hc_pos (m + 1)) (hc_pos m)
      (hc_le_one m) (hc_anti m) i
  let T := TopTriple.ofSubset (X := TopCat.of ↥Yᶜ) (Set.compl_subset_compl.2 (K.subset_succ m))
  rw [LocalCoefficientSystem.relativeChainComplexTower_map_succ L K m]
  have hf_iso : IsIso ((TopTriple.totalPair.obj T).singularHomologyMap
      (TopTriple.totalToOuter.app T) M i) := by
    have hf_eq : TopTriple.totalToOuter.app T =
        TopPair.ofSubsetMap (𝟙 (TopCat.of ↥Yᶜ)) (B := (K (m + 1))ᶜ) (B' := (K m)ᶜ) hK_step := by
      apply TopPair.hom_ext_of_fst
      exact (TopTriple.totalToOuter_app_fst (T := T)).trans (TopPair.ofSubsetMap_fst _ _).symm
    change IsIso (TopPair.singularHomologyMap (TopTriple.totalToOuter.app T) M i)
    rw [hf_eq]
    exact h_step_U
  exact isIso_homologyMap_totalToOuter_of_isIso M T i hf_iso

private def borelMooreIsoExhaustionZero {R : Type u} [Ring R] (M : ModuleCat.{w} R)
    {X : Type w} [TopologicalSpace X] [CompactSpace X] {Y : Set X} (hY : IsClosed Y)
    (d : AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR X Y) (j : ℕ) :
    SingularityTheory.constBorelMooreHomology M (TopCat.of ↥Yᶜ) j ≅
      (TopPair.ofSubset (X := TopCat.of ↥Yᶜ) ((ndrCompactExhaustion d) 0)ᶜ).twistedHomology
        ((LocalCoefficientSystem.constantFunctor (TopCat.of ↥Yᶜ)).obj M) j := by
  let K := ndrCompactExhaustion d
  let L := (LocalCoefficientSystem.constantFunctor (TopCat.of ↥Yᶜ)).obj M
  let F := LocalCoefficientSystem.relativeChainComplexTower L K
  have h_trans_bij : ∀ (i m : ℕ), Function.Bijective ((F.homology i).transition m) := fun i m ↦ by
    rw [ComplexTower.homology_transition]
    exact (ConcreteCategory.isIso_iff_bijective _).mp (isIso_tower_transition_of_ndr M hY d i m)
  have _ : Subsingleton (F.homology (j + 1)).limOne :=
    (F.homology (j + 1)).subsingleton_limOne_of_isMittagLeffler
      ((F.homology (j + 1)).isMittagLeffler_of_surjective fun m ↦ (h_trans_bij (j + 1) m).2)
  have h_bm_bij : Function.Bijective (LocalCoefficientSystem.borelMooreHomologyToLim L K j) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
      LocalCoefficientSystem.borelMooreHomologyToLim_surjective L K j⟩
    obtain ⟨y, rfl⟩ :=
      (LocalCoefficientSystem.exact_limOneToBorelMooreHomology_borelMooreHomologyToLim
        L K j x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  have h_limπ_bij : Function.Bijective ((F.homology j).limπ 0) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
      (F.homology j).limπ_surjective (fun m ↦ (h_trans_bij j m).2) 0⟩
    refine ModuleTower.lim_ext _ fun n ↦ ?_
    simp only [map_zero]
    induction n with
    | zero => exact hx
    | succ n ih =>
      apply (h_trans_bij j n).1
      rw [ModuleTower.limπ_apply, ModuleTower.transition_coe_lim_succ, map_zero]
      rw [ModuleTower.limπ_apply] at ih; exact ih
  exact (LinearEquiv.ofBijective (LocalCoefficientSystem.borelMooreHomologyToLim L K j)
    h_bm_bij).toModuleIso ≪≫
    (LinearEquiv.ofBijective ((F.homology j).limπ 0) h_limπ_bij).toModuleIso

/-- **Compact-pair complement comparison**: for a closed subset `Y` of a compact space
`X` admitting a `FiberPreservingNDR X Y`, the constant-coefficient Borel–Moore homology of `Yᶜ`
is isomorphic in every degree `j` to the relative singular homology of `(X, Y)`. -/
theorem constBorelMooreHomology_compl_iso_singularHomology_pair {R : Type u} [Ring R]
    (M : ModuleCat.{w} R) {X : Type w} [TopologicalSpace X] [CompactSpace X]
    {Y : Set X} (hY : IsClosed Y)
    (d : AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR X Y) (j : ℕ) :
    Nonempty (SingularityTheory.constBorelMooreHomology M (TopCat.of ↥Yᶜ) j ≅
      (TopPair.ofSubset (X := TopCat.of X) Y).singularHomology M j) := by
  let K := ndrCompactExhaustion d
  let Z₀ : Set X := Subtype.val '' K 0
  have hZ₀_sub : Z₀ ⊆ Yᶜ := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hZ₀_compl : (Z₀)ᶜ = d.sublevel (1 / 2) := by
    change (Subtype.val '' (ndrCompactExhaustion d) 0)ᶜ = d.sublevel (1 / 2)
    rw [ndr_exhaustion_val_image d 0, compl_compl]; norm_num
  have hZ₀_closed : IsClosed Z₀ := by
    rw [show Z₀ = (d.sublevel (1 / 2))ᶜ from by rw [← hZ₀_compl, compl_compl]]
    exact (d.isOpen_sublevel (1 / 2)).isClosed_compl
  have _ := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset (X := TopCat.of X) M
    hY.isOpen_compl hZ₀_closed hZ₀_sub j
  have _ := isIso_singularHomologyMap_sublevel_incl M d (c := 1 / 2) (by norm_num) (by norm_num) j
  exact ⟨borelMooreIsoExhaustionZero M hY d j ≪≫
    (TopPair.ofSubset (X := TopCat.of ↥Yᶜ) (K 0)ᶜ).twistedHomologyConstantIso M j ≪≫
    topPairIsoSingularHomologyIso M (ofSubset_congr_iso (ndr_exhaustion_preimage K 0).symm) j ≪≫
    asIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of X) Yᶜ (Z₀)ᶜ) M j) ≪≫
    topPairIsoSingularHomologyIso M (ofSubset_congr_iso hZ₀_compl) j ≪≫
    (asIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (B := Y) (B' := d.sublevel (1 / 2))
        fun _ hx ↦ d.subset_sublevel (by norm_num) hx) M j)).symm⟩

/-- Transported fiber-preserving NDR data for the polyhedron of any precomplex
`P : PreAbstractSimplicialComplex ι` inside `Realization K`, obtained from the full subcomplex
NDR in the barycentric subdivision. -/
noncomputable def fiberPreservingNDRSubcomplex {ι : Type*} (K : AbstractSimplicialComplex ι)
    (P : PreAbstractSimplicialComplex ι) :
    AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR
      (AbstractSimplicialComplex.Realization K)
      {x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P} :=
  let e := AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K
  have he : e '' {x | (x.1.support : Set (Face K)) ⊆ {σ | σ.1 ∈ P}} =
      {x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P} := by
    have hpre : e ⁻¹' {x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P} =
        {x | (x.1.support : Set (Face K)) ⊆ {σ | σ.1 ∈ P}} :=
      preimage_barycentricSubdivisionRealizationHomeomorph_setOf_support_mem K P
    rw [← hpre]
    exact e.image_preimage _
  (AlgebraicGeometry.RegularNeighborhood.fiberPreservingNDRFullSubcomplex
    (PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex)
    {σ : Face K | σ.1 ∈ P}).transport e he

private noncomputable def cwSubcomplexOfPrecomplex {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    let _ := AbstractSimplicialComplex.realizationCWComplex K
    Topology.RelCWComplex.Subcomplex
      (Set.univ : Set (AbstractSimplicialComplex.Realization K)) :=
  let _ := AbstractSimplicialComplex.realizationCWComplex K
  { carrier := {x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P}
    I := fun n ↦ {c | (AbstractSimplicialComplex.realizationCellEquiv K n c).1.1 ∈ P}
    closed' := AbstractSimplicialComplex.isClosed_setOf_support_mem hP
    union' := by
      ext x
      simp only [Set.mem_union, Set.mem_empty_iff_false, false_or, Set.mem_ofPred_eq]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        obtain ⟨⟨c, hc⟩, hxc⟩ := mem_iUnion.mp hn
        have hxc' : x ∈ Topology.RelCWComplex.openCell n c := by simpa using hxc
        rw [← (AbstractSimplicialComplex.realizationCellEquiv K n).symm_apply_apply c,
          AbstractSimplicialComplex.openCell_realizationCellEquiv_symm] at hxc'
        exact hxc' ▸ hc
      · intro hx
        have hface := AbstractSimplicialComplex.support_mem K x
        have hne := K.isRelLowerSet_faces.prop_of_mem hface
        let n := x.1.support.card - 1
        have hcard : x.1.support.card = n + 1 :=
          (Nat.sub_add_cancel (Finset.card_pos.mpr hne)).symm
        let d : AbstractSimplicialComplex.RealizationCell K n := ⟨⟨x.1.support, hface⟩, hcard⟩
        let c := (AbstractSimplicialComplex.realizationCellEquiv K n).symm d
        refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨c, ?_⟩, ?_⟩⟩
        · simpa [c, d] using hx
        · simp only [c, AbstractSimplicialComplex.openCell_realizationCellEquiv_symm]; rfl }

private lemma finite_of_finite_face {ι : Type*} (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] : Finite ι :=
  Finite.of_injective
    (fun v : ι ↦ (⟨{v}, K.singleton_mem v⟩ : Face K)) fun _ _ h ↦
    Finset.singleton_injective (congrArg Subtype.val h)

private noncomputable def ofInclusionUnivIsoOfSubset {X : Type w} [TopologicalSpace X]
    (Y : Set X) :
    TopPair.ofInclusion (X := TopCat.of X) (show Y ⊆ Set.univ from Set.subset_univ Y) ≅
      TopPair.ofSubset (X := TopCat.of X) Y :=
  let e : (Set.univ : Set X) ≃ₜ X := Homeomorph.Set.univ X
  { hom := TopPair.ofHom (TopCat.ofHom ⟨e, e.continuous⟩)
      (TopCat.ofHom ⟨fun y ↦ ⟨y.1, y.2⟩, continuous_subtype_val.subtype_mk _⟩)
    inv := TopPair.ofHom (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩)
      (TopCat.ofHom ⟨fun y ↦ ⟨y.1, y.2⟩, continuous_subtype_val.subtype_mk _⟩)
    hom_inv_id := by ext x : 2 <;> rfl
    inv_hom_id := by ext x : 2 <;> rfl }

private lemma nonempty_constBorelMooreHomology_iso_subcomplexPair {ι : Type w} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (Face K)]
    {P : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex)
    {R : Type u} [Ring R] (M : ModuleCat.{w} R) (j : ℕ) :
    let _ := AbstractSimplicialComplex.realizationCWComplex K
    let E := cwSubcomplexOfPrecomplex K hP
    Nonempty (SingularityTheory.constBorelMooreHomology M
      (TopCat.of ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P}ᶜ) j ≅
      (TopPair.ofInclusion (X := TopCat.of (AbstractSimplicialComplex.Realization K))
        E.subset_complex).singularHomology M j) := by
  have _ : Finite ι := finite_of_finite_face K
  let Y : Set (AbstractSimplicialComplex.Realization K) := {x | x.1.support ∈ P}
  obtain ⟨iso⟩ := constBorelMooreHomology_compl_iso_singularHomology_pair M
    (AbstractSimplicialComplex.isClosed_setOf_support_mem hP)
    (fiberPreservingNDRSubcomplex K P) j
  exact ⟨iso ≪≫ (topPairIsoSingularHomologyIso M (ofInclusionUnivIsoOfSubset Y) j).symm⟩

private lemma finite_singularHomology_ofInclusion_relCW {X : Type w} [TopologicalSpace X]
    [T2Space X] (C D : Set X) (hDC : D ⊆ C) [Topology.RelCWComplex C D]
    [Topology.RelCWComplex.Finite C] {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{w} R) [Module.Finite R M] (j : ℕ) :
    Module.Finite R
      (((TopPair.ofInclusion (X := TopCat.of X) hDC).singularHomology M j : ModuleCat.{w} R)) := by
  classical
  have _ : ∀ m, HasExactColimitsOfShape (Discrete (Topology.RelCWComplex.cell C m))
      (ModuleCat.{w, u} R) := fun m ↦
    HasExactColimitsOfShape.domain_of_functor _ (forget₂ (ModuleCat.{w, u} R) AddCommGrpCat.{w})
  have _ : Finite (Topology.RelCWComplex.cell C j) :=
    Topology.RelCWComplex.FiniteType.finite_cell (C := C) j
  let hChainIso : (TauCeti.cellularChainGroup C M j : ModuleCat.{w, u} R) ≃ₗ[R]
      DirectSum (Topology.RelCWComplex.cell C j) (fun _ ↦ M) :=
    (TauCeti.cellularChainGroupIso C M j ≪≫ ModuleCat.coprodIsoDirectSum _).toLinearEquiv
  have _ : Module.Finite R ((TauCeti.cellularChainComplex C M).sc j).X₂ := by
    rw [HomologicalComplex.shortComplexFunctor_obj_X₂, TauCeti.cellularChainComplex_X]
    exact Module.Finite.equiv hChainIso.symm
  have _ : Module.Finite R ((TauCeti.cellularChainComplex C M).homology j) :=
    ((TauCeti.cellularChainComplex C M).sc j).finite_homology
  rw [← TauCeti.complexBasePair_eq_ofInclusion C]
  exact Module.Finite.equiv (TauCeti.cellularSingularHomologyIso C M j).toLinearEquiv

private lemma finite_bm_realization_compl_lin {ι : Type w} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (Face K)]
    {P : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex)
    {R : Type u} [Ring R] [IsNoetherianRing R] (M : ModuleCat.{w} R) [Module.Finite R M]
    (j : ℕ) :
    Module.Finite R (SingularityTheory.constBorelMooreHomology M
      (TopCat.of ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P}ᶜ) j) := by
  have _ : Finite ι := finite_of_finite_face K
  let _ := AbstractSimplicialComplex.realizationCWComplex K
  have _ := AbstractSimplicialComplex.finite_realizationCWComplex K
  let E := cwSubcomplexOfPrecomplex K hP
  have _ : Module.Finite R
      (((TopPair.ofInclusion (X := TopCat.of (AbstractSimplicialComplex.Realization K))
        E.subset_complex).singularHomology M j : ModuleCat.{w} R)) :=
    @finite_singularHomology_ofInclusion_relCW _ _ _
      (Set.univ : Set (AbstractSimplicialComplex.Realization K))
      (E : Set (AbstractSimplicialComplex.Realization K)) E.subset_complex
      E.relCWComplex E.finite_relCWComplex R _ _ M _ j
  obtain ⟨iso⟩ := nonempty_constBorelMooreHomology_iso_subcomplexPair K hP M j
  exact Module.Finite.equiv iso.symm.toLinearEquiv

/-- Over any Noetherian ring `R` and finitely generated coefficient module `M`, the
constant-coefficient Borel–Moore homology of the complement of a subcomplex polyhedron in a finite
simplicial realization is finitely generated in every degree. -/
theorem finite_constBorelMooreHomology_realization_compl {ι : Type w}
    (K : AbstractSimplicialComplex ι) [Finite (Face K)]
    {P : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex)
    {R : Type u} [Ring R] [IsNoetherianRing R] (M : ModuleCat.{w} R) [Module.Finite R M]
    (j : ℕ) :
    Module.Finite R (SingularityTheory.constBorelMooreHomology M
      (TopCat.of ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P}ᶜ) j) :=
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  finite_bm_realization_compl_lin K hP M j

private lemma eventually_isZero_singularHomology_ofInclusion_relCW {X : Type w} [TopologicalSpace X]
    [T2Space X] (C D : Set X) (hDC : D ⊆ C) [Topology.RelCWComplex C D]
    [Topology.RelCWComplex.FiniteDimensional C] {R : Type u} [Ring R] (M : ModuleCat.{w} R) :
    ∀ᶠ j in Filter.atTop,
      Limits.IsZero ((TopPair.ofInclusion (X := TopCat.of X) hDC).singularHomology M j) := by
  have _ : ∀ m, HasExactColimitsOfShape (Discrete (Topology.RelCWComplex.cell C m))
      (ModuleCat.{w, u} R) := fun m ↦
    HasExactColimitsOfShape.domain_of_functor _ (forget₂ (ModuleCat.{w, u} R) AddCommGrpCat.{w})
  simpa only [TauCeti.complexBasePair_eq_ofInclusion C] using
    TauCeti.eventually_isZero_singularHomology_complexBasePair C M

private lemma eventually_isZero_bm_realization_compl_lin {ι : Type w} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (Face K)]
    {P : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex)
    {R : Type u} [Ring R] (M : ModuleCat.{w} R) :
    ∀ᶠ j in Filter.atTop,
      Limits.IsZero (SingularityTheory.constBorelMooreHomology M
        (TopCat.of ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P}ᶜ) j) := by
  have _ : Finite ι := finite_of_finite_face K
  let _ := AbstractSimplicialComplex.realizationCWComplex K
  have _ := AbstractSimplicialComplex.finite_realizationCWComplex K
  let E := cwSubcomplexOfPrecomplex K hP
  have hev : ∀ᶠ j in Filter.atTop, Limits.IsZero ((TopPair.ofInclusion
      (X := TopCat.of (AbstractSimplicialComplex.Realization K))
      E.subset_complex).singularHomology M j) :=
    @eventually_isZero_singularHomology_ofInclusion_relCW _ _ _
      (Set.univ : Set (AbstractSimplicialComplex.Realization K))
      (E : Set (AbstractSimplicialComplex.Realization K)) E.subset_complex
      E.relCWComplex E.finite_relCWComplex.toFiniteDimensional R _ M
  refine hev.mono fun j hj ↦ ?_
  obtain ⟨iso⟩ := nonempty_constBorelMooreHomology_iso_subcomplexPair K hP M j
  exact hj.of_iso iso

/-- For any ring `R` and module `M`, the constant-coefficient Borel–Moore homology of the
complement of a subcomplex polyhedron in a finite simplicial realization vanishes in all
sufficiently large degrees. -/
theorem eventually_isZero_constBorelMooreHomology_realization_compl {ι : Type w}
    (K : AbstractSimplicialComplex ι) [Finite (Face K)]
    {P : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex)
    {R : Type u} [Ring R] (M : ModuleCat.{w} R) :
    ∀ᶠ j in Filter.atTop,
      Limits.IsZero (SingularityTheory.constBorelMooreHomology M
        (TopCat.of ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P}ᶜ) j) :=
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  eventually_isZero_bm_realization_compl_lin K hP M

@[instance_reducible]
private noncomputable def uliftUnivCWComplex {X : Type w} [TopologicalSpace X]
    [CWComplex (Set.univ : Set X)] :
    CWComplex (Set.univ : Set (ULift.{u, w} X)) where
  cell n := ULift.{u, w} (Topology.CWComplex.cell (Set.univ : Set X) n)
  map n i :=
    (Topology.CWComplex.map (C := (Set.univ : Set X)) n i.down).trans
      Equiv.ulift.symm.toPartialEquiv
  source_eq n i := by simp [PartialEquiv.trans_source, Topology.CWComplex.source_eq]
  continuousOn n i :=
    Homeomorph.ulift.symm.continuous.comp_continuousOn
      (Topology.CWComplex.continuousOn (C := (Set.univ : Set X)) n i.down)
  continuousOn_symm n i := by
    rw [PartialEquiv.coe_trans_symm, PartialEquiv.trans_target]
    exact (Topology.CWComplex.continuousOn_symm (C := (Set.univ : Set X)) n i.down).comp
      Homeomorph.ulift.continuous.continuousOn fun _ hy ↦ hy.2
  pairwiseDisjoint' := by
    rintro ⟨n, ⟨i⟩⟩ - ⟨m, ⟨j⟩⟩ - hne
    simp only [Function.onFun, PartialEquiv.coe_trans, Equiv.toPartialEquiv_apply,
      Equiv.ulift_symm_apply, image_comp]
    have hdisj := Topology.CWComplex.pairwiseDisjoint' (C := (Set.univ : Set X))
      (mem_univ (⟨n, i⟩ : Σ n, Topology.CWComplex.cell (Set.univ : Set X) n))
      (mem_univ (⟨m, j⟩ : Σ n, Topology.CWComplex.cell (Set.univ : Set X) n)) fun heq ↦ by
        apply hne; cases heq; rfl
    dsimp only [Function.onFun] at hdisj
    exact (disjoint_image_iff ULift.up_injective).2 hdisj
  mapsTo' n i := by
    classical
    obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo (C := (Set.univ : Set X)) n i.down
    refine ⟨fun m ↦ (I m).map Equiv.ulift.symm.toEmbedding, ?_⟩
    simp only [PartialEquiv.coe_trans, Equiv.toPartialEquiv_apply,
      Equiv.ulift_symm_apply, Function.comp_apply]
    intro x hx
    have hxu := hI hx
    simp only [mem_iUnion, mem_image, exists_prop] at hxu ⊢
    obtain ⟨m, hm, j, hj, y, hy, hyx⟩ := hxu
    exact ⟨m, hm, ULift.up j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, y, hy, congrArg ULift.up hyx⟩
  closed' A _ hA := by
    have hcl : IsClosed (ULift.up ⁻¹' A) := by
      refine Topology.CWComplex.closed' (C := (Set.univ : Set X)) (ULift.up ⁻¹' A) (subset_univ _)
        fun n j ↦ ?_
      have hpre : ULift.up ⁻¹' A ∩
            Topology.CWComplex.map (C := (Set.univ : Set X)) n j '' Metric.closedBall 0 1 =
          ULift.up ⁻¹' (A ∩
            ((Topology.CWComplex.map (C := (Set.univ : Set X)) n j).trans
              Equiv.ulift.symm.toPartialEquiv) '' Metric.closedBall 0 1) := by
        rw [preimage_inter]
        simp only [PartialEquiv.coe_trans, Equiv.toPartialEquiv_apply,
          Equiv.ulift_symm_apply, image_comp, preimage_image_eq _ ULift.up_injective]
      rw [hpre]
      exact (hA n (ULift.up j)).preimage Homeomorph.ulift.symm.continuous
    exact (Homeomorph.ulift.{u, w} (X := X)).symm.isClosed_preimage.mp hcl
  union' := by
    ext ⟨z⟩
    simp only [mem_iUnion, mem_image, PartialEquiv.coe_trans, Equiv.toPartialEquiv_apply,
      Equiv.ulift_symm_apply, Function.comp_apply, mem_univ, iff_true]
    have hz : z ∈ (Set.univ : Set X) := trivial
    rw [← Topology.CWComplex.union' (C := (Set.univ : Set X))] at hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    obtain ⟨j, y, hy, hyz⟩ := mem_iUnion.mp hn
    exact ⟨n, ⟨j⟩, y, hy, congrArg ULift.up hyz⟩

private noncomputable def uliftSubcomplex {X : Type w} [TopologicalSpace X]
    [CWComplex (Set.univ : Set X)] (E : Topology.RelCWComplex.Subcomplex (Set.univ : Set X)) :
    let _ := uliftUnivCWComplex.{u, w} (X := X)
    Topology.RelCWComplex.Subcomplex (Set.univ : Set (ULift.{u, w} X)) :=
  let _ := uliftUnivCWComplex.{u, w} (X := X)
  { carrier := ULift.up '' (E : Set X)
    I := fun n ↦ {c : ULift.{u, w} (Topology.CWComplex.cell (Set.univ : Set X) n) |
      c.down ∈ E.I n}
    closed' := Homeomorph.ulift.symm.isClosedMap _ E.closed
    union' := by
      have hu := congrArg (ULift.up '' ·) E.union
      rw [image_union, image_empty, empty_union, image_iUnion] at hu
      ext ⟨z⟩
      rw [← hu, empty_union]
      simp only [mem_iUnion, mem_image, Topology.RelCWComplex.openCell]
      constructor
      · rintro ⟨n, ⟨⟨c⟩, hc⟩, y, hy, hyz⟩
        refine ⟨n, z, ⟨⟨c, hc⟩, y, hy, ?_⟩, rfl⟩
        change ((Topology.CWComplex.map (C := (Set.univ : Set X)) n c).trans
          Equiv.ulift.symm.toPartialEquiv) y = ⟨z⟩ at hyz
        rw [PartialEquiv.coe_trans, Function.comp_apply, Equiv.toPartialEquiv_apply,
          Equiv.ulift_symm_apply] at hyz
        exact congrArg ULift.down hyz
      · rintro ⟨n, x, ⟨⟨c, hc⟩, y, hy, hyx⟩, hxz⟩
        refine ⟨n, ⟨ULift.up c, hc⟩, y, hy, ?_⟩
        change ((Topology.CWComplex.map (C := (Set.univ : Set X)) n c).trans
          Equiv.ulift.symm.toPartialEquiv) y = ⟨z⟩
        change Topology.CWComplex.map (C := (Set.univ : Set X)) n c y = x at hyx
        rw [PartialEquiv.coe_trans, Function.comp_apply, Equiv.toPartialEquiv_apply,
          Equiv.ulift_symm_apply]
        exact (congrArg ULift.up hyx).trans hxz }

private lemma borelMooreEulerChar_realization_compl_lin (k : Type u) [DivisionRing k]
    {ι : Type w} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    borelMooreEulerChar k ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P}ᶜ =
      ∑ᶠ σ : {σ : Face K // σ.1 ∉ P}, (-1 : ℤ) ^ (σ.1.1.card + 1) := by
  classical
  have _ : Finite ι := finite_of_finite_face K
  let _ := AbstractSimplicialComplex.realizationCWComplex K
  have hfin_cw := AbstractSimplicialComplex.finite_realizationCWComplex K
  let E := cwSubcomplexOfPrecomplex K hP
  let X := AbstractSimplicialComplex.Realization K
  let Y : Set X := {x | x.1.support ∈ P}
  let _ : CWComplex (Set.univ : Set (ULift.{u, w} X)) := uliftUnivCWComplex.{u, w} (X := X)
  have _ : Topology.RelCWComplex.Finite (Set.univ : Set (ULift.{u, w} X)) :=
    { eventually_isEmpty_cell :=
        (Topology.RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
          (C := (Set.univ : Set X))).mono fun _ h ↦ @Equiv.isEmpty _ _ Equiv.ulift h
      finite_cell := fun n ↦
        Equiv.ulift.finite_iff.mpr
          (Topology.RelCWComplex.FiniteType.finite_cell (C := (Set.univ : Set X)) n) }
  have _ : T2Space (ULift.{u, w} X) := Homeomorph.ulift.isEmbedding.t2Space
  have _ : CompactSpace (ULift.{u, w} X) := Homeomorph.ulift.symm.compactSpace
  let E' := uliftSubcomplex.{u, w} E
  let Y' : Set (ULift.{u, w} X) := ULift.up '' Y
  have hY'_closed : IsClosed Y' :=
    Homeomorph.ulift.symm.isClosedMap _ (AbstractSimplicialComplex.isClosed_setOf_support_mem hP)
  let d' : AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR (ULift.{u, w} X) Y' :=
    (fiberPreservingNDRSubcomplex K P).transport Homeomorph.ulift.symm rfl
  let eCompl : ULift.{u, w} ↥Yᶜ ≃ₜ ↥(Y')ᶜ :=
    { toFun := fun u ↦ ⟨ULift.up u.down.1, fun ⟨x, hxY, hxu⟩ ↦
        u.down.2 ((ULift.up_injective hxu) ▸ hxY)⟩
      invFun := fun z ↦ ULift.up ⟨z.1.down, fun hxY ↦ z.2 ⟨z.1.down, hxY, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
      continuous_toFun :=
        (Homeomorph.ulift.symm.continuous.comp
          (continuous_subtype_val.comp Homeomorph.ulift.continuous)).subtype_mk _
      continuous_invFun := Homeomorph.ulift.symm.continuous.comp
        ((Homeomorph.ulift.continuous.comp continuous_subtype_val).subtype_mk _) }
  let k' := ULift.{w, u} k
  have hE'Y' : Y' = (E' : Set (ULift.{u, w} X)) := by
    change ULift.up '' {x : X | x.1.support ∈ P} = ULift.up '' (E : Set X)
    rfl
  have hbm : borelMooreEulerChar k ↥Yᶜ =
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * Module.finrank k'
        ((TopPair.ofInclusion (X := TopCat.of (ULift.{u, w} X))
          E'.subset_complex).singularHomology (ModuleCat.of k' k') i : ModuleCat k') := by
    rw [borelMooreEulerChar_def]
    refine finsum_congr fun i ↦ ?_
    obtain ⟨iso1⟩ := constBorelMooreHomology_compl_iso_singularHomology_pair
      (ModuleCat.of k' k') hY'_closed d' i
    let iso0 := constBorelMooreHomologyIso (ModuleCat.of k' k') eCompl i
    let iso2 := topPairIsoSingularHomologyIso (ModuleCat.of k' k')
        (ofSubset_congr_iso hE'Y') i ≪≫
      (topPairIsoSingularHomologyIso (ModuleCat.of k' k')
        (ofInclusionUnivIsoOfSubset (E' : Set (ULift.{u, w} X))) i).symm
    change (-1 : ℤ) ^ i * Module.finrank k'
        (SingularityTheory.constBorelMooreHomology (ModuleCat.of k' k')
          (TopCat.of (ULift.{u, w} ↥Yᶜ)) i) = _
    rw [(iso0 ≪≫ iso1 ≪≫ iso2).toLinearEquiv.finrank_eq]
  rw [hbm, finsum_finrank_singularHomology_subcomplexPair
    (Set.univ : Set (ULift.{u, w} X)) (ModuleCat.of k' k') E',
    ModuleCat.finrank_of_self, Nat.cast_one, one_mul]
  have hcard_compl : ∀ n : ℕ, Nat.card ↥(E'.I n)ᶜ = Nat.card ↥(E.I n)ᶜ := fun n ↦
    Nat.card_congr (Equiv.ulift.subtypeEquiv (p := (· ∈ (E'.I n)ᶜ)) (q := (· ∈ (E.I n)ᶜ))
      fun ⟨_⟩ ↦ Iff.rfl)
  simp_rw [hcard_compl]
  have _ := Fintype.ofFinite (Face K)
  let N := Finset.univ.sup fun σ : Face K ↦ σ.1.card
  have hcell_empty : ∀ n ≥ N, IsEmpty ↥(E.I n)ᶜ := fun n hn ↦ ⟨fun c ↦ by
    have hcard := (AbstractSimplicialComplex.realizationCellEquiv K n c.1).2
    have hle := Finset.le_sup (f := fun σ : Face K ↦ σ.1.card)
      (Finset.mem_univ (AbstractSimplicialComplex.realizationCellEquiv K n c.1).1)
    omega⟩
  have hcompl_sum : (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card ↥(E.I n)ᶜ) =
      ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * Nat.card ↥(E.I n)ᶜ :=
    finsum_eq_sum_of_support_subset _ fun n hn ↦ by
      by_contra hlt
      have _ := hcell_empty n (not_lt.mp (by simpa using hlt))
      exact (Function.mem_support.mp hn) (by simp [Nat.card_of_isEmpty])
  rw [hcompl_sum, finsum_eq_sum_of_fintype]
  have hpos : ∀ σ : {σ : Face K // σ.1 ∉ P}, 0 < σ.1.1.card := fun σ ↦
    Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem σ.1.2)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range N)
      (g := fun σ : {σ : Face K // σ.1 ∉ P} ↦ σ.1.1.card - 1)
      fun σ _ ↦ by
        have := hpos σ
        have := Finset.le_sup (f := fun τ : Face K ↦ τ.1.card)
          (Finset.mem_univ σ.1)
        exact Finset.mem_range.mpr (by omega)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  let equiv_n :
      ↥(E.I n)ᶜ ≃ {σ : {σ : Face K // σ.1 ∉ P} // σ.1.1.card - 1 = n} :=
    { toFun := fun c ↦ ⟨⟨(AbstractSimplicialComplex.realizationCellEquiv K n c.1).1, c.2⟩,
        Nat.sub_eq_of_eq_add (AbstractSimplicialComplex.realizationCellEquiv K n c.1).2⟩
      invFun := fun σ ↦ ⟨(AbstractSimplicialComplex.realizationCellEquiv K n).symm
        ⟨σ.1.1, by have := hpos σ.1; omega⟩, by
          change (AbstractSimplicialComplex.realizationCellEquiv K n
            ((AbstractSimplicialComplex.realizationCellEquiv K n).symm _)).1.1 ∉ P
          rw [Equiv.apply_symm_apply]; exact σ.1.2⟩
      left_inv := fun c ↦ Subtype.ext
        ((AbstractSimplicialComplex.realizationCellEquiv K n).symm_apply_apply c.1)
      right_inv := fun σ ↦ by apply Subtype.ext; apply Subtype.ext; simp }
  rw [Nat.card_congr equiv_n, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hterm :
      (Finset.univ.filter fun σ : {σ : Face K // σ.1 ∉ P} ↦
        σ.1.1.card - 1 = n).sum (fun σ ↦ (-1 : ℤ) ^ (σ.1.1.card + 1)) =
      ∑ _σ ∈ Finset.univ.filter
          (fun σ : {σ : Face K // σ.1 ∉ P} ↦ σ.1.1.card - 1 = n),
        (-1 : ℤ) ^ n := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hcard : σ.1.1.card = n + 1 := by
      have := hpos σ; have := (Finset.mem_filter.mp hσ).2; omega
    rw [hcard, show n + 1 + 1 = n + 2 by omega, pow_add]; simp
  rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The Borel–Moore Euler characteristic of the complement of a subcomplex polyhedron in a finite
simplicial realization equals the alternating sum over the faces of `K` outside `P`. -/
theorem borelMooreEulerChar_realization_compl (k : Type u) [DivisionRing k] {ι : Type w}
    (K : AbstractSimplicialComplex ι) [Finite (Face K)]
    {P : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    borelMooreEulerChar k ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P}ᶜ =
      ∑ᶠ σ : {σ : Face K // σ.1 ∉ P}, (-1 : ℤ) ^ (σ.1.1.card + 1) :=
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  borelMooreEulerChar_realization_compl_lin k K hP

private lemma sum_filter_face_eq {ι : Type*} {K : AbstractSimplicialComplex ι}
    [Fintype (Face K)]
    (p : Face K → Prop) [DecidablePred p] :
    (∑ᶠ σ : {σ : Face K // p σ}, (-1 : ℤ) ^ (σ.1.1.card + 1)) =
      ∑ σ ∈ Finset.univ.filter p, (-1 : ℤ) ^ (σ.1.card + 1) := by
  rw [finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp)
    (fun σ ↦ (-1 : ℤ) ^ (σ.1.card + 1))).symm

/-- The Borel–Moore Euler characteristic of the complement of a subcomplex polyhedron in a finite
simplicial realization equals `eulerChar (Realization K) - eulerChar ↥{x | x.1.support ∈ P}`. -/
theorem borelMooreEulerChar_realization_compl_eq_sub (k : Type u) [DivisionRing k] {ι : Type w}
    (K : AbstractSimplicialComplex ι) [Finite (Face K)]
    {P : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    let _ : FiniteCWType ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P} :=
      finiteCWType_setOf_support_mem K hP
    borelMooreEulerChar k ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P}ᶜ =
      eulerChar (AbstractSimplicialComplex.Realization K) -
        eulerChar ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P} := by
  classical
  intro _
  have _ := Fintype.ofFinite (Face K)
  rw [borelMooreEulerChar_realization_compl k K hP,
    AbstractSimplicialComplex.eulerChar_realization, eulerChar_setOf_support_mem K hP,
    sum_filter_face_eq (fun σ : Face K ↦ σ.1 ∉ P),
    sum_filter_face_eq (fun σ : Face K ↦ σ.1 ∈ P),
    finsum_eq_sum_of_fintype]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Face K))
    (fun σ : Face K ↦ σ.1 ∈ P) (fun σ ↦ (-1 : ℤ) ^ (σ.1.card + 1))
  linarith

end CompactPairComparison

/-! ## 2. Stereographic Compactification and Closed–Open Additivity -/

section StereographicAndAdditivity

private def homeoSubtypePreimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set Y} (Φ : X ≃ₜ S) (A : Set X) {U : Set Y} (hUS : U ⊆ S)
    (hiff : ∀ x : X, (Φ x : Y) ∈ U ↔ x ∈ A) :
    ↥A ≃ₜ ↥U where
  toFun x := ⟨(Φ x.1 : Y), (hiff x.1).mpr x.2⟩
  invFun y := ⟨Φ.symm ⟨y.1, hUS y.2⟩, (hiff _).mp <| by
    have heq : (Φ (Φ.symm ⟨y.1, hUS y.2⟩) : Y) = y.1 :=
      congrArg Subtype.val (Φ.apply_symm_apply ⟨y.1, hUS y.2⟩)
    rw [heq]; exact y.2⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext
    (congrArg (Subtype.val : ↥S → Y) (Φ.apply_symm_apply ⟨y.1, hUS y.2⟩))
  continuous_toFun :=
    (continuous_subtype_val.comp (Φ.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (Φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

private def homeoComplSubtypePreimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set Y} (Φ : X ≃ₜ S) (A : Set X) {C : Set Y}
    (hiff : ∀ x : X, (Φ x : Y) ∈ C ↔ x ∈ A) :
    ↥Aᶜ ≃ₜ ↥(S \ C) :=
  homeoSubtypePreimage Φ Aᶜ Set.sdiff_subset fun x ↦ by
    simp only [mem_sdiff, mem_compl_iff, (Φ x).2, true_and, hiff x]

private lemma isEmbedding_stereoNorthInv (n : ℕ) :
    Topology.IsEmbedding (stereoNorthInv n) :=
  Topology.IsEmbedding.subtypeVal.comp
    (isOpenEmbedding_stereoNorthInv_unitSphereLocus n).isEmbedding

private lemma isLocallyClosed_range_stereoNorthInv (n : ℕ) :
    IsLocallyClosed (range (stereoNorthInv n)) := by
  have hr : range (stereoNorthInv n) = unitSphereLocus n ∩ {northPoleVec n}ᶜ := by
    ext u
    simp only [mem_range, mem_inter_iff, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨stereoNorthInv_mem_unitSphereLocus n w, stereoNorthInv_ne_northPoleVec n w⟩
    · rintro ⟨hu, hne⟩
      exact ⟨stereoNorthFwd n u, stereoNorthInv_stereoNorthFwd hu hne⟩
  rw [hr]
  exact (isClosed_unitSphereLocus n).isLocallyClosed.inter
    isClosed_singleton.isOpen_compl.isLocallyClosed

/-- **Stereographic compactification data**: for any locally closed semialgebraic subset
`A ⊆ Fin n → ℝ`, its stereographic image `A_img := stereoNorthInv n '' A`, closure
`A_hat := closure A_img`, and boundary `B_A := A_hat \ A_img` satisfy compactness and
semialgebraicity of `A_hat`, closedness and semialgebraicity of `B_A`, `B_A ⊆ A_hat`, and
`A ≃ₜ ↥(A_hat \ B_A)`. -/
theorem stereographicCompactification_spec {n : ℕ} {A : Set (Fin n → ℝ)}
    (hAlc : IsLocallyClosed A) (hAsa : IsSemialgebraic A) :
    let A_img := stereoNorthInv n '' A
    let A_hat := closure A_img
    let B_A := A_hat \ A_img
    IsCompact A_hat ∧ IsSemialgebraic A_hat ∧ IsClosed B_A ∧ IsSemialgebraic B_A ∧
      B_A ⊆ A_hat ∧ Nonempty (A ≃ₜ ↥(A_hat \ B_A)) := by
  intro A_img A_hat B_A
  have hAhat_sub : A_hat ⊆ unitSphereLocus n :=
    closure_minimal (image_subset_iff.mpr fun w _ ↦ stereoNorthInv_mem_unitSphereLocus n w)
      (isClosed_unitSphereLocus n)
  have hAhat_comp : IsCompact A_hat :=
    (isCompact_unitSphereLocus n).of_isClosed_subset isClosed_closure hAhat_sub
  have hAimg_sa : IsSemialgebraic A_img := isSemialgebraic_image_stereoNorthInv_iff.mpr hAsa
  have hAhat_sa : IsSemialgebraic A_hat := hAimg_sa.closure
  have hAimg_lc : IsLocallyClosed A_img :=
    hAlc.image (isEmbedding_stereoNorthInv n).isInducing (isLocallyClosed_range_stereoNorthInv n)
  have hBA_eq : B_A = (coborder A_img)ᶜ := (compl_compl B_A).symm
  have hBA_closed : IsClosed B_A := hBA_eq ▸ hAimg_lc.isOpen_coborder.isClosed_compl
  have hBA_sa : IsSemialgebraic B_A := hAhat_sa.sdiff hAimg_sa
  have hdiff_eq : A_hat \ B_A = A_img := sdiff_sdiff_eq_self subset_closure
  have he : A ≃ₜ A_img := (isEmbedding_stereoNorthInv n).homeomorphImage A
  exact ⟨hAhat_comp, hAhat_sa, hBA_closed, hBA_sa, Set.sdiff_subset,
    ⟨he.trans (Homeomorph.setCongr hdiff_eq.symm)⟩⟩

/-- For any compact semialgebraic pair `C ⊆ H ⊆ Fin n → ℝ` with `C` closed, the Borel–Moore Euler
characteristic of the complement `H \ C` equals `eulerChar H - eulerChar C`. -/
theorem borelMooreEulerChar_sdiff_of_isCompact_isClosed_isSemialgebraic (k : Type u)
    [DivisionRing k] {n : ℕ} {H C : Set (Fin n → ℝ)} (hHcomp : IsCompact H)
    (hHsa : IsSemialgebraic H) (hCH : C ⊆ H) (hCclosed : IsClosed C) (hCsa : IsSemialgebraic C) :
    let _ : FiniteCWType H := finiteCWType_of_isCompact_isSemialgebraic hHcomp hHsa
    let _ : FiniteCWType C :=
      finiteCWType_of_isCompact_isSemialgebraic (hHcomp.of_isClosed_subset hCclosed hCH) hCsa
    borelMooreEulerChar k ↥(H \ C) = eulerChar H - eulerChar C := by
  intro _ _
  obtain ⟨m, K, Φ, P, hPle, hPiff⟩ :=
    AlgebraicGeometry.exists_triangulation_compact_semialgebraic
      hHcomp hHsa (T := fun _ : Fin 1 ↦ C) (fun _ ↦ hCH) (fun _ ↦ hCclosed) (fun _ ↦ hCsa)
  let Y : Set (AbstractSimplicialComplex.Realization K) := {x | x.1.support ∈ P 0}
  let hY_homeo := homeoSubtypePreimage Φ Y hCH (fun x ↦ hPiff 0 x)
  let hYc_homeo := homeoComplSubtypePreimage Φ Y (fun x ↦ hPiff 0 x)
  have _ : FiniteCWType Y := finiteCWType_setOf_support_mem K (hPle 0)
  rw [← borelMooreEulerChar_eq_of_homeomorph k hYc_homeo,
    borelMooreEulerChar_realization_compl_eq_sub k K (hPle 0),
    Φ.symm.eulerChar_eq, hY_homeo.symm.eulerChar_eq]

private theorem exists_triangulated_compl_homeomorph {n : ℕ} {A : Set (Fin n → ℝ)}
    (hAlc : IsLocallyClosed A) (hAsa : IsSemialgebraic A) :
    ∃ (m : ℕ) (K : AbstractSimplicialComplex (Fin m))
      (P : PreAbstractSimplicialComplex (Fin m)),
      P ≤ K.toPreAbstractSimplicialComplex ∧
      Nonempty (A ≃ₜ ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P}ᶜ) := by
  obtain ⟨hcomp, hsa, hBclosed, hBsa, hBsub, ⟨eA⟩⟩ := stereographicCompactification_spec hAlc hAsa
  let A_img := stereoNorthInv n '' A
  let A_hat := closure A_img
  let B_A := A_hat \ A_img
  obtain ⟨m, K, Φ, P, hPle, hPiff⟩ :=
    AlgebraicGeometry.exists_triangulation_compact_semialgebraic
      hcomp hsa (T := fun _ : Fin 1 ↦ B_A) (fun _ ↦ hBsub) (fun _ ↦ hBclosed) (fun _ ↦ hBsa)
  let eY := homeoComplSubtypePreimage Φ {x | x.1.support ∈ P 0} (fun x ↦ hPiff 0 x)
  exact ⟨m, K, P 0, hPle 0, ⟨eA.trans eY.symm⟩⟩

/-- For any locally closed semialgebraic set `A ⊆ Fin n → ℝ`, any Noetherian ring `R`, and any
finitely generated `R`-module `M`, `constBorelMooreHomology M (TopCat.of A) j` is finitely
generated in every degree `j`. -/
theorem finite_constBorelMooreHomology_of_isLocallyClosed_isSemialgebraic {n : ℕ}
    {A : Set (Fin n → ℝ)} (hAlc : IsLocallyClosed A) (hAsa : IsSemialgebraic A)
    {R : Type u} [Ring R] [IsNoetherianRing R] (M : ModuleCat.{0, u} R) [Module.Finite R M]
    (j : ℕ) :
    Module.Finite R (SingularityTheory.constBorelMooreHomology M (TopCat.of A) j) := by
  obtain ⟨m, K, P, hP, ⟨e⟩⟩ := exists_triangulated_compl_homeomorph hAlc hAsa
  have _ := finite_constBorelMooreHomology_realization_compl K hP M j
  exact Module.Finite.equiv (constBorelMooreHomologyIso M e j).symm.toLinearEquiv

/-- For any locally closed semialgebraic set `A ⊆ Fin n → ℝ`, any ring `R`, and any `R`-module
`M`, `constBorelMooreHomology M (TopCat.of A) j` vanishes for all sufficiently large degrees
`j`. -/
theorem eventually_isZero_constBorelMooreHomology_of_isLocallyClosed_isSemialgebraic {n : ℕ}
    {A : Set (Fin n → ℝ)} (hAlc : IsLocallyClosed A) (hAsa : IsSemialgebraic A)
    {R : Type u} [Ring R] (M : ModuleCat.{0, u} R) :
    ∀ᶠ j in Filter.atTop,
      Limits.IsZero (SingularityTheory.constBorelMooreHomology M (TopCat.of A) j) := by
  obtain ⟨m, K, P, hP, ⟨e⟩⟩ := exists_triangulated_compl_homeomorph hAlc hAsa
  exact (eventually_isZero_constBorelMooreHomology_realization_compl K hP M).mono fun j hj ↦
    hj.of_iso (constBorelMooreHomologyIso M e j)

/-- For any locally closed semialgebraic set `A ⊆ Fin n → ℝ`, `borelMooreEulerChar k A` is
independent of the choice of division ring `k`. -/
theorem borelMooreEulerChar_eq_of_divisionRing (k₁ : Type u) (k₂ : Type v)
    [DivisionRing k₁] [DivisionRing k₂]
    {n : ℕ} {A : Set (Fin n → ℝ)} (hAlc : IsLocallyClosed A) (hAsa : IsSemialgebraic A) :
    borelMooreEulerChar k₁ A = borelMooreEulerChar k₂ A := by
  obtain ⟨m, K, P, hP, ⟨e⟩⟩ := exists_triangulated_compl_homeomorph hAlc hAsa
  rw [borelMooreEulerChar_eq_of_homeomorph k₁ e, borelMooreEulerChar_eq_of_homeomorph k₂ e,
    borelMooreEulerChar_realization_compl k₁ K hP,
    borelMooreEulerChar_realization_compl k₂ K hP]

private lemma closure_stereoNorthInv_inter_image {n : ℕ} {A Z : Set (Fin n → ℝ)} (hZA : Z ⊆ A)
    (hZclosed : IsClosed ((Subtype.val : A → Fin n → ℝ) ⁻¹' Z)) :
    closure (stereoNorthInv n '' Z) ∩ (stereoNorthInv n '' A) = stereoNorthInv n '' Z := by
  refine Subset.antisymm ?_ (subset_inter subset_closure (image_mono hZA))
  rintro u ⟨hu_cl, x, hxA, rfl⟩
  let ι : (Fin n → ℝ) → unitSphereLocus n :=
    fun w ↦ ⟨stereoNorthInv n w, stereoNorthInv_mem_unitSphereLocus n w⟩
  have hι_open : IsOpenEmbedding ι := isOpenEmbedding_stereoNorthInv_unitSphereLocus n
  have hx_cl_Z : x ∈ closure Z := by
    rw [mem_closure_iff]; intro U hU_open hxU
    obtain ⟨V, hV_open, hVeq⟩ := isOpen_induced_iff.mp (hι_open.isOpenMap U hU_open)
    have h_mem_V : stereoNorthInv n x ∈ V := by
      have hx_ι : ι x ∈ ι '' U := ⟨x, hxU, rfl⟩; rwa [← hVeq] at hx_ι
    obtain ⟨_, hyV, z, hzZ, hyz⟩ := mem_closure_iff.mp hu_cl V hV_open h_mem_V
    have hιz_mem : ι z ∈ Subtype.val ⁻¹' V := by change stereoNorthInv n z ∈ V; rwa [hyz]
    rw [hVeq] at hιz_mem; obtain ⟨w, hwU, hwz⟩ := hιz_mem
    exact ⟨z, (hι_open.injective hwz) ▸ hwU, hzZ⟩
  have hxA_cl : (⟨x, hxA⟩ : A) ∈ closure ((Subtype.val : A → Fin n → ℝ) ⁻¹' Z) := by
    rw [mem_closure_iff]; intro W hW_open hxW
    obtain ⟨U, hU_open, hUeq⟩ := isOpen_induced_iff.mp hW_open
    have hxU : x ∈ U := by have := hxW; rwa [← hUeq] at this
    obtain ⟨z, hzU, hzZ⟩ := mem_closure_iff.mp hx_cl_Z U hU_open hxU
    refine ⟨⟨z, hZA hzZ⟩, ?_, hzZ⟩; rw [← hUeq]; exact hzU
  rw [hZclosed.closure_eq] at hxA_cl; exact ⟨x, hxA_cl, rfl⟩

/-- **Closed–open additivity of the Borel–Moore Euler characteristic**: if `A ⊆ Fin n → ℝ` is
locally closed and semialgebraic and `Z ⊆ A` is a relatively closed semialgebraic subset, then
`borelMooreEulerChar k A = borelMooreEulerChar k Z + borelMooreEulerChar k ↥(A \ Z)`. -/
theorem borelMooreEulerChar_eq_add_sdiff (k : Type u) [DivisionRing k] {n : ℕ}
    {A Z : Set (Fin n → ℝ)} (hAlc : IsLocallyClosed A) (hAsa : IsSemialgebraic A)
    (hZA : Z ⊆ A) (hZsa : IsSemialgebraic Z)
    (hZclosed : IsClosed ((Subtype.val : A → Fin n → ℝ) ⁻¹' Z)) :
    borelMooreEulerChar k A = borelMooreEulerChar k Z + borelMooreEulerChar k ↥(A \ Z) := by
  let A_img := stereoNorthInv n '' A
  let Z_img := stereoNorthInv n '' Z
  let A_hat := closure A_img
  let Z_hat := closure Z_img
  let B_A := A_hat \ A_img
  let B_Z := Z_hat \ Z_img
  have hZlc : IsLocallyClosed Z := isLocallyClosed_of_isClosed_preimage_val hAlc hZA hZclosed
  obtain ⟨hAhat_comp, hAhat_sa, hBA_closed, hBA_sa, hBA_sub, ⟨eA⟩⟩ :=
    stereographicCompactification_spec hAlc hAsa
  obtain ⟨hZhat_comp, hZhat_sa, hBZ_closed, hBZ_sa, hBZ_sub, ⟨eZ⟩⟩ :=
    stereographicCompactification_spec hZlc hZsa
  have hZ_hat_sub_A_hat : Z_hat ⊆ A_hat := closure_mono (image_mono hZA)
  have hZhat_inter_Aimg : Z_hat ∩ A_img = Z_img :=
    closure_stereoNorthInv_inter_image hZA hZclosed
  have hZhat_inter_BA : Z_hat ∩ B_A = B_Z := by
    ext u
    simp only [mem_inter_iff, B_A, B_Z, mem_sdiff]
    refine ⟨fun ⟨huZ, _, huA⟩ ↦ ⟨huZ, fun huZimg ↦ huA (image_mono hZA huZimg)⟩, ?_⟩
    rintro ⟨huZ, huZimg⟩
    exact ⟨huZ, hZ_hat_sub_A_hat huZ, fun huAimg ↦ huZimg (hZhat_inter_Aimg ▸ ⟨huZ, huAimg⟩)⟩
  have h_sdiff_eq : A_hat \ (Z_hat ∪ B_A) = stereoNorthInv n '' (A \ Z) := by
    rw [Set.image_sdiff (stereoNorthInv_injective n)]
    ext u
    change (u ∈ A_hat ∧ ¬(u ∈ Z_hat ∨ u ∈ B_A)) ↔ u ∈ A_img ∧ u ∉ Z_img
    simp only [not_or]
    refine ⟨fun ⟨huAhat, huZhat, hnot⟩ ↦ ?_, fun ⟨huAimg, huZimg⟩ ↦ ?_⟩
    · have huAimg : u ∈ A_img := by by_contra hnotA; exact hnot ⟨huAhat, hnotA⟩
      exact ⟨huAimg, fun huZimg ↦ huZhat (subset_closure huZimg)⟩
    · exact ⟨subset_closure huAimg, fun huZhat ↦ huZimg (hZhat_inter_Aimg ▸ ⟨huZhat, huAimg⟩),
        fun h ↦ h.2 huAimg⟩
  have eDiff : ↥(A \ Z) ≃ₜ ↥(A_hat \ (Z_hat ∪ B_A)) :=
    ((isEmbedding_stereoNorthInv n).homeomorphImage (A \ Z)).trans
      (Homeomorph.setCongr h_sdiff_eq.symm)
  have hbm_A := (borelMooreEulerChar_eq_of_homeomorph k eA).trans
    (borelMooreEulerChar_sdiff_of_isCompact_isClosed_isSemialgebraic k
      hAhat_comp hAhat_sa hBA_sub hBA_closed hBA_sa)
  have hbm_Z := (borelMooreEulerChar_eq_of_homeomorph k eZ).trans
    (borelMooreEulerChar_sdiff_of_isCompact_isClosed_isSemialgebraic k
      hZhat_comp hZhat_sa hBZ_sub hBZ_closed hBZ_sa)
  have hbm_AZ := (borelMooreEulerChar_eq_of_homeomorph k eDiff).trans
    (borelMooreEulerChar_sdiff_of_isCompact_isClosed_isSemialgebraic k hAhat_comp hAhat_sa
      (union_subset hZ_hat_sub_A_hat hBA_sub) (isClosed_closure.union hBA_closed)
      (hZhat_sa.union hBA_sa))
  have h_ie := eulerChar_union_add_inter_of_isCompact_isSemialgebraic
    hZhat_comp hZhat_sa (hAhat_comp.of_isClosed_subset hBA_closed hBA_sub) hBA_sa
  have _ : FiniteCWType ↥(Z_hat ∩ B_A) := finiteCWType_of_isCompact_isSemialgebraic
    (hZhat_comp.of_isClosed_subset (isClosed_closure.inter hBA_closed) inter_subset_left)
    (hZhat_sa.inter hBA_sa)
  have _ : FiniteCWType B_Z := finiteCWType_of_isCompact_isSemialgebraic
    (hZhat_comp.of_isClosed_subset hBZ_closed hBZ_sub) hBZ_sa
  have h_inter_eq : eulerChar ↥(Z_hat ∩ B_A) = eulerChar B_Z :=
    (Homeomorph.setCongr hZhat_inter_BA).eulerChar_eq
  dsimp only at hbm_A hbm_Z hbm_AZ h_ie; rw [hbm_A, hbm_Z, hbm_AZ]; linarith

/-- Concrete witness: the Borel–Moore Euler characteristic of `Fin 0 → ℝ` is `1`. -/
theorem borelMooreEulerChar_fin_zero_univ (k : Type u) [DivisionRing k] :
    borelMooreEulerChar k (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
  have _ : Finite (Set.univ : Set (Fin 0 → ℝ)) := Finite.of_subsingleton
  rw [borelMooreEulerChar_eq_eulerChar k (Set.univ : Set (Fin 0 → ℝ)),
    eulerChar_of_discreteTopology, Nat.card_unique, Nat.cast_one]

/-- Concrete witness: the Borel–Moore Euler characteristic of `Fin 1 → ℝ` is `-1`. -/
theorem borelMooreEulerChar_fin_one_univ (k : Type u) [DivisionRing k] :
    borelMooreEulerChar k (Set.univ : Set (Fin 1 → ℝ)) = -1 := by
  let I : Set (Fin 1 → ℝ) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
  let Z : Set (Fin 1 → ℝ) := {fun _ ↦ -1, fun _ ↦ 1}
  have hI_convex : Convex ℝ I := fun x hx y hy a b ha hb _ ↦ by
    simp only [I, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    constructor <;> nlinarith
  have _ : ContractibleSpace I := hI_convex.contractibleSpace ⟨0, by simp [I]⟩
  have hI_closed : IsClosed I :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le (continuous_apply 0) continuous_const)
  have _ : CompactSpace I := isCompact_iff_compactSpace.mp <|
    Metric.isCompact_of_isClosed_isBounded hI_closed <|
      (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 1)).subset fun x hx ↦ by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; rw [Fin.eq_zero i, Real.norm_eq_abs, abs_le]; exact hx
  have hI_sa : IsSemialgebraic I := by
    have hI_eq : I =
        {x : Fin 1 → ℝ | MvPolynomial.eval x (-1) ≤ MvPolynomial.eval x (MvPolynomial.X 0)} ∩
          {x : Fin 1 → ℝ | MvPolynomial.eval x (MvPolynomial.X 0) ≤ MvPolynomial.eval x 1} := by
      ext x; simp [I]
    rw [hI_eq]
    exact (isSemialgebraic_eval_le (-1) (MvPolynomial.X 0)).inter
      (isSemialgebraic_eval_le (MvPolynomial.X 0) 1)
  have hZA : Z ⊆ I := by rintro x (rfl | rfl) <;> simp [I]
  have hZ_closed : IsClosed Z := (Set.Finite.insert _ (Set.finite_singleton _)).isClosed
  have _ : CompactSpace Z := isCompact_iff_compactSpace.mp
    (Set.Finite.insert _ (Set.finite_singleton _)).isCompact
  have _ : Finite Z := (Set.Finite.insert _ (Set.finite_singleton _)).to_subtype
  have _ : DiscreteTopology Z := Finite.instDiscreteTopology
  have hadd := borelMooreEulerChar_eq_add_sdiff k hI_closed.isLocallyClosed hI_sa hZA
    ((isSemialgebraic_singleton _).union (isSemialgebraic_singleton _))
    (hZ_closed.preimage continuous_subtype_val)
  have hbm_I : borelMooreEulerChar k I = 1 := by
    rw [borelMooreEulerChar_eq_eulerChar k I, eulerChar_of_contractibleSpace]
  have hbm_Z : borelMooreEulerChar k Z = 2 := by
    have hne : (fun _ : Fin 1 ↦ (-1 : ℝ)) ≠ (fun _ ↦ 1) := fun h ↦ by
      have := congrFun h 0; norm_num at this
    let eZ : Z ≃ Bool :=
      { toFun := fun x ↦ if x.1 = (fun _ ↦ -1) then true else false
        invFun := fun b ↦ if b then ⟨fun _ ↦ -1, Or.inl rfl⟩ else ⟨fun _ ↦ 1, Or.inr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hne.symm]
        right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
    rw [borelMooreEulerChar_eq_eulerChar k Z, eulerChar_of_discreteTopology, Nat.card_congr eZ,
      Nat.card_eq_fintype_card, Fintype.card_bool]
    norm_num
  have hdiff_eq : I \ Z = {x : Fin 1 → ℝ | -1 < x 0 ∧ x 0 < 1} := by
    ext x; simp only [I, Z, mem_sdiff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨⟨hlo, hhi⟩, hne⟩ ↦ ⟨lt_of_le_of_ne hlo fun h ↦ hne (Or.inl (funext fun i ↦ by
      rw [Fin.eq_zero i, h])), lt_of_le_of_ne hhi fun h ↦ hne (Or.inr (funext fun i ↦ by
      rw [Fin.eq_zero i, h]))⟩, fun ⟨hlo, hhi⟩ ↦ ⟨⟨hlo.le, hhi.le⟩, ?_⟩⟩
    rintro (rfl | rfl) <;> linarith
  have hbm_diff : borelMooreEulerChar k ↥(I \ Z) = -1 := by linarith
  let e_open : (Set.univ : Set (Fin 1 → ℝ)) ≃ₜ ↥(I \ Z) :=
    { toFun := fun y ↦ ⟨fun _ ↦ y.1 0 / (1 + |y.1 0|), by
        rw [hdiff_eq]; have hden : 0 < 1 + |y.1 0| := by positivity
        have hlt1 : y.1 0 < 1 + |y.1 0| := by linarith [le_abs_self (y.1 0)]
        have hlt2 : -(1 + |y.1 0|) < y.1 0 := by linarith [neg_abs_le (y.1 0)]
        exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_one hden).mpr hlt1⟩⟩
      invFun := fun x ↦ ⟨fun _ ↦ x.1 0 / (1 - |x.1 0|), trivial⟩
      left_inv := fun y ↦ Subtype.ext (funext fun i ↦ by
        dsimp only; rw [Fin.eq_zero i]
        have hden : 0 < 1 + |y.1 0| := by positivity
        rw [show |y.1 0 / (1 + |y.1 0|)| = |y.1 0| / (1 + |y.1 0|) by
          rw [abs_div, abs_of_pos hden]]; field_simp; ring)
      right_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
        dsimp only; rw [Fin.eq_zero i]
        have hx : -1 < x.1 0 ∧ x.1 0 < 1 := by simpa [hdiff_eq] using x.2
        have hden : 0 < 1 - |x.1 0| := sub_pos.mpr (abs_lt.mpr hx)
        rw [show |x.1 0 / (1 - |x.1 0|)| = |x.1 0| / (1 - |x.1 0|) by
          rw [abs_div, abs_of_pos hden]]; field_simp; ring)
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun _ ↦ ?_) _
        have hc : Continuous fun y : ↥(Set.univ : Set (Fin 1 → ℝ)) ↦ y.1 0 :=
          (continuous_apply 0).comp continuous_subtype_val
        exact hc.div (continuous_const.add hc.abs) fun y ↦ by positivity
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun _ ↦ ?_) _
        have hc : Continuous fun x : ↥(I \ Z) ↦ x.1 0 :=
          (continuous_apply 0).comp continuous_subtype_val
        refine hc.div (continuous_const.sub hc.abs) fun x ↦ ?_
        have hx : -1 < x.1 0 ∧ x.1 0 < 1 := by simpa [hdiff_eq] using x.2
        exact (sub_pos.mpr (abs_lt.mpr hx)).ne' }
  rw [borelMooreEulerChar_eq_of_homeomorph k e_open, hbm_diff]

end StereographicAndAdditivity

end RealAlgebraic

end
