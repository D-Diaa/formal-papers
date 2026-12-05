/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CircleVietorisRips.EdgeStability
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperLib.AlgebraicTopology.SimplicialComplex.Domination
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Homotopy Type and Connectivity of Vietoris–Rips Complexes of the Circle

This module proves the Adamaszek–Adams theorem on the homotopy type and higher connectivity
of open-diameter Vietoris–Rips complexes of the circle `UnitAddCircle = ℝ / ℤ` endowed with the
quotient geodesic metric: for every `k ≥ 1` and `k / (2k + 1) < r < (k + 1) / (2k + 3)`,
the weak geometric realization `|VR_<(S¹; r)|` is homotopy equivalent to `TopCat.sphere (2k + 1)`
and is `(2k)`-connected (`IsConnBelow (2k + 1)`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.CircleVietorisRips.isClosedEmbedding_realizationMap_subcomplex`,
  `PaperLib.CircleVietorisRips.isClosedEmbedding_realizationMap_restrict`,
  `PaperLib.CircleVietorisRips.exists_finite_simplices_cover_of_isCompact`,
  `PaperLib.CircleVietorisRips.exists_vietorisRips_factorization`:
  subcomplex closed embeddings, compact closed-simplex cover, and compact scale factorization
  for Vietoris–Rips complexes of `UnitAddCircle`.
- `PaperLib.CircleVietorisRips.homotopyEquiv_of_two_out_of_six`,
  `PaperLib.CircleVietorisRips.bijective_homotopyGroupMap_of_homotopyEquiv`:
  two-out-of-six for homotopy equivalences and induced homotopy-group bijections.
- `PaperLib.CircleVietorisRips.vietorisRips_unitAddCircle_homotopyEquiv_sphere`:
  **Adamaszek–Adams theorem**: `|VR_<(S¹; r)| ≃ₕ TopCat.sphere.{u} (2 * k + 1)` for
  `k ≥ 1` and `k / (2k + 1) < r < (k + 1) / (2k + 3)`.
- `PaperLib.CircleVietorisRips.isConnBelow_vietorisRips_unitAddCircle`:
  `(2k)`-connectedness (`IsConnBelow (2 * k + 1)`) of `|VR_<(S¹; r)|`.

## References

* M. Adamaszek, H. Adams, *The Vietoris–Rips complexes of a circle*, Pacific Journal of
  Mathematics **290** (2017), 1–40, `doi:10.2140/pjm.2017.290.1`.
-/

public section

noncomputable section

open Set Metric Topology TauCeti TauCeti.SetLike
open PreAbstractSimplicialComplex (SimplicialMap AreContiguous)
open AbstractSimplicialComplex (Realization)
open scoped ContinuousMap Topology Topology.Homotopy

local notation "I" => unitInterval

universe u

namespace PaperLib.CircleVietorisRips

/-! ### 1. Subcomplex Embeddings and Compactness Factorization -/

section CompactFactorization

/-- For any subcomplex `L ≤ K`, `realizationMap` is a closed embedding onto
`{x : Realization K | x.1.support ∈ L}`. -/
theorem isClosedEmbedding_realizationMap_subcomplex {ι : Type*} {K L : AbstractSimplicialComplex ι}
    (hLK : L ≤ K) :
    IsClosedEmbedding (AbstractSimplicialComplex.realizationMap hLK) ∧
      Set.range (AbstractSimplicialComplex.realizationMap hLK) =
        {x : Realization K | x.1.support ∈ L} := by
  refine ⟨AbstractSimplicialComplex.isClosedEmbedding_realizationMap hLK, ?_⟩
  ext x
  exact AbstractSimplicialComplex.mem_range_realizationMap hLK x

/-- For any vertex subset `F ⊆ ι` and subcomplex `L ≤ K.restrict F`, the realization of the
canonical inclusion `L → K` is a closed embedding onto the subcomplex polyhedron
`{x : Realization K | (x.1.support : Set ι) ⊆ F ∧ ∃ σ ∈ L, σ.image Subtype.val = x.1.support}`.
-/
theorem isClosedEmbedding_realizationMap_restrict {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (F : Set ι) {L : AbstractSimplicialComplex F}
    (hLK : L ≤ K.restrict F) :
    let ιF : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
      { toFun := Subtype.val
        map_face' := fun σ hσ ↦ K.mem_toPreAbstractSimplicialComplex.mpr
          (by convert (AbstractSimplicialComplex.mem_restrict_iff K F σ).mp (hLK hσ)) }
    IsClosedEmbedding ιF.realizationMap ∧
      Set.range ιF.realizationMap =
        {x : Realization K | ∃ σ ∈ L, σ.image Subtype.val = x.1.support} := by
  let ιF : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    { toFun := Subtype.val
      map_face' := fun σ hσ ↦ K.mem_toPreAbstractSimplicialComplex.mpr
        (by convert (AbstractSimplicialComplex.mem_restrict_iff K F σ).mp (hLK hσ)) }
  let rK : C((K.restrict F).Realization, K.Realization) :=
    @PreAbstractSimplicialComplex.SimplicialMap.realizationMap _ _ (Classical.decEq ι) _ _
      (K.restrictInclusion F)
  have hcomp : ιF.realizationMap =
      rK.comp ⟨AbstractSimplicialComplex.realizationMap hLK,
        AbstractSimplicialComplex.continuous_realizationMap hLK⟩ := by
    refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
    rw [SimplicialMap.realizationMap_val, ContinuousMap.comp_apply]
    change Finsupp.mapDomain ⇑ιF ↑x =
      ((@PreAbstractSimplicialComplex.SimplicialMap.realizationMap _ _ (Classical.decEq ι) _ _
        (K.restrictInclusion F)) (AbstractSimplicialComplex.realizationMap hLK x)).1
    rw [@SimplicialMap.realizationMap_val _ _ (Classical.decEq ι),
      AbstractSimplicialComplex.realizationMap_val,
      AbstractSimplicialComplex.coe_restrictInclusion]
    rfl
  have hclosed : IsClosedEmbedding ιF.realizationMap := by
    rw [hcomp]
    exact (AbstractSimplicialComplex.isClosedEmbedding_restrictInclusion_realizationMap K F).comp
      (AbstractSimplicialComplex.isClosedEmbedding_realizationMap hLK)
  refine ⟨hclosed, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y.1.support, L.support_mem y, ?_⟩
    rw [SimplicialMap.realizationMap_val]
    change y.1.support.image Subtype.val =
      (Finsupp.mapDomain (⟨Subtype.val, Subtype.val_injective⟩ : F ↪ ι) y.1).support
    rw [Finsupp.support_mapDomain_embedding, Finset.map_eq_image]
    rfl
  · rintro ⟨σ, hσ, hsupp⟩
    have hxF : (x.1.support : Set ι) ⊆ F := by
      intro v hv
      rw [← hsupp] at hv
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact a.2
    obtain ⟨y, hy⟩ :=
      (AbstractSimplicialComplex.mem_range_restrictInclusion_realizationMap K F x).mpr hxF
    have hy_supp : y.1.support ∈ L := by
      have hmap : Finsupp.mapDomain (Subtype.val : F → ι) y.1 = x.1 := by
        simpa only [SimplicialMap.realizationMap_val,
          AbstractSimplicialComplex.coe_restrictInclusion] using congrArg Subtype.val hy
      have himg : y.1.support.image Subtype.val = x.1.support := by
        rw [← hmap]
        change y.1.support.image Subtype.val =
          (Finsupp.mapDomain (⟨Subtype.val, Subtype.val_injective⟩ : F ↪ ι) y.1).support
        rw [Finsupp.support_mapDomain_embedding, Finset.map_eq_image]
        rfl
      have hσ_eq : σ = y.1.support :=
        Finset.image_injective Subtype.val_injective (hsupp.trans himg.symm)
      exact hσ_eq ▸ hσ
    obtain ⟨z, hz⟩ := (AbstractSimplicialComplex.mem_range_realizationMap hLK y).mpr hy_supp
    refine ⟨z, ?_⟩
    rw [hcomp, ContinuousMap.comp_apply]
    change rK (AbstractSimplicialComplex.realizationMap hLK z) = x
    rw [hz, hy]

/-- Every compact subset of a weak geometric realization is covered by the closed simplices of
finitely many faces of `K`. -/
theorem exists_finite_simplices_cover_of_isCompact {ι : Type*} (K : AbstractSimplicialComplex ι)
    {C : Set (Realization K)} (hC : IsCompact C) :
    ∃ S : Finset K.faces, C ⊆ ⋃ σ ∈ S, Set.range (AbstractSimplicialComplex.faceInclusion K σ) := by
  classical
  have hfin := AbstractSimplicialComplex.finite_image_support_of_isCompact hC
  let suppFin : Finset (Finset ι) := hfin.toFinset
  have hmemK : ∀ σ ∈ suppFin, σ ∈ K := fun σ hσ ↦ by
    obtain ⟨x, _, rfl⟩ := hfin.mem_toFinset.mp hσ
    exact K.support_mem x
  let S : Finset K.faces := suppFin.attach.image fun σ ↦ ⟨σ.1, hmemK σ.1 σ.2⟩
  refine ⟨S, fun x hx ↦ ?_⟩
  have hsupp_mem : x.1.support ∈ suppFin := hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩
  have hface_mem : K.carrier x ∈ S := Finset.mem_image.mpr
    ⟨⟨x.1.support, hsupp_mem⟩, Finset.mem_attach _ _, Subtype.ext (K.carrier_val x).symm⟩
  refine Set.mem_biUnion hface_mem ?_
  exact ⟨⟨x.1, K.mem_convexHull_carrier x⟩,
    Subtype.ext (AbstractSimplicialComplex.faceInclusion_val _ _ _)⟩

/-- Compact scale-factorization for continuous maps into `|VR_<(S¹; r)|`: any continuous map
from a compact space `Z` factors through `|VR_<(F; s)|` for some finite `F ⊇ B₀` and some
`s ∈ (r₀, r)`. -/
theorem exists_vietorisRips_factorization {r : ℝ} (hr : 0 < r) (B₀ : Finset UnitAddCircle)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (f : C(Z, (AbstractSimplicialComplex.vietorisRipsComplex UnitAddCircle r hr).Realization)) :
    ∃ (F : Finset UnitAddCircle) (_ : B₀ ⊆ F) (s : ℝ) (hs0 : r₀ < s) (hsr : s < r)
      (g : C(Z, (AbstractSimplicialComplex.vietorisRipsComplex
        (F : Set UnitAddCircle) s (lt_trans hr₀ hs0)).Realization)),
      ((AbstractSimplicialComplex.vietorisRipsSubtypeInclusion
          (F : Set UnitAddCircle) r hr).comp
        (AbstractSimplicialComplex.vietorisRipsInclusion
          (F : Set UnitAddCircle) (lt_trans hr₀ hs0) hr hsr.le)).realizationMap.comp g = f := by
  classical
  let K := AbstractSimplicialComplex.vietorisRipsComplex UnitAddCircle r hr
  obtain ⟨S, hS⟩ := exists_finite_simplices_cover_of_isCompact K (isCompact_range f.continuous)
  let F : Finset UnitAddCircle := B₀ ∪ S.biUnion fun σ ↦ σ.1
  have hB₀F : B₀ ⊆ F := Finset.subset_union_left
  let pairs : Finset (UnitAddCircle × UnitAddCircle) :=
    S.biUnion fun σ ↦ σ.1 ×ˢ σ.1
  let dists : Finset ℝ := insert 0 (pairs.image fun p ↦ dist p.1 p.2)
  let m₀ : ℝ := dists.max' (Finset.insert_nonempty _ _)
  have hm₀_lt : m₀ < r := by
    rw [Finset.max'_lt_iff]
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact hr
    · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd'
      obtain ⟨σ, hσS, hxyσ⟩ := Finset.mem_biUnion.mp hxy
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxyσ
      exact (AbstractSimplicialComplex.mem_vietorisRipsComplex_iff.mp σ.2).2 x hx y hy
  let s : ℝ := max ((r₀ + r) / 2) ((m₀ + r) / 2)
  have hs0 : r₀ < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsr : s < r := max_lt (by linarith) (by linarith)
  have hs_pos : 0 < s := lt_trans hr₀ hs0
  have hm₀_lt_s : m₀ < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let Ls := AbstractSimplicialComplex.vietorisRipsComplex (F : Set UnitAddCircle) s hs_pos
  let incl_s : SimplicialMap Ls.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    (AbstractSimplicialComplex.vietorisRipsSubtypeInclusion (F : Set UnitAddCircle) r hr).comp
      (AbstractSimplicialComplex.vietorisRipsInclusion (F : Set UnitAddCircle) hs_pos hr hsr.le)
  have hLs : Ls ≤ K.restrict (F : Set UnitAddCircle) := fun σ hσ ↦ by
    change σ ∈ (K.restrict (F : Set UnitAddCircle)).toPreAbstractSimplicialComplex
    rw [AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.mem_restrict_iff,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_vietorisRipsComplex_iff]
    change σ ∈ Ls at hσ
    rw [AbstractSimplicialComplex.mem_vietorisRipsComplex_iff] at hσ
    refine ⟨hσ.1.image _, fun x hx y hy ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    simpa only [Subtype.dist_eq] using (hσ.2 a ha b hb).trans hsr
  have hres := isClosedEmbedding_realizationMap_restrict (F : Set UnitAddCircle) hLs
  let ιF : SimplicialMap Ls.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    { toFun := Subtype.val
      map_face' := fun σ hσ ↦ K.mem_toPreAbstractSimplicialComplex.mpr
        (by have h := (AbstractSimplicialComplex.mem_restrict_iff K
              (F : Set UnitAddCircle) σ).mp (hLs hσ)
            convert h) }
  have hincl_eq : incl_s = ιF := DFunLike.ext _ _ fun _ ↦ by
    simp only [incl_s, ιF, SimplicialMap.comp_apply,
      AbstractSimplicialComplex.vietorisRipsSubtypeInclusion_apply]
    rw [AbstractSimplicialComplex.vietorisRipsInclusion_apply]
    rfl
  have hcomp_emb : IsClosedEmbedding incl_s.realizationMap := by
    rw [hincl_eq]
    exact hres.1
  have hrange_sub : Set.range f ⊆ Set.range incl_s.realizationMap := by
    rintro x ⟨z, rfl⟩
    have hx_cov := hS (Set.mem_range_self z)
    obtain ⟨σ, hσS, u, hu⟩ := Set.mem_iUnion₂.mp hx_cov
    have hσF : ∀ a ∈ σ.1, a ∈ (F : Set UnitAddCircle) := fun a ha ↦
      Finset.mem_coe.mpr (Finset.mem_union_right B₀ (Finset.mem_biUnion.mpr ⟨σ, hσS, ha⟩))
    have hsupp_sub : (f z).1.support ⊆ σ.1 := by
      rw [← hu, AbstractSimplicialComplex.faceInclusion_val]
      exact AbstractSimplicialComplex.StandardSimplex.support_subset u
    have hsupp_ne : (f z).1.support.Nonempty :=
      (K.isRelLowerSet_faces (K.support_mem (f z))).1
    have hsupp_in_Ls : (f z).1.support.subtype (· ∈ (F : Set UnitAddCircle)) ∈ Ls := by
      rw [AbstractSimplicialComplex.mem_vietorisRipsComplex_iff]
      refine ⟨?_, fun a ha b hb ↦ ?_⟩
      · obtain ⟨v, hv⟩ := hsupp_ne
        exact ⟨⟨v, hσF v (hsupp_sub hv)⟩, Finset.mem_subtype.mpr hv⟩
      · rw [Finset.mem_subtype] at ha hb
        have haσ : a.1 ∈ σ.1 := hsupp_sub ha
        have hbσ : b.1 ∈ σ.1 := hsupp_sub hb
        have hpair : (a.1, b.1) ∈ pairs :=
          Finset.mem_biUnion.mpr ⟨σ, hσS, Finset.mem_product.mpr ⟨haσ, hbσ⟩⟩
        have hmem_d : dist a.1 b.1 ∈ dists :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a.1, b.1), hpair, rfl⟩)
        have hd_le : dist a.1 b.1 ≤ m₀ := Finset.le_max' dists _ hmem_d
        exact (by simpa only [Subtype.dist_eq] using hd_le.trans_lt hm₀_lt_s)
    have hx_sub : ∀ a ∈ (f z).1.support, a ∈ (F : Set UnitAddCircle) :=
      fun a ha ↦ hσF a (hsupp_sub ha)
    have himg_supp : ((f z).1.support.subtype (· ∈ (F : Set UnitAddCircle))).image Subtype.val =
        (f z).1.support := by
      ext a
      simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun ha ↦ ⟨hx_sub a ha, ha⟩⟩
    have hmem_range : f z ∈ Set.range ιF.realizationMap := by
      rw [hres.2]
      exact ⟨_, hsupp_in_Ls, himg_supp⟩
    rw [hincl_eq]
    exact hmem_range
  have hlift : Continuous (fun z : Z ↦ hcomp_emb.toIsEmbedding.toHomeomorph.symm
      ⟨f z, hrange_sub (Set.mem_range_self z)⟩) :=
    hcomp_emb.toIsEmbedding.toHomeomorph.symm.continuous.comp
      (f.continuous.subtype_mk (fun z ↦ hrange_sub (Set.mem_range_self z)))
  refine ⟨F, hB₀F, s, hs0, hsr, ⟨_, hlift⟩, ?_⟩
  ext z v
  have hz : incl_s.realizationMap (hcomp_emb.toIsEmbedding.toHomeomorph.symm
      ⟨f z, hrange_sub (Set.mem_range_self z)⟩) = f z := by
    have := hcomp_emb.toIsEmbedding.toHomeomorph.apply_symm_apply
      ⟨f z, hrange_sub (Set.mem_range_self z)⟩
    exact congrArg Subtype.val this
  exact congrArg (fun p : K.Realization ↦ p.1 v) hz

end CompactFactorization

/-! ### 2. Two-out-of-Six and Homotopy-Group Bijectivity -/

section HomotopyEquivLemmas

/-- **Two-out-of-six for homotopy equivalences**: if `A -u→ B -v→ C -w→ D` satisfies that
`v ∘ u` and `w ∘ v` are homotopy equivalences, then `u`, `v`, and `w` are all homotopy
equivalences. -/
theorem homotopyEquiv_of_two_out_of_six {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (u : C(A, B)) (v : C(B, C)) (w : C(C, D))
    (e₁ : A ≃ₕ C) (he₁ : e₁.toFun = v.comp u)
    (e₂ : B ≃ₕ D) (he₂ : e₂.toFun = w.comp v) :
    (∃ eu : A ≃ₕ B, eu.toFun = u) ∧
      (∃ ev : B ≃ₕ C, ev.toFun = v) ∧
      (∃ ew : C ≃ₕ D, ew.toFun = w) := by
  let r₁ : C(C, A) := e₁.invFun
  let r₂ : C(D, B) := e₂.invFun
  let gR : C(C, B) := u.comp r₁
  let gL : C(C, B) := r₂.comp w
  have hv_gR : (v.comp gR).Homotopic (ContinuousMap.id C) := by
    change ((v.comp u).comp r₁).Homotopic (ContinuousMap.id C)
    rw [← he₁]
    exact e₁.right_inv
  have hgL_v : (gL.comp v).Homotopic (ContinuousMap.id B) := by
    change (r₂.comp (w.comp v)).Homotopic (ContinuousMap.id B)
    rw [← he₂]
    exact e₂.left_inv
  have hgL_gR : gL.Homotopic gR :=
    ((ContinuousMap.Homotopic.refl gL).comp hv_gR.symm).trans
      (hgL_v.comp (ContinuousMap.Homotopic.refl gR))
  have hv_gL : (v.comp gL).Homotopic (ContinuousMap.id C) :=
    ((ContinuousMap.Homotopic.refl v).comp hgL_gR).trans hv_gR
  let ev : B ≃ₕ C := ⟨v, gL, hgL_v, hv_gL⟩
  let eu : A ≃ₕ B :=
    { toFun := u
      invFun := r₁.comp v
      left_inv := by
        change (r₁.comp (v.comp u)).Homotopic (ContinuousMap.id A)
        rw [← he₁]; exact e₁.left_inv
      right_inv :=
        (hgL_gR.symm.comp (ContinuousMap.Homotopic.refl v)).trans hgL_v }
  let ew : C ≃ₕ D :=
    { toFun := w
      invFun := v.comp r₂
      left_inv := hv_gL
      right_inv := by
        change ((w.comp v).comp r₂).Homotopic (ContinuousMap.id D)
        rw [← he₂]; exact e₂.right_inv }
  exact ⟨⟨eu, rfl⟩, ⟨ev, rfl⟩, ⟨ew, rfl⟩⟩

/-- A homotopy equivalence induces a bijection on `π_m` for every `m ≥ 1` and every basepoint. -/
theorem bijective_homotopyGroupMap_of_homotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (x₀ : X) {m : ℕ} (_hm : 1 ≤ m) :
    Function.Bijective
      (HomotopyGroup.map (N := Fin m) e.toFun (rfl : e.toFun x₀ = e.toFun x₀)) :=
  HomotopyGroup.map_bijective_of_homotopyEquiv e x₀

end HomotopyEquivLemmas

/-! ### 3. Adamaszek–Adams Theorem on `VR_<(S¹; r)` -/

section AdamaszekAdams

private lemma areContiguous_homotopicRel_of_eqOn {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {f g : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : AreContiguous f g) {S : Set (Realization K)}
    (hfix : ∀ x ∈ S, ∀ a ∈ x.1.support, f a = g a) :
    f.realizationMap.HomotopicRel g.realizationMap S := by
  have hmem : ∀ (σ : Finset α) (x : AbstractSimplicialComplex.StandardSimplex σ) (t : I),
      AffineMap.lineMap (Finsupp.mapDomain f x.1) (Finsupp.mapDomain g x.1) (t : ℝ) ∈
        convexHull ℝ ((σ.image f ∪ σ.image g).image
          (fun b ↦ Finsupp.single b (1 : ℝ)) : Set _) := by
    intro σ x t
    have hh (h : α → β) (hsub : σ.image h ⊆ σ.image f ∪ σ.image g) :
        Finsupp.mapDomain h x.1 ∈ convexHull ℝ ((σ.image f ∪ σ.image g).image
          (fun b ↦ Finsupp.single b (1 : ℝ)) : Set _) := by
      rw [← AbstractSimplicialComplex.StandardSimplex.map_val x h]
      simpa only [Finset.coe_image] using convexHull_mono
        (Finset.coe_subset.mpr (Finset.image_mono _ hsub))
        (by simpa only [Finset.coe_image] using
          (AbstractSimplicialComplex.StandardSimplex.map x h).2)
    exact (convex_convexHull ℝ _).lineMap_mem (hh f Finset.subset_union_left)
      (hh g Finset.subset_union_right) t.2
  have hcont : ∀ (σ : Finset α) (h : α → β) (b : β),
      Continuous (fun p : I × AbstractSimplicialComplex.StandardSimplex σ ↦
        (AbstractSimplicialComplex.StandardSimplex.map p.2 h).1 b) := fun σ h b ↦
    ((continuous_apply b).comp
      ((continuous_induced_dom
        (f := fun z : AbstractSimplicialComplex.StandardSimplex (σ.image h) ↦ (z.1 : β → ℝ))).comp
        (AbstractSimplicialComplex.StandardSimplex.continuous_map h))).comp continuous_snd
  let H : ∀ σ : Face K,
      (f.realizationMap.comp ⟨K.faceInclusion σ, K.continuous_faceInclusion σ⟩).Homotopy
        (g.realizationMap.comp ⟨K.faceInclusion σ, K.continuous_faceInclusion σ⟩) := fun σ ↦
    { toFun := fun p ↦
        L.faceInclusion ⟨σ.1.image f ∪ σ.1.image g, hfg σ.2⟩
          ⟨_, by simpa only [Finset.coe_image] using hmem σ.1 p.2 p.1⟩
      continuous_toFun :=
        (L.continuous_faceInclusion ⟨σ.1.image f ∪ σ.1.image g, hfg σ.2⟩).comp <|
          continuous_induced_rng.mpr (continuous_pi fun b ↦ by
            have ht : Continuous (fun p : I × AbstractSimplicialComplex.StandardSimplex σ.1 ↦
                (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
            exact (((continuous_const (y := (1 : ℝ))).sub ht).mul (hcont σ.1 f b)).add
              (ht.mul (hcont σ.1 g b)) |>.congr fun p ↦ by
                change (1 - (p.1 : ℝ)) * (p.2.map f).1 b + (p.1 : ℝ) * (p.2.map g).1 b =
                  (AffineMap.lineMap (Finsupp.mapDomain f p.2.1) (Finsupp.mapDomain g p.2.1)
                    (p.1 : ℝ)) b
                simp only [AbstractSimplicialComplex.StandardSimplex.map_val,
                  AffineMap.lineMap_apply_module, Finsupp.add_apply, Finsupp.smul_apply,
                  smul_eq_mul])
      map_zero_left := fun x ↦ Subtype.ext <| by simp [SimplicialMap.realizationMap_val]
      map_one_left := fun x ↦ Subtype.ext <| by simp [SimplicialMap.realizationMap_val] }
  refine ⟨AbstractSimplicialComplex.homotopyRelOfFaces K H
    (fun σ τ x y hxy t ↦ Subtype.ext <| by
      have hval : x.1 = y.1 := by
        simpa only [AbstractSimplicialComplex.faceInclusion_val] using congrArg Subtype.val hxy
      change (L.faceInclusion _ _ : β →₀ ℝ) = (L.faceInclusion _ _ : β →₀ ℝ)
      simp only [AbstractSimplicialComplex.faceInclusion_val]
      exact congrArg
        (fun z ↦ AffineMap.lineMap (Finsupp.mapDomain f z) (Finsupp.mapDomain g z) (t : ℝ))
        hval)
    (fun σ t x hx ↦ Subtype.ext <| by
      have hfg_eq : Finsupp.mapDomain f x.1 = Finsupp.mapDomain g x.1 := by
        dsimp only [Finsupp.mapDomain]
        refine Finsupp.sum_congr fun a ha ↦ ?_
        have hx' : a ∈ (K.faceInclusion σ x).1.support := by
          simpa only [AbstractSimplicialComplex.faceInclusion_val] using ha
        rw [hfix _ hx a hx']
      change (L.faceInclusion _ _ : β →₀ ℝ) = (f.realizationMap (K.faceInclusion σ x) : β →₀ ℝ)
      simp only [AbstractSimplicialComplex.faceInclusion_val, SimplicialMap.realizationMap_val,
        hfg_eq, AffineMap.lineMap_same, AffineMap.const_apply])⟩

private lemma pathConnectedSpace_vietorisRips_unitAddCircle {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr_pos : 0 < r) (hlo : (k : ℝ) / (2 * k + 1) < r) :
    PathConnectedSpace
      (AbstractSimplicialComplex.vietorisRipsComplex UnitAddCircle r hr_pos).Realization := by
  classical
  let K := AbstractSimplicialComplex.vietorisRipsComplex UnitAddCircle r hr_pos
  let v₀ : K.Realization := K.vertex (0 : UnitAddCircle)
  rw [pathConnectedSpace_iff_eq]
  refine ⟨v₀, ?_⟩
  ext p
  simp only [Set.mem_univ, iff_true]
  have hedge : ∀ a b : UnitAddCircle, dist a b < r → Joined (K.vertex a) (K.vertex b) := by
    intro a b hab
    have hface : ({a, b} : Finset UnitAddCircle) ∈ K := by
      rw [AbstractSimplicialComplex.mem_vietorisRipsComplex_iff]
      refine ⟨Finset.insert_nonempty _ _, fun x hx y hy ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simpa using hr_pos
      · exact hab
      · simpa [dist_comm] using hab
      · simpa using hr_pos
    let σ : K.faces := ⟨{a, b}, hface⟩
    have ha_cl : Finsupp.single a (1 : ℝ) ∈
        convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (σ.1 : Set _)) :=
      subset_convexHull ℝ _ ⟨a, Finset.mem_coe.mpr (Finset.mem_insert_self a {b}), rfl⟩
    have hb_cl : Finsupp.single b (1 : ℝ) ∈
        convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (σ.1 : Set _)) :=
      subset_convexHull ℝ _
        ⟨b, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), rfl⟩
    have hline : ∀ t : I, AffineMap.lineMap (Finsupp.single a (1 : ℝ))
        (Finsupp.single b (1 : ℝ)) (t : ℝ) ∈
        convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (σ.1 : Set _)) := fun t ↦
      (convex_convexHull ℝ _).lineMap_mem ha_cl hb_cl ⟨t.2.1, t.2.2⟩
    let γ₀ : C(I, AbstractSimplicialComplex.StandardSimplex σ.1) :=
      { toFun := fun t ↦ ⟨_, by simpa only [Finset.coe_image] using hline t⟩
        continuous_toFun := by
          refine continuous_induced_rng.mpr (continuous_pi fun z ↦ ?_)
          have ht : Continuous (fun t : I ↦ (t : ℝ)) := continuous_subtype_val
          exact (((continuous_const (y := (1 : ℝ))).sub ht).mul
            (continuous_const (y := Finsupp.single a (1 : ℝ) z))).add
            (ht.mul (continuous_const (y := Finsupp.single b (1 : ℝ) z))) |>.congr fun t ↦ by
              change (1 - (t : ℝ)) * Finsupp.single a (1 : ℝ) z +
                (t : ℝ) * Finsupp.single b (1 : ℝ) z =
                (AffineMap.lineMap (Finsupp.single a (1 : ℝ))
                  (Finsupp.single b (1 : ℝ)) (t : ℝ)) z
              simp only [AffineMap.lineMap_apply_module, Finsupp.add_apply, Finsupp.smul_apply,
                smul_eq_mul] }
    let γ : C(I, K.Realization) :=
      (⟨K.faceInclusion σ, K.continuous_faceInclusion σ⟩ :
        C(AbstractSimplicialComplex.StandardSimplex σ.1, K.Realization)).comp γ₀
    refine ⟨{ toFun := γ
              source' := Subtype.ext (by simp [γ, γ₀, AbstractSimplicialComplex.faceInclusion_val])
              target' := Subtype.ext
                (by simp [γ, γ₀, AbstractSimplicialComplex.faceInclusion_val]) }⟩
  have hv_join : ∀ v : UnitAddCircle, Joined v₀ (K.vertex v) := by
    intro v
    obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨L, hLpos, hLt⟩ : ∃ L : ℕ, 1 ≤ L ∧ |t₀| / (L : ℝ) < r := by
      have hk1 : (1 : ℝ) / 3 < r := lt_of_le_of_lt (by
        have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith) hlo
      obtain ⟨L, hL⟩ := exists_nat_gt (|t₀| * 4 + 1)
      refine ⟨max L 1, le_max_right _ _, ?_⟩
      have hL1 : (1 : ℝ) ≤ ((max L 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right L 1
      have hLgt : |t₀| * 4 < ((max L 1 : ℕ) : ℝ) := by
        have : (L : ℝ) ≤ ((max L 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left L 1
        linarith
      calc |t₀| / ((max L 1 : ℕ) : ℝ) < 1 / 4 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith
        _ < 1 / 3 := by norm_num
        _ < r := hk1
    let y : ℕ → UnitAddCircle := fun ℓ ↦ (((ℓ : ℝ) / (L : ℝ) * t₀ : ℝ) : UnitAddCircle)
    have hy0 : K.vertex (y 0) = v₀ := by simp [y, v₀]
    have hyL : K.vertex (y L) = K.vertex (t₀ : UnitAddCircle) := by
      have hL0 : (L : ℝ) ≠ 0 := by positivity
      simp [y, hL0]
    have hstep : ∀ ℓ : ℕ, Joined v₀ (K.vertex (y ℓ)) := by
      intro ℓ
      induction ℓ with
      | zero => rw [hy0]
      | succ ℓ ih =>
        refine ih.trans (hedge (y ℓ) (y (ℓ + 1)) ?_)
        have hsub : ((ℓ : ℝ) / (L : ℝ) * t₀) - (((ℓ + 1 : ℕ) : ℝ) / (L : ℝ) * t₀) =
            -(t₀ / (L : ℝ)) := by
          push_cast; ring
        obtain ⟨m₀, hm0, _, hm_min⟩ := unitAddCircle_dist_attained
          ((ℓ : ℝ) / (L : ℝ) * t₀) (((ℓ + 1 : ℕ) : ℝ) / (L : ℝ) * t₀)
        have h0 := hm_min 0
        rw [Int.cast_zero, sub_zero, hsub, abs_neg, abs_div, Nat.abs_cast] at h0
        rw [hsub] at hm0
        exact lt_of_le_of_lt (by simpa only [y] using hm0.trans_le h0) hLt
    rw [← hyL]
    exact hstep L
  have hsupp_ne : p.1.support.Nonempty := (K.isRelLowerSet_faces (K.support_mem p)).1
  obtain ⟨v, hv⟩ := hsupp_ne
  have hp_cl := K.mem_convexHull_carrier p
  simp only [Finset.coe_image] at hp_cl
  have hv_cl : Finsupp.single v (1 : ℝ) ∈
      convexHull ℝ ((fun w ↦ Finsupp.single w (1 : ℝ)) '' ↑(K.carrier p).1) :=
    subset_convexHull ℝ _ ⟨v, (K.carrier_val p).symm ▸ hv, rfl⟩
  have hline_p : ∀ t : I, AffineMap.lineMap (Finsupp.single v (1 : ℝ)) p.1 (t : ℝ) ∈
      convexHull ℝ ((fun w ↦ Finsupp.single w (1 : ℝ)) '' ↑(K.carrier p).1) := fun t ↦
    (convex_convexHull ℝ _).lineMap_mem hv_cl hp_cl ⟨t.2.1, t.2.2⟩
  let γp₀ : C(I, AbstractSimplicialComplex.StandardSimplex (K.carrier p).1) :=
    { toFun := fun t ↦ ⟨_, by simpa only [Finset.coe_image] using hline_p t⟩
      continuous_toFun := by
        refine continuous_induced_rng.mpr (continuous_pi fun z ↦ ?_)
        have ht : Continuous (fun t : I ↦ (t : ℝ)) := continuous_subtype_val
        exact (((continuous_const (y := (1 : ℝ))).sub ht).mul
          (continuous_const (y := Finsupp.single v (1 : ℝ) z))).add
          (ht.mul (continuous_const (y := p.1 z))) |>.congr fun t ↦ by
            change (1 - (t : ℝ)) * Finsupp.single v (1 : ℝ) z + (t : ℝ) * p.1 z =
              (AffineMap.lineMap (Finsupp.single v (1 : ℝ)) p.1 (t : ℝ)) z
            simp only [AffineMap.lineMap_apply_module, Finsupp.add_apply, Finsupp.smul_apply,
              smul_eq_mul] }
  let γp : C(I, K.Realization) :=
    (⟨K.faceInclusion (K.carrier p), K.continuous_faceInclusion (K.carrier p)⟩ :
      C(AbstractSimplicialComplex.StandardSimplex (K.carrier p).1, K.Realization)).comp γp₀
  have hp_join : Joined (K.vertex v) p :=
    ⟨{ toFun := γp
       source' := Subtype.ext (by simp [γp, γp₀, AbstractSimplicialComplex.faceInclusion_val])
       target' := Subtype.ext (by simp [γp, γp₀, AbstractSimplicialComplex.faceInclusion_val]) }⟩
  exact (hv_join v).trans hp_join

private lemma grid_inclusion_homotopyEquiv {k N₀ M : ℕ} (hk : 1 ≤ k) (hN₀ : 1 ≤ N₀)
    (hM : 1 ≤ M) {r₀ δ₀ s' : ℝ} (hr₀ : 0 < r₀) (hδ₀ : 0 < δ₀) (hN₀δ : 1 / (N₀ : ℝ) < δ₀)
    (hlo : (k : ℝ) / (2 * k + 1) < r₀ - δ₀) (hr₀s : r₀ ≤ s')
    (hr₀δ_hi : r₀ + δ₀ < (k + 1 : ℝ) / (2 * k + 3))
    (hsr : s' < (k + 1 : ℝ) / (2 * k + 3)) :
    let N := M * N₀
    let i := AbstractSimplicialComplex.vietorisRipsSetInclusion
      (circleGrid_subset_mul hN₀ hM) r₀ hr₀
    let j := AbstractSimplicialComplex.vietorisRipsInclusion (circleGrid N)
      hr₀ (lt_of_lt_of_le hr₀ hr₀s) hr₀s
    ∃ e : (AbstractSimplicialComplex.vietorisRipsComplex (circleGrid N₀) r₀ hr₀).Realization ≃ₕ
        (AbstractSimplicialComplex.vietorisRipsComplex (circleGrid N) s'
          (lt_of_lt_of_le hr₀ hr₀s)).Realization,
      e.toFun = (j.comp i).realizationMap := by
  classical
  let N := M * N₀
  have hN : 1 ≤ N := Nat.mul_pos hM hN₀
  have hr₀δ : 0 < r₀ + δ₀ := add_pos hr₀ hδ₀
  have hs' : 0 < s' := lt_of_lt_of_le hr₀ hr₀s
  let umax : ℝ := max (r₀ + δ₀) s'
  have humax_hi : umax < (k + 1 : ℝ) / (2 * k + 3) := max_lt hr₀δ_hi hsr
  have hceil_bound : ∀ {N' : ℕ} {s : ℝ}, N₀ ≤ N' → r₀ ≤ s → s ≤ umax →
      (k : ℝ) / (2 * k + 1) < ((Nat.ceil ((N' : ℝ) * s) - 1 : ℕ) : ℝ) / (N' : ℝ) ∧
        ((Nat.ceil ((N' : ℝ) * s) - 1 : ℕ) : ℝ) / (N' : ℝ) < (k + 1 : ℝ) / (2 * k + 3) := by
    intro N' s hNN' hrs hss
    have hN'0 : 1 ≤ N' := le_trans hN₀ hNN'
    have hN'pos : (0 : ℝ) < N' := by positivity
    have h1N' : 1 / (N' : ℝ) < δ₀ := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hNN')) hN₀δ
    have hs_pos : 0 < s := lt_of_lt_of_le hr₀ hrs
    have hNs1 : 1 ≤ Nat.ceil ((N' : ℝ) * s) :=
      Nat.one_le_ceil_iff.mpr (mul_pos hN'pos hs_pos)
    have hle_ceil := Nat.le_ceil ((N' : ℝ) * s)
    have hceil_lt := Nat.ceil_lt_add_one (mul_nonneg hN'pos.le hs_pos.le)
    have hcast : ((Nat.ceil ((N' : ℝ) * s) - 1 : ℕ) : ℝ) =
        (Nat.ceil ((N' : ℝ) * s) : ℝ) - 1 := by
      rw [Nat.cast_sub hNs1, Nat.cast_one]
    rw [hcast]
    constructor
    · have h1 : s - 1 / (N' : ℝ) ≤ ((Nat.ceil ((N' : ℝ) * s) : ℝ) - 1) / (N' : ℝ) :=
        (le_div_iff₀ hN'pos).mpr
          (by rw [sub_mul, one_div_mul_cancel hN'pos.ne']; linarith)
      linarith
    · have h2 : ((Nat.ceil ((N' : ℝ) * s) : ℝ) - 1) / (N' : ℝ) < s := by
        rw [div_lt_iff₀ hN'pos]; linarith
      linarith
  have hgrid_heq : ∀ {N' : ℕ} {s₁ s₂ : ℝ} (hNN' : N₀ ≤ N') (hs₁ : r₀ ≤ s₁) (hle : s₁ ≤ s₂)
      (hs₂ : s₂ ≤ umax),
      ∃ e : (AbstractSimplicialComplex.vietorisRipsComplex (circleGrid N') s₁
          (lt_of_lt_of_le hr₀ hs₁)).Realization ≃ₕ
          (AbstractSimplicialComplex.vietorisRipsComplex (circleGrid N') s₂
            (lt_of_lt_of_le (lt_of_lt_of_le hr₀ hs₁) hle)).Realization,
        e.toFun = (AbstractSimplicialComplex.vietorisRipsInclusion (circleGrid N')
          (lt_of_lt_of_le hr₀ hs₁) (lt_of_lt_of_le (lt_of_lt_of_le hr₀ hs₁) hle)
          hle).realizationMap := by
    intro N' s₁ s₂ hNN' hs₁ hle hs₂
    have hN' : 1 ≤ N' := le_trans hN₀ hNN'
    have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hr₀ hs₁
    have hs₂_pos : 0 < s₂ := lt_of_lt_of_le hs₁_pos hle
    let d₁ := Nat.ceil ((N' : ℝ) * s₁) - 1
    let d₂ := Nat.ceil ((N' : ℝ) * s₂) - 1
    have hd12 : d₁ ≤ d₂ := Nat.sub_le_sub_right
      (Nat.ceil_mono (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N'))) 1
    obtain ⟨hb1_lo, _⟩ := hceil_bound hNN' hs₁ (hle.trans hs₂)
    obtain ⟨_, hb2_hi⟩ := hceil_bound hNN' (hs₁.trans hle) hs₂
    obtain ⟨e_graph, he_graph⟩ := homotopyEquiv_inclusion_cyclicPowerGraph hk hN' hd12 hb1_lo hb2_hi
    let h₁ := gridToVRHomeomorph hN' hs₁_pos
    let h₂ := gridToVRHomeomorph hN' hs₂_pos
    refine ⟨(h₁.symm.toHomotopyEquiv.trans e_graph).trans h₂.toHomotopyEquiv, ?_⟩
    have hnat := gridToVR_natural hN' hs₁_pos hs₂_pos hle
    ext x v
    change (h₂ (e_graph (h₁.symm x))).1 v = _
    have hx : h₂ (e_graph (h₁.symm x)) =
        (gridToVR hN' hs₂_pos).realizationMap (e_graph.toFun (h₁.symm x)) :=
      gridToVRHomeomorph_apply hN' hs₂_pos _
    rw [hx, he_graph]
    have h1 := congrArg (fun f : C(_, _) ↦ (f (h₁.symm x)).1 v) hnat
    have h2 : (gridToVR hN' hs₁_pos).realizationMap (h₁.symm x) = x := by
      have := h₁.apply_symm_apply x
      simpa only [h₁, gridToVRHomeomorph_apply] using this
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply] at h1
    simpa [h2] using h1.symm
  let C_N₀ := circleGrid N₀
  let C_N := circleGrid N
  have hsub : C_N₀ ⊆ C_N := circleGrid_subset_mul hN₀ hM
  have hp_exists : ∀ y : C_N, ∃ x : C_N₀, (y.1 ∈ C_N₀ → x.1 = y.1) ∧
      dist y.1 x.1 ≤ 1 / (2 * (N₀ : ℝ)) := fun y ↦ by
    by_cases hy : y.1 ∈ C_N₀
    · exact ⟨⟨y.1, hy⟩, fun _ ↦ rfl, by rw [dist_self]; positivity⟩
    · obtain ⟨x, hx, hdx⟩ := exists_dist_circleGrid_le hN₀ y.1
      exact ⟨⟨x, hx⟩, fun h ↦ absurd h hy, hdx⟩
  let p_fun : C_N → C_N₀ := fun y ↦ Classical.choose (hp_exists y)
  have hp_spec : ∀ y : C_N, (y.1 ∈ C_N₀ → (p_fun y).1 = y.1) ∧
      dist y.1 (p_fun y).1 ≤ 1 / (2 * (N₀ : ℝ)) := fun y ↦
    Classical.choose_spec (hp_exists y)
  have hp_dist : ∀ y : C_N, dist y.1 (p_fun y).1 < δ₀ / 2 := fun y ↦ by
    have h1 := (hp_spec y).2
    have h2 : 1 / (2 * (N₀ : ℝ)) < δ₀ / 2 := by
      have : 1 / (2 * (N₀ : ℝ)) = (1 / (N₀ : ℝ)) / 2 := by ring
      linarith
    exact lt_of_le_of_lt h1 h2
  let pBar : SimplicialMap
      (AbstractSimplicialComplex.vietorisRipsComplex C_N r₀ hr₀).toPreAbstractSimplicialComplex
      (AbstractSimplicialComplex.vietorisRipsComplex C_N₀ (r₀ + δ₀)
        hr₀δ).toPreAbstractSimplicialComplex :=
    { toFun := p_fun
      map_face' := fun σ hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.mem_vietorisRipsComplex_iff] at hσ ⊢
        refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hb
        have h12 : dist y₁.1 y₂.1 < r₀ := by simpa only [Subtype.dist_eq] using hσ.2 y₁ hy₁ y₂ hy₂
        have hd1 : dist (p_fun y₁).1 y₁.1 < δ₀ / 2 := by rw [dist_comm]; exact hp_dist y₁
        have hd2 : dist y₂.1 (p_fun y₂).1 < δ₀ / 2 := hp_dist y₂
        change dist (p_fun y₁).1 (p_fun y₂).1 < r₀ + δ₀
        linarith [dist_triangle4 (p_fun y₁).1 y₁.1 y₂.1 (p_fun y₂).1] }
  let u := (AbstractSimplicialComplex.vietorisRipsSetInclusion hsub r₀ hr₀).realizationMap
  let u' := (AbstractSimplicialComplex.vietorisRipsSetInclusion hsub (r₀ + δ₀) hr₀δ).realizationMap
  have hcomp_1 : pBar.realizationMap.comp u =
      (AbstractSimplicialComplex.vietorisRipsInclusion C_N₀ hr₀ hr₀δ
        (le_add_of_nonneg_right hδ₀.le)).realizationMap := by
    rw [← SimplicialMap.realizationMap_comp]
    congr 1
    refine DFunLike.ext _ _ fun x ↦ ?_
    simp only [SimplicialMap.comp_apply, AbstractSimplicialComplex.vietorisRipsSetInclusion_apply,
      AbstractSimplicialComplex.vietorisRipsInclusion_apply]
    exact Subtype.ext ((hp_spec ⟨x.1, hsub x.2⟩).1 x.2)
  have hcontig : AreContiguous
      ((AbstractSimplicialComplex.vietorisRipsSetInclusion hsub (r₀ + δ₀) hr₀δ).comp pBar)
      (AbstractSimplicialComplex.vietorisRipsInclusion C_N hr₀ hr₀δ
        (le_add_of_nonneg_right hδ₀.le)) := by
    intro σ hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_vietorisRipsComplex_iff] at hσ ⊢
    refine ⟨Finset.union_nonempty.mpr (Or.inl (hσ.1.image _)), fun a ha b hb ↦ ?_⟩
    have htri : ∀ z ∈ σ.image ((AbstractSimplicialComplex.vietorisRipsSetInclusion hsub (r₀ + δ₀)
        hr₀δ).comp pBar) ∪ σ.image (AbstractSimplicialComplex.vietorisRipsInclusion C_N hr₀ hr₀δ
        (le_add_of_nonneg_right hδ₀.le)), ∃ w ∈ σ, dist z.1 w.1 < δ₀ / 2 := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz1
        refine ⟨y, hy, ?_⟩
        rw [SimplicialMap.comp_apply, dist_comm]
        exact hp_dist y
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz2
        simp only [AbstractSimplicialComplex.vietorisRipsInclusion_apply]
        exact ⟨y, hy, by rw [dist_self]; positivity⟩
    obtain ⟨w₁, hw₁, hd1⟩ := htri a ha
    obtain ⟨w₂, hw₂, hd2⟩ := htri b hb
    have h12 : dist w₁.1 w₂.1 < r₀ := by simpa only [Subtype.dist_eq] using hσ.2 w₁ hw₁ w₂ hw₂
    change dist a.1 b.1 < r₀ + δ₀
    linarith [dist_triangle4 a.1 w₁.1 w₂.1 b.1, dist_comm b.1 w₂.1]
  have hN_ge : N₀ ≤ N := Nat.le_mul_of_pos_left N₀ hM
  obtain ⟨eA, heA⟩ := hgrid_heq (le_refl N₀) le_rfl (le_add_of_nonneg_right hδ₀.le)
    (le_max_left _ _)
  obtain ⟨eB, heB⟩ := hgrid_heq hN_ge le_rfl (le_add_of_nonneg_right hδ₀.le)
    (le_max_left _ _)
  have heqA : pBar.realizationMap.comp u = eA.toFun := hcomp_1.trans heA.symm
  have hhomB : (u'.comp pBar.realizationMap).Homotopic eB.toFun := by
    rw [heB, ← SimplicialMap.realizationMap_comp]
    exact hcontig.homotopic_realizationMap
  let eB' : _ ≃ₕ _ := ⟨u'.comp pBar.realizationMap, eB.invFun,
    ((ContinuousMap.Homotopic.refl eB.invFun).comp hhomB).trans eB.left_inv,
    (hhomB.comp (ContinuousMap.Homotopic.refl eB.invFun)).trans eB.right_inv⟩
  obtain ⟨⟨eu, heu⟩, _, _⟩ :=
    homotopyEquiv_of_two_out_of_six u pBar.realizationMap u' eA heqA.symm eB' rfl
  obtain ⟨es', hes'⟩ := hgrid_heq hN_ge le_rfl hr₀s (le_max_right _ _)
  refine ⟨eu.trans es', ?_⟩
  change es'.toFun.comp eu.toFun = _
  rw [hes', heu, ← SimplicialMap.realizationMap_comp]

/-- **Adamaszek–Adams theorem**: for every integer `k ≥ 1` and every real `r` with
`k / (2k + 1) < r < (k + 1) / (2k + 3)`, the weak geometric realization `|VR_<(S¹; r)|`
is homotopy equivalent to `TopCat.sphere.{u} (2 * k + 1)`. -/
theorem vietorisRips_unitAddCircle_homotopyEquiv_sphere {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hlo : (k : ℝ) / (2 * k + 1) < r) (hhi : r < (k + 1 : ℝ) / (2 * k + 3)) :
    Nonempty ((AbstractSimplicialComplex.vietorisRipsComplex UnitAddCircle r
      (lt_trans (div_pos (Nat.cast_pos.mpr hk) (by positivity)) hlo)).Realization ≃ₕ
        TopCat.sphere.{u} (2 * k + 1)) := by
  classical
  have hr_pos : 0 < r := lt_trans (div_pos (Nat.cast_pos.mpr hk) (by positivity)) hlo
  let r₀ : ℝ := ((k : ℝ) / (2 * k + 1) + r) / 2
  have hr₀_lo : (k : ℝ) / (2 * k + 1) < r₀ := by simp only [r₀]; linarith
  have hr₀_r : r₀ < r := by simp only [r₀]; linarith
  have hr₀_pos : 0 < r₀ := lt_trans (div_pos (Nat.cast_pos.mpr hk) (by positivity)) hr₀_lo
  let δ₀ : ℝ := min (r₀ - (k : ℝ) / (2 * k + 1)) (r - r₀) / 2
  have hδ₀_pos : 0 < δ₀ := by
    simp only [δ₀]; exact div_pos (lt_min (sub_pos.mpr hr₀_lo) (sub_pos.mpr hr₀_r)) two_pos
  have hlo_sub : (k : ℝ) / (2 * k + 1) < r₀ - δ₀ := by
    have : δ₀ ≤ (r₀ - (k : ℝ) / (2 * k + 1)) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    linarith
  have hhi_add : r₀ + δ₀ < r := by
    have : δ₀ ≤ (r - r₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
    linarith
  obtain ⟨N₀_raw, hN₀_gt⟩ := exists_nat_gt (1 / δ₀)
  let N₀ : ℕ := max N₀_raw 1
  have hN₀ : 1 ≤ N₀ := le_max_right _ _
  have hN₀δ : 1 / (N₀ : ℝ) < δ₀ := by
    have hle : (N₀_raw : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_max_left N₀_raw 1
    have hlt : 1 / δ₀ < (N₀ : ℝ) := lt_of_lt_of_le hN₀_gt hle
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < N₀)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hδ₀_pos).mp hlt)
  let K := AbstractSimplicialComplex.vietorisRipsComplex UnitAddCircle r hr_pos
  let K₀ := AbstractSimplicialComplex.vietorisRipsComplex (circleGrid N₀) r₀ hr₀_pos
  let x₀ : circleGrid N₀ := ⟨circleGridEmbed N₀ ⟨0, hN₀⟩, ⟨0, hN₀⟩, rfl⟩
  let v₀ : K₀.Realization := K₀.vertex x₀
  let ι₀Simp : SimplicialMap K₀.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    (AbstractSimplicialComplex.vietorisRipsSubtypeInclusion (circleGrid N₀) r hr_pos).comp
      (AbstractSimplicialComplex.vietorisRipsInclusion (circleGrid N₀) hr₀_pos hr_pos hr₀_r.le)
  let ι₀ : C(K₀.Realization, K.Realization) := ι₀Simp.realizationMap
  have hK_pc : PathConnectedSpace K.Realization :=
    pathConnectedSpace_vietorisRips_unitAddCircle hk hr_pos hlo
  have hd₀_bounds :
      (k : ℝ) / (2 * k + 1) < ((Nat.ceil ((N₀ : ℝ) * r₀) - 1 : ℕ) : ℝ) / (N₀ : ℝ) ∧
        ((Nat.ceil ((N₀ : ℝ) * r₀) - 1 : ℕ) : ℝ) / (N₀ : ℝ) < (k + 1 : ℝ) / (2 * k + 3) := by
    have hN₀pos : (0 : ℝ) < N₀ := by positivity
    have hNs1 : 1 ≤ Nat.ceil ((N₀ : ℝ) * r₀) := Nat.one_le_ceil_iff.mpr (mul_pos hN₀pos hr₀_pos)
    have hle_ceil := Nat.le_ceil ((N₀ : ℝ) * r₀)
    have hceil_lt := Nat.ceil_lt_add_one (mul_nonneg hN₀pos.le hr₀_pos.le)
    rw [Nat.cast_sub hNs1, Nat.cast_one]
    constructor
    · have : r₀ - 1 / (N₀ : ℝ) ≤ ((Nat.ceil ((N₀ : ℝ) * r₀) : ℝ) - 1) / (N₀ : ℝ) :=
        (le_div_iff₀ hN₀pos).mpr
          (by rw [sub_mul, one_div_mul_cancel hN₀pos.ne']; linarith)
      linarith
    · have : ((Nat.ceil ((N₀ : ℝ) * r₀) : ℝ) - 1) / (N₀ : ℝ) < r₀ := by
        rw [div_lt_iff₀ hN₀pos]; linarith
      linarith [hhi_add.trans hhi]
  obtain ⟨e_graph0⟩ := cliqueComplex_cyclicPowerGraph_homotopyEquiv_sphere.{0} hk hN₀
    hd₀_bounds.1 hd₀_bounds.2
  let e_K₀_sph : K₀.Realization ≃ₕ TopCat.sphere.{0} (2 * k + 1) :=
    (gridToVRHomeomorph hN₀ hr₀_pos).symm.toHomotopyEquiv.trans e_graph0
  have hK₀_pc : PathConnectedSpace K₀.Realization := by
    have hconn : TopologicalSpace.IsConnBelow 1 (TopCat.sphere.{0} (2 * k + 1)) := by
      let E := EuclideanSpace ℝ (Fin (2 * k + 2))
      have hfin : Module.finrank ℝ E = (2 * k + 1) + 1 := by simp [E]
      let e_ulift : TopCat.sphere.{0} (2 * k + 1) ≃ₜ sphere (0 : E) 1 := Homeomorph.ulift
      rw [TopologicalSpace.IsConnBelow.homeomorph_iff e_ulift 1]
      refine ⟨(NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype, fun x j hj ↦ ?_⟩
      exact TauCeti.subsingleton_homotopyGroup_sphere_of_lt hfin
        (by simpa [Nat.card_fin] using lt_of_lt_of_le hj (by omega : 1 ≤ 2 * k + 1)) x
    exact ((TopologicalSpace.isConnBelow_one_iff K₀.Realization).mp
      ((TopologicalSpace.IsConnBelow.homotopyEquiv_iff e_K₀_sph 1).mpr hconn)).2
  have hstep2 : ∀ (M : ℕ) (hM : 1 ≤ M) {s' : ℝ} (hs' : r₀ ≤ s')
      (hsr : s' < (k + 1 : ℝ) / (2 * k + 3)),
      ∃ e : K₀.Realization ≃ₕ (AbstractSimplicialComplex.vietorisRipsComplex
        (circleGrid (M * N₀)) s' (lt_of_lt_of_le hr₀_pos hs')).Realization,
        e.toFun = ((AbstractSimplicialComplex.vietorisRipsInclusion (circleGrid (M * N₀)) hr₀_pos
          (lt_of_lt_of_le hr₀_pos hs') hs').comp
          (AbstractSimplicialComplex.vietorisRipsSetInclusion (circleGrid_subset_mul hN₀ hM) r₀
            hr₀_pos)).realizationMap :=
    fun M hM s' hs' hsr ↦ grid_inclusion_homotopyEquiv hk hN₀ hM hr₀_pos hδ₀_pos hN₀δ hlo_sub
      hs' (hhi_add.trans hhi) hsr
  have hretract_approx :
      ∀ {F : Finset UnitAddCircle} (hCF : circleGrid N₀ ⊆ (F : Set UnitAddCircle))
        {s : ℝ} (hs0 : r₀ < s) (hsr : s < r),
      ∃ (M : ℕ) (hM : 1 ≤ M) (δ : ℝ) (hδ : 0 < δ) (hsδ : s + δ < r)
        (fBar : SimplicialMap
          (AbstractSimplicialComplex.vietorisRipsComplex
            ((F ∪ (Finset.univ : Finset (Fin (M * N₀))).image (circleGridEmbed (M * N₀)) :
              Finset UnitAddCircle) : Set UnitAddCircle)
            s (lt_trans hr₀_pos hs0)).toPreAbstractSimplicialComplex
          (AbstractSimplicialComplex.vietorisRipsComplex (circleGrid (M * N₀)) (s + δ)
            (add_pos (lt_trans hr₀_pos hs0) hδ)).toPreAbstractSimplicialComplex),
        (∀ x : circleGrid N₀,
          fBar ⟨x.1, Finset.mem_coe.mpr (Finset.mem_union_right F (by
            obtain ⟨i, hi⟩ := circleGrid_subset_mul hN₀ hM x.2
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))⟩ =
          ⟨x.1, circleGrid_subset_mul hN₀ hM x.2⟩) ∧
        AreContiguous
          ((AbstractSimplicialComplex.vietorisRipsSetInclusion
            (fun y hy ↦ Finset.mem_coe.mpr (Finset.mem_union_right F (by
              obtain ⟨i, hi⟩ := hy
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)))
            (s + δ) (add_pos (lt_trans hr₀_pos hs0) hδ)).comp fBar)
          (AbstractSimplicialComplex.vietorisRipsInclusion _ (lt_trans hr₀_pos hs0)
            (add_pos (lt_trans hr₀_pos hs0) hδ) (le_add_of_nonneg_right hδ.le)) := by
    intro F hCF s hs0 hsr
    let δ : ℝ := (r - s) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    have hsδ : s + δ < r := by simp only [δ]; linarith
    obtain ⟨M_raw, hMgt⟩ := exists_nat_gt (1 / (N₀ : ℝ) / δ)
    let M : ℕ := max M_raw 1
    have hM : 1 ≤ M := le_max_right _ _
    let N := M * N₀
    have hN : 1 ≤ N := Nat.mul_pos hM hN₀
    have hNδ : 1 / (N : ℝ) < δ := by
      have h1 : (1 : ℝ) / δ < (M : ℝ) * (N₀ : ℝ) := by
        have hMge : (M_raw : ℝ) ≤ M := by exact_mod_cast le_max_left M_raw 1
        have hlt : 1 / (N₀ : ℝ) / δ < M := lt_of_lt_of_le hMgt hMge
        have hN₀p : (0 : ℝ) < N₀ := by positivity
        rw [div_lt_iff₀ hδ, div_lt_iff₀ hN₀p] at hlt
        rw [div_lt_iff₀ hδ]
        linarith
      rw [div_lt_iff₀ (by positivity)]
      push_cast [N]
      linarith [(div_lt_iff₀ hδ).mp h1]
    let C_N := circleGrid N
    let F' : Finset UnitAddCircle := F ∪ (Finset.univ : Finset (Fin N)).image (circleGridEmbed N)
    have hC_N_eq : (F' : Set UnitAddCircle) = (F : Set UnitAddCircle) ∪ C_N := by
      ext z
      simp only [F', C_N, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_union, Set.mem_range, circleGrid_def]
    have hF'sub : ∀ y ∈ C_N, y ∈ (F' : Set UnitAddCircle) := fun y hy ↦
      by rw [hC_N_eq]; exact Or.inr hy
    have hf_ex : ∀ y : ↥(F' : Set UnitAddCircle), ∃ z : C_N, (y.1 ∈ C_N → z.1 = y.1) ∧
        dist y.1 z.1 ≤ 1 / (2 * (N : ℝ)) := fun y ↦ by
      by_cases hy : y.1 ∈ C_N
      · exact ⟨⟨y.1, hy⟩, fun _ ↦ rfl, by rw [dist_self]; positivity⟩
      · obtain ⟨z, hz, hdz⟩ := exists_dist_circleGrid_le hN y.1
        exact ⟨⟨z, hz⟩, fun h ↦ absurd h hy, hdz⟩
    let f_fun : ↥(F' : Set UnitAddCircle) → C_N := fun y ↦ Classical.choose (hf_ex y)
    have hf_spec : ∀ y : ↥(F' : Set UnitAddCircle), (y.1 ∈ C_N → (f_fun y).1 = y.1) ∧
        dist y.1 (f_fun y).1 ≤ 1 / (2 * (N : ℝ)) := fun y ↦
      Classical.choose_spec (hf_ex y)
    have hf_dist : ∀ y : ↥(F' : Set UnitAddCircle), dist y.1 (f_fun y).1 < δ / 2 := fun y ↦ by
      have h1 := (hf_spec y).2
      have h2 : 1 / (2 * (N : ℝ)) < δ / 2 := by
        have : 1 / (2 * (N : ℝ)) = (1 / (N : ℝ)) / 2 := by ring
        linarith
      exact lt_of_le_of_lt h1 h2
    have hs_pos : 0 < s := lt_trans hr₀_pos hs0
    let fBar : SimplicialMap
        (AbstractSimplicialComplex.vietorisRipsComplex (F' : Set UnitAddCircle) s
          hs_pos).toPreAbstractSimplicialComplex
        (AbstractSimplicialComplex.vietorisRipsComplex C_N (s + δ)
          (add_pos hs_pos hδ)).toPreAbstractSimplicialComplex :=
      { toFun := f_fun
        map_face' := fun σ hσ ↦ by
          rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            AbstractSimplicialComplex.mem_vietorisRipsComplex_iff] at hσ ⊢
          refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
          obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hb
          have h12 : dist y₁.1 y₂.1 < s := by
            simpa only [Subtype.dist_eq] using hσ.2 y₁ hy₁ y₂ hy₂
          have hd1 : dist (f_fun y₁).1 y₁.1 < δ / 2 := by rw [dist_comm]; exact hf_dist y₁
          have hd2 : dist y₂.1 (f_fun y₂).1 < δ / 2 := hf_dist y₂
          change dist (f_fun y₁).1 (f_fun y₂).1 < s + δ
          linarith [dist_triangle4 (f_fun y₁).1 y₁.1 y₂.1 (f_fun y₂).1] }
    have hcont : AreContiguous
        ((AbstractSimplicialComplex.vietorisRipsSetInclusion hF'sub (s + δ)
          (add_pos hs_pos hδ)).comp fBar)
        (AbstractSimplicialComplex.vietorisRipsInclusion (F' : Set UnitAddCircle) hs_pos
          (add_pos hs_pos hδ) (le_add_of_nonneg_right hδ.le)) := by
      intro σ hσ
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        AbstractSimplicialComplex.mem_vietorisRipsComplex_iff] at hσ ⊢
      refine ⟨Finset.union_nonempty.mpr (Or.inl (hσ.1.image _)), fun a ha b hb ↦ ?_⟩
      have htri : ∀ z ∈ σ.image ((AbstractSimplicialComplex.vietorisRipsSetInclusion hF'sub
          (s + δ) (add_pos hs_pos hδ)).comp fBar) ∪
          σ.image (AbstractSimplicialComplex.vietorisRipsInclusion (F' : Set UnitAddCircle)
            hs_pos (add_pos hs_pos hδ) (le_add_of_nonneg_right hδ.le)),
          ∃ w ∈ σ, dist z.1 w.1 < δ / 2 := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz1
          refine ⟨y, hy, ?_⟩
          rw [SimplicialMap.comp_apply, dist_comm]
          exact hf_dist y
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz2
          simp only [AbstractSimplicialComplex.vietorisRipsInclusion_apply]
          exact ⟨y, hy, by rw [dist_self]; positivity⟩
      obtain ⟨w₁, hw₁, hd1⟩ := htri a ha
      obtain ⟨w₂, hw₂, hd2⟩ := htri b hb
      have h12 : dist w₁.1 w₂.1 < s := by simpa only [Subtype.dist_eq] using hσ.2 w₁ hw₁ w₂ hw₂
      change dist a.1 b.1 < s + δ
      linarith [dist_triangle4 a.1 w₁.1 w₂.1 b.1, dist_comm b.1 w₂.1]
    exact ⟨M, hM, δ, hδ, hsδ, fBar, fun x ↦ Subtype.ext ((hf_spec ⟨x.1,
      Finset.mem_coe.mpr (Finset.mem_union_right F (by
        obtain ⟨i, hi⟩ := circleGrid_subset_mul hN₀ hM x.2
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))⟩).1
      (circleGrid_subset_mul hN₀ hM x.2)), hcont⟩
  have hw_bij : ∀ m : ℕ, Function.Bijective
      (HomotopyGroup.map (N := Fin (m + 1)) ι₀ (rfl : ι₀ v₀ = ι₀ v₀)) := by
    intro m
    let B₀ : Finset UnitAddCircle := (Finset.univ : Finset (Fin N₀)).image (circleGridEmbed N₀)
    have hB₀_eq : (B₀ : Set UnitAddCircle) = circleGrid N₀ := by
      ext z
      simp only [B₀, Finset.coe_image, Finset.coe_univ, Set.image_univ, circleGrid_def]
    have hi_vr_inj : ∀ (E : Finset UnitAddCircle) {t : ℝ} (ht0 : 0 < t) (htr : t < r),
        Function.Injective ((AbstractSimplicialComplex.vietorisRipsSubtypeInclusion
          (E : Set UnitAddCircle) r hr_pos).comp
          (AbstractSimplicialComplex.vietorisRipsInclusion (E : Set UnitAddCircle)
            ht0 hr_pos htr.le)).realizationMap := by
      intro E t ht0 htr
      have htE : AbstractSimplicialComplex.vietorisRipsComplex (E : Set UnitAddCircle) t ht0 ≤
          K.restrict (E : Set UnitAddCircle) := fun τ hτ ↦ by
        change τ ∈ (K.restrict (E : Set UnitAddCircle)).toPreAbstractSimplicialComplex
        rw [AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex,
          PreAbstractSimplicialComplex.mem_restrict_iff,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.mem_vietorisRipsComplex_iff]
        change τ ∈ AbstractSimplicialComplex.vietorisRipsComplex (E : Set UnitAddCircle) t ht0
          at hτ
        rw [AbstractSimplicialComplex.mem_vietorisRipsComplex_iff] at hτ
        refine ⟨hτ.1.image _, fun a ha b hb ↦ ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
        exact lt_trans (by simpa only [Subtype.dist_eq] using hτ.2 u hu v hv) htr
      have hι := (isClosedEmbedding_realizationMap_restrict (E : Set UnitAddCircle) htE).1
      have heq_f : ((AbstractSimplicialComplex.vietorisRipsSubtypeInclusion
            (E : Set UnitAddCircle) r hr_pos).comp
            (AbstractSimplicialComplex.vietorisRipsInclusion (E : Set UnitAddCircle)
              ht0 hr_pos htr.le)).realizationMap =
          ({ toFun := Subtype.val
             map_face' := fun σ hσ ↦ K.mem_toPreAbstractSimplicialComplex.mpr
               (by convert (AbstractSimplicialComplex.mem_restrict_iff K
                 (E : Set UnitAddCircle) σ).mp (htE hσ)) } :
            SimplicialMap _ K.toPreAbstractSimplicialComplex).realizationMap :=
        congrArg SimplicialMap.realizationMap (DFunLike.ext _ _ fun _ ↦ by
          simp only [SimplicialMap.comp_apply,
            AbstractSimplicialComplex.vietorisRipsSubtypeInclusion_apply,
            AbstractSimplicialComplex.vietorisRipsInclusion_apply]
          rfl)
      rw [heq_f]
      exact hι.injective
    constructor
    · -- Injectivity on π_{m+1}
      intro a₁ a₂ heq
      induction a₁, a₂ using Quotient.inductionOn₂ with | h α₁ α₂ =>
      have hhom : ((GenLoop.map ι₀ (rfl : ι₀ v₀ = ι₀ v₀) α₁).1).HomotopicRel
          ((GenLoop.map ι₀ (rfl : ι₀ v₀ = ι₀ v₀) α₂).1) (Cube.boundary (Fin (m + 1))) :=
        Quotient.exact heq
      obtain ⟨Hrel⟩ := hhom
      let Hmap : C(I × (Fin (m + 1) → I), K.Realization) := Hrel.toHomotopy.toContinuousMap
      obtain ⟨F, hB₀F, s, hs0, hsr, Htilde, hHtilde⟩ :=
        exists_vietorisRips_factorization hr_pos B₀ hr₀_pos hr₀_r Hmap
      have hCF : circleGrid N₀ ⊆ (F : Set UnitAddCircle) := hB₀_eq ▸ hB₀F
      obtain ⟨M, hM, δ, hδ, hsδ, fBar, hfBar_id, _⟩ := hretract_approx hCF hs0 hsr
      let N := M * N₀
      let C_N := circleGrid N
      let F' : Finset UnitAddCircle := F ∪ (Finset.univ : Finset (Fin N)).image (circleGridEmbed N)
      have hF_F' : (F : Set UnitAddCircle) ⊆ (F' : Set UnitAddCircle) :=
        fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hz))
      let i_F_F' := AbstractSimplicialComplex.vietorisRipsSetInclusion hF_F' s
        (lt_trans hr₀_pos hs0)
      let i_F'_S1 : SimplicialMap
          (AbstractSimplicialComplex.vietorisRipsComplex (F' : Set UnitAddCircle) s
            (lt_trans hr₀_pos hs0)).toPreAbstractSimplicialComplex
          K.toPreAbstractSimplicialComplex :=
        (AbstractSimplicialComplex.vietorisRipsSubtypeInclusion
          (F' : Set UnitAddCircle) r hr_pos).comp
          (AbstractSimplicialComplex.vietorisRipsInclusion (F' : Set UnitAddCircle)
            (lt_trans hr₀_pos hs0) hr_pos hsr.le)
      let j_N₀_F := (AbstractSimplicialComplex.vietorisRipsInclusion (F : Set UnitAddCircle)
        hr₀_pos (lt_trans hr₀_pos hs0) hs0.le).comp
        (AbstractSimplicialComplex.vietorisRipsSetInclusion hCF r₀ hr₀_pos)
      let j_N₀_CN := (AbstractSimplicialComplex.vietorisRipsInclusion C_N hr₀_pos
        (add_pos (lt_trans hr₀_pos hs0) hδ) (hs0.le.trans (le_add_of_nonneg_right hδ.le))).comp
        (AbstractSimplicialComplex.vietorisRipsSetInclusion (circleGrid_subset_mul hN₀ hM) r₀
          hr₀_pos)
      have hj_comp : fBar.comp (i_F_F'.comp j_N₀_F) = j_N₀_CN := by
        refine DFunLike.ext _ _ fun x ↦ ?_
        simp only [j_N₀_F, j_N₀_CN, i_F_F', SimplicialMap.comp_apply,
          AbstractSimplicialComplex.vietorisRipsInclusion_apply,
          AbstractSimplicialComplex.vietorisRipsSetInclusion_apply]
        exact (congrArg fBar (Subtype.ext rfl)).trans (hfBar_id x)
      have htop_comp : (fBar.realizationMap.comp i_F_F'.realizationMap).comp
          j_N₀_F.realizationMap = j_N₀_CN.realizationMap := by
        rw [← SimplicialMap.realizationMap_comp, ← SimplicialMap.realizationMap_comp,
          SimplicialMap.comp_assoc, hj_comp]
      have hfac_eq : i_F'_S1.realizationMap.comp i_F_F'.realizationMap =
          ((AbstractSimplicialComplex.vietorisRipsSubtypeInclusion
            (F : Set UnitAddCircle) r hr_pos).comp
            (AbstractSimplicialComplex.vietorisRipsInclusion (F : Set UnitAddCircle)
              (lt_trans hr₀_pos hs0) hr_pos hsr.le)).realizationMap := by
        rw [← SimplicialMap.realizationMap_comp]
        exact congrArg SimplicialMap.realizationMap
          (DFunLike.ext _ _ fun _ ↦ by
            simp only [i_F'_S1, i_F_F', SimplicialMap.comp_apply,
              AbstractSimplicialComplex.vietorisRipsSubtypeInclusion_apply,
              AbstractSimplicialComplex.vietorisRipsInclusion_apply,
              AbstractSimplicialComplex.vietorisRipsSetInclusion_apply])
      have hi_comp_inj :
          Function.Injective (fun x ↦ i_F'_S1.realizationMap (i_F_F'.realizationMap x)) := by
        change Function.Injective (i_F'_S1.realizationMap.comp i_F_F'.realizationMap)
        rw [hfac_eq]
        exact hi_vr_inj F (lt_trans hr₀_pos hs0) hsr
      have hH_eq : ∀ q, i_F'_S1.realizationMap (i_F_F'.realizationMap (Htilde q)) = Hmap q := by
        intro q
        have := congrArg (fun φ : C(I × (Fin (m + 1) → I), K.Realization) ↦ φ q) hHtilde
        rw [← hfac_eq] at this
        exact this
      let w_F := j_N₀_F.realizationMap v₀
      let w_CN := j_N₀_CN.realizationMap v₀
      have hw_F_eq : i_F'_S1.realizationMap (i_F_F'.realizationMap w_F) = ι₀ v₀ := by
        dsimp only [w_F]
        rw [← ContinuousMap.comp_apply, hfac_eq, ← ContinuousMap.comp_apply,
          ← SimplicialMap.realizationMap_comp]
        exact congrArg (fun φ : C(K₀.Realization, K.Realization) ↦ φ v₀)
          (congrArg SimplicialMap.realizationMap
            (DFunLike.ext _ _ fun _ ↦ by
              simp only [j_N₀_F, ι₀Simp, SimplicialMap.comp_apply,
                AbstractSimplicialComplex.vietorisRipsSubtypeInclusion_apply,
                AbstractSimplicialComplex.vietorisRipsInclusion_apply,
                AbstractSimplicialComplex.vietorisRipsSetInclusion_apply]
              rw [AbstractSimplicialComplex.vietorisRipsInclusion_apply]))
      let Htilde' : C(I × (Fin (m + 1) → I),
          (AbstractSimplicialComplex.vietorisRipsComplex C_N (s + δ)
            (add_pos (lt_trans hr₀_pos hs0) hδ)).Realization) :=
        (fBar.realizationMap.comp i_F_F'.realizationMap).comp Htilde
      have hHtilde'_0 : ∀ y, Htilde' (0, y) =
          j_N₀_CN.realizationMap (α₁ y) := fun y ↦ by
        have h0 : i_F'_S1.realizationMap (i_F_F'.realizationMap (Htilde (0, y))) =
            i_F'_S1.realizationMap (i_F_F'.realizationMap (j_N₀_F.realizationMap (α₁ y))) := by
          rw [hH_eq (0, y)]
          have : Hmap (0, y) = ι₀ (α₁ y) :=
            (Hrel.apply_zero y).trans (GenLoop.map_apply ι₀ (rfl : ι₀ v₀ = ι₀ v₀) α₁ y)
          rw [this]
          change ι₀Simp.realizationMap (α₁ y) = _
          rw [← ContinuousMap.comp_apply (f := i_F'_S1.realizationMap), hfac_eq,
            ← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp]
          exact congrArg (fun φ : C(K₀.Realization, K.Realization) ↦ φ (α₁ y))
            (congrArg SimplicialMap.realizationMap
              (DFunLike.ext _ _ fun _ ↦ by
                simp only [j_N₀_F, ι₀Simp, SimplicialMap.comp_apply,
                  AbstractSimplicialComplex.vietorisRipsSubtypeInclusion_apply,
                  AbstractSimplicialComplex.vietorisRipsInclusion_apply,
                  AbstractSimplicialComplex.vietorisRipsSetInclusion_apply]
                rw [AbstractSimplicialComplex.vietorisRipsInclusion_apply]))
        have h1 : Htilde (0, y) = j_N₀_F.realizationMap (α₁ y) := hi_comp_inj h0
        simp only [Htilde', ContinuousMap.comp_apply, h1]
        rw [← ContinuousMap.comp_apply, ← ContinuousMap.comp_apply, htop_comp]
      have hHtilde'_1 : ∀ y, Htilde' (1, y) =
          j_N₀_CN.realizationMap (α₂ y) := fun y ↦ by
        have h0 : i_F'_S1.realizationMap (i_F_F'.realizationMap (Htilde (1, y))) =
            i_F'_S1.realizationMap (i_F_F'.realizationMap (j_N₀_F.realizationMap (α₂ y))) := by
          rw [hH_eq (1, y)]
          have : Hmap (1, y) = ι₀ (α₂ y) :=
            (Hrel.apply_one y).trans (GenLoop.map_apply ι₀ (rfl : ι₀ v₀ = ι₀ v₀) α₂ y)
          rw [this]
          change ι₀Simp.realizationMap (α₂ y) = _
          rw [← ContinuousMap.comp_apply (f := i_F'_S1.realizationMap), hfac_eq,
            ← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp]
          exact congrArg (fun φ : C(K₀.Realization, K.Realization) ↦ φ (α₂ y))
            (congrArg SimplicialMap.realizationMap
              (DFunLike.ext _ _ fun _ ↦ by
                simp only [j_N₀_F, ι₀Simp, SimplicialMap.comp_apply,
                  AbstractSimplicialComplex.vietorisRipsSubtypeInclusion_apply,
                  AbstractSimplicialComplex.vietorisRipsInclusion_apply,
                  AbstractSimplicialComplex.vietorisRipsSetInclusion_apply]
                rw [AbstractSimplicialComplex.vietorisRipsInclusion_apply]))
        have h1 : Htilde (1, y) = j_N₀_F.realizationMap (α₂ y) := hi_comp_inj h0
        simp only [Htilde', ContinuousMap.comp_apply, h1]
        rw [← ContinuousMap.comp_apply, ← ContinuousMap.comp_apply, htop_comp]
      have hHtilde'_bdry : ∀ (t : I) (y : Fin (m + 1) → I),
          y ∈ Cube.boundary (Fin (m + 1)) → Htilde' (t, y) = w_CN := fun t y hy ↦ by
        have h0 : i_F'_S1.realizationMap (i_F_F'.realizationMap (Htilde (t, y))) =
            i_F'_S1.realizationMap (i_F_F'.realizationMap w_F) := by
          rw [hH_eq (t, y), hw_F_eq]
          exact (Hrel.prop' t y hy).trans
            ((GenLoop.map_apply ι₀ (rfl : ι₀ v₀ = ι₀ v₀) α₁ y).trans (congrArg ι₀ (α₁.2 y hy)))
        have h1 : Htilde (t, y) = w_F := hi_comp_inj h0
        simp only [Htilde', ContinuousMap.comp_apply, h1]
        rw [← ContinuousMap.comp_apply, ← ContinuousMap.comp_apply, htop_comp]
      have hCN_eq : HomotopyGroup.map (N := Fin (m + 1)) j_N₀_CN.realizationMap
          (rfl : j_N₀_CN.realizationMap v₀ = w_CN) ⟦α₁⟧ =
          HomotopyGroup.map (N := Fin (m + 1)) j_N₀_CN.realizationMap
            (rfl : j_N₀_CN.realizationMap v₀ = w_CN) ⟦α₂⟧ := by
        apply Quotient.sound
        refine ⟨⟨⟨Htilde',
          fun y ↦ (hHtilde'_0 y).trans (GenLoop.map_apply j_N₀_CN.realizationMap rfl α₁ y).symm,
          fun y ↦ (hHtilde'_1 y).trans (GenLoop.map_apply j_N₀_CN.realizationMap rfl α₂ y).symm⟩,
          fun t y hy ↦ (hHtilde'_bdry t y hy).trans
            ((congrArg j_N₀_CN.realizationMap (α₁.2 y hy)).symm.trans
              (GenLoop.map_apply j_N₀_CN.realizationMap rfl α₁ y).symm)⟩⟩
      obtain ⟨eCN, heCN⟩ := hstep2 M hM (hs0.le.trans (le_add_of_nonneg_right hδ.le))
        (lt_trans hsδ hhi)
      have hbijCN := bijective_homotopyGroupMap_of_homotopyEquiv eCN v₀ (Nat.succ_pos m)
      have hj_eq_eCN : j_N₀_CN.realizationMap = eCN.toFun := heCN.symm
      rw [hj_eq_eCN] at hCN_eq
      exact hbijCN.injective hCN_eq
    · -- Surjectivity on π_{m+1}
      intro b
      induction b using Quotient.inductionOn with | h g =>
      obtain ⟨F, hB₀F, s, hs0, hsr, gtilde, hgtilde⟩ :=
        exists_vietorisRips_factorization hr_pos B₀ hr₀_pos hr₀_r g.1
      have hCF : circleGrid N₀ ⊆ (F : Set UnitAddCircle) := hB₀_eq ▸ hB₀F
      obtain ⟨M, hM, δ, hδ, hsδ, fBar, hfBar_id, hcontig⟩ := hretract_approx hCF hs0 hsr
      let N := M * N₀
      let C_N := circleGrid N
      let F' : Finset UnitAddCircle := F ∪ (Finset.univ : Finset (Fin N)).image (circleGridEmbed N)
      have hF_F' : (F : Set UnitAddCircle) ⊆ (F' : Set UnitAddCircle) :=
        fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hz))
      let i_F_F' := AbstractSimplicialComplex.vietorisRipsSetInclusion hF_F' s
        (lt_trans hr₀_pos hs0)
      let i_F'_S1 : SimplicialMap
          (AbstractSimplicialComplex.vietorisRipsComplex (F' : Set UnitAddCircle) (s + δ)
            (add_pos (lt_trans hr₀_pos hs0) hδ)).toPreAbstractSimplicialComplex
          K.toPreAbstractSimplicialComplex :=
        (AbstractSimplicialComplex.vietorisRipsSubtypeInclusion
          (F' : Set UnitAddCircle) r hr_pos).comp
          (AbstractSimplicialComplex.vietorisRipsInclusion (F' : Set UnitAddCircle)
            (add_pos (lt_trans hr₀_pos hs0) hδ) hr_pos hsδ.le)
      let i_F_S1 : SimplicialMap
          (AbstractSimplicialComplex.vietorisRipsComplex (F : Set UnitAddCircle) s
            (lt_trans hr₀_pos hs0)).toPreAbstractSimplicialComplex
          K.toPreAbstractSimplicialComplex :=
        (AbstractSimplicialComplex.vietorisRipsSubtypeInclusion
          (F : Set UnitAddCircle) r hr_pos).comp
          (AbstractSimplicialComplex.vietorisRipsInclusion (F : Set UnitAddCircle)
            (lt_trans hr₀_pos hs0) hr_pos hsr.le)
      have hi_F_inj : Function.Injective i_F_S1.realizationMap :=
        hi_vr_inj F (lt_trans hr₀_pos hs0) hsr
      let j_N₀_F := (AbstractSimplicialComplex.vietorisRipsInclusion (F : Set UnitAddCircle)
        hr₀_pos (lt_trans hr₀_pos hs0) hs0.le).comp
        (AbstractSimplicialComplex.vietorisRipsSetInclusion hCF r₀ hr₀_pos)
      let j_N₀_CN := (AbstractSimplicialComplex.vietorisRipsInclusion C_N hr₀_pos
        (add_pos (lt_trans hr₀_pos hs0) hδ) (hs0.le.trans (le_add_of_nonneg_right hδ.le))).comp
        (AbstractSimplicialComplex.vietorisRipsSetInclusion (circleGrid_subset_mul hN₀ hM) r₀
          hr₀_pos)
      have hCN_F' : C_N ⊆ (F' : Set UnitAddCircle) := fun y hy ↦
        Finset.mem_coe.mpr (Finset.mem_union_right F (by
          dsimp only [C_N] at hy
          rw [circleGrid_def] at hy
          obtain ⟨i, hi⟩ := hy
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))
      let i_CN_F' := AbstractSimplicialComplex.vietorisRipsSetInclusion
        (B := C_N) (M := (F' : Set UnitAddCircle)) hCN_F'
        (s + δ) (add_pos (lt_trans hr₀_pos hs0) hδ)
      let i_CN_S1 : SimplicialMap
          (AbstractSimplicialComplex.vietorisRipsComplex C_N (s + δ)
            (add_pos (lt_trans hr₀_pos hs0) hδ)).toPreAbstractSimplicialComplex
          K.toPreAbstractSimplicialComplex :=
        i_F'_S1.comp i_CN_F'
      have hi_CN_v0 : i_CN_S1.realizationMap (j_N₀_CN.realizationMap v₀) = ι₀ v₀ := by
        rw [← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp]
        exact congrArg (fun φ : C(K₀.Realization, K.Realization) ↦ φ v₀)
          (congrArg SimplicialMap.realizationMap
            (DFunLike.ext _ _ fun _ ↦ by
              simp only [i_CN_S1, i_F'_S1, i_CN_F', j_N₀_CN, ι₀Simp,
                SimplicialMap.comp_apply,
                AbstractSimplicialComplex.vietorisRipsSubtypeInclusion_apply,
                AbstractSimplicialComplex.vietorisRipsInclusion_apply,
                AbstractSimplicialComplex.vietorisRipsSetInclusion_apply]
              rw [AbstractSimplicialComplex.vietorisRipsInclusion_apply]))
      let w_F : (AbstractSimplicialComplex.vietorisRipsComplex (F : Set UnitAddCircle) s
          (lt_trans hr₀_pos hs0)).Realization := j_N₀_F.realizationMap v₀
      have hgtilde_bdry : ∀ y ∈ Cube.boundary (Fin (m + 1)), gtilde y = w_F := fun y hy ↦ by
        apply hi_F_inj
        have hg1 : i_F_S1.realizationMap (gtilde y) = g.1 y :=
          congrArg (fun φ : C(_, _) ↦ φ y) hgtilde
        have hg2 : i_F_S1.realizationMap w_F = ι₀ v₀ := by
          rw [← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp]
          exact congrArg (fun φ : C(K₀.Realization, K.Realization) ↦ φ v₀)
            (congrArg SimplicialMap.realizationMap
              (DFunLike.ext _ _ fun _ ↦ by
                simp only [i_F_S1, j_N₀_F, ι₀Simp, SimplicialMap.comp_apply,
                  AbstractSimplicialComplex.vietorisRipsSubtypeInclusion_apply,
                  AbstractSimplicialComplex.vietorisRipsInclusion_apply,
                  AbstractSimplicialComplex.vietorisRipsSetInclusion_apply]
                rw [AbstractSimplicialComplex.vietorisRipsInclusion_apply]))
        rw [hg1, hg2]
        exact g.2 y hy
      let g_CN : Ω^ (Fin (m + 1)) (AbstractSimplicialComplex.vietorisRipsComplex C_N (s + δ)
          (add_pos (lt_trans hr₀_pos hs0) hδ)).Realization (j_N₀_CN.realizationMap v₀) :=
        ⟨(fBar.realizationMap.comp i_F_F'.realizationMap).comp gtilde, fun y hy ↦ by
          simp only [ContinuousMap.comp_apply, hgtilde_bdry y hy]
          rw [← ContinuousMap.comp_apply, ← ContinuousMap.comp_apply,
            ← SimplicialMap.realizationMap_comp, ← SimplicialMap.realizationMap_comp]
          refine congrArg (fun φ : C(K₀.Realization, _) ↦ φ v₀)
            (congrArg SimplicialMap.realizationMap (DFunLike.ext _ _ fun x ↦ ?_))
          simp only [j_N₀_F, j_N₀_CN, i_F_F', SimplicialMap.comp_apply,
            AbstractSimplicialComplex.vietorisRipsInclusion_apply,
            AbstractSimplicialComplex.vietorisRipsSetInclusion_apply]
          exact (congrArg fBar (Subtype.ext rfl)).trans (hfBar_id x)⟩
      obtain ⟨eCN, heCN⟩ := hstep2 M hM (hs0.le.trans (le_add_of_nonneg_right hδ.le))
        (lt_trans hsδ hhi)
      have hbijCN := bijective_homotopyGroupMap_of_homotopyEquiv eCN v₀ (Nat.succ_pos m)
      have hj_eq_eCN : j_N₀_CN.realizationMap = eCN.toFun := heCN.symm
      obtain ⟨a, ha⟩ := (hj_eq_eCN ▸ hbijCN).surjective ⟦g_CN⟧
      refine ⟨a, ?_⟩
      have ha' := congrArg (HomotopyGroup.map i_CN_S1.realizationMap hi_CN_v0) ha
      have hleft : HomotopyGroup.map i_CN_S1.realizationMap hi_CN_v0
          (HomotopyGroup.map j_N₀_CN.realizationMap rfl a) =
          HomotopyGroup.map ι₀ (rfl : ι₀ v₀ = ι₀ v₀) a := by
        rw [HomotopyGroup.map_comp_apply]
        refine HomotopyGroup.map_congr ?_ _ _ a
        rw [← SimplicialMap.realizationMap_comp]
        exact congrArg SimplicialMap.realizationMap
          (DFunLike.ext _ _ fun _ ↦ by
            simp only [i_CN_S1, i_F'_S1, i_CN_F', j_N₀_CN, ι₀Simp,
              SimplicialMap.comp_apply,
              AbstractSimplicialComplex.vietorisRipsSubtypeInclusion_apply,
              AbstractSimplicialComplex.vietorisRipsInclusion_apply,
              AbstractSimplicialComplex.vietorisRipsSetInclusion_apply]
            rw [AbstractSimplicialComplex.vietorisRipsInclusion_apply])
      rw [hleft] at ha'
      refine ha'.trans ?_
      let incl_sd := AbstractSimplicialComplex.vietorisRipsInclusion (F' : Set UnitAddCircle)
        (lt_trans hr₀_pos hs0) (add_pos (lt_trans hr₀_pos hs0) hδ)
        (le_add_of_nonneg_right hδ.le)
      let x₀F : (F' : Set UnitAddCircle) := ⟨x₀.1, Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_coe.mp (hCF x₀.2)))⟩
      have hw_supp : (i_F_F'.realizationMap w_F).1.support ⊆ {x₀F} := by
        have hw_eq : (i_F_F'.realizationMap w_F).1 = Finsupp.single x₀F (1 : ℝ) := by
          rw [SimplicialMap.realizationMap_val]
          change Finsupp.mapDomain i_F_F' (j_N₀_F.realizationMap (K₀.vertex x₀)).1 = _
          rw [SimplicialMap.realizationMap_val, AbstractSimplicialComplex.vertex_val,
            Finsupp.mapDomain_single, Finsupp.mapDomain_single]
          simp only [j_N₀_F, i_F_F', SimplicialMap.comp_apply,
            AbstractSimplicialComplex.vietorisRipsInclusion_apply,
            AbstractSimplicialComplex.vietorisRipsSetInclusion_apply]
          rfl
        rw [hw_eq, Finsupp.support_single _ one_ne_zero]
      have hrel : (i_CN_F'.comp fBar).realizationMap.HomotopicRel incl_sd.realizationMap
          {i_F_F'.realizationMap w_F} :=
        areContiguous_homotopicRel_of_eqOn hcontig fun z hz a ha ↦ by
          have ha_eq : a = x₀F := Finset.mem_singleton.mp (hw_supp (hz ▸ ha))
          subst ha_eq
          simp only [SimplicialMap.comp_apply,
            AbstractSimplicialComplex.vietorisRipsInclusion_apply]
          exact Subtype.ext
            ((congrArg (fun q : ↥(F' : Set UnitAddCircle) ↦ (fBar q).1)
              (Subtype.ext rfl)).trans (congrArg Subtype.val (hfBar_id x₀)))
      let g_F' : Ω^ (Fin (m + 1)) (AbstractSimplicialComplex.vietorisRipsComplex
          (F' : Set UnitAddCircle) s (lt_trans hr₀_pos hs0)).Realization
          (i_F_F'.realizationMap w_F) :=
        ⟨i_F_F'.realizationMap.comp gtilde, fun y hy ↦ by
          simp only [ContinuousMap.comp_apply, hgtilde_bdry y hy]⟩
      have hw_eq_map : (i_CN_F'.comp fBar).realizationMap (i_F_F'.realizationMap w_F) =
          i_CN_F'.realizationMap (j_N₀_CN.realizationMap v₀) := by
        dsimp only [w_F]
        simp only [← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp]
        refine congrArg (fun φ : C(K₀.Realization, _) ↦ φ v₀)
          (congrArg SimplicialMap.realizationMap (DFunLike.ext _ _ fun x ↦ ?_))
        simp only [j_N₀_F, j_N₀_CN, i_F_F', SimplicialMap.comp_apply,
          AbstractSimplicialComplex.vietorisRipsInclusion_apply,
          AbstractSimplicialComplex.vietorisRipsSetInclusion_apply]
        exact congrArg (fun p : C_N ↦ i_CN_F' p)
          ((congrArg fBar (Subtype.ext rfl)).trans (hfBar_id x))
      have hmap_eq := congrArg (fun ψ ↦ ψ ⟦g_F'⟧)
        (HomotopyGroup.map_eq_of_homotopicRel (N := Fin (m + 1)) hw_eq_map
          (Set.mem_singleton _) hrel)
      have hi_F'_v0 :
          i_F'_S1.realizationMap (i_CN_F'.realizationMap (j_N₀_CN.realizationMap v₀)) = ι₀ v₀ := by
        simp only [← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp]
        exact congrArg (fun φ : C(K₀.Realization, K.Realization) ↦ φ v₀)
          (congrArg SimplicialMap.realizationMap
            (DFunLike.ext _ _ fun _ ↦ by
              simp only [i_F'_S1, i_CN_F', j_N₀_CN, ι₀Simp, SimplicialMap.comp_apply,
                AbstractSimplicialComplex.vietorisRipsSubtypeInclusion_apply,
                AbstractSimplicialComplex.vietorisRipsInclusion_apply,
                AbstractSimplicialComplex.vietorisRipsSetInclusion_apply]
              rw [AbstractSimplicialComplex.vietorisRipsInclusion_apply]))
      have hpush := congrArg (HomotopyGroup.map i_F'_S1.realizationMap hi_F'_v0) hmap_eq
      have hL : HomotopyGroup.map i_CN_S1.realizationMap hi_CN_v0 ⟦g_CN⟧ =
          HomotopyGroup.map i_F'_S1.realizationMap hi_F'_v0 (HomotopyGroup.map
            (i_CN_F'.comp fBar).realizationMap hw_eq_map ⟦g_F'⟧) := by
        simp only [HomotopyGroup.map_mk]
        apply congrArg Quotient.mk'
        apply Subtype.ext
        refine ContinuousMap.ext fun y ↦ ?_
        change (GenLoop.map _ _ _) y = (GenLoop.map _ _ (GenLoop.map _ _ _)) y
        simp only [GenLoop.map_apply, ContinuousMap.comp_apply, g_CN, g_F', i_CN_S1,
          SimplicialMap.realizationMap_comp]
        rfl
      have hR : HomotopyGroup.map i_F'_S1.realizationMap hi_F'_v0
          (HomotopyGroup.map incl_sd.realizationMap
            ((hrel.fst_eq_snd (Set.mem_singleton _)).symm.trans hw_eq_map) ⟦g_F'⟧) = ⟦g⟧ := by
        simp only [HomotopyGroup.map_mk]
        apply congrArg Quotient.mk'
        apply Subtype.ext
        refine ContinuousMap.ext fun y ↦ ?_
        have hy_gt : i_F_S1.realizationMap (gtilde y) = g.1 y :=
          congrArg (fun φ : C(_, _) ↦ φ y) hgtilde
        change (GenLoop.map _ _ (GenLoop.map _ _ _)) y = g.1 y
        simp only [GenLoop.map_apply]
        change i_F'_S1.realizationMap (incl_sd.realizationMap
          (i_F_F'.realizationMap (gtilde y))) = g.1 y
        rw [← hy_gt, ← ContinuousMap.comp_apply, ← ContinuousMap.comp_apply,
          ← SimplicialMap.realizationMap_comp, ← SimplicialMap.realizationMap_comp]
        exact congrArg (fun φ : C(_, K.Realization) ↦ φ (gtilde y))
          (congrArg SimplicialMap.realizationMap
            (DFunLike.ext _ _ fun _ ↦ by
              simp only [i_F'_S1, incl_sd, i_F_F', i_F_S1, SimplicialMap.comp_apply,
                AbstractSimplicialComplex.vietorisRipsSubtypeInclusion_apply,
                AbstractSimplicialComplex.vietorisRipsInclusion_apply,
                AbstractSimplicialComplex.vietorisRipsSetInclusion_apply]))
      exact hL.trans (hpush.trans hR)
  have hw_equiv : ι₀.IsWeakHomotopyEquivalence :=
    ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ (rfl : ι₀ v₀ = ι₀ v₀) hw_bij
  let e_whitehead : K₀.Realization ≃ₕ K.Realization :=
    @ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv _ _ _ _ _
      (AbstractSimplicialComplex.cwType_realization K₀)
      (AbstractSimplicialComplex.cwType_realization K) hw_equiv
  let e_ulift : TopCat.sphere.{0} (2 * k + 1) ≃ₜ TopCat.sphere.{u} (2 * k + 1) :=
    Homeomorph.ulift.trans Homeomorph.ulift.symm
  exact ⟨(e_whitehead.symm.trans e_K₀_sph).trans e_ulift.toHomotopyEquiv⟩

/-- **`(2k)`-connectedness of `VR_<(S¹; r)`**: for `k ≥ 1` and
`k / (2k + 1) < r < (k + 1) / (2k + 3)`, the realization `|VR_<(S¹; r)|` is
`(2k)`-connected (`IsConnBelow (2 * k + 1)`). -/
theorem isConnBelow_vietorisRips_unitAddCircle {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hlo : (k : ℝ) / (2 * k + 1) < r) (hhi : r < (k + 1 : ℝ) / (2 * k + 3)) :
    TopologicalSpace.IsConnBelow (2 * k + 1)
      (AbstractSimplicialComplex.vietorisRipsComplex UnitAddCircle r
        (lt_trans (div_pos (Nat.cast_pos.mpr hk) (by positivity)) hlo)).Realization := by
  obtain ⟨e⟩ := vietorisRips_unitAddCircle_homotopyEquiv_sphere.{0} hk hlo hhi
  rw [TopologicalSpace.IsConnBelow.homotopyEquiv_iff e (2 * k + 1)]
  let E := EuclideanSpace ℝ (Fin (2 * k + 2))
  have hfin : Module.finrank ℝ E = (2 * k + 1) + 1 := by simp [E]
  let e_ulift : TopCat.sphere.{0} (2 * k + 1) ≃ₜ sphere (0 : E) 1 := Homeomorph.ulift
  rw [TopologicalSpace.IsConnBelow.homeomorph_iff e_ulift (2 * k + 1)]
  refine ⟨(NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype, fun x j hj ↦ ?_⟩
  exact TauCeti.subsingleton_homotopyGroup_sphere_of_lt hfin
    (by simpa [Nat.card_fin] using hj) x

/-! ### 4. Non-Vacuity Witnesses -/

example : Nonempty ((AbstractSimplicialComplex.vietorisRipsComplex UnitAddCircle
    (3 / 8 : ℝ) (by norm_num)).Realization ≃ₕ TopCat.sphere.{0} 3) :=
  vietorisRips_unitAddCircle_homotopyEquiv_sphere (k := 1) le_rfl
    (by norm_num) (by norm_num)

example : TopologicalSpace.IsConnBelow 3
    (AbstractSimplicialComplex.vietorisRipsComplex UnitAddCircle
      (3 / 8 : ℝ) (by norm_num)).Realization :=
  isConnBelow_vietorisRips_unitAddCircle (k := 1) le_rfl
    (by norm_num) (by norm_num)

example : ∃ e : (cyclicPowerGraph 29 10).cliqueComplex.Realization ≃ₕ
      (cyclicPowerGraph 29 11).cliqueComplex.Realization,
    e.toFun = (SimplicialMap.inclusion
      (SimpleGraph.cliqueComplex_mono
        (cyclicPowerGraph_mono (by norm_num : 10 ≤ 11)))).realizationMap :=
  homotopyEquiv_inclusion_cyclicPowerGraph (k := 1) (n := 29) (d₁ := 10) (d₂ := 11)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end AdamaszekAdams

end PaperLib.CircleVietorisRips
