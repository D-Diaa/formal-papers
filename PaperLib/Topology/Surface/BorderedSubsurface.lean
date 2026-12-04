/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import PaperLib.GroupTheory.Braid.SurfaceBraid.DiskBoundary
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SurfaceTopology.Defs
public import PaperLib.Topology.Surface.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Euclidean

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Topology.Manifold.CollarBicollarChart.BoundaryCollarDouble
import PaperLib.Topology.Manifold.OneManifold.Basic
import PaperLib.Topology.Manifold.OneManifold.NoncompactLine
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.Boundary.Collar.Brown
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic

/-!
# Compact Bordered Subsurfaces and Boundary Collars

This module defines compact bordered subsurfaces `PaperLib.CompactBorderedSubsurface` inside a
topological `2`-manifold without boundary and develops their intrinsic boundary theory:

1. Identification of `Subtype.val  manifoldBoundary2 ↥P.carrier` with `frontier P.carrier` and
   of `(manifoldBoundary2 ↥P.carrier)ᶜ` with `interior P.carrier`.
2. Local `ℝ`-chart neighborhoods along `manifoldBoundary2 M`, finiteness of boundary connected
   components, and `Circle` homeomorphism type of each boundary component.
3. Brown's interior boundary collar theorem (`exists_boundaryCollar`) and density of the interior
   (`closure_interior_carrier`).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Manifold unitInterval

namespace PaperLib

/-! ### 1. Compact Bordered Subsurfaces and Intrinsic Boundary Identification -/

/-- A *compact bordered subsurface* of a topological space `S` is a nonempty, compact, connected
subset `carrier ⊆ S` whose subspace topology is a topological `2`-manifold with boundary. -/
structure CompactBorderedSubsurface (S : Type*) [TopologicalSpace S] where
  /-- Underlying subset of `S`. -/
  carrier : Set S
  /-- Nonemptiness of `carrier`. -/
  nonempty : carrier.Nonempty
  /-- Compactness of `carrier`. -/
  isCompact : IsCompact carrier
  /-- Connectedness of `carrier`. -/
  isConnected : IsConnected carrier
  /-- Subspace `2`-manifold-with-boundary structure on `↥carrier`. -/
  isSurfaceWithBoundary : TopologicalSpace.IsSurfaceWithBoundary ↥carrier

namespace CompactBorderedSubsurface

variable {S : Type*} [TopologicalSpace S]

@[ext]
theorem ext {P Q : CompactBorderedSubsurface S} (h : P.carrier = Q.carrier) : P = Q := by
  cases P; cases Q; simp only [mk.injEq]; exact h

instance instCompactSpace (P : CompactBorderedSubsurface S) : CompactSpace ↥P.carrier :=
  isCompact_iff_compactSpace.mp P.isCompact

instance instConnectedSpace (P : CompactBorderedSubsurface S) : ConnectedSpace ↥P.carrier :=
  isConnected_iff_connectedSpace.mp P.isConnected

theorem isClosed_carrier [T2Space S] (P : CompactBorderedSubsurface S) : IsClosed P.carrier :=
  P.isCompact.isClosed

private def upperHalfToPlaneChart {M : Type*} [TopologicalSpace M]
    (φ : OpenPartialHomeomorph M (ℝ × Set.Ici (0 : ℝ))) (x₀ : M) :
    OpenPartialHomeomorph M (ℝ × ℝ) := by
  classical
  exact
    { toFun := fun u ↦ ((φ u).1, Real.log (φ u).2.1)
      invFun := fun p ↦
        if hp : (p.1, ⟨Real.exp p.2, (Real.exp_pos p.2).le⟩) ∈ φ.target then
          φ.symm (p.1, ⟨Real.exp p.2, (Real.exp_pos p.2).le⟩)
        else x₀
      source := φ.source ∩ φ ⁻¹' {q : ℝ × Set.Ici (0 : ℝ) | 0 < q.2.1}
      target := (fun p : ℝ × ℝ ↦
        (p.1, (⟨Real.exp p.2, (Real.exp_pos p.2).le⟩ : Set.Ici (0 : ℝ)))) ⁻¹' φ.target
      map_source' := fun u hu ↦ by
        have hpos : 0 < (φ u).2.1 := hu.2
        have hexp : Real.exp (Real.log (φ u).2.1) = (φ u).2.1 := Real.exp_log hpos
        change ((φ u).1, (⟨Real.exp (Real.log (φ u).2.1),
          (Real.exp_pos _).le⟩ : Set.Ici (0 : ℝ))) ∈ φ.target
        have hpair : ((φ u).1, (⟨Real.exp (Real.log (φ u).2.1),
            (Real.exp_pos _).le⟩ : Set.Ici (0 : ℝ))) = φ u :=
          Prod.ext rfl (Subtype.ext hexp)
        rw [hpair]
        exact φ.map_source hu.1
      map_target' := fun p hp ↦ by
        change (p.1, (⟨Real.exp p.2, (Real.exp_pos p.2).le⟩ : Set.Ici (0 : ℝ))) ∈ φ.target at hp
        simp only [hp, ↓reduceDIte, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        refine ⟨φ.map_target hp, ?_⟩
        rw [φ.right_inv hp]
        exact Real.exp_pos p.2
      left_inv' := fun u hu ↦ by
        have hpos : 0 < (φ u).2.1 := hu.2
        have hexp : Real.exp (Real.log (φ u).2.1) = (φ u).2.1 := Real.exp_log hpos
        have hpair : ((φ u).1, (⟨Real.exp (Real.log (φ u).2.1),
            (Real.exp_pos _).le⟩ : Set.Ici (0 : ℝ))) = φ u :=
          Prod.ext rfl (Subtype.ext hexp)
        have hp : ((φ u).1, (⟨Real.exp (Real.log (φ u).2.1),
            (Real.exp_pos _).le⟩ : Set.Ici (0 : ℝ))) ∈ φ.target := by
          rw [hpair]; exact φ.map_source hu.1
        simp only [hp, ↓reduceDIte]
        rw [hpair, φ.left_inv hu.1]
      right_inv' := fun p hp ↦ by
        change (p.1, (⟨Real.exp p.2, (Real.exp_pos p.2).le⟩ : Set.Ici (0 : ℝ))) ∈ φ.target at hp
        simp only [hp, ↓reduceDIte]
        rw [φ.right_inv hp]
        exact Prod.ext rfl (Real.log_exp p.2)
      open_source := φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
      open_target := φ.open_target.preimage
        (continuous_fst.prodMk ((Real.continuous_exp.comp continuous_snd).subtype_mk _))
      continuousOn_toFun := by
        refine ContinuousOn.prodMk
          (continuous_fst.continuousOn.comp (φ.continuousOn_toFun.mono inter_subset_left)
            fun _ _ ↦ mem_univ _) ?_
        refine Real.continuousOn_log.comp
          ((continuous_subtype_val.comp continuous_snd).continuousOn.comp
            (φ.continuousOn_toFun.mono inter_subset_left) fun _ _ ↦ mem_univ _) ?_
        intro u hu
        exact ne_of_gt hu.2
      continuousOn_invFun := by
        refine (φ.continuousOn_invFun.comp
          (continuous_fst.prodMk
            ((Real.continuous_exp.comp continuous_snd).subtype_mk _)).continuousOn
          fun p hp ↦ hp).congr fun p hp ↦ ?_
        change (p.1, (⟨Real.exp p.2, (Real.exp_pos p.2).le⟩ : Set.Ici (0 : ℝ))) ∈ φ.target at hp
        by_cases h : (p.1, (⟨Real.exp p.2, (Real.exp_pos p.2).le⟩ : Set.Ici (0 : ℝ))) ∈ φ.target
        · simp [h]
        · exact (h hp).elim }

private theorem isOpen_image_of_planeChart {K : Set S} (hS : IsTopologicalSurface S)
    {U : Set ↥K} (hU : IsOpen U) (eU : OpenPartialHomeomorph ↥K (ℝ × ℝ))
    (hUe : U ⊆ eU.source) (x : ↥K) (hx : x ∈ U) :
    x.1 ∈ interior K := by
  obtain ⟨φS, hxφ⟩ := hS.exists_openPartialHomeomorph x.1
  let U₁ : Set ↥K := U ∩ (Subtype.val ⁻¹' φS.source)
  have hU₁open : IsOpen U₁ := hU.inter (φS.open_source.preimage continuous_subtype_val)
  have hxU₁ : x ∈ U₁ := ⟨hx, hxφ⟩
  let B : TopologicalSpace.Opens (ℝ × ℝ) :=
    ⟨eU '' U₁, eU.isOpen_image_of_subset_source hU₁open (inter_subset_left.trans hUe)⟩
  have hBmem : eU x ∈ B := mem_image_of_mem eU hxU₁
  let g : B → S := fun p ↦ (eU.symm p.1 : ↥K).1
  have hg_cont : Continuous g := continuous_subtype_val.comp <|
    eU.continuousOn_invFun.comp_continuous continuous_subtype_val fun p ↦ by
      obtain ⟨u, hu, hpu⟩ := p.2
      rw [← hpu]
      exact eU.map_source (hUe hu.1)
  have hf_cont : Continuous (fun p : B ↦ φS (g p)) :=
    φS.continuousOn_toFun.comp_continuous hg_cont fun p ↦ by
      obtain ⟨u, hu, hpu⟩ := p.2
      change (eU.symm p.1 : ↥K).1 ∈ φS.source
      rw [← hpu, eU.left_inv (hUe hu.1)]
      exact hu.2
  have hf_inj : Function.Injective (fun p : B ↦ φS (g p)) := by
    intro p₁ p₂ h
    obtain ⟨u₁, hu₁, hpu₁⟩ := p₁.2
    obtain ⟨u₂, hu₂, hpu₂⟩ := p₂.2
    dsimp only [g] at h
    rw [← hpu₁, ← hpu₂, eU.left_inv (hUe hu₁.1), eU.left_inv (hUe hu₂.1)] at h
    have hu_eq : u₁.1 = u₂.1 := φS.injOn hu₁.2 hu₂.2 h
    exact Subtype.ext (hpu₁.symm.trans ((congrArg eU (Subtype.ext hu_eq)).trans hpu₂))
  have hf_open : IsOpenEmbedding (fun p : B ↦ φS (g p)) :=
    hf_cont.isOpenEmbedding_of_injective (E := ℝ × ℝ) (F := ℝ × ℝ) hf_inj rfl
  let V : Set S := φS.source ∩ φS ⁻¹' Set.range (fun p : B ↦ φS (g p))
  have hVopen : IsOpen V :=
    φS.continuousOn_toFun.isOpen_inter_preimage φS.open_source hf_open.isOpen_range
  have hVK : V ⊆ K := by
    rintro y ⟨hyφ, ⟨p, hy⟩⟩
    obtain ⟨u, hu, hpu⟩ := p.2
    dsimp only [g] at hy
    rw [← hpu, eU.left_inv (hUe hu.1)] at hy
    have hyu : u.1 = y := φS.injOn hu.2 hyφ hy
    exact hyu ▸ u.2
  have hxV : x.1 ∈ V := ⟨hxφ, ⟨⟨eU x, hBmem⟩, by
    dsimp only [g]; rw [eU.left_inv (hUe hxU₁.1)]⟩⟩
  exact mem_interior.mpr ⟨V, hVK, hVopen, hxV⟩

/-- For a topological surface `S` without boundary and a subset `K ⊆ S` with
`IsSurfaceWithBoundary ↥K`, every point of `↥K \ manifoldBoundary2 ↥K` maps into `interior K`
and every point of `interior K` avoids `manifoldBoundary2 ↥K`. -/
theorem notMem_manifoldBoundary2_iff_mem_interior (hS : IsTopologicalSurface S) {K : Set S}
    (hK : TopologicalSpace.IsSurfaceWithBoundary ↥K) {x : S} (hx : x ∈ K) :
    (⟨x, hx⟩ : ↥K) ∉ TopologicalSpace.manifoldBoundary2 ↥K ↔ x ∈ interior K := by
  classical
  constructor
  · intro hnot
    obtain ⟨φ, hxφ⟩ := hK.exists_chart ⟨x, hx⟩
    have hy_pos : 0 < (φ ⟨x, hx⟩).2.1 := by
      refine lt_of_le_of_ne (Set.mem_Ici.mp (φ ⟨x, hx⟩).2.2) (Ne.symm fun h0 ↦ hnot ?_)
      exact ⟨φ, hxφ, h0⟩
    let eU := upperHalfToPlaneChart φ ⟨x, hx⟩
    exact isOpen_image_of_planeChart hS eU.open_source eU subset_rfl ⟨x, hx⟩ ⟨hxφ, hy_pos⟩
  · intro hxint
    obtain ⟨φ, hxφ⟩ := hS.exists_openPartialHomeomorph x
    let V : Set S := φ.source ∩ interior K
    have hVopen : IsOpen V := φ.open_source.inter isOpen_interior
    have hxV : x ∈ V := ⟨hxφ, hxint⟩
    let ψ : OpenPartialHomeomorph ↥K (ℝ × ℝ) :=
      { toFun := fun u ↦ φ u.1
        invFun := fun p ↦
          if hp : p ∈ φ.target ∩ φ.symm ⁻¹' interior K then
            ⟨φ.symm p, interior_subset hp.2⟩
          else ⟨x, hx⟩
        source := Subtype.val ⁻¹' V
        target := φ.target ∩ φ.symm ⁻¹' interior K
        map_source' := fun u hu ↦ ⟨φ.map_source hu.1, by
          change φ.symm (φ u.1) ∈ interior K
          rw [φ.left_inv hu.1]; exact hu.2⟩
        map_target' := fun p hp ↦ by
          simp only [hp, ↓reduceDIte, mem_preimage, V, mem_inter_iff]
          exact ⟨φ.map_target hp.1, hp.2⟩
        left_inv' := fun u hu ↦ by
          have hp : φ u.1 ∈ φ.target ∩ φ.symm ⁻¹' interior K :=
            ⟨φ.map_source hu.1, by
              change φ.symm (φ u.1) ∈ interior K
              rw [φ.left_inv hu.1]; exact hu.2⟩
          simp only [hp, ↓reduceDIte]
          exact Subtype.ext (φ.left_inv hu.1)
        right_inv' := fun p hp ↦ by
          simp only [hp, ↓reduceDIte]
          exact φ.right_inv hp.1
        open_source := hVopen.preimage continuous_subtype_val
        open_target := φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target isOpen_interior
        continuousOn_toFun :=
          φ.continuousOn_toFun.comp continuous_subtype_val.continuousOn fun _ hu ↦ hu.1
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hbase : Continuous
              (fun p : ↥(φ.target ∩ φ.symm ⁻¹' interior K) ↦
                (⟨φ.symm p.1, interior_subset p.2.2⟩ : ↥K)) :=
            Continuous.subtype_mk
              (continuousOn_iff_continuous_domRestrict.mp
                (φ.continuousOn_invFun.mono inter_subset_left)) _
          exact hbase.congr fun p ↦ by simp [Set.domRestrict, p.2] }
    exact TopologicalSpace.notMem_manifoldBoundary2_of_exists_planeChart ψ hxV

/-- Under the subspace inclusion `↥P.carrier ↪ S`, the intrinsic `2`-manifold boundary
`manifoldBoundary2 ↥P.carrier` maps onto `frontier P.carrier`. -/
theorem val_manifoldBoundary2_eq_frontier (hS : IsTopologicalSurface S)
    (P : CompactBorderedSubsurface S) :
    Subtype.val '' TopologicalSpace.manifoldBoundary2 ↥P.carrier = frontier P.carrier := by
  have : T2Space S := hS.1
  ext x
  rw [P.isClosed_carrier.frontier_eq]
  simp only [mem_image, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨y, hy⟩, hyb, rfl⟩
    refine ⟨hy, fun hint ↦ ?_⟩
    exact ((notMem_manifoldBoundary2_iff_mem_interior hS P.isSurfaceWithBoundary hy).2 hint) hyb
  · rintro ⟨hx, hxnot⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    by_contra hnot
    exact hxnot ((notMem_manifoldBoundary2_iff_mem_interior hS P.isSurfaceWithBoundary hx).1 hnot)

/-- Under the subspace inclusion `↥P.carrier ↪ S`, the manifold interior
`(manifoldBoundary2 ↥P.carrier)ᶜ` maps onto `interior P.carrier`. -/
theorem val_compl_manifoldBoundary2_eq_interior (hS : IsTopologicalSurface S)
    (P : CompactBorderedSubsurface S) :
    Subtype.val '' (TopologicalSpace.manifoldBoundary2 ↥P.carrier)ᶜ = interior P.carrier := by
  ext x
  simp only [mem_image, mem_compl_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, hyb, rfl⟩
    exact (notMem_manifoldBoundary2_iff_mem_interior hS P.isSurfaceWithBoundary hy).1 hyb
  · intro hint
    have hx : x ∈ P.carrier := interior_subset hint
    exact ⟨⟨x, hx⟩,
      (notMem_manifoldBoundary2_iff_mem_interior hS P.isSurfaceWithBoundary hx).2 hint, rfl⟩

/-- Every point in a `2`-manifold with boundary lies in the closure of the manifold interior. -/
theorem closure_compl_manifoldBoundary2 {M : Type*} [TopologicalSpace M]
    (hM : TopologicalSpace.IsSurfaceWithBoundary M) :
    closure (TopologicalSpace.manifoldBoundary2 M)ᶜ = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨φ, hxφ⟩ := hM.exists_chart x
  have hsymm_cont : ContinuousAt φ.symm (φ x) :=
    φ.continuousOn_invFun.continuousAt (φ.open_target.mem_nhds (φ.map_source hxφ))
  have hpre : φ.symm ⁻¹' (φ.source ∩ U) ∈ 𝓝 (φ x) := by
    refine hsymm_cont.preimage_mem_nhds ?_
    rw [φ.left_inv hxφ]
    exact Filter.inter_mem (φ.open_source.mem_nhds hxφ) hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (φ.open_target.mem_nhds (φ.map_source hxφ)) hpre)
  have hx2 : 0 ≤ (φ x).2.1 := Set.mem_Ici.mp (φ x).2.2
  let q : ℝ × Set.Ici (0 : ℝ) :=
    ((φ x).1, ⟨(φ x).2.1 + ε / 2, Set.mem_Ici.mpr (by linarith)⟩)
  have hq_ball : q ∈ Metric.ball (φ x) ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · change dist (φ x).1 (φ x).1 < ε; simp [hε]
    · change dist q.2 (φ x).2 < ε
      rw [Subtype.dist_eq, Real.dist_eq]
      have hsub : (q.2 : ℝ) - (φ x).2.1 = ε / 2 := by simp [q]
      rw [hsub, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  have hq_target : q ∈ φ.target := (hball hq_ball).1
  have hq_pre : φ.symm q ∈ φ.source ∩ U := (hball hq_ball).2
  refine ⟨φ.symm q, hq_pre.2, ?_⟩
  rw [mem_compl_iff]
  intro hb
  have hpos : 0 < (φ (φ.symm q)).2.1 := by
    have hq_eq : φ (φ.symm q) = q := φ.right_inv hq_target
    rw [hq_eq]
    change 0 < (φ x).2.1 + ε / 2
    linarith
  exact TopologicalSpace.notMem_manifoldBoundary2_of_exists_planeChart
    (upperHalfToPlaneChart φ (φ.symm q)) ⟨φ.map_target hq_target, hpos⟩ hb

/-! ### 2. Boundary Circle Components and Brown's Collar -/

/-- Every point of `manifoldBoundary2 M` admits an open neighborhood homeomorphic to `ℝ`. -/
theorem exists_openEmbedding_real_boundary {M : Type*} [TopologicalSpace M]
    (_hM : TopologicalSpace.IsSurfaceWithBoundary M) (b : TopologicalSpace.manifoldBoundary2 M) :
    ∃ e : ℝ → TopologicalSpace.manifoldBoundary2 M, IsOpenEmbedding e ∧ b ∈ Set.range e := by
  obtain ⟨φ, hbφ, hb0⟩ := b.2
  let a : ℝ := (φ b.1).1
  have hpair_b : (a, (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))) = φ b.1 :=
    Prod.ext rfl (Subtype.ext hb0.symm)
  have htarget_nhd : φ.target ∈ 𝓝 (a, (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))) := by
    refine φ.open_target.mem_nhds ?_
    rw [hpair_b]
    exact φ.map_source hbφ
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp htarget_nhd
  let IooHomeo : Ioo (a - r) (a + r) ≃ₜ ℝ :=
    { toFun := fun t ↦ (_root_.orderIsoIooNegOneOne ℝ).symm ⟨(t.1 - a) / r, by
        change (t.1 - a) / r ∈ Ioo (-1 : ℝ) 1
        rw [mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr]
        exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
      invFun := fun s ↦ ⟨a + r * (_root_.orderIsoIooNegOneOne ℝ s).1, by
        have hs := (_root_.orderIsoIooNegOneOne ℝ s).2
        change a + r * (_root_.orderIsoIooNegOneOne ℝ s).1 ∈ Ioo (a - r) (a + r)
        rw [mem_Ioo]
        exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩⟩
      left_inv := fun t ↦ Subtype.ext <| by
        simp only [OrderIso.apply_symm_apply]
        field_simp [hr.ne']; ring
      right_inv := fun s ↦ by
        apply (_root_.orderIsoIooNegOneOne ℝ).injective
        apply Subtype.ext
        simp only [OrderIso.apply_symm_apply, add_sub_cancel_left]
        field_simp [hr.ne']
      continuous_toFun := (_root_.orderIsoIooNegOneOne ℝ).symm.continuous.comp <|
        Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div_const r)
          fun t ↦ by
            change (t.1 - a) / r ∈ Ioo (-1 : ℝ) 1
            rw [mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr]
            exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      continuous_invFun := Continuous.subtype_mk (continuous_const.add
        (continuous_const.mul (continuous_subtype_val.comp
          (_root_.orderIsoIooNegOneOne ℝ).continuous)))
          fun s ↦ by
            have hs := (_root_.orderIsoIooNegOneOne ℝ s).2
            change a + r * (_root_.orderIsoIooNegOneOne ℝ s).1 ∈ Ioo (a - r) (a + r)
            rw [mem_Ioo]
            exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ }
  have hmem_ball : ∀ t ∈ Ioo (a - r) (a + r),
      (t, (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))) ∈ φ.target := fun t ht ↦ by
    refine hrball ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ (by simp [hr])
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let g : Ioo (a - r) (a + r) → TopologicalSpace.manifoldBoundary2 M := fun t ↦
    ⟨φ.symm (t.1, ⟨0, le_rfl⟩), by
      refine ⟨φ, φ.map_target (hmem_ball t.1 t.2), ?_⟩
      rw [φ.right_inv (hmem_ball t.1 t.2)]⟩
  have hg_cont : Continuous g := Continuous.subtype_mk
    (φ.continuousOn_invFun.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun t ↦ hmem_ball t.1 t.2) _
  have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ by
    have hq := congrArg φ (congrArg Subtype.val h)
    dsimp only [g] at hq
    rw [φ.right_inv (hmem_ball t₁.1 t₁.2), φ.right_inv (hmem_ball t₂.1 t₂.2)] at hq
    exact Subtype.ext (congrArg Prod.fst hq)
  let U : Set (TopologicalSpace.manifoldBoundary2 M) :=
    {z | z.1 ∈ φ.source ∧ (φ z.1).1 ∈ Ioo (a - r) (a + r) ∧ (φ z.1).2.1 < r}
  have hUopen : IsOpen U := by
    have h1 : IsOpen {z : M | z ∈ φ.source ∧ (φ z).1 ∈ Ioo (a - r) (a + r) ∧ (φ z).2.1 < r} :=
      φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source
        ((isOpen_Ioo.preimage continuous_fst).inter
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
    exact h1.preimage continuous_subtype_val
  have hrange : Set.range g = U := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨φ.map_target (hmem_ball t.1 t.2), ?_, ?_⟩
      · rw [φ.right_inv (hmem_ball t.1 t.2)]; exact t.2
      · rw [φ.right_inv (hmem_ball t.1 t.2)]; exact hr
    · rintro ⟨hzφ, hz1, _⟩
      have hz0 : (φ z.1).2.1 = 0 := by
        by_contra hne
        have hpos : 0 < (φ z.1).2.1 :=
          lt_of_le_of_ne (Set.mem_Ici.mp (φ z.1).2.2) (Ne.symm hne)
        exact TopologicalSpace.notMem_manifoldBoundary2_of_exists_planeChart
          (upperHalfToPlaneChart φ z.1) ⟨hzφ, hpos⟩ z.2
      refine ⟨⟨(φ z.1).1, hz1⟩, Subtype.ext ?_⟩
      dsimp only [g]
      have hpair : ((φ z.1).1, (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))) = φ z.1 :=
        Prod.ext rfl (Subtype.ext hz0.symm)
      rw [hpair, φ.left_inv hzφ]
  have hg_openEmb : IsOpenEmbedding g := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hg_cont hg_inj ?_
    let invG : U → Ioo (a - r) (a + r) := fun u ↦ ⟨(φ u.1.1).1, u.2.2.1⟩
    let eG : Ioo (a - r) (a + r) ≃ₜ U :=
      { toFun := fun t ↦ ⟨g t, hrange ▸ mem_range_self t⟩
        invFun := invG
        left_inv := fun t ↦ Subtype.ext <| by
          change (φ (φ.symm (t.1, ⟨0, le_rfl⟩))).1 = t.1
          rw [φ.right_inv (hmem_ball t.1 t.2)]
        right_inv := fun u ↦ Subtype.ext <| Subtype.ext <| by
          change φ.symm ((φ u.1.1).1, ⟨0, le_rfl⟩) = u.1.1
          have hz0 : (φ u.1.1).2.1 = 0 := by
            by_contra hne
            have hpos : 0 < (φ u.1.1).2.1 :=
              lt_of_le_of_ne (Set.mem_Ici.mp (φ u.1.1).2.2) (Ne.symm hne)
            exact TopologicalSpace.notMem_manifoldBoundary2_of_exists_planeChart
              (upperHalfToPlaneChart φ u.1.1) ⟨u.2.1, hpos⟩ u.1.2
          have hpair : ((φ u.1.1).1, (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))) = φ u.1.1 :=
            Prod.ext rfl (Subtype.ext hz0.symm)
          rw [hpair, φ.left_inv u.2.1]
        continuous_toFun := Continuous.subtype_mk hg_cont _
        continuous_invFun := Continuous.subtype_mk (continuous_fst.comp <|
          φ.continuousOn_toFun.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
            fun u ↦ u.2.1) _ }
    intro V hV
    have : g '' V = Subtype.val '' (eG '' V) := by
      ext z
      simp only [mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨eG t, ⟨t, ht, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, rfl⟩
    rw [this]
    exact hUopen.isOpenMap_subtype_val _ (eG.isOpenMap _ hV)
  refine ⟨g ∘ IooHomeo.symm, hg_openEmb.comp IooHomeo.symm.isOpenEmbedding, ?_⟩
  refine ⟨IooHomeo ⟨a, by linarith, by linarith⟩, ?_⟩
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  apply Subtype.ext
  dsimp only [g]
  rw [hpair_b, φ.left_inv hbφ]

/-- On any `IsSurfaceWithBoundary M`, `manifoldBoundary2 M` is locally connected. -/
theorem locallyConnectedSpace_manifoldBoundary2 {M : Type*} [TopologicalSpace M]
    (hM : TopologicalSpace.IsSurfaceWithBoundary M) :
    LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 M) := by
  refine locallyConnectedSpace_of_connected_bases
    (fun (_ : TopologicalSpace.manifoldBoundary2 M)
      (U : Set (TopologicalSpace.manifoldBoundary2 M)) ↦ U)
    (fun x U ↦ IsOpen U ∧ x ∈ U ∧ IsPreconnected U) ?_ ?_
  · intro x
    refine ⟨fun W ↦ ?_⟩
    constructor
    · intro hW
      obtain ⟨e, he, hx⟩ := exists_openEmbedding_real_boundary hM x
      obtain ⟨r, rfl⟩ := hx
      have hpre : e ⁻¹' W ∈ 𝓝 r := he.continuous.continuousAt.preimage_mem_nhds hW
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
      refine ⟨e '' Metric.ball r ε, ⟨he.isOpenMap _ Metric.isOpen_ball,
        mem_image_of_mem e (Metric.mem_ball_self hε),
        (convex_ball r ε).isPreconnected.image e he.continuous.continuousOn⟩,
        image_subset_iff.mpr hball⟩
    · rintro ⟨U, ⟨hUo, hxU, _⟩, hUW⟩
      exact Filter.mem_of_superset (hUo.mem_nhds hxU) hUW
  · intro _ _ h; exact h.2.2

/-- Every connected component of the boundary `manifoldBoundary2 ↥P.carrier` of a compact
bordered subsurface is homeomorphic to `Circle`. -/
theorem connectedComponent_boundary_homeomorph_circle (P : CompactBorderedSubsurface S)
    (c : ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) :
    Nonempty (↥((ConnectedComponents.mk : _ → _) ⁻¹' {c}) ≃ₜ Circle) := by
  have hM := P.isSurfaceWithBoundary
  have : T2Space ↥P.carrier := hM.t2Space
  have : SecondCountableTopology ↥P.carrier := hM.secondCountableTopology
  have : LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    locallyConnectedSpace_manifoldBoundary2 hM
  have hclosed_b : IsClosed (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    hM.isClosed_manifoldBoundary2
  have : CompactSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    isCompact_iff_compactSpace.mp hclosed_b.isCompact
  let C : Set (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    (ConnectedComponents.mk : _ → _) ⁻¹' {c}
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  have hCeq : C = connectedComponent x := by
    ext y
    change ConnectedComponents.mk y = ConnectedComponents.mk x ↔ y ∈ connectedComponent x
    rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
  have hCopen : IsOpen C := hCeq ▸ isOpen_connectedComponent
  have hCclosed : IsClosed C := hCeq ▸ isClosed_connectedComponent
  have : CompactSpace ↥C := isCompact_iff_compactSpace.mp hCclosed.isCompact
  have : ConnectedSpace ↥C :=
    isConnected_iff_connectedSpace.mp (hCeq ▸ isConnected_connectedComponent)
  have hcov : ∀ y : ↥C, ∃ e : ℝ → ↥C, IsOpenEmbedding e ∧ y ∈ Set.range e := fun y ↦ by
    obtain ⟨e, he, hy⟩ := exists_openEmbedding_real_boundary hM y.1
    obtain ⟨r, hr⟩ := hy
    let U : Set ℝ := e ⁻¹' C
    have hUopen : IsOpen U := hCopen.preimage he.continuous
    have hrU : r ∈ U := by simp [U, hr]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen r hrU
    let eBall : ℝ ≃ₜ Metric.ball r ε :=
      { toFun := fun s ↦ ⟨r + ε * (_root_.orderIsoIooNegOneOne ℝ s).1, by
          have hs := (_root_.orderIsoIooNegOneOne ℝ s).2
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hε]
          nlinarith [abs_lt.mpr hs]⟩
        invFun := fun t ↦ (_root_.orderIsoIooNegOneOne ℝ).symm ⟨(t.1 - r) / ε, by
          rw [mem_Ioo, lt_div_iff₀ hε, div_lt_iff₀ hε]
          have ht := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp t.2)
          exact ⟨by linarith, by linarith⟩⟩
        left_inv := fun s ↦ by
          apply (_root_.orderIsoIooNegOneOne ℝ).injective
          apply Subtype.ext
          simp only [OrderIso.apply_symm_apply, add_sub_cancel_left]
          field_simp [hε.ne']
        right_inv := fun t ↦ Subtype.ext <| by
          simp only [OrderIso.apply_symm_apply]
          field_simp [hε.ne']; ring
        continuous_toFun := Continuous.subtype_mk (continuous_const.add
          (continuous_const.mul (continuous_subtype_val.comp
            (_root_.orderIsoIooNegOneOne ℝ).continuous)))
          fun s ↦ by
            have hs := (_root_.orderIsoIooNegOneOne ℝ s).2
            rw [Metric.mem_ball, Real.dist_eq]
            dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
            rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
            nlinarith [abs_lt.mpr hs]
        continuous_invFun := (_root_.orderIsoIooNegOneOne ℝ).symm.continuous.comp <|
          Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div_const ε)
          fun t ↦ by
            rw [mem_Ioo, lt_div_iff₀ hε, div_lt_iff₀ hε]
            have ht := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp t.2)
            dsimp only [Pi.sub_apply]
            exact ⟨by linarith, by linarith⟩ }
    let f : ℝ → ↥C := fun s ↦ ⟨e (eBall s).1, hball (eBall s).2⟩
    have hf_open : IsOpenEmbedding f := by
      have hsub : IsOpenEmbedding (Subtype.val : ↥C → _) := hCopen.isOpenEmbedding_subtypeVal
      refine (hsub.of_comp_iff f).mp ?_
      change IsOpenEmbedding (fun s ↦ e (eBall s).1)
      exact (he.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal).comp eBall.isOpenEmbedding
    refine ⟨f, hf_open, eBall.symm ⟨r, Metric.mem_ball_self hε⟩, Subtype.ext ?_⟩
    simp [f, hr]
  rcases PaperLib.TopologicalSpace.connected_openArcCover_dichotomy hcov with h | ⟨⟨eR⟩⟩
  · exact h
  · exfalso
    have hcomp : IsCompact (univ : Set ℝ) :=
      eR.isCompact_preimage.mp (by simpa using (isCompact_univ : IsCompact (univ : Set ↥C)))
    obtain ⟨R, hRbd⟩ := hcomp.isBounded.subset_closedBall 0
    have hmem : ‖|R| + 1‖ ≤ R := mem_closedBall_zero_iff.mp (hRbd (mem_univ (|R| + 1)))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hmem
    linarith [le_abs_self R]

/-- The boundary `manifoldBoundary2 ↥P.carrier` of any compact bordered subsurface has finitely
many connected components. -/
theorem finite_connectedComponents_boundary (P : CompactBorderedSubsurface S) :
    Finite (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) := by
  have hM := P.isSurfaceWithBoundary
  have : T2Space ↥P.carrier := hM.t2Space
  have : LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    locallyConnectedSpace_manifoldBoundary2 hM
  have hclosed_b : IsClosed (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    hM.isClosed_manifoldBoundary2
  have : CompactSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    isCompact_iff_compactSpace.mp hclosed_b.isCompact
  let U : ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier) →
      Set (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    fun c ↦ (ConnectedComponents.mk : _ → _) ⁻¹' {c}
  have hUo : ∀ c, IsOpen (U c) := fun c ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have hpre : U (ConnectedComponents.mk x) = connectedComponent x := by
      ext y
      change ConnectedComponents.mk y = ConnectedComponents.mk x ↔ y ∈ connectedComponent x
      rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
    exact hpre ▸ isOpen_connectedComponent
  have hcov : (univ : Set (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) ⊆
      ⋃ c, U c := fun y _ ↦ mem_iUnion.mpr ⟨ConnectedComponents.mk y, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo hcov
  have hmem : ∀ c : ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier),
      c ∈ t := fun c ↦ by
    obtain ⟨y, hy⟩ := Quotient.exists_rep c
    obtain ⟨c', hc', hyc'⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    have hEq : ConnectedComponents.mk y = c' := by simpa [U] using hyc'
    have hy' : ConnectedComponents.mk y = c := hy
    rw [← hy', hEq]
    exact hc'
  exact Finite.of_injective (fun c ↦ (⟨c, hmem c⟩ : t)) fun _ _ h ↦ congrArg Subtype.val h

private def halfPlaneEquivEuclideanHalfSpace :
    ℝ × Set.Ici (0 : ℝ) ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨WithLp.toLp 2 ![p.2.1, p.1], p.2.2⟩
  invFun q := (q.1 1, ⟨q.1 0, q.2⟩)
  left_inv p := Prod.ext rfl (Subtype.ext rfl)
  right_inv q := Subtype.ext <| (WithLp.equiv 2 (Fin 2 → ℝ)).injective <| by
    ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_subtype_val.comp continuous_snd
      · exact continuous_fst)
  continuous_invFun := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
    · exact (continuous_apply 1).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).comp continuous_subtype_val)
    · exact (continuous_apply 0).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).comp continuous_subtype_val)

theorem exists_collar_of_isSurfaceWithBoundary {M : Type*} [TopologicalSpace M]
    (hM : TopologicalSpace.IsSurfaceWithBoundary M)
    [CompactSpace (TopologicalSpace.manifoldBoundary2 M)] :
    ∃ c : TopologicalSpace.manifoldBoundary2 M × Set.Ico (0 : ℝ) 1 → M,
      IsOpenEmbedding c ∧
      (∀ b, c (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1) ∧
      (∀ b (t : Set.Ico (0 : ℝ) 1), 0 < (t : ℝ) →
        c (b, t) ∉ TopologicalSpace.manifoldBoundary2 M) := by
  classical
  have : T2Space M := hM.t2Space
  let chartOf : M → OpenPartialHomeomorph M (EuclideanHalfSpace 2) :=
    fun x ↦ (Classical.choose (hM.exists_chart x)).transHomeomorph
      halfPlaneEquivEuclideanHalfSpace
  let cs : ChartedSpace (EuclideanHalfSpace 2) M :=
    { atlas := Set.range chartOf
      chartAt := chartOf
      mem_chart_source := fun x ↦ Classical.choose_spec (hM.exists_chart x)
      chart_mem_atlas := fun x ↦ mem_range_self x }
  have hb_eq : (@ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ (1 + 1)) M _ cs) =
      TopologicalSpace.manifoldBoundary2 M := by
    ext x
    constructor
    · intro hx
      have h0 : (chartOf x x).1 0 = 0 :=
        (@Geometry.FlowCurrentManifold.isBoundaryPoint_iff_chart_zero 1 M _ cs
          (chartOf x) x (Classical.choose_spec (hM.exists_chart x))).mp hx
      refine ⟨Classical.choose (hM.exists_chart x),
        Classical.choose_spec (hM.exists_chart x), ?_⟩
      exact h0
    · rintro ⟨φ, hxφ, hφ0⟩
      let ψ : OpenPartialHomeomorph M (EuclideanHalfSpace 2) :=
        φ.transHomeomorph halfPlaneEquivEuclideanHalfSpace
      have hxψ : x ∈ ψ.source := hxφ
      let tr := ψ.symm.trans (chartOf x)
      have hxtr : ψ x ∈ tr.source := by
        refine ⟨ψ.map_source hxψ, ?_⟩
        change ψ.symm (ψ x) ∈ (chartOf x).source
        rw [ψ.left_inv hxψ]
        exact Classical.choose_spec (hM.exists_chart x)
      have hψ0 : (ψ x).1 0 = 0 := by simpa [ψ, halfPlaneEquivEuclideanHalfSpace] using hφ0
      have heq := (Geometry.FlowCurrentManifold.euclideanHalfSpace_homeomorph_preserves_boundary
        (n := 1) tr.open_source tr.open_target tr.toHomeomorphSourceTarget
        ⟨ψ x, hxtr⟩).mpr hψ0
      have hchart0 : (chartOf x x).1 0 = 0 := by
        have hval : (tr (ψ x)).1 0 = (chartOf x x).1 0 := by
          simp only [tr, OpenPartialHomeomorph.trans_apply, ψ.left_inv hxψ]
        change (tr.toHomeomorphSourceTarget ⟨ψ x, hxtr⟩).1.1 0 = 0 at heq
        simpa [hval] using heq
      exact (@Geometry.FlowCurrentManifold.isBoundaryPoint_iff_chart_zero 1 M _ cs
        (chartOf x) x (Classical.choose_spec (hM.exists_chart x))).mpr hchart0
  have hcompact_b :
      IsCompact (@ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ (1 + 1)) M _ cs) := by
    rw [hb_eq]
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hc_sp :
      CompactSpace (@ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ (1 + 1)) M _ cs) :=
    isCompact_iff_compactSpace.mp hcompact_b
  obtain ⟨c₀, hc₀⟩ := @Geometry.FlowCurrentManifold.exists_boundaryCollar_of_compactBoundary
    1 0 M _ cs _ hc_sp _
  let bEquiv : TopologicalSpace.manifoldBoundary2 M ≃ₜ
      (@ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ (1 + 1)) M _ cs) :=
    Homeomorph.setCongr hb_eq.symm
  let c : TopologicalSpace.manifoldBoundary2 M × Set.Ico (0 : ℝ) 1 → M :=
    fun p ↦ c₀ (bEquiv p.1, p.2)
  refine ⟨c, hc₀.isOpenEmbedding.comp (bEquiv.prodCongr (Homeomorph.refl _)).isOpenEmbedding,
    fun b ↦ hc₀.apply_zero (bEquiv b), fun b t ht hmem ↦ ?_⟩
  have hint := @Geometry.FlowCurrentManifold.boundaryCollar_image_interior 1 M _ cs c₀ hc₀
    (bEquiv b) t ht
  have hmem' : c₀ (bEquiv b, t) ∈
      (@ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ (1 + 1)) M _ cs) :=
    (Set.ext_iff.mp hb_eq _).mpr hmem
  rw [← @ModelWithCorners.compl_boundary ℝ _ _ _ _ _ _ (𝓡∂ (1 + 1)) M _ cs] at hint
  exact hint hmem'

/-- Brown's boundary collar theorem for compact bordered subsurfaces: `manifoldBoundary2 ↥P.carrier`
admits a global open collar embedding into `↥P.carrier`. -/
theorem exists_boundaryCollar (P : CompactBorderedSubsurface S) :
    ∃ c : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier,
      IsOpenEmbedding c ∧
      (∀ b, c (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1) ∧
      (∀ b (t : Set.Ico (0 : ℝ) 1), 0 < (t : ℝ) →
        c (b, t) ∉ TopologicalSpace.manifoldBoundary2 ↥P.carrier) := by
  have hM := P.isSurfaceWithBoundary
  have : T2Space ↥P.carrier := hM.t2Space
  have : CompactSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    isCompact_iff_compactSpace.mp hM.isClosed_manifoldBoundary2.isCompact
  exact exists_collar_of_isSurfaceWithBoundary hM

/-- The interior of a boundary collar of `P` maps into `interior P.carrier`. -/
theorem exists_boundaryCollar_interior (hS : IsTopologicalSurface S)
    (P : CompactBorderedSubsurface S) :
    ∃ c : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier,
      IsOpenEmbedding c ∧
      (∀ b, c (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1) ∧
      (∀ b (t : Set.Ico (0 : ℝ) 1), 0 < (t : ℝ) → (c (b, t)).1 ∈ interior P.carrier) := by
  obtain ⟨c, hc_emb, hc0, hc_int⟩ := P.exists_boundaryCollar
  refine ⟨c, hc_emb, hc0, fun b t ht ↦
    (notMem_manifoldBoundary2_iff_mem_interior hS
      P.isSurfaceWithBoundary (c (b, t)).2).mp (hc_int b t ht)⟩

/-- A compact bordered subsurface `P ⊆ S` is the closure of its topological interior
`interior P`. -/
theorem closure_interior_carrier (hS : IsTopologicalSurface S)
    (P : CompactBorderedSubsurface S) :
    closure (interior P.carrier) = P.carrier := by
  have : T2Space S := hS.1
  refine Subset.antisymm (closure_minimal interior_subset P.isClosed_carrier) ?_
  intro x hx
  have h1 : (⟨x, hx⟩ : ↥P.carrier) ∈
      closure (TopologicalSpace.manifoldBoundary2 ↥P.carrier)ᶜ := by
    rw [closure_compl_manifoldBoundary2 P.isSurfaceWithBoundary]
    exact mem_univ _
  rw [mem_closure_iff_nhds] at h1 ⊢
  intro U hU
  obtain ⟨y, hyU, hycompl⟩ := h1 (Subtype.val ⁻¹' U)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  exact ⟨y.1, hyU,
    (notMem_manifoldBoundary2_iff_mem_interior hS P.isSurfaceWithBoundary y.2).1 hycompl⟩


end CompactBorderedSubsurface

end PaperLib
