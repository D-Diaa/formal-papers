/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Surface.BorderedSubsurface
public import PaperLib.Topology.Surface.BorderedSubsurfaceBicollar

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PaperLib.Topology.Surface.OrientabilityEnds
import PaperLib.Topology.Surface.SurfacePatchUnpinch
import PaperLib.Topology.SurfaceMappingClass.SurfaceChartTools
import PaperLib.Topology.SurfaceMappingClass.SurfaceDiskCover

/-!
# Canonical Exhaustions of Topological Surfaces by Compact Bordered Subsurfaces

This module defines `PaperLib.CanonicalSurfaceExhaustion` and proves Richards's canonical
compact exhaustion theorem (`PaperLib.exists_canonicalSurfaceExhaustion`): every nonempty
connected topological $2$-manifold without boundary admits an exhaustion
`K₀ ⊆ interior K₁ ⊆ K₁ ⊆ interior K₂ ⊆ ⋯` by compact bordered subsurfaces whose complementary
connected components all have noncompact closure.

## Main declarations

- `PaperLib.CanonicalSurfaceExhaustion`
- `PaperLib.exists_compactBorderedSubsurface_superset`
- `PaperLib.exists_canonicalSurfaceExhaustion`
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Manifold unitInterval

namespace PaperLib

/-! ### 1. Canonical Surface Exhaustions and Cofinality API -/

/-- A *canonical surface exhaustion* of a topological space `S` is a sequence `stage : ℕ →
CompactBorderedSubsurface S` such that `stage n ⊆ interior (stage (n + 1))`, `⋃ n, stage n = univ`,
and every connected component of `S \ stage n` has noncompact closure. -/
structure CanonicalSurfaceExhaustion (S : Type*) [TopologicalSpace S] where
  /-- The `n`-th compact bordered subsurface stage. -/
  stage : ℕ → CompactBorderedSubsurface S
  /-- Strict interior nesting between consecutive stages. -/
  subset_interior_succ : ∀ n, (stage n).carrier ⊆ interior (stage (n + 1)).carrier
  /-- Exhaustion of the ambient space. -/
  iUnion_eq_univ : (⋃ n, (stage n).carrier) = Set.univ
  /-- Unboundedness (noncompact closure) of every complementary connected component. -/
  not_isCompact_closure_compl : ∀ (n : ℕ) (c : ConnectedComponents ↥(stage n).carrierᶜ),
    ¬ IsCompact (closure (Subtype.val '' ((ConnectedComponents.mk : _ → _) ⁻¹' {c})))

namespace CanonicalSurfaceExhaustion

variable {S : Type*} [TopologicalSpace S]

@[ext]
theorem ext {K L : CanonicalSurfaceExhaustion S} (h : K.stage = L.stage) : K = L := by
  cases K; cases L; simp only [mk.injEq]; exact h

/-- Monotonicity of consecutive stages in a canonical surface exhaustion. -/
theorem stage_mono (K : CanonicalSurfaceExhaustion S) (n : ℕ) :
    (K.stage n).carrier ⊆ (K.stage (n + 1)).carrier :=
  (K.subset_interior_succ n).trans interior_subset

/-- Monotonicity of stages `m ≤ n` in a canonical surface exhaustion. -/
theorem stage_le_mono (K : CanonicalSurfaceExhaustion S) {m n : ℕ} (hmn : m ≤ n) :
    (K.stage m).carrier ⊆ (K.stage n).carrier := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (K.stage_mono _)

/-- Strict interior inclusion `(K.stage m).carrier ⊆ interior (K.stage n).carrier` for `m < n`. -/
theorem stage_lt_interior (K : CanonicalSurfaceExhaustion S) {m n : ℕ} (hmn : m < n) :
    (K.stage m).carrier ⊆ interior (K.stage n).carrier := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - (m + 1), by omega⟩
  exact (K.stage_le_mono (by omega : m ≤ m + k)).trans
    (by rw [Nat.add_right_comm]; exact K.subset_interior_succ (m + k))

/-- The open interiors of the exhaustion stages cover `S`. -/
theorem iUnion_interior_eq_univ (K : CanonicalSurfaceExhaustion S) :
    (⋃ n, interior (K.stage n).carrier) = Set.univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨n, hn⟩ := mem_iUnion.mp (K.iUnion_eq_univ.symm ▸ mem_univ x)
  exact mem_iUnion.mpr ⟨n + 1, K.subset_interior_succ n hn⟩

/-- Every compact subset of `S` lies in the interior of some exhaustion stage. -/
theorem exists_subset_interior (K : CanonicalSurfaceExhaustion S) {M : Set S} (hM : IsCompact M) :
    ∃ n : ℕ, M ⊆ interior (K.stage n).carrier := by
  obtain ⟨t, ht⟩ := hM.elim_finite_subcover (fun n ↦ interior (K.stage n).carrier)
    (fun _ ↦ isOpen_interior) fun x _ ↦ K.iUnion_interior_eq_univ.symm ▸ mem_univ x
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · exact ⟨0, ht.trans (by simp)⟩
  · obtain ⟨N, -, hN_max⟩ := Finset.exists_max_image t id ht_ne
    refine ⟨N + 1, ht.trans (iUnion₂_subset fun m hm ↦ ?_)⟩
    exact interior_subset.trans ((K.stage_le_mono (hN_max m hm)).trans (K.subset_interior_succ N))

end CanonicalSurfaceExhaustion

/-! ### 2. Connected Compact Enlargement and Complementary Component Absorption -/

private lemma isPathConnected_univ_of_surface {S : Type*} [TopologicalSpace S]
    (hS : IsTopologicalSurface S) [ConnectedSpace S] [Nonempty S] :
    IsPathConnected (univ : Set S) := by
  classical
  let : ChartedSpace (ℝ × ℝ) S := IsTopologicalSurface.chartedSpacePlane S
  obtain ⟨x₀⟩ := ‹Nonempty S›
  refine ⟨x₀, mem_univ x₀, fun y _ ↦ ?_⟩
  let P : Set S := pathComponent x₀
  have hP_open : ∀ z : S, IsOpen (pathComponent z) := fun z ↦ by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨V, hV_open, -, hwV, φ, hφ_zero⟩ :=
      Homeomorph.MappingClassGroup.exists_chart_ball_three (E := ℝ × ℝ)
        (by simp) isOpen_univ (mem_univ w)
    refine mem_of_superset (hV_open.mem_nhds hwV) fun u hu ↦ ?_
    have hball_pc : IsPathConnected (ball (0 : ℂ) 3) :=
      (convex_ball (0 : ℂ) 3).isPathConnected (nonempty_ball.mpr (by norm_num))
    obtain ⟨γC, hγC⟩ := hball_pc.joinedIn _ (mem_ball_self (by norm_num)) _ (φ ⟨u, hu⟩).2
    have hγC_ball : ∀ t, γC t ∈ ball (0 : ℂ) 3 := hγC
    let γ : Path w u :=
      { toFun := fun t ↦ (φ.symm ⟨γC t, hγC_ball t⟩).1
        continuous_toFun := continuous_subtype_val.comp
          (φ.symm.continuous.comp (Continuous.subtype_mk γC.continuous _))
        source' := by
          have h1 : (⟨γC 0, hγC_ball 0⟩ : ball (0 : ℂ) 3) = φ ⟨w, hwV⟩ :=
            Subtype.ext (γC.source.trans (congrArg Subtype.val hφ_zero.symm))
          rw [h1, φ.symm_apply_apply]
        target' := by
          have h1 : (⟨γC 1, hγC_ball 1⟩ : ball (0 : ℂ) 3) = φ ⟨u, hu⟩ :=
            Subtype.ext γC.target
          rw [h1, φ.symm_apply_apply] }
    exact hw.trans ⟨γ⟩
  have hP_cl : IsClosed P := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    refine mem_of_superset ((hP_open z).mem_nhds (mem_pathComponent_self z)) fun u hu hux ↦ ?_
    exact hz (hux.trans hu.symm)
  rcases isClopen_iff.mp ⟨hP_cl, hP_open x₀⟩ with h_emp | h_univ
  · exfalso
    have h_in : x₀ ∈ (∅ : Set S) := h_emp ▸ mem_pathComponent_self x₀
    exact h_in
  · have h_in : y ∈ P := h_univ.symm ▸ mem_univ y
    exact Nonempty.elim h_in fun γ ↦ ⟨γ, fun _ ↦ mem_univ _⟩

private lemma exists_compact_connected_patch {S : Type*} [TopologicalSpace S]
    (hS : IsTopologicalSurface S) [ConnectedSpace S]
    {M : Set S} (hM_ne : M.Nonempty) (hM_comp : IsCompact M) :
    ∃ (M_conn : Set S) (P : Homeomorph.MappingClassGroup.SurfaceDiskPatch S),
      M ⊆ M_conn ∧ IsCompact M_conn ∧ IsConnected M_conn ∧ M_conn ⊆ interior P.carrier := by
  classical
  have : T2Space S := hS.toT2Space
  have : Nonempty S := ⟨hM_ne.some⟩
  let : ChartedSpace (ℝ × ℝ) S := IsTopologicalSurface.chartedSpacePlane S
  have hpc_univ := isPathConnected_univ_of_surface hS
  have hcov_M : ∀ x ∈ M, ∃ (V : Set S) (hV : IsOpen V) (φ : V ≃ₜ ball (0 : ℂ) 3),
      x ∈ (fun z : ball (0 : ℂ) 3 ↦ (φ.symm z : S)) '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1} := by
    intro x _
    obtain ⟨V, hV, -, hxV, φ, hφ0⟩ :=
      Homeomorph.MappingClassGroup.exists_chart_ball_three (E := ℝ × ℝ)
        (by simp) isOpen_univ (mem_univ x)
    refine ⟨V, hV, φ, ⟨0, mem_ball_self (by norm_num)⟩, mem_ball_self zero_lt_one, ?_⟩
    have h0 : (⟨0, mem_ball_self (by norm_num)⟩ : ball (0 : ℂ) 3) = φ ⟨x, hxV⟩ := hφ0.symm
    dsimp only
    rw [h0, φ.symm_apply_apply]
  choose V_M hVo_M φ_M hx_M using hcov_M
  let openBallM : M → Set S := fun x ↦
    (fun z : ball (0 : ℂ) 3 ↦ ((φ_M x.1 x.2).symm z : S)) '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1}
  have hopenBallM : ∀ x : M, IsOpen (openBallM x) := fun x ↦ by
    have h_eq : openBallM x = Subtype.val '' ((φ_M x.1 x.2).symm ''
        ((Subtype.val : ball (0 : ℂ) 3 → ℂ) ⁻¹' ball (0 : ℂ) 1)) := by
      ext y
      simp only [openBallM, mem_image, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    rw [h_eq]
    exact (hVo_M x.1 x.2).isOpenMap_subtype_val _
      ((φ_M x.1 x.2).symm.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val))
  obtain ⟨tM, htM⟩ := hM_comp.elim_finite_subcover openBallM hopenBallM fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hx_M x hx⟩
  obtain ⟨x₀, hx₀M⟩ := hM_ne
  let x₀_sub : M := ⟨x₀, hx₀M⟩
  let tM' : Finset M := insert x₀_sub tM
  have hγ_ex : ∀ x : M, ∃ γ : Path x₀ (x : S), True := fun x ↦ by
    obtain ⟨γ, _⟩ := hpc_univ.joinedIn x₀ (mem_univ x₀) x.1 (mem_univ x.1)
    exact ⟨γ, trivial⟩
  choose γ_M _ using hγ_ex
  let closedBallM : M → Set S := fun x ↦
    (fun z : ball (0 : ℂ) 3 ↦ ((φ_M x.1 x.2).symm z : S)) ''
      {z | (z : ℂ) ∈ closedBall (0 : ℂ) 1}
  have hcomp_closedBallM : ∀ x : M, IsCompact (closedBallM x) := fun x ↦ by
    have h_eq : closedBallM x = (fun z : closedBall (0 : ℂ) 1 ↦
        ((φ_M x.1 x.2).symm ⟨z.1, closedBall_subset_ball (by norm_num) z.2⟩ : S)) '' Set.univ := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z.1, hz⟩, mem_univ _, rfl⟩
      · rintro ⟨z, -, rfl⟩
        exact ⟨⟨z.1, closedBall_subset_ball (by norm_num) z.2⟩, z.2, rfl⟩
    rw [h_eq]
    have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    exact isCompact_univ.image (continuous_subtype_val.comp ((φ_M x.1 x.2).symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _)))
  have hconn_closedBallM : ∀ x : M, IsConnected (closedBallM x) := fun x ↦ by
    have h_eq : closedBallM x = (fun z : closedBall (0 : ℂ) 1 ↦
        ((φ_M x.1 x.2).symm ⟨z.1, closedBall_subset_ball (by norm_num) z.2⟩ : S)) '' Set.univ := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z.1, hz⟩, mem_univ _, rfl⟩
      · rintro ⟨z, -, rfl⟩
        exact ⟨⟨z.1, closedBall_subset_ball (by norm_num) z.2⟩, z.2, rfl⟩
    rw [h_eq]
    have : ConnectedSpace ↥(closedBall (0 : ℂ) 1) :=
      isConnected_iff_connectedSpace.mp
        ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.mpr zero_le_one))
    exact isConnected_univ.image _ (continuous_subtype_val.comp ((φ_M x.1 x.2).symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))).continuousOn
  let M_conn : Set S :=
    (⋃ x ∈ tM', closedBallM x) ∪ ⋃ x ∈ tM', range (γ_M x)
  have hM_sub_Mconn : M ⊆ M_conn := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (htM hy)
    refine Or.inl (mem_biUnion (Finset.mem_insert_of_mem hx) ?_)
    obtain ⟨z, hz, rfl⟩ := hyx
    exact ⟨z, ball_subset_closedBall hz, rfl⟩
  have hMconn_comp : IsCompact M_conn :=
    (tM'.isCompact_biUnion fun x _ ↦ hcomp_closedBallM x).union
      (tM'.isCompact_biUnion fun x _ ↦ isCompact_range (γ_M x).continuous)
  have hMconn_conn : IsConnected M_conn := by
    have hx₀_mem : x₀ ∈ M_conn := Or.inr (mem_biUnion (Finset.mem_insert_self x₀_sub tM)
      ⟨0, (γ_M x₀_sub).source⟩)
    refine ⟨⟨x₀, hx₀_mem⟩, ?_⟩
    let piece : M → Set S := fun x ↦ closedBallM x ∪ range (γ_M x)
    let S_pieces : Set (Set S) := piece '' (tM' : Set M)
    have hMconn_eq : M_conn = ⋃₀ S_pieces := by
      ext y
      simp only [M_conn, S_pieces, piece, mem_union, mem_iUnion, mem_sUnion, mem_image,
        Finset.mem_coe, exists_prop]
      constructor
      · rintro (⟨x, hx, hy⟩ | ⟨x, hx, hy⟩)
        · exact ⟨piece x, ⟨x, hx, rfl⟩, Or.inl hy⟩
        · exact ⟨piece x, ⟨x, hx, rfl⟩, Or.inr hy⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, hy | hy⟩
        · exact Or.inl ⟨x, hx, hy⟩
        · exact Or.inr ⟨x, hx, hy⟩
    rw [hMconn_eq]
    refine isPreconnected_sUnion x₀ S_pieces ?_ ?_
    · rintro _ ⟨x, -, rfl⟩
      exact Or.inr (γ_M x).source_mem_range
    · rintro _ ⟨x, -, rfl⟩
      refine (hconn_closedBallM x).isPreconnected.union' ?_
        (isConnected_range (γ_M x).continuous).isPreconnected
      obtain ⟨z, hz, hzx⟩ := hx_M x.1 x.2
      exact ⟨x.1, ⟨z, ball_subset_closedBall hz, hzx⟩, (γ_M x).target_mem_range⟩
  have hcov_C : ∀ x ∈ M_conn, ∃ (V : Set S) (hV : IsOpen V) (φ : V ≃ₜ ball (0 : ℂ) 3),
      x ∈ (fun z : ball (0 : ℂ) 3 ↦ (φ.symm z : S)) '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1} := by
    intro x _
    obtain ⟨V, hV, -, hxV, φ, hφ0⟩ :=
      Homeomorph.MappingClassGroup.exists_chart_ball_three (E := ℝ × ℝ)
        (by simp) isOpen_univ (mem_univ x)
    refine ⟨V, hV, φ, ⟨0, mem_ball_self (by norm_num)⟩, mem_ball_self zero_lt_one, ?_⟩
    have h0 : (⟨0, mem_ball_self (by norm_num)⟩ : ball (0 : ℂ) 3) = φ ⟨x, hxV⟩ := hφ0.symm
    dsimp only
    rw [h0, φ.symm_apply_apply]
  choose V_C hVo_C φ_C hx_C using hcov_C
  let openBallC : M_conn → Set S := fun x ↦
    (fun z : ball (0 : ℂ) 3 ↦ ((φ_C x.1 x.2).symm z : S)) '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1}
  have hopenBallC : ∀ x : M_conn, IsOpen (openBallC x) := fun x ↦ by
    have h_eq : openBallC x = Subtype.val '' ((φ_C x.1 x.2).symm ''
        ((Subtype.val : ball (0 : ℂ) 3 → ℂ) ⁻¹' ball (0 : ℂ) 1)) := by
      ext y
      simp only [openBallC, mem_image, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    rw [h_eq]
    exact (hVo_C x.1 x.2).isOpenMap_subtype_val _
      ((φ_C x.1 x.2).symm.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val))
  obtain ⟨tC, htC⟩ := hMconn_comp.elim_finite_subcover openBallC hopenBallC fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hx_C x hx⟩
  let tC' : Finset M_conn := insert ⟨x₀, hM_sub_Mconn hx₀M⟩ tC
  let nC : ℕ := tC'.card
  have hnC_pos : 0 < nC := Finset.card_pos.mpr ⟨_, Finset.mem_insert_self _ _⟩
  let eC : Fin nC ≃ tC' := (tC'.equivFin).symm
  have h_patch_prefix : ∀ k : ℕ, k ≤ nC → 0 < k →
      ∃ P : Homeomorph.MappingClassGroup.SurfaceDiskPatch S,
        ∀ j : Fin nC, (j : ℕ) < k →
          ((fun z : ball (0 : ℂ) 3 ↦ ((φ_C (eC j).1.1 (eC j).1.2).symm z : S)) ''
            {z | (z : ℂ) ∈ closedBall (0 : ℂ) 1}) ⊆ P.carrier := by
    intro k
    induction k with
    | zero => intro _ h0; exact absurd h0 (lt_irrefl 0)
    | @succ k ih =>
      intro hk _
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · let j0 : Fin nC := ⟨0, hk⟩
        obtain ⟨P0, hP0⟩ := Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_init_chart
          (hVo_C (eC j0).1.1 (eC j0).1.2) (φ_C (eC j0).1.1 (eC j0).1.2)
        refine ⟨P0, fun j hj ↦ ?_⟩
        have hj0 : j = j0 := Fin.ext (Nat.lt_one_iff.mp hj)
        subst hj0; exact hP0.symm.subset
      · obtain ⟨Pk, hPk⟩ := ih (Nat.le_of_succ_le hk) hk_pos
        let jk : Fin nC := ⟨k, hk⟩
        obtain ⟨P_ext, hP_sub, hP_ball⟩ :=
          Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_extend_chart Pk
            (hVo_C (eC jk).1.1 (eC jk).1.2) (φ_C (eC jk).1.1 (eC jk).1.2)
        refine ⟨P_ext, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact (hPk j hlt).trans hP_sub
        · have hjk : j = jk := Fin.ext heq
          subst hjk; exact hP_ball
  obtain ⟨P, hP⟩ := h_patch_prefix nC le_rfl hnC_pos
  refine ⟨M_conn, P, hM_sub_Mconn, hMconn_comp, hMconn_conn, ?_⟩
  let U_cov : Set S := ⋃ j : Fin nC, openBallC (eC j).1
  have hU_open : IsOpen U_cov := isOpen_iUnion fun j ↦ hopenBallC (eC j).1
  have hMconn_sub_U : M_conn ⊆ U_cov := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (htC hy)
    let j : Fin nC := eC.symm ⟨x, Finset.mem_insert_of_mem hx⟩
    refine mem_iUnion.mpr ⟨j, ?_⟩
    simpa [U_cov, openBallC, j] using hyx
  have hU_sub_P : U_cov ⊆ P.carrier := iUnion_subset fun j _ hz ↦ by
    obtain ⟨w, hw, rfl⟩ := hz
    exact hP j j.2 ⟨w, ball_subset_closedBall hw, rfl⟩
  exact hMconn_sub_U.trans (interior_maximal hU_sub_P hU_open)

/-- Every nonempty compact set `M` in a connected topological surface `S` without boundary lies
in the interior of a compact bordered subsurface `K` whose complementary connected components all
have noncompact closure. -/
theorem exists_compactBorderedSubsurface_superset {S : Type*} [TopologicalSpace S]
    (hS : IsTopologicalSurface S) [ConnectedSpace S]
    {M : Set S} (hM_ne : M.Nonempty) (hM_comp : IsCompact M) :
    ∃ K : CompactBorderedSubsurface S,
      M ⊆ interior K.carrier ∧
      ∀ c : ConnectedComponents ↥K.carrierᶜ,
        ¬ IsCompact (closure (Subtype.val '' ((ConnectedComponents.mk : _ → _) ⁻¹' {c}))) := by
  classical
  have : T2Space S := hS.toT2Space
  have : SecondCountableTopology S := hS.toSecondCountableTopology
  obtain ⟨M_conn, P, hM_sub_Mconn, hMconn_comp, hMconn_conn, hMconn_sub_intP⟩ :=
    exists_compact_connected_patch hS hM_ne hM_comp
  obtain ⟨P₀, hMconn_sub_P₀, -⟩ := CompactBorderedSubsurface.exists_of_surfaceDiskPatch hS P
    (hM_ne.mono hM_sub_Mconn) hMconn_comp hMconn_conn hMconn_sub_intP
  have hM_sub_intP₀ : M ⊆ interior P₀.carrier := hM_sub_Mconn.trans hMconn_sub_P₀
  have hP₀_closed : IsClosed P₀.carrier := P₀.isCompact.isClosed
  have hP₀_compl_open : IsOpen P₀.carrierᶜ := hP₀_closed.isOpen_compl
  have hP₀_compl_lpc : LocallyPathConnectedSpace ↥P₀.carrierᶜ :=
    (hP₀_compl_open.isTopologicalSurface).isSurfaceWithBoundary.locallyPathConnectedSpace
  let compSet : ConnectedComponents ↥P₀.carrierᶜ → Set S := fun c ↦
    Subtype.val '' ((ConnectedComponents.mk : _ → _) ⁻¹' {c})
  have hcomp_eq : ∀ (c : ConnectedComponents ↥P₀.carrierᶜ) {x : ↥P₀.carrierᶜ},
      ConnectedComponents.mk x = c →
      ((ConnectedComponents.mk : _ → _) ⁻¹' {c}) = connectedComponent x := by
    intro c x hx; ext y
    simp only [mem_preimage, mem_singleton_iff]
    rw [← hx, ConnectedComponents.coe_eq_coe]
    exact ⟨fun h ↦ by rw [← h]; exact mem_connectedComponent,
      fun h ↦ (connectedComponent_eq h).symm⟩
  have hcomp_ne : ∀ c, (compSet c).Nonempty := fun c ↦ by
    obtain ⟨x, hx⟩ := Quotient.exists_rep c
    exact ⟨x.1, x, hx, rfl⟩
  have hcomp_open : ∀ c, IsOpen (compSet c) := fun c ↦ by
    obtain ⟨x, hx⟩ := Quotient.exists_rep c
    rw [show compSet c = Subtype.val '' connectedComponent x by rw [← hcomp_eq c hx]]
    exact IsOpen.isOpenMap_subtype_val hP₀_compl_open _ isOpen_connectedComponent
  have hcomp_conn : ∀ c, IsConnected (compSet c) := fun c ↦ by
    obtain ⟨x, hx⟩ := Quotient.exists_rep c
    rw [show compSet c = Subtype.val '' connectedComponent x by rw [← hcomp_eq c hx]]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hcomp_cl_inter : ∀ c, closure (compSet c) ∩ P₀.carrierᶜ = compSet c := fun c ↦ by
    obtain ⟨x, hx⟩ := Quotient.exists_rep c
    ext y; constructor
    · rintro ⟨hy_cl, hy_compl⟩
      by_contra hy_not
      let U : Set ↥P₀.carrierᶜ := (connectedComponent x)ᶜ
      have hU_open : IsOpen (Subtype.val '' U) :=
        IsOpen.isOpenMap_subtype_val hP₀_compl_open _ isClosed_connectedComponent.isOpen_compl
      have hyU : y ∈ Subtype.val '' U := ⟨⟨y, hy_compl⟩, fun hyc ↦
        hy_not ⟨⟨y, hy_compl⟩, hcomp_eq c hx ▸ hyc, rfl⟩, rfl⟩
      obtain ⟨z, hzU, hzC⟩ := mem_closure_iff.mp hy_cl _ hU_open hyU
      obtain ⟨u, huU, rfl⟩ := hzU
      obtain ⟨v, hvC, hvu⟩ := hzC
      have hvu_sub : v = u := Subtype.ext hvu
      exact huU (hvu_sub ▸ (hcomp_eq c hx ▸ hvC))
    · intro hy
      exact ⟨subset_closure hy, by
        obtain ⟨u, _, rfl⟩ := hy; exact u.2⟩
  have hcomp_cl_meet : ∀ c, (P₀.carrier ∩ closure (compSet c)).Nonempty := fun c ↦ by
    by_contra h_emp
    have hdisj : Disjoint P₀.carrier (closure (compSet c)) :=
      Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h_emp)
    have hcl_eq : closure (compSet c) = compSet c := by
      refine Subset.antisymm (fun y hy ↦ ?_) subset_closure
      exact (hcomp_cl_inter c).subset ⟨hy, hdisj.symm.notMem_of_mem_left hy⟩
    have hclopen : IsClopen (compSet c) := ⟨hcl_eq ▸ isClosed_closure, hcomp_open c⟩
    rcases isClopen_iff.mp hclopen with h0 | h1
    · exact (hcomp_ne c).ne_empty h0
    · obtain ⟨p, hp⟩ := P₀.nonempty
      have hp_comp : p ∈ compSet c := h1 ▸ mem_univ p
      obtain ⟨u, _, rfl⟩ := hp_comp
      exact u.2 hp
  let B : Set (ConnectedComponents ↥P₀.carrierᶜ) := {c | IsCompact (closure (compSet c))}
  have : Finite (ConnectedComponents ↥P₀.carrierᶜ) := P₀.finite_connectedComponents_compl hS
  have hB_fin : B.Finite := Set.toFinite B
  let B_fin : Finset (ConnectedComponents ↥P₀.carrierᶜ) := hB_fin.toFinset
  let K_set : Set S := P₀.carrier ∪ ⋃ c ∈ B, closure (compSet c)
  have hK_eq_fin : K_set = P₀.carrier ∪ ⋃ c ∈ B_fin, closure (compSet c) := by
    ext y; simp [K_set, B_fin]
  have hP₀_sub_K : P₀.carrier ⊆ K_set := subset_union_left
  have hM_sub_intK : M ⊆ interior K_set := hM_sub_intP₀.trans (interior_mono hP₀_sub_K)
  have hK_ne : K_set.Nonempty := P₀.nonempty.mono hP₀_sub_K
  have hK_comp : IsCompact K_set :=
    P₀.isCompact.union (hB_fin.isCompact_biUnion fun c hc ↦ hc)
  have hK_conn : IsConnected K_set := by
    refine ⟨hK_ne, ?_⟩
    rw [hK_eq_fin]
    induction B_fin using Finset.induction with
    | empty => simpa using P₀.isConnected.isPreconnected
    | @insert c F _ ih =>
      have h_eq : P₀.carrier ∪ ⋃ c' ∈ insert c F, closure (compSet c') =
          (P₀.carrier ∪ ⋃ c' ∈ F, closure (compSet c')) ∪ closure (compSet c) := by
        ext y
        simp only [mem_union, mem_iUnion, Finset.mem_insert, exists_prop]
        constructor
        · rintro (hy | ⟨c', rfl | hc'F, hyc⟩)
          · exact Or.inl (Or.inl hy)
          · exact Or.inr hyc
          · exact Or.inl (Or.inr ⟨c', hc'F, hyc⟩)
        · rintro ((hy | ⟨c', hc'F, hyc⟩) | hyc)
          · exact Or.inl hy
          · exact Or.inr ⟨c', Or.inr hc'F, hyc⟩
          · exact Or.inr ⟨c, Or.inl rfl, hyc⟩
      rw [h_eq]
      obtain ⟨p, hpP, hpc⟩ := hcomp_cl_meet c
      exact ih.union' ⟨p, Or.inl hpP, hpc⟩ (hcomp_conn c).closure.isPreconnected
  obtain ⟨b, hb_emb, hb0, hb_pos, hb_neg⟩ := P₀.exists_boundaryBicollar hS
  have hbd_lconn : LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 ↥P₀.carrier) :=
    CompactBorderedSubsurface.locallyConnectedSpace_manifoldBoundary2 P₀.isSurfaceWithBoundary
  have hK_swb : TopologicalSpace.IsSurfaceWithBoundary ↥K_set := by
    refine CompactBorderedSubsurface.isSurfaceWithBoundary_of_local_agree fun x hxK ↦ ?_
    by_cases hx_intP : x ∈ interior P₀.carrier
    · refine ⟨interior P₀.carrier, isOpen_interior, hx_intP, P₀.carrier, ?_,
        P₀.isSurfaceWithBoundary⟩
      ext y; constructor
      · rintro ⟨(hyP | hyU), hy_intP⟩
        · exact ⟨hyP, hy_intP⟩
        · obtain ⟨c, -, hyc⟩ := mem_iUnion₂.mp hyU
          have hy_nint : y ∉ interior P₀.carrier := fun hyi ↦ by
            have hcl : closure (compSet c) ⊆ (interior P₀.carrier)ᶜ :=
              closure_minimal (fun z ⟨u, _, hzu⟩ h ↦ u.2 (hzu ▸ interior_subset h))
                isOpen_interior.isClosed_compl
            exact hcl hyc hyi
          exact absurd hy_intP hy_nint
      · rintro ⟨hyP, hy_intP⟩; exact ⟨hP₀_sub_K hyP, hy_intP⟩
    · by_cases hxP : x ∈ P₀.carrier
      · have hx_fr : x ∈ frontier P₀.carrier :=
          ⟨subset_closure hxP, hx_intP⟩
        rw [← P₀.val_manifoldBoundary2_eq_frontier hS] at hx_fr
        obtain ⟨bx, hbx_mem, hbx_eq⟩ := hx_fr
        let bx' : TopologicalSpace.manifoldBoundary2 ↥P₀.carrier := ⟨bx, hbx_mem⟩
        let C_bx : Set (TopologicalSpace.manifoldBoundary2 ↥P₀.carrier) := connectedComponent bx'
        have hC_open : IsOpen C_bx := isOpen_connectedComponent
        have hC_conn : IsConnected C_bx := isConnected_connectedComponent
        let U_bi : Set S := b '' (C_bx ×ˢ (Set.univ : Set (Set.Ioo (-1 : ℝ) 1)))
        have hU_open : IsOpen U_bi :=
          hb_emb.isOpenMap _ (hC_open.prod isOpen_univ)
        have hxU : x ∈ U_bi := ⟨(bx', ⟨0, by norm_num, by norm_num⟩),
          ⟨mem_connectedComponent, mem_univ _⟩, (hb0 bx').trans hbx_eq⟩
        let negI : Set (Set.Ioo (-1 : ℝ) 1) := {t | (t : ℝ) < 0}
        have hnegI_conn : IsConnected negI := by
          have him : (fun r : Set.Ioo (-1 : ℝ) 0 ↦
              (⟨r.1, r.2.1, r.2.2.trans zero_lt_one⟩ : Set.Ioo (-1 : ℝ) 1)) '' Set.univ = negI := by
            ext t; constructor
            · rintro ⟨r, -, rfl⟩; exact r.2.2
            · intro ht; exact ⟨⟨t.1, t.2.1, ht⟩, mem_univ _, Subtype.ext rfl⟩
          rw [← him]
          have : ConnectedSpace ↥(Set.Ioo (-1 : ℝ) 0) :=
            isConnected_iff_connectedSpace.mp
              ((convex_Ioo (-1 : ℝ) 0).isConnected (nonempty_Ioo.mpr (by norm_num)))
          exact isConnected_univ.image _
            (Continuous.subtype_mk continuous_subtype_val _).continuousOn
        let negHalf : Set S := b '' (C_bx ×ˢ negI)
        have hneg_sub : negHalf ⊆ P₀.carrierᶜ := by
          rintro _ ⟨⟨y, t⟩, ⟨_, ht⟩, rfl⟩
          exact hb_neg y t ht
        have hneg_conn : IsConnected negHalf :=
          (hC_conn.prod hnegI_conn).image b hb_emb.continuous.continuousOn
        let t_half : Set.Ioo (-1 : ℝ) 1 := ⟨-1 / 2, by norm_num⟩
        let x_neg : S := b (bx', t_half)
        have hx_neg_mem : x_neg ∈ negHalf :=
          ⟨(bx', t_half), ⟨mem_connectedComponent, by change (-1 / 2 : ℝ) < 0; norm_num⟩, rfl⟩
        have hx_neg_compl : x_neg ∈ P₀.carrierᶜ := hneg_sub hx_neg_mem
        let c_x : ConnectedComponents ↥P₀.carrierᶜ :=
          ConnectedComponents.mk ⟨x_neg, hx_neg_compl⟩
        have hneg_sub_cx : negHalf ⊆ compSet c_x := by
          let preNeg : Set ↥P₀.carrierᶜ :=
            (fun p : negHalf ↦ (⟨p.1, hneg_sub p.2⟩ : ↥P₀.carrierᶜ)) '' Set.univ
          have hpre_eq : preNeg = Subtype.val ⁻¹' negHalf := by
            ext u; constructor
            · rintro ⟨p, -, rfl⟩; exact p.2
            · intro hu; exact ⟨⟨u.1, hu⟩, mem_univ _, Subtype.ext rfl⟩
          have hpre_conn : IsConnected preNeg := by
            have : ConnectedSpace negHalf := isConnected_iff_connectedSpace.mp hneg_conn
            exact isConnected_univ.image _
              (Continuous.subtype_mk continuous_subtype_val _).continuousOn
          have hx_pre : (⟨x_neg, hx_neg_compl⟩ : ↥P₀.carrierᶜ) ∈ preNeg := by
            rw [hpre_eq]; exact hx_neg_mem
          have hpre_sub : preNeg ⊆ connectedComponent ⟨x_neg, hx_neg_compl⟩ :=
            hpre_conn.isPreconnected.subset_connectedComponent hx_pre
          intro z hz
          have hz_compl : z ∈ P₀.carrierᶜ := hneg_sub hz
          exact ⟨⟨z, hz_compl⟩, hcomp_eq c_x rfl ▸ hpre_sub (hpre_eq.symm ▸ hz), rfl⟩
        by_cases hcx_B : c_x ∈ B
        · refine ⟨U_bi, hU_open, hxU, Set.univ, ?_,
            ((Homeomorph.Set.univ S).isSurfaceWithBoundary_iff).mpr hS.isSurfaceWithBoundary⟩
          ext y; constructor
          · rintro ⟨_, hyU⟩; exact ⟨mem_univ y, hyU⟩
          · rintro ⟨_, ⟨⟨q, t⟩, ⟨hqC, -⟩, rfl⟩⟩
            refine ⟨?_, ⟨(q, t), ⟨hqC, mem_univ t⟩, rfl⟩⟩
            rcases lt_trichotomy (t : ℝ) 0 with ht_neg | ht_zero | ht_pos
            · exact Or.inr (mem_biUnion hcx_B (subset_closure
                (hneg_sub_cx ⟨(q, t), ⟨hqC, ht_neg⟩, rfl⟩)))
            · have ht0 : t = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext ht_zero
              rw [ht0, hb0 q]
              exact hP₀_sub_K q.1.2
            · exact hP₀_sub_K (interior_subset (hb_pos q t ht_pos))
        · refine ⟨U_bi, hU_open, hxU, P₀.carrier, ?_, P₀.isSurfaceWithBoundary⟩
          ext y; constructor
          · rintro ⟨(hyP | hyU), hyU_bi⟩
            · exact ⟨hyP, hyU_bi⟩
            · obtain ⟨⟨q, t⟩, ⟨hqC, -⟩, rfl⟩ := hyU_bi
              rcases lt_trichotomy (t : ℝ) 0 with ht_neg | ht_zero | ht_pos
              · exfalso
                have hy_cx : b (q, t) ∈ compSet c_x :=
                  hneg_sub_cx ⟨(q, t), ⟨hqC, ht_neg⟩, rfl⟩
                obtain ⟨c, hcB, hyc⟩ := mem_iUnion₂.mp hyU
                have hy_c : b (q, t) ∈ compSet c :=
                  (hcomp_cl_inter c).subset ⟨hyc, hb_neg q t ht_neg⟩
                obtain ⟨u, huc, hu_eq⟩ := hy_c
                obtain ⟨v, hvcx, hv_eq⟩ := hy_cx
                have huv : u = v := Subtype.ext (hu_eq.trans hv_eq.symm)
                have hc_eq : c = c_x := by
                  rw [mem_preimage, mem_singleton_iff] at huc hvcx
                  exact huc.symm.trans (huv ▸ hvcx)
                exact hcx_B (hc_eq ▸ hcB)
              · have ht0 : t = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext ht_zero
                rw [ht0, hb0 q]
                exact ⟨q.1.2, ⟨(q, ⟨0, by norm_num, by norm_num⟩), ⟨hqC, mem_univ _⟩, hb0 q⟩⟩
              · exact ⟨interior_subset (hb_pos q t ht_pos),
                  ⟨(q, t), ⟨hqC, mem_univ t⟩, rfl⟩⟩
          · rintro ⟨hyP, hyU⟩; exact ⟨hP₀_sub_K hyP, hyU⟩
      · have hxU : x ∈ ⋃ c ∈ B, closure (compSet c) := by
          rcases hxK with hxP' | hxU'
          · exact absurd hxP' hxP
          · exact hxU'
        obtain ⟨c, hcB, hxc⟩ := mem_iUnion₂.mp hxU
        have hx_comp : x ∈ compSet c := (hcomp_cl_inter c).subset ⟨hxc, hxP⟩
        refine ⟨compSet c, hcomp_open c, hx_comp, Set.univ, ?_,
          ((Homeomorph.Set.univ S).isSurfaceWithBoundary_iff).mpr hS.isSurfaceWithBoundary⟩
        ext y; constructor
        · rintro ⟨_, hyc⟩; exact ⟨mem_univ y, hyc⟩
        · rintro ⟨_, hyc⟩
          exact ⟨Or.inr (mem_biUnion hcB (subset_closure hyc)), hyc⟩
  refine ⟨⟨K_set, hK_ne, hK_comp, hK_conn, hK_swb⟩, hM_sub_intK, fun d hd_comp ↦ ?_⟩
  obtain ⟨y, hy_eq⟩ := Quotient.exists_rep d
  have hy_nK : y.1 ∉ K_set := y.2
  have hy_nP₀ : y.1 ∉ P₀.carrier := fun hyP ↦ hy_nK (hP₀_sub_K hyP)
  let y₀ : ↥P₀.carrierᶜ := ⟨y.1, hy_nP₀⟩
  let c : ConnectedComponents ↥P₀.carrierᶜ := ConnectedComponents.mk y₀
  have hc_nB : c ∉ B := fun hcB ↦
    hy_nK (Or.inr (mem_biUnion hcB (subset_closure ⟨y₀, rfl, rfl⟩)))
  have hcomp_sub_nK : compSet c ⊆ K_setᶜ := fun z hz hK_mem ↦ by
    obtain ⟨u, hu, rfl⟩ := hz
    rcases hK_mem with hzP | hzU
    · exact u.2 hzP
    · obtain ⟨c', hc'B, hzc'⟩ := mem_iUnion₂.mp hzU
      have hzc'' : u.1 ∈ compSet c' := (hcomp_cl_inter c').subset ⟨hzc', u.2⟩
      obtain ⟨v, hvc', hv_eq⟩ := hzc''
      have huv : u = v := Subtype.ext hv_eq.symm
      rw [mem_preimage, mem_singleton_iff] at hu hvc'
      exact hc_nB (hu.symm.trans (huv ▸ hvc') ▸ hc'B)
  let compSetK : Set S := Subtype.val '' ((ConnectedComponents.mk : _ → _) ⁻¹' {d})
  have hcompK_eq : ((ConnectedComponents.mk : ↥K_setᶜ → _) ⁻¹' {d}) = connectedComponent y := by
    ext z
    simp only [mem_preimage, mem_singleton_iff]
    rw [← hy_eq]
    change ConnectedComponents.mk z = ConnectedComponents.mk y ↔ z ∈ connectedComponent y
    rw [ConnectedComponents.coe_eq_coe]
    exact ⟨fun h ↦ by rw [← h]; exact mem_connectedComponent,
      fun h ↦ (connectedComponent_eq h).symm⟩
  have hcomp_eq_d : compSetK = compSet c := by
    refine Subset.antisymm ?_ ?_
    · have hcompK_conn : IsConnected compSetK := by
        rw [show compSetK = Subtype.val '' connectedComponent y by rw [← hcompK_eq]]
        exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
      have hcompK_sub : compSetK ⊆ P₀.carrierᶜ := fun z ⟨u, _, hu_eq⟩ hzP ↦
        u.2 (hu_eq ▸ hP₀_sub_K hzP)
      let preK : Set ↥P₀.carrierᶜ :=
        (fun p : compSetK ↦ (⟨p.1, hcompK_sub p.2⟩ : ↥P₀.carrierᶜ)) '' Set.univ
      have hpreK_eq : preK = Subtype.val ⁻¹' compSetK := by
        ext u; constructor
        · rintro ⟨p, -, rfl⟩; exact p.2
        · intro hu; exact ⟨⟨u.1, hu⟩, mem_univ _, Subtype.ext rfl⟩
      have hpreK_conn : IsConnected preK := by
        have : ConnectedSpace compSetK := isConnected_iff_connectedSpace.mp hcompK_conn
        exact isConnected_univ.image _
          (Continuous.subtype_mk continuous_subtype_val _).continuousOn
      have hy_compK : y₀ ∈ preK := by
        rw [hpreK_eq]; exact ⟨y, hy_eq, rfl⟩
      have hpreK_sub : preK ⊆ connectedComponent y₀ :=
        hpreK_conn.isPreconnected.subset_connectedComponent hy_compK
      intro z hz
      exact ⟨⟨z, hcompK_sub hz⟩, hcomp_eq c rfl ▸ hpreK_sub (hpreK_eq.symm ▸ hz), rfl⟩
    · let preC : Set ↥K_setᶜ :=
        (fun p : compSet c ↦ (⟨p.1, hcomp_sub_nK p.2⟩ : ↥K_setᶜ)) '' Set.univ
      have hpreC_eq : preC = Subtype.val ⁻¹' compSet c := by
        ext u; constructor
        · rintro ⟨p, -, rfl⟩; exact p.2
        · intro hu; exact ⟨⟨u.1, hu⟩, mem_univ _, Subtype.ext rfl⟩
      have hpreC_conn : IsConnected preC := by
        have : ConnectedSpace (compSet c) := isConnected_iff_connectedSpace.mp (hcomp_conn c)
        exact isConnected_univ.image _
          (Continuous.subtype_mk continuous_subtype_val _).continuousOn
      have hy_comp : y ∈ preC := by
        rw [hpreC_eq]; exact ⟨y₀, rfl, rfl⟩
      have hpreC_sub : preC ⊆ connectedComponent y :=
        hpreC_conn.isPreconnected.subset_connectedComponent hy_comp
      intro z hz
      exact ⟨⟨z, hcomp_sub_nK hz⟩, hcompK_eq ▸ hpreC_sub (hpreC_eq.symm ▸ hz), rfl⟩
  exact hc_nB (show IsCompact (closure (compSet c)) from hcomp_eq_d ▸ hd_comp)

/-- Every nonempty connected topological surface `S` without boundary admits a canonical surface
exhaustion (`CanonicalSurfaceExhaustion S`). -/
theorem exists_canonicalSurfaceExhaustion {S : Type*} [TopologicalSpace S]
    (hS : IsTopologicalSurface S) [ConnectedSpace S] [Nonempty S] :
    Nonempty (CanonicalSurfaceExhaustion S) := by
  classical
  have : SigmaCompactSpace S := IsTopologicalSurface.sigmaCompactSpace S
  let x₀ : S := Classical.arbitrary S
  let L : ℕ → Set S := fun n ↦ insert x₀ (compactCovering S n)
  have hL_ne : ∀ n, (L n).Nonempty := fun n ↦ insert_nonempty x₀ _
  have hL_comp : ∀ n, IsCompact (L n) := fun n ↦ (isCompact_compactCovering S n).insert x₀
  let seq : ℕ → CompactBorderedSubsurface S :=
    Nat.rec
      (exists_compactBorderedSubsurface_superset hS (hL_ne 0) (hL_comp 0)).choose
      fun n prev ↦
        (exists_compactBorderedSubsurface_superset hS (prev.nonempty.mono subset_union_left)
          (prev.isCompact.union (hL_comp (n + 1)))).choose
  have hseq_spec0 : L 0 ⊆ interior (seq 0).carrier ∧
      ∀ c : ConnectedComponents ↥(seq 0).carrierᶜ,
        ¬ IsCompact (closure (Subtype.val '' ((ConnectedComponents.mk : _ → _) ⁻¹' {c}))) :=
    (exists_compactBorderedSubsurface_superset hS (hL_ne 0) (hL_comp 0)).choose_spec
  have hseq_specS : ∀ n, (seq n).carrier ∪ L (n + 1) ⊆ interior (seq (n + 1)).carrier ∧
      ∀ c : ConnectedComponents ↥(seq (n + 1)).carrierᶜ,
        ¬ IsCompact (closure (Subtype.val '' ((ConnectedComponents.mk : _ → _) ⁻¹' {c}))) :=
    fun n ↦ (exists_compactBorderedSubsurface_superset hS
      ((seq n).nonempty.mono subset_union_left)
      ((seq n).isCompact.union (hL_comp (n + 1)))).choose_spec
  refine ⟨⟨seq, fun n ↦ subset_union_left.trans (hseq_specS n).1, ?_, fun n ↦ ?_⟩⟩
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp ((iUnion_compactCovering S).symm ▸ mem_univ x)
    have hxL : x ∈ L n := Or.inr hn
    cases n with
    | zero => exact mem_iUnion.mpr ⟨0, interior_subset (hseq_spec0.1 hxL)⟩
    | succ m => exact mem_iUnion.mpr ⟨m + 1, interior_subset ((hseq_specS m).1 (Or.inr hxL))⟩
  · cases n with
    | zero => exact hseq_spec0.2
    | succ m => exact (hseq_specS m).2

end PaperLib
