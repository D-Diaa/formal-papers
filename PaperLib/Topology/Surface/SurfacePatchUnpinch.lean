/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Surface.BorderedSubsurface
public import PaperLib.Topology.Surface.PatchVertexCut
public import PaperLib.Topology.SurfaceMappingClass.SurfaceDiskPatch

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PaperLib.GroupTheory.Braid.SurfaceBraid.SurfaceConfigurationConnected
import PaperLib.Topology.Surface.OrientabilityEnds
import PaperLib.Topology.SurfaceMappingClass.CubicTruncation
import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
import PaperLib.Topology.SurfaceMappingClass.SurfaceChartTools
import TauCeti.Topology.FilledHull
import TauCeti.Topology.JordanCurve.Basic

/-!
# Boundary Vertex Unpinching for Topological Surface Disk Patches

This module proves that given a finite topological disk patch `P : SurfaceDiskPatch S` on a
topological $2$-manifold without boundary and a compact connected nonempty set
`M ⊆ interior P.carrier`, removing small pairwise disjoint open vertex disks around the boundary
vertices `P.graph.verts \ interior P.carrier` and taking the connected component containing `M`
yields a compact bordered subsurface `P₀ : CompactBorderedSubsurface S` with
`M ⊆ interior P₀.carrier` and `P₀.carrier ⊆ P.carrier`.

## Main declarations

- `PaperLib.CompactBorderedSubsurface.isSurfaceWithBoundary_of_homeomorph_closedBall`
- `PaperLib.CompactBorderedSubsurface.isSurfaceWithBoundary_of_local_agree`
- `PaperLib.CompactBorderedSubsurface.exists_of_surfaceDiskPatch`
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Manifold unitInterval

namespace PaperLib

namespace CompactBorderedSubsurface

/-- A subset `K ⊆ S` of a Hausdorff second-countable space that locally agrees on open
neighborhoods with subsets `A` satisfying `IsSurfaceWithBoundary ↥A` is itself a topological
$2$-manifold with boundary. -/
theorem isSurfaceWithBoundary_of_local_agree {S : Type*} [TopologicalSpace S]
    [T2Space S] [SecondCountableTopology S] {K : Set S}
    (hK : ∀ x ∈ K, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧
      ∃ A : Set S, K ∩ U = A ∩ U ∧ TopologicalSpace.IsSurfaceWithBoundary ↥A) :
    TopologicalSpace.IsSurfaceWithBoundary ↥K := by
  classical
  refine ⟨inferInstance, inferInstance, fun x ↦ ?_⟩
  obtain ⟨U, hU_open, hxU, A, hKA, hA⟩ := hK x.1 x.2
  obtain ⟨φ, hxφ⟩ := hA.exists_chart ⟨x.1, (hKA.subset ⟨x.2, hxU⟩).1⟩
  let W_A : Set ↥A := φ.source ∩ Subtype.val ⁻¹' U
  have hW_A_open : IsOpen W_A := φ.open_source.inter (hU_open.preimage continuous_subtype_val)
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hW_A_open
  let O' : Set S := O ∩ U
  have hO'_open : IsOpen O' := hO_open.inter hU_open
  have hKO'_eq : K ∩ O' = A ∩ O' := by
    calc K ∩ (O ∩ U) = (K ∩ U) ∩ O := by ext z; simp only [mem_inter_iff]; tauto
      _ = (A ∩ U) ∩ O := by rw [hKA]
      _ = A ∩ (O ∩ U) := by ext z; simp only [mem_inter_iff]; tauto
  have hA_O'_eq : (Subtype.val : ↥A → S) ⁻¹' O' = W_A := by
    ext a
    simp only [O', mem_preimage, mem_inter_iff, W_A]
    constructor
    · rintro ⟨haO, haU⟩
      have haW : a ∈ W_A := by rw [← hO_eq]; exact haO
      exact ⟨haW.1, haU⟩
    · rintro ⟨haφ, haU⟩
      have haO : a ∈ (Subtype.val : ↥A → S) ⁻¹' O := by rw [hO_eq]; exact ⟨haφ, haU⟩
      exact ⟨haO, haU⟩
  have h_mem_sub : ∀ u : ↥K, u.1 ∈ O' → u.1 ∈ A := fun u hu ↦ (hKO'_eq.subset ⟨u.2, hu⟩).1
  have h_mem_K : ∀ a : ↥A, a.1 ∈ O' → a.1 ∈ K := fun a ha ↦ (hKO'_eq.symm.subset ⟨a.2, ha⟩).1
  let targetSet : Set (ℝ × Set.Ici (0 : ℝ)) := φ.target ∩ φ.symm ⁻¹' W_A
  have htarget_open : IsOpen targetSet :=
    φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target hW_A_open
  refine ⟨
    { toFun := fun u ↦ if hu : u.1 ∈ O' then φ ⟨u.1, h_mem_sub u hu⟩ else (0, ⟨0, le_rfl⟩)
      invFun := fun p ↦ if hp : p ∈ targetSet then
        ⟨(φ.symm p).1, h_mem_K (φ.symm p) (by
          change φ.symm p ∈ (Subtype.val : ↥A → S) ⁻¹' O'
          rw [hA_O'_eq]; exact hp.2)⟩
        else x
      source := Subtype.val ⁻¹' O'
      target := targetSet
      map_source' := fun u hu ↦ by
        simp only [mem_preimage] at hu
        simp only [hu, ↓reduceDIte, targetSet, mem_inter_iff, mem_preimage]
        have huA : (⟨u.1, h_mem_sub u hu⟩ : ↥A) ∈ W_A := by rw [← hA_O'_eq]; exact hu
        refine ⟨φ.map_source huA.1, ?_⟩
        rw [φ.left_inv huA.1]; exact huA
      map_target' := fun p hp ↦ by
        simp only [hp, ↓reduceDIte, mem_preimage]
        change φ.symm p ∈ (Subtype.val : ↥A → S) ⁻¹' O'
        rw [hA_O'_eq]; exact hp.2
      left_inv' := fun u hu ↦ by
        simp only [mem_preimage] at hu
        have huA : (⟨u.1, h_mem_sub u hu⟩ : ↥A) ∈ W_A := by rw [← hA_O'_eq]; exact hu
        have hp : φ ⟨u.1, h_mem_sub u hu⟩ ∈ targetSet := by
          refine ⟨φ.map_source huA.1, ?_⟩
          change φ.symm (φ ⟨u.1, h_mem_sub u hu⟩) ∈ W_A
          rw [φ.left_inv huA.1]; exact huA
        simp only [hu, hp, ↓reduceDIte]
        apply Subtype.ext
        exact congrArg (Subtype.val : ↥A → S) (φ.left_inv huA.1)
      right_inv' := fun p hp ↦ by
        have hO' : (φ.symm p).1 ∈ O' := by
          change φ.symm p ∈ (Subtype.val : ↥A → S) ⁻¹' O'; rw [hA_O'_eq]; exact hp.2
        simp only [hp, hO', ↓reduceDIte]
        exact φ.right_inv hp.1
      open_source := hO'_open.preimage continuous_subtype_val
      open_target := htarget_open
      continuousOn_toFun := by
        have hcont : Continuous (fun u : ↥(Subtype.val ⁻¹' O' : Set ↥K) ↦
            φ ⟨u.1.1, h_mem_sub u.1 u.2⟩) := by
          refine φ.continuousOn_toFun.comp_continuous
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
            fun u ↦ ?_
          have huW : (⟨u.1.1, h_mem_sub u.1 u.2⟩ : ↥A) ∈ W_A := by rw [← hA_O'_eq]; exact u.2
          exact huW.1
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcont.congr fun u ↦ ?_
        dsimp [Set.domRestrict]
        split_ifs with h
        · rfl
        · exact absurd u.2 h
      continuousOn_invFun := by
        have hcont : Continuous (fun p : ↥targetSet ↦
            (⟨(φ.symm p.1).1, h_mem_K (φ.symm p.1) (by
              change φ.symm p.1 ∈ (Subtype.val : ↥A → S) ⁻¹' O'
              rw [hA_O'_eq]; exact p.2.2)⟩ : ↥K)) := by
          refine Continuous.subtype_mk (continuous_subtype_val.comp ?_) _
          exact φ.continuousOn_invFun.comp_continuous continuous_subtype_val fun p ↦ p.2.1
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcont.congr fun p ↦ ?_
        dsimp [Set.domRestrict]
        split_ifs with h
        · rfl
        · exact absurd p.2 h }, ?_⟩
  change x.1 ∈ O'
  have hxW : (⟨x.1, (hKA.subset ⟨x.2, hxU⟩).1⟩ : ↥A) ∈ W_A := ⟨hxφ, hxU⟩
  have hxO : x.1 ∈ O := by
    change (⟨x.1, (hKA.subset ⟨x.2, hxU⟩).1⟩ : ↥A) ∈ (Subtype.val : ↥A → S) ⁻¹' O
    rw [hO_eq]; exact hxW
  exact ⟨hxO, hxU⟩

private def closedBallComplexEquivDisk2 :
    closedBall (0 : ℂ) 1 ≃ₜ Topology.CompactClosedDisk2 where
  toFun z := ⟨WithLp.toLp 2 ![z.1.re, z.1.im], by
    rw [mem_closedBall_zero_iff]
    have hnorm : ‖WithLp.toLp 2 ![z.1.re, z.1.im]‖ = ‖(z : ℂ)‖ := by
      rw [PiLp.norm_eq_of_L2, Complex.norm_eq_sqrt_sq_add_sq]
      congr 1; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hnorm]; exact mem_closedBall_zero_iff.mp z.2⟩
  invFun w := ⟨(w.1 0 : ℂ) + (w.1 1 : ℂ) * Complex.I, by
    rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq]
    have hnorm : ‖w.1‖ = √((w.1 0) ^ 2 + (w.1 1) ^ 2) := by
      rw [PiLp.norm_eq_of_L2]; congr 1; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simpa [← hnorm] using mem_closedBall_zero_iff.mp w.2⟩
  left_inv z := Subtype.ext (Complex.ext (by simp) (by simp))
  right_inv w := Subtype.ext <| (WithLp.equiv 2 (Fin 2 → ℝ)).injective <| by
    ext i; fin_cases i <;> simp
  continuous_toFun := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact Complex.continuous_re.comp continuous_subtype_val
      · exact Complex.continuous_im.comp continuous_subtype_val))
    (fun z ↦ by
      rw [mem_closedBall_zero_iff]
      change ‖WithLp.toLp 2 ![z.1.re, z.1.im]‖ ≤ 1
      have hnorm : ‖WithLp.toLp 2 ![z.1.re, z.1.im]‖ = ‖(z : ℂ)‖ := by
        rw [PiLp.norm_eq_of_L2, Complex.norm_eq_sqrt_sq_add_sq]
        congr 1; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rw [hnorm]; exact mem_closedBall_zero_iff.mp z.2)
  continuous_invFun := Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)).mul continuous_const))
    (fun w ↦ by
      rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq]
      have hnorm : ‖w.1‖ = √((w.1 0) ^ 2 + (w.1 1) ^ 2) := by
        rw [PiLp.norm_eq_of_L2]; congr 1; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      simpa [← hnorm] using mem_closedBall_zero_iff.mp w.2)

/-- Any subset `A ⊆ S` homeomorphic to the closed unit disk `closedBall (0 : ℂ) 1` is a
topological $2$-manifold with boundary. -/
theorem isSurfaceWithBoundary_of_homeomorph_closedBall {S : Type*} [TopologicalSpace S]
    {A : Set S} (h : Nonempty (closedBall (0 : ℂ) 1 ≃ₜ A)) :
    TopologicalSpace.IsSurfaceWithBoundary A :=
  (h.some.isSurfaceWithBoundary_iff).mp <|
    (closedBallComplexEquivDisk2.isSurfaceWithBoundary_iff).mpr
      Topology.isSurfaceWithBoundary_compactClosedDisk2

private def complexEquivBallThree : ℂ ≃ₜ ball (0 : ℂ) 3 where
  toFun z := ⟨((3 / (1 + ‖z‖) : ℝ) : ℂ) * z, by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : 0 < 1 + ‖z‖ := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
    linarith [norm_nonneg z]⟩
  invFun w := ((1 / (3 - ‖w.1‖) : ℝ) : ℂ) * w.1
  left_inv z := by
    have h1 : 0 < 1 + ‖z‖ := by positivity
    have h3 : ‖((3 / (1 + ‖z‖) : ℝ) : ℂ) * z‖ = 3 * ‖z‖ / (1 + ‖z‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
    have hden : 3 - ‖((3 / (1 + ‖z‖) : ℝ) : ℂ) * z‖ = 3 / (1 + ‖z‖) := by
      rw [h3]; field_simp [h1.ne']; ring
    dsimp only
    rw [hden, ← mul_assoc, ← Complex.ofReal_mul]
    have hmul : (1 / (3 / (1 + ‖z‖))) * (3 / (1 + ‖z‖)) = 1 := by
      field_simp [h1.ne']
    rw [hmul, Complex.ofReal_one, one_mul]
  right_inv w := Subtype.ext <| by
    have hw : ‖w.1‖ < 3 := mem_ball_zero_iff.mp w.2
    have h3 : 0 < 3 - ‖w.1‖ := sub_pos.mpr hw
    have hz : ‖((1 / (3 - ‖w.1‖) : ℝ) : ℂ) * w.1‖ = ‖w.1‖ / (3 - ‖w.1‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div,
        inv_mul_eq_div]
    have hden : 1 + ‖((1 / (3 - ‖w.1‖) : ℝ) : ℂ) * w.1‖ = 3 / (3 - ‖w.1‖) := by
      rw [hz]; field_simp [h3.ne']; ring
    dsimp only
    rw [hden, ← mul_assoc, ← Complex.ofReal_mul]
    have hmul : (3 / (3 / (3 - ‖w.1‖))) * (1 / (3 - ‖w.1‖)) = 1 := by
      field_simp [h3.ne']
    rw [hmul, Complex.ofReal_one, one_mul]
  continuous_toFun := Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add continuous_norm)
        fun z ↦ (by positivity : 0 < 1 + ‖z‖).ne')).mul continuous_id)
    (fun z ↦ by
      rw [mem_ball_zero_iff]
      change ‖((3 / (1 + ‖z‖) : ℝ) : ℂ) * z‖ < 3
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : 0 < 1 + ‖z‖ := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
      linarith [norm_nonneg z])
  continuous_invFun := (Complex.continuous_ofReal.comp
    (continuous_const.div (continuous_const.sub (continuous_norm.comp continuous_subtype_val))
      fun w ↦ (sub_pos.mpr (mem_ball_zero_iff.mp w.2)).ne')).mul continuous_subtype_val

private lemma isSurfaceWithBoundary_compl_jordanInside {S : Type*} [TopologicalSpace S]
    {ψ' : ℂ → S} (hψ' : IsOpenEmbedding ψ') {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) :
    TopologicalSpace.IsSurfaceWithBoundary ↥(ψ' '' (TauCeti.jordanInside Γ)ᶜ) := by
  obtain ⟨eΓ⟩ := TauCeti.isJordanCurve_iff.mp hΓ
  let φ : sphere (0 : ℂ) 1 ≃ₜ Γ := Circle.homeomorphSphere.symm.trans eΓ.symm
  obtain ⟨E, -, -, hE_ball, -⟩ := TauCeti.exists_homeomorph_complex_filledHull_of_boundary hΓ φ
  have hE_compl : E '' (ball (0 : ℂ) 1)ᶜ = (TauCeti.jordanInside Γ)ᶜ := by
    rw [← TauCeti.jordanInside_def] at hE_ball
    rw [← hE_ball, E.image_compl]
  let A₀ : Set (closedBall (0 : ℂ) 1) := {z | z.1 ≠ 0}
  have hA₀_open : IsOpen A₀ := isOpen_ne.preimage continuous_subtype_val
  have hA₀_swb : TopologicalSpace.IsSurfaceWithBoundary ↥A₀ := by
    refine isSurfaceWithBoundary_of_local_agree fun x hx ↦
      ⟨A₀, hA₀_open, hx, univ, ?_, ?_⟩
    · ext y; simp
    · exact ((Homeomorph.Set.univ (closedBall (0 : ℂ) 1)).isSurfaceWithBoundary_iff).mpr <|
        (closedBallComplexEquivDisk2.isSurfaceWithBoundary_iff).mpr
          Topology.isSurfaceWithBoundary_compactClosedDisk2
  let invEquiv : ↥((ball (0 : ℂ) 1)ᶜ) ≃ₜ ↥A₀ :=
    { toFun := fun z ↦ ⟨⟨z.1⁻¹, by
        rw [mem_closedBall_zero_iff, norm_inv]
        have hz : 1 ≤ ‖z.1‖ := not_lt.mp (fun h ↦ z.2 (mem_ball_zero_iff.mpr h))
        exact inv_le_one_of_one_le₀ hz⟩, by
        have hz0 : z.1 ≠ 0 := norm_ne_zero_iff.mp (by
          have hz : 1 ≤ ‖z.1‖ := not_lt.mp (fun h ↦ z.2 (mem_ball_zero_iff.mpr h))
          linarith)
        exact inv_ne_zero hz0⟩
      invFun := fun w ↦ ⟨w.1.1⁻¹, by
        rw [mem_compl_iff, mem_ball_zero_iff, norm_inv, not_lt]
        have hw1 : ‖w.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.1.2
        have hw0 : 0 < ‖w.1.1‖ := norm_pos_iff.mpr w.2
        exact one_le_inv₀ hw0 |>.mpr hw1⟩
      left_inv := fun z ↦ Subtype.ext (inv_inv z.1)
      right_inv := fun w ↦ Subtype.ext (Subtype.ext (inv_inv w.1.1))
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
        (Continuous.inv₀ continuous_subtype_val fun z ↦ norm_ne_zero_iff.mp <| by
          have hz : 1 ≤ ‖z.1‖ := not_lt.mp (fun h ↦ z.2 (mem_ball_zero_iff.mpr h))
          linarith)
        (fun z ↦ by
          change z.1⁻¹ ∈ closedBall (0 : ℂ) 1
          rw [mem_closedBall_zero_iff, norm_inv]
          have hz : 1 ≤ ‖z.1‖ := not_lt.mp (fun h ↦ z.2 (mem_ball_zero_iff.mpr h))
          exact inv_le_one_of_one_le₀ hz))
        (fun z ↦ by
          have hz0 : z.1 ≠ 0 := norm_ne_zero_iff.mp (by
            have hz : 1 ≤ ‖z.1‖ := not_lt.mp (fun h ↦ z.2 (mem_ball_zero_iff.mpr h))
            linarith)
          exact inv_ne_zero hz0)
      continuous_invFun := Continuous.subtype_mk
        (Continuous.inv₀ (continuous_subtype_val.comp continuous_subtype_val) fun w ↦ w.2)
        (fun w ↦ by
          change w.1.1⁻¹ ∈ (ball (0 : ℂ) 1)ᶜ
          rw [mem_compl_iff, mem_ball_zero_iff, norm_inv, not_lt]
          have hw1 : ‖w.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.1.2
          have hw0 : 0 < ‖w.1.1‖ := norm_pos_iff.mpr w.2
          exact one_le_inv₀ hw0 |>.mpr hw1) }
  let eE : ↥((ball (0 : ℂ) 1)ᶜ) ≃ₜ ↥(TauCeti.jordanInside Γ)ᶜ :=
    (E.image (ball (0 : ℂ) 1)ᶜ).trans (Homeomorph.setCongr hE_compl)
  let eψ : ↥((TauCeti.jordanInside Γ)ᶜ) ≃ₜ ↥(ψ' '' (TauCeti.jordanInside Γ)ᶜ) :=
    hψ'.isEmbedding.homeomorphImage (TauCeti.jordanInside Γ)ᶜ
  exact ((invEquiv.symm.trans (eE.trans eψ)).isSurfaceWithBoundary_iff).mp hA₀_swb

private lemma exists_pairwise_disjoint_nhds_finset {S : Type*} [TopologicalSpace S] [T2Space S]
    (F : Finset S) :
    ∃ U : S → Set S, (∀ v ∈ F, IsOpen (U v) ∧ v ∈ U v) ∧
      Pairwise fun v₁ v₂ : F ↦ Disjoint (U v₁.1) (U v₂.1) := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨fun _ ↦ univ, by simp, by rintro ⟨_, h⟩; simp at h⟩
  | @insert v F hv ih =>
    obtain ⟨U, hU_mem, hU_disj⟩ := ih
    have hsep : ∀ w ∈ F, ∃ A B : Set S, IsOpen A ∧ IsOpen B ∧ v ∈ A ∧ w ∈ B ∧ Disjoint A B :=
      fun w hw ↦ t2_separation (fun h ↦ hv (h ▸ hw))
    choose A B hAo hBo hvA hwB hAB using hsep
    let V : S → Set S := fun u ↦
      if hu : u = v then ⋂ w : F, A w.1 w.2
      else if huF : u ∈ F then U u ∩ B u huF
      else univ
    refine ⟨V, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with huv_eq | huF
      · have hVu : V u = ⋂ w : F, A w.1 w.2 := by simp [V, huv_eq]
        rw [hVu]
        refine ⟨isOpen_iInter_of_finite (fun w : F ↦ hAo w.1 w.2),
          mem_iInter.mpr fun w ↦ huv_eq ▸ hvA w.1 w.2⟩
      · have huv : u ≠ v := fun h ↦ hv (h ▸ huF)
        simpa [V, huv, huF] using
          ⟨(hU_mem u huF).1.inter (hBo u huF), (hU_mem u huF).2, hwB u huF⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      rcases Finset.mem_insert.mp hx with hxv_eq | hxF <;>
        rcases Finset.mem_insert.mp hy with hyv_eq | hyF
      · exact absurd (Subtype.ext (hxv_eq.trans hyv_eq.symm)) hxy
      · have hyv : y ≠ v := fun h ↦ hv (h ▸ hyF)
        have hVx : V x = ⋂ w : F, A w.1 w.2 := by simp [V, hxv_eq]
        have hVy : V y = U y ∩ B y hyF := by simp [V, hyv, hyF]
        rw [hVx, hVy]
        exact (hAB y hyF).mono (iInter_subset _ ⟨y, hyF⟩) inter_subset_right
      · have hxv : x ≠ v := fun h ↦ hv (h ▸ hxF)
        have hVx : V x = U x ∩ B x hxF := by simp [V, hxv, hxF]
        have hVy : V y = ⋂ w : F, A w.1 w.2 := by simp [V, hyv_eq]
        rw [hVx, hVy]
        exact (hAB x hxF).symm.mono inter_subset_right (iInter_subset _ ⟨x, hxF⟩)
      · have hxv : x ≠ v := fun h ↦ hv (h ▸ hxF)
        have hyv : y ≠ v := fun h ↦ hv (h ▸ hyF)
        have hVx : V x = U x ∩ B x hxF := by simp [V, hxv, hxF]
        have hVy : V y = U y ∩ B y hyF := by simp [V, hyv, hyF]
        rw [hVx, hVy]
        have hne : (⟨x, hxF⟩ : F) ≠ ⟨y, hyF⟩ :=
          fun h ↦ hxy (Subtype.ext (congrArg (fun z : F ↦ z.1) h))
        exact (hU_disj hne).mono inter_subset_left inter_subset_left

/-- Given a finite topological disk patch `P : SurfaceDiskPatch S` on a topological surface `S`
without boundary and a nonempty compact connected set `M ⊆ interior P.carrier`, removing small
pairwise disjoint open vertex-crossing Jordan disks around all boundary vertices
`P.graph.verts \ interior P.carrier` and taking the connected component containing `M` yields a
compact bordered subsurface `P₀` with `M ⊆ interior P₀.carrier` and `P₀.carrier ⊆ P.carrier`. -/
theorem exists_of_surfaceDiskPatch {S : Type*} [TopologicalSpace S] (hS : IsTopologicalSurface S)
    (P : Homeomorph.MappingClassGroup.SurfaceDiskPatch S) {M : Set S}
    (hM_ne : M.Nonempty) (hM_comp : IsCompact M) (hM_conn : IsConnected M)
    (hM_sub : M ⊆ interior P.carrier) :
    ∃ P₀ : CompactBorderedSubsurface S,
      M ⊆ interior P₀.carrier ∧ P₀.carrier ⊆ P.carrier := by
  classical
  have : T2Space S := hS.toT2Space
  have : SecondCountableTopology S := hS.toSecondCountableTopology
  let : ChartedSpace (ℝ × ℝ) S := IsTopologicalSurface.chartedSpacePlane S
  obtain ⟨Ge, hGe_verts, -, -, eIso, heIso⟩ := surfaceGraphToEmbedded P.graph
  have hGe_bi : ∀ C ∈ P.cells,
      (⋃ (e ∈ P.graph.edges) (_ : e ⊆ frontier C), e) =
        ⋃ (i : Fin Ge.numEdges) (_ : range (Ge.edge i) ⊆ frontier C), range (Ge.edge i) :=
    fun C _ ↦ by
      ext y; simp only [mem_iUnion, exists_prop]; constructor
      · rintro ⟨e, he, heC, hye⟩
        refine ⟨eIso.symm ⟨e, he⟩, ?_, ?_⟩
        · rw [heIso, Equiv.apply_symm_apply]; exact heC
        · rw [heIso, Equiv.apply_symm_apply]; exact hye
      · rintro ⟨i, hiC, hyi⟩
        exact ⟨(eIso i).1, (eIso i).2, heIso i ▸ hiC, heIso i ▸ hyi⟩
  let V_bd : Finset S := P.graph.verts.filter (· ∉ interior P.carrier)
  obtain ⟨U_sep, hU_sep_mem, hU_sep_disj⟩ := exists_pairwise_disjoint_nhds_finset V_bd
  have h_local_v : ∀ v : V_bd, ∃ (V_v : Set S) (hVv : IsOpen V_v)
      (hVv_sub : V_v ⊆ U_sep v.1 ∩ Mᶜ ∩ (⋂ C ∈ P.cells.filter (v.1 ∉ ·), Cᶜ))
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1) (Γ : Set ℂ)
      (ψ' : ℂ → S) (hψ' : IsOpenEmbedding ψ') (hψ'0 : ψ' 0 = v.1)
      (m : Ge.incEdges v.1 → I),
      TauCeti.IsJordanCurve Γ ∧ Γ ⊆ ball (0 : ℂ) (1 / 2) ∧ (0 : ℂ) ∈ TauCeti.jordanInside Γ ∧
      ψ' '' closedBall (0 : ℂ) 1 ⊆ V_v ∧
      (∀ e : Fin Ge.numEdges, e ∉ Ge.incEdges v.1 →
        Disjoint (range (Ge.edge e)) (ψ' '' closedBall (0 : ℂ) 1)) ∧
      (∀ e : Ge.incEdges v.1, m e ∈ Ioo (0 : I) 1 ∧
        Ge.orientFrom v.1 e.1 (m e) ∈ ψ' '' Γ ∧
        (∀ t : I, t < m e → Ge.orientFrom v.1 e.1 t ∈ ψ' '' TauCeti.jordanInside Γ) ∧
        (∀ t : I, m e < t → Ge.orientFrom v.1 e.1 t ∉ ψ' '' TauCeti.filledHull Γ)) := fun v ↦ by
    let W : Set S := U_sep v.1 ∩ Mᶜ ∩ (⋂ C ∈ P.cells.filter (v.1 ∉ ·), Cᶜ)
    have hW_open : IsOpen W := ((hU_sep_mem v.1 v.2).1.inter hM_comp.isClosed.isOpen_compl).inter
      (isOpen_biInter_finset fun C hC ↦ (P.isClosed_cell (Finset.mem_filter.mp hC).1).isOpen_compl)
    have hvW : v.1 ∈ W := ⟨⟨(hU_sep_mem v.1 v.2).2,
        fun hvM ↦ (Finset.mem_filter.mp v.2).2 (hM_sub hvM)⟩,
      mem_biInter fun _ hC ↦ (Finset.mem_filter.mp hC).2⟩
    obtain ⟨V_v, hVv_open, hVv_sub, hvV, φ_v, hφ0⟩ :=
      Homeomorph.MappingClassGroup.exists_chart_ball_three (E := ℝ × ℝ) (by simp) hW_open hvW
    let ψ_v : ℂ → S := fun z ↦ (φ_v.symm (complexEquivBallThree z) : S)
    have hψ_emb : IsOpenEmbedding ψ_v :=
      hVv_open.isOpenEmbedding_subtypeVal.comp
        (φ_v.symm.isOpenEmbedding.comp complexEquivBallThree.isOpenEmbedding)
    have hψ0 : ψ_v 0 = v.1 := by
      have h0 : complexEquivBallThree 0 = ⟨0, mem_ball_self (by norm_num)⟩ :=
        Subtype.ext (by simp [complexEquivBallThree])
      change (φ_v.symm (complexEquivBallThree 0) : S) = v.1
      rw [h0, ← hφ0, φ_v.symm_apply_apply]
    have hvGe : v.1 ∈ Ge.verts := hGe_verts ▸ (Finset.mem_filter.mp v.2).1
    obtain ⟨δ, hδ_pos, hδ_le, Γ, m, hΓ, hΓ_ball, h0_in, -, h_noninc, h_inc⟩ :=
      TopologicalSpace.exists_vertex_crossing_curve Ge hvGe hψ_emb hψ0
    let ψ' : ℂ → S := fun z ↦ ψ_v ((δ : ℂ) * z)
    have hδc : ((δ : ℂ) ≠ 0) := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    have hψ'_emb : IsOpenEmbedding ψ' :=
      hψ_emb.comp (Homeomorph.mulLeft₀ (δ : ℂ) hδc).isOpenEmbedding
    have hψ'0 : ψ' 0 = v.1 := by dsimp [ψ']; rw [mul_zero, hψ0]
    have hψ'_sub : ψ' '' closedBall (0 : ℂ) 1 ⊆ V_v := by
      rintro _ ⟨z, _, rfl⟩; exact (φ_v.symm _).2
    exact ⟨V_v, hVv_open, hVv_sub, δ, hδ_pos, hδ_le, Γ, ψ', hψ'_emb, hψ'0, m,
      hΓ, hΓ_ball, h0_in, hψ'_sub, h_noninc, h_inc⟩
  choose V_v hVv_open hVv_sub δ_v hδ_pos hδ_le Γ_v ψ'_v hψ'_emb hψ'0 m_v
    hΓ_v hΓ_ball h0_in hψ'_sub h_noninc h_inc using h_local_v
  let intD_v : V_bd → Set S := fun v ↦ ψ'_v v '' TauCeti.jordanInside (Γ_v v)
  let D_v : V_bd → Set S := fun v ↦ ψ'_v v '' TauCeti.filledHull (Γ_v v)
  have hintD_open : ∀ v, IsOpen (intD_v v) := fun v ↦
    (hψ'_emb v).isOpenMap _ (hΓ_v v).isOpen_jordanInside
  have hD_sub_W : ∀ v, D_v v ⊆ U_sep v.1 ∩ Mᶜ ∩ (⋂ C ∈ P.cells.filter (v.1 ∉ ·), Cᶜ) := fun v ↦ by
    have hfill_sub : TauCeti.filledHull (Γ_v v) ⊆ closedBall (0 : ℂ) 1 := by
      have h1 : Γ_v v ⊆ TauCeti.filledHull (sphere (0 : ℂ) 1) := by
        rw [← TauCeti.jordanInside_union_self (sphere (0 : ℂ) 1),
          TauCeti.jordanInside_sphere 0 zero_le_one, ball_union_sphere]
        exact (hΓ_ball v).trans (Metric.ball_subset_closedBall.trans'
          (Metric.ball_subset_ball (by norm_num)))
      have h2 := TauCeti.filledHull_mono h1
      rw [TauCeti.filledHull_filledHull, ← TauCeti.jordanInside_union_self (sphere (0 : ℂ) 1),
        TauCeti.jordanInside_sphere 0 zero_le_one, ball_union_sphere] at h2
      exact h2
    exact (image_mono hfill_sub).trans ((hψ'_sub v).trans (hVv_sub v))
  have hintD_sub_D : ∀ v, intD_v v ⊆ D_v v := fun v ↦
    image_mono (TauCeti.jordanInside_subset_filledHull _)
  have hD_cl : ∀ v, IsClosed (D_v v) := fun v ↦
    ((hΓ_v v).isCompact_filledHull.image (hψ'_emb v).continuous).isClosed
  let K' : Set S := P.carrier \ (⋃ v : V_bd, intD_v v)
  have hK'_comp : IsCompact K' :=
    P.isCompact_carrier.diff (isOpen_iUnion hintD_open)
  have hM_sub_intK' : M ⊆ interior K' := by
    let U_M : Set S := interior P.carrier ∩ (⋃ v : V_bd, D_v v)ᶜ
    have hUM_open : IsOpen U_M :=
      isOpen_interior.inter (isClosed_iUnion_of_finite hD_cl).isOpen_compl
    have hM_sub_UM : M ⊆ U_M := fun x hxM ↦ ⟨hM_sub hxM, fun hxD ↦ by
      obtain ⟨v, hxv⟩ := mem_iUnion.mp hxD
      exact (hD_sub_W v hxv).1.2 hxM⟩
    have hUM_sub_K' : U_M ⊆ K' := fun x ⟨hx_int, hx_nD⟩ ↦
      ⟨interior_subset hx_int, fun hx_intD ↦ by
        obtain ⟨v, hxv⟩ := mem_iUnion.mp hx_intD
        exact hx_nD (mem_iUnion.mpr ⟨v, hintD_sub_D v hxv⟩)⟩
    exact hM_sub_UM.trans (interior_maximal hUM_sub_K' hUM_open)
  have hK'_swb : TopologicalSpace.IsSurfaceWithBoundary ↥K' := by
    refine isSurfaceWithBoundary_of_local_agree fun x ⟨hxP, hx_nintD⟩ ↦ ?_
    by_cases hx_intP : x ∈ interior P.carrier
    · by_cases hx_D : ∃ v : V_bd, x ∈ D_v v
      · obtain ⟨v, hxv⟩ := hx_D
        refine ⟨interior P.carrier ∩ U_sep v.1 ∩ range (ψ'_v v),
          (isOpen_interior.inter (hU_sep_mem v.1 v.2).1).inter (hψ'_emb v).isOpen_range,
          ⟨⟨hx_intP, (hD_sub_W v hxv).1.1⟩, image_subset_range _ _ hxv⟩,
          ψ'_v v '' (TauCeti.jordanInside (Γ_v v))ᶜ, ?_,
          isSurfaceWithBoundary_compl_jordanInside (hψ'_emb v) (hΓ_v v)⟩
        ext y; constructor
        · rintro ⟨⟨_, hy_nintD⟩, ⟨hy_intP, hyUv⟩, z, rfl⟩
          exact ⟨⟨z, fun hz ↦ hy_nintD (mem_iUnion.mpr ⟨v, z, hz, rfl⟩), rfl⟩,
            ⟨hy_intP, hyUv⟩, mem_range_self z⟩
        · rintro ⟨⟨z, hz, rfl⟩, ⟨hy_intP, hyUv⟩, -⟩
          refine ⟨⟨interior_subset hy_intP, fun hy_all ↦ ?_⟩, ⟨hy_intP, hyUv⟩, mem_range_self z⟩
          obtain ⟨w, hyw⟩ := mem_iUnion.mp hy_all
          by_cases hwv : w = v
          · obtain ⟨z', hz', heq⟩ := hwv ▸ hyw
            exact hz ((hψ'_emb v).injective heq ▸ hz')
          · exact Set.disjoint_left.mp (hU_sep_disj (fun heq ↦ hwv heq))
              (hD_sub_W w (hintD_sub_D w hyw)).1.1 hyUv
      · let U : Set S := interior P.carrier ∩ (⋃ v : V_bd, D_v v)ᶜ
        refine ⟨U, isOpen_interior.inter (isClosed_iUnion_of_finite hD_cl).isOpen_compl,
          ⟨hx_intP, fun hmem ↦ hx_D (mem_iUnion.mp hmem)⟩, univ, ?_,
          ((Homeomorph.Set.univ S).isSurfaceWithBoundary_iff).mpr hS.isSurfaceWithBoundary⟩
        ext y; constructor
        · rintro ⟨⟨_, _⟩, hyU⟩; exact ⟨mem_univ y, hyU⟩
        · rintro ⟨_, hy_intP, hy_nD⟩
          exact ⟨⟨interior_subset hy_intP, fun h ↦
            let ⟨v, hv⟩ := mem_iUnion.mp h
            hy_nD (mem_iUnion.mpr ⟨v, hintD_sub_D v hv⟩)⟩, hy_intP, hy_nD⟩
    · have hx_nV : x ∉ P.graph.verts := fun hxV ↦ by
        let v : V_bd := ⟨x, Finset.mem_filter.mpr ⟨hxV, hx_intP⟩⟩
        exact hx_nintD (mem_iUnion.mpr ⟨v, ⟨0, h0_in v, hψ'0 v⟩⟩)
      rw [P.carrier_def] at hxP
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hxP
      have hC_uniq : ∀ C' ∈ P.cells, x ∈ C' → C' = C := fun C' hC' hxC' ↦ by
        by_contra hne
        have hx_loc : x ∈ P.graph.locus := P.cell_disj C' hC' C hC hne ⟨hxC', hxC⟩
        obtain ⟨e, he, hxe⟩ := P.graph.mem_locus_iff.mp hx_loc
        have heC : e ⊆ C := by
          by_contra hnot
          exact Set.disjoint_left.mp
            (P.disjoint_edge_sdiff_verts_cell_of_not_subset he hC hnot) ⟨hxe, hx_nV⟩ hxC
        have heC' : e ⊆ C' := by
          by_contra hnot
          exact Set.disjoint_left.mp
            (P.disjoint_edge_sdiff_verts_cell_of_not_subset he hC' hnot) ⟨hxe, hx_nV⟩ hxC'
        exact hx_intP (P.mem_interior_carrier_of_two_cells (E := ℝ × ℝ) (by simp)
          he hC' hC hne heC' heC ⟨hxe, hx_nV⟩)
      let U_cells : Set S := (⋃ C' ∈ P.cells.erase C, C')ᶜ
      have hUc_open : IsOpen U_cells :=
        (isClosed_biUnion_finset fun C' hC' ↦
          P.isClosed_cell (Finset.mem_erase.mp hC').2).isOpen_compl
      have hxUc : x ∈ U_cells := fun hmem ↦ by
        obtain ⟨C', hC', hxC'⟩ := mem_iUnion₂.mp hmem
        exact (Finset.mem_erase.mp hC').1 (hC_uniq C' (Finset.mem_erase.mp hC').2 hxC')
      by_cases hx_D : ∃ v : V_bd, x ∈ D_v v
      · obtain ⟨v, hxv⟩ := hx_D
        have hvC_mem : v.1 ∈ C := by
          by_contra hv_nC
          exact (mem_iInter₂.mp (hD_sub_W v hxv).2 C (Finset.mem_filter.mpr ⟨hC, hv_nC⟩)) hxC
        have hvC_fr : v.1 ∈ frontier C :=
          ⟨(P.isClosed_cell hC).closure_eq.symm ▸ hvC_mem, fun hv_intC ↦
            (Finset.mem_filter.mp v.2).2 (interior_mono
              (P.carrier_def.symm ▸ subset_biUnion_of_mem (u := id) hC) hv_intC)⟩
        have h_cell_swb : TopologicalSpace.IsSurfaceWithBoundary ↥(C \ intD_v v) :=
          isSurfaceWithBoundary_of_homeomorph_closedBall <|
            cell_sdiff_vertexDisk_homeomorph_closedBall P hC Ge hGe_verts (hGe_bi C hC)
              (Finset.mem_filter.mp v.2).1 (Finset.mem_filter.mp v.2).2 hvC_fr
              (hψ'_emb v) (hψ'0 v) (hΓ_v v) (hΓ_ball v) (h0_in v) (m_v v)
              (fun e ↦ (h_inc v e).1) (fun e ↦ (h_inc v e).2.1)
              (fun e ↦ (h_inc v e).2.2.1) (fun e ↦ (h_inc v e).2.2.2) (h_noninc v)
        refine ⟨U_cells ∩ U_sep v.1, hUc_open.inter (hU_sep_mem v.1 v.2).1,
          ⟨hxUc, (hD_sub_W v hxv).1.1⟩, C \ intD_v v, ?_, h_cell_swb⟩
        ext y; constructor
        · rintro ⟨⟨hyP, hy_nintD⟩, hyUc, hyUv⟩
          rw [P.carrier_def] at hyP
          obtain ⟨C', hC', hyC'⟩ := mem_iUnion₂.mp hyP
          have hC'C : C' = C := by
            by_contra hne
            exact hyUc (mem_iUnion₂.mpr ⟨C', Finset.mem_erase.mpr ⟨hne, hC'⟩, hyC'⟩)
          refine ⟨⟨hC'C ▸ hyC', fun hy_v ↦ hy_nintD (mem_iUnion.mpr ⟨v, hy_v⟩)⟩, hyUc, hyUv⟩
        · rintro ⟨⟨hyC, hy_nv⟩, hyUc, hyUv⟩
          refine ⟨⟨P.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨C, hC, hyC⟩, fun hy_all ↦ ?_⟩,
            hyUc, hyUv⟩
          obtain ⟨w, hyw⟩ := mem_iUnion.mp hy_all
          by_cases hwv : w = v
          · exact hy_nv (hwv ▸ hyw)
          · exact Set.disjoint_left.mp (hU_sep_disj (fun heq ↦ hwv heq))
              (hD_sub_W w (hintD_sub_D w hyw)).1.1 hyUv
      · let U : Set S := U_cells ∩ (⋃ v : V_bd, D_v v)ᶜ
        have hU_open : IsOpen U := hUc_open.inter (isClosed_iUnion_of_finite hD_cl).isOpen_compl
        obtain ⟨eC, -⟩ := P.cell_disk C hC
        refine ⟨U, hU_open, ⟨hxUc, fun hmem ↦ hx_D (mem_iUnion.mp hmem)⟩, C, ?_,
          isSurfaceWithBoundary_of_homeomorph_closedBall ⟨eC⟩⟩
        ext y; constructor
        · rintro ⟨⟨hyP, _⟩, hyUc, hy_nD⟩
          rw [P.carrier_def] at hyP
          obtain ⟨C', hC', hyC'⟩ := mem_iUnion₂.mp hyP
          have hC'C : C' = C := by
            by_contra hne
            exact hyUc (mem_iUnion₂.mpr ⟨C', Finset.mem_erase.mpr ⟨hne, hC'⟩, hyC'⟩)
          exact ⟨hC'C ▸ hyC', hyUc, hy_nD⟩
        · rintro ⟨hyC, hyUc, hy_nD⟩
          exact ⟨⟨P.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨C, hC, hyC⟩, fun hy_all ↦
            let ⟨v, hv⟩ := mem_iUnion.mp hy_all
            hy_nD (mem_iUnion.mpr ⟨v, hintD_sub_D v hv⟩)⟩, hyUc, hy_nD⟩
  obtain ⟨x₀, hx₀M⟩ := hM_ne
  have hx₀K' : x₀ ∈ K' := interior_subset (hM_sub_intK' hx₀M)
  let P₀_set : Set S := connectedComponentIn K' x₀
  let pre_P₀ : Set ↥K' := connectedComponent (⟨x₀, hx₀K'⟩ : ↥K')
  have hP₀_eq : P₀_set = Subtype.val '' pre_P₀ := connectedComponentIn_eq_image hx₀K'
  have hP₀_sub_K' : P₀_set ⊆ K' := connectedComponentIn_subset K' x₀
  have hM_sub_P₀ : M ⊆ P₀_set :=
    hM_conn.isPreconnected.subset_connectedComponentIn hx₀M (hM_sub_intK'.trans interior_subset)
  have : CompactSpace ↥K' := isCompact_iff_compactSpace.mp hK'_comp
  have hpre_comp : IsCompact pre_P₀ := (isClosed_connectedComponent).isCompact
  have hP₀_comp : IsCompact P₀_set := hP₀_eq ▸ hpre_comp.image continuous_subtype_val
  have hP₀_conn : IsConnected P₀_set :=
    hP₀_eq ▸ isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hpre_open : IsOpen pre_P₀ := by
    have : LocallyPathConnectedSpace ↥K' := hK'_swb.locallyPathConnectedSpace
    exact isOpen_connectedComponent
  obtain ⟨O₀, hO₀_open, hO₀_eq⟩ := isOpen_induced_iff.mp hpre_open
  have hKO₀_eq : K' ∩ O₀ = P₀_set := by
    ext y; constructor
    · rintro ⟨hyK', hyO₀⟩
      have hy_pre : (⟨y, hyK'⟩ : ↥K') ∈ pre_P₀ := hO₀_eq ▸ hyO₀
      exact hP₀_eq ▸ ⟨⟨y, hyK'⟩, hy_pre, rfl⟩
    · intro hyP₀
      have hyK' : y ∈ K' := hP₀_sub_K' hyP₀
      obtain ⟨z, hz, hzy⟩ := hP₀_eq ▸ hyP₀
      have hzx : z = ⟨y, hyK'⟩ := Subtype.ext hzy
      exact ⟨hyK', show (⟨y, hyK'⟩ : ↥K') ∈ Subtype.val ⁻¹' O₀ from hO₀_eq.symm ▸ (hzx ▸ hz)⟩
  have hP₀_swb : TopologicalSpace.IsSurfaceWithBoundary ↥P₀_set :=
    isSurfaceWithBoundary_of_local_agree fun y hyP₀ ↦
      ⟨O₀, hO₀_open, (hKO₀_eq.symm.subset hyP₀).2, K',
        by rw [← hKO₀_eq, inter_assoc, inter_self], hK'_swb⟩
  refine ⟨⟨P₀_set, ⟨x₀, hM_sub_P₀ hx₀M⟩, hP₀_comp, hP₀_conn, hP₀_swb⟩, ?_,
    hP₀_sub_K'.trans Set.sdiff_subset⟩
  have hM_sub_O₀ : M ⊆ O₀ ∩ interior K' := fun y hyM ↦
    ⟨(hKO₀_eq.symm.subset (hM_sub_P₀ hyM)).2, hM_sub_intK' hyM⟩
  have hO₀_sub : O₀ ∩ interior K' ⊆ P₀_set := fun y ⟨hyO₀, hy_intK'⟩ ↦
    hKO₀_eq.subset ⟨interior_subset hy_intK', hyO₀⟩
  exact hM_sub_O₀.trans (interior_maximal hO₀_sub (hO₀_open.inter isOpen_interior))

end CompactBorderedSubsurface

end PaperLib
