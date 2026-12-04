module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.GlobalRTProj
public import PaperLib.NumericalAnalysis.SimplicialSobolev.LocalRTApprox
public import PaperLib.NumericalAnalysis.SimplicialSobolev.SimplicialLagrangeInterp

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Edge Averages/Jumps and Elementwise Raviart–Thomas Weak Gradient $\nabla_w$

Constructs canonical edge averages `avgBrokenEdge`, normal jumps `jumpBrokenEdge`, the boundary-
vanishing broken polynomial subspace `brokenZeroSpace` ($V_h^0$), the local Raviart–Thomas weak
gradient `weakGradElem` ($\nabla_w|_T \in \mathrm{RT}_k(T)$), and the continuous linear global
weak gradient `weakGradL : brokenPolySpace Omega mesh k →L[ℝ] Lp Vec2 2 (volume.restrict ↑Omega)`.
Establishes the conforming-divergence duality identity (`\label{lem:ss-weak-grad-div-duality}`)
and agreement $\nabla_w v = \nabla v$ on conforming $H^1$ finite element functions
(`\label{lem:ss-weak-grad-conforming}`).

## Main declarations

* `FiniteElement.SimplicialSobolev.avgBrokenEdge`,
  `FiniteElement.SimplicialSobolev.jumpBrokenEdge`,
  `FiniteElement.SimplicialSobolev.avgBrokenEdge_mem_polyFunSubmodule`,
  `FiniteElement.SimplicialSobolev.avgBrokenEdge_interiorEdge`,
  `FiniteElement.SimplicialSobolev.avgBrokenEdge_boundaryEdge`,
  `FiniteElement.SimplicialSobolev.jumpBrokenEdge_interiorEdge`,
  `FiniteElement.SimplicialSobolev.jumpBrokenEdge_boundaryEdge`.
* `FiniteElement.SimplicialSobolev.brokenZeroSpace`,
  `FiniteElement.SimplicialSobolev.mem_brokenZeroSpace_iff`,
  `FiniteElement.SimplicialSobolev.eqOn_zero_brokenPolyAt_of_mem_brokenZeroSpace`,
  `FiniteElement.SimplicialSobolev.eqOn_zero_avgBrokenEdge_of_mem_brokenZeroSpace`,
  `FiniteElement.SimplicialSobolev.avgBrokenEdge_eq_of_mem_conformingLagrangeSpace`,
  `FiniteElement.SimplicialSobolev.jumpBrokenEdge_eq_zero_of_mem_conformingLagrangeSpace`,
  `FiniteElement.SimplicialSobolev.mem_brokenZeroSpace_of_mem_conformingLagrangeZeroSpace`.
* `FiniteElement.SimplicialSobolev.weakGradElem`,
  `FiniteElement.SimplicialSobolev.setIntegral_inner_weakGradElem`,
  `FiniteElement.SimplicialSobolev.weakGradElem_unique`,
  `FiniteElement.SimplicialSobolev.weakGradElem_zero`,
  `FiniteElement.SimplicialSobolev.weakGradElem_add`,
  `FiniteElement.SimplicialSobolev.weakGradElem_smul`,
  `FiniteElement.SimplicialSobolev.weakGradElem_sub`.
* `FiniteElement.SimplicialSobolev.weakGradL`,
  `FiniteElement.SimplicialSobolev.weakGradL_ae`,
  `FiniteElement.SimplicialSobolev.inner_weakGradL_eq_sum`,
  `FiniteElement.SimplicialSobolev.setIntegral_inner_weakGradL_eq`,
  `FiniteElement.SimplicialSobolev.sum_edge_avg_inner_normal_globalRT_eq_zero`,
  `FiniteElement.SimplicialSobolev.setIntegral_div_mul_broken_eq_inner_weakGrad`,
  `FiniteElement.SimplicialSobolev.weakGradElem_eq_gradient_of_mem_conformingLagrangeSpace`,
  `FiniteElement.SimplicialSobolev.weakGradL_eq_gradient_of_mem_conformingLagrangeSpace`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Edge Averages, Normal Jumps, and Boundary-Vanishing Space $V_h^0$ -/

section EdgeOperators

private def localBrokenPoly {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {k : ℕ} (v : brokenPolySpace Omega mesh k) (T : Affine.Triangle ℝ Vec2) : Vec2 → ℝ := by
  classical exact if hT : T ∈ mesh then (brokenPolyAt v hT : Vec2 → ℝ) else 0

private lemma localBrokenPoly_mem {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {k : ℕ} (v : brokenPolySpace Omega mesh k) (T : Affine.Triangle ℝ Vec2) :
    localBrokenPoly v T ∈ Module.polyFunSubmodule Vec2 k := by
  classical
  dsimp only [localBrokenPoly]
  split_ifs with hT
  · exact (brokenPolyAt v hT).2
  · exact Submodule.zero_mem _

private lemma localBrokenPoly_pos {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {k : ℕ} (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    localBrokenPoly v T = (brokenPolyAt v hT : Vec2 → ℝ) := by
  classical exact dite_eq_left hT

/-- Canonical edge average `\{v\}` (`\label{def:ss-broken-edge-ops}`) of a broken polynomial
`v : brokenPolySpace Omega mesh k` across all mesh triangles incident to edge `e`. On an interior
edge shared by `T₁ ≠ T₂`, this equals `(1 / 2) * (v|_{T₁} + v|_{T₂})`; on a boundary edge of `T`,
it equals `v|_T`. -/
def avgBrokenEdge (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) (e : Set Vec2) : Vec2 → ℝ :=
  fun x ↦ ((incidentTriangles mesh e).card : ℝ)⁻¹ *
    ∑ T ∈ incidentTriangles mesh e, localBrokenPoly v T x

/-- Canonical vector jump `[v]` (`\label{def:ss-broken-edge-ops}`) of a broken polynomial
`v : brokenPolySpace Omega mesh k` across edge `e`, weighted by outward unit normals
`triangleNormal T (edgeIndexOf T e)`. -/
def jumpBrokenEdge (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) (e : Set Vec2) : Vec2 → Vec2 :=
  fun x ↦ ∑ T ∈ incidentTriangles mesh e,
    localBrokenPoly v T x • triangleNormal T (edgeIndexOf T e)

theorem avgBrokenEdge_mem_polyFunSubmodule (Omega : Opens Vec2)
    (mesh : Finset (Affine.Triangle ℝ Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) (e : Set Vec2) :
    avgBrokenEdge Omega mesh v e ∈ Module.polyFunSubmodule Vec2 k := by
  have hsum : (∑ T ∈ incidentTriangles mesh e, localBrokenPoly v T) ∈
      Module.polyFunSubmodule Vec2 k :=
    Submodule.sum_mem _ fun T _ ↦ localBrokenPoly_mem v T
  have heq : avgBrokenEdge Omega mesh v e =
      ((incidentTriangles mesh e).card : ℝ)⁻¹ •
        ∑ T ∈ incidentTriangles mesh e, localBrokenPoly v T := by
    ext x; simp only [avgBrokenEdge, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [heq]; exact Submodule.smul_mem _ _ hsum

@[simp]
theorem avgBrokenEdge_zero (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) (k : ℕ) (e : Set Vec2) :
    avgBrokenEdge Omega mesh (0 : brokenPolySpace Omega mesh k) e = 0 := by
  ext x
  simp only [avgBrokenEdge, Pi.zero_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun T hT ↦ ?_)
  rw [localBrokenPoly_pos _ (incidentTriangles_subset hT), brokenPolyAt_zero hsub,
    Submodule.coe_zero, Pi.zero_apply]

theorem avgBrokenEdge_add {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (u v : brokenPolySpace Omega mesh k) (e : Set Vec2) :
    avgBrokenEdge Omega mesh (u + v) e =
      avgBrokenEdge Omega mesh u e + avgBrokenEdge Omega mesh v e := by
  ext x
  simp only [avgBrokenEdge, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTm : T ∈ mesh := incidentTriangles_subset hT
  rw [localBrokenPoly_pos _ hTm, localBrokenPoly_pos _ hTm, localBrokenPoly_pos _ hTm,
    brokenPolyAt_add hsub, Submodule.coe_add, Pi.add_apply]

theorem avgBrokenEdge_smul {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (c : ℝ) (v : brokenPolySpace Omega mesh k) (e : Set Vec2) :
    avgBrokenEdge Omega mesh (c • v) e = c • avgBrokenEdge Omega mesh v e := by
  funext x
  simp only [avgBrokenEdge, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTm : T ∈ mesh := incidentTriangles_subset hT
  rw [localBrokenPoly_pos _ hTm, localBrokenPoly_pos _ hTm, brokenPolyAt_smul hsub,
    SetLike.val_smul, Pi.smul_apply, smul_eq_mul]

theorem avgBrokenEdge_sub {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (u v : brokenPolySpace Omega mesh k) (e : Set Vec2) :
    avgBrokenEdge Omega mesh (u - v) e =
      avgBrokenEdge Omega mesh u e - avgBrokenEdge Omega mesh v e := by
  rw [sub_eq_add_neg, avgBrokenEdge_add hsub, ← neg_one_smul ℝ v,
    avgBrokenEdge_smul hsub, neg_one_smul, sub_eq_add_neg]

@[simp]
theorem jumpBrokenEdge_zero (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) (k : ℕ) (e : Set Vec2) :
    jumpBrokenEdge Omega mesh (0 : brokenPolySpace Omega mesh k) e = 0 := by
  funext x
  simp only [jumpBrokenEdge, Pi.zero_apply]
  exact Finset.sum_eq_zero fun T hT ↦ by
    rw [localBrokenPoly_pos _ (incidentTriangles_subset hT), brokenPolyAt_zero hsub,
      Submodule.coe_zero, Pi.zero_apply, zero_smul]

theorem jumpBrokenEdge_add {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (u v : brokenPolySpace Omega mesh k) (e : Set Vec2) :
    jumpBrokenEdge Omega mesh (u + v) e =
      jumpBrokenEdge Omega mesh u e + jumpBrokenEdge Omega mesh v e := by
  funext x
  simp only [jumpBrokenEdge, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTm : T ∈ mesh := incidentTriangles_subset hT
  rw [localBrokenPoly_pos _ hTm, localBrokenPoly_pos _ hTm, localBrokenPoly_pos _ hTm,
    brokenPolyAt_add hsub, Submodule.coe_add, Pi.add_apply, add_smul]

theorem jumpBrokenEdge_smul {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (c : ℝ) (v : brokenPolySpace Omega mesh k) (e : Set Vec2) :
    jumpBrokenEdge Omega mesh (c • v) e = c • jumpBrokenEdge Omega mesh v e := by
  funext x
  simp only [jumpBrokenEdge, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTm : T ∈ mesh := incidentTriangles_subset hT
  rw [localBrokenPoly_pos _ hTm, localBrokenPoly_pos _ hTm, brokenPolyAt_smul hsub,
    SetLike.val_smul, Pi.smul_apply, smul_eq_mul, smul_smul]

theorem jumpBrokenEdge_sub {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (u v : brokenPolySpace Omega mesh k) (e : Set Vec2) :
    jumpBrokenEdge Omega mesh (u - v) e =
      jumpBrokenEdge Omega mesh u e - jumpBrokenEdge Omega mesh v e := by
  rw [sub_eq_add_neg, jumpBrokenEdge_add hsub, ← neg_one_smul ℝ v,
    jumpBrokenEdge_smul hsub, neg_one_smul, sub_eq_add_neg]

theorem avgBrokenEdge_interiorEdge [DecidableEq (Affine.Triangle ℝ Vec2)]
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {k : ℕ} (v : brokenPolySpace Omega mesh k)
    {e : Set Vec2} {T₁ T₂ : Affine.Triangle ℝ Vec2}
    (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) (hne : T₁ ≠ T₂)
    (hpair : incidentTriangles mesh e = {T₁, T₂}) (x : Vec2) :
    avgBrokenEdge Omega mesh v e x =
      (1 / 2 : ℝ) *
        ((brokenPolyAt v hT₁ : Vec2 → ℝ) x + (brokenPolyAt v hT₂ : Vec2 → ℝ) x) := by
  simp only [avgBrokenEdge, hpair, Finset.card_pair hne, Nat.cast_two,
    Finset.sum_pair hne, localBrokenPoly_pos _ hT₁, localBrokenPoly_pos _ hT₂, one_div]

theorem avgBrokenEdge_boundaryEdge {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {k : ℕ} (v : brokenPolySpace Omega mesh k)
    {e : Set Vec2} (he : e ∈ boundaryEdges (Omega : Set Vec2) mesh)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (i : Fin 3) (hi : triangleEdge T i = e)
    (x : Vec2) :
    avgBrokenEdge Omega mesh v e x = (brokenPolyAt v hT : Vec2 → ℝ) x := by
  obtain ⟨_, hcard1⟩ := (mem_boundaryEdges_iff_card_eq_one hconf hreg).mp he
  obtain ⟨T', hT'⟩ := Finset.card_eq_one.mp hcard1
  have hT_mem : T ∈ incidentTriangles mesh e := mem_incidentTriangles_iff.mpr ⟨hT, i, hi⟩
  rw [hT', Finset.mem_singleton] at hT_mem
  subst hT_mem
  simp only [avgBrokenEdge, hT', Finset.card_singleton, Nat.cast_one, inv_one, one_mul,
    Finset.sum_singleton, localBrokenPoly_pos _ hT]

theorem jumpBrokenEdge_interiorEdge [DecidableEq (Affine.Triangle ℝ Vec2)]
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {k : ℕ} (v : brokenPolySpace Omega mesh k)
    {e : Set Vec2} {T₁ T₂ : Affine.Triangle ℝ Vec2}
    (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) (hne : T₁ ≠ T₂)
    (hpair : incidentTriangles mesh e = {T₁, T₂})
    {i₁ i₂ : Fin 3} (hi₁ : triangleEdge T₁ i₁ = e) (hi₂ : triangleEdge T₂ i₂ = e)
    (x : Vec2) :
    jumpBrokenEdge Omega mesh v e x =
      (brokenPolyAt v hT₁ : Vec2 → ℝ) x • triangleNormal T₁ i₁ +
        (brokenPolyAt v hT₂ : Vec2 → ℝ) x • triangleNormal T₂ i₂ := by
  simp only [jumpBrokenEdge, hpair, Finset.sum_pair hne, localBrokenPoly_pos _ hT₁,
    localBrokenPoly_pos _ hT₂, edgeIndexOf_eq_of_triangleEdge_eq hi₁,
    edgeIndexOf_eq_of_triangleEdge_eq hi₂]

theorem jumpBrokenEdge_boundaryEdge {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {k : ℕ} (v : brokenPolySpace Omega mesh k)
    {e : Set Vec2} (he : e ∈ boundaryEdges (Omega : Set Vec2) mesh)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (i : Fin 3) (hi : triangleEdge T i = e)
    (x : Vec2) :
    jumpBrokenEdge Omega mesh v e x =
      (brokenPolyAt v hT : Vec2 → ℝ) x • triangleNormal T i := by
  obtain ⟨_, hcard1⟩ := (mem_boundaryEdges_iff_card_eq_one hconf hreg).mp he
  obtain ⟨T', hT'⟩ := Finset.card_eq_one.mp hcard1
  have hT_mem : T ∈ incidentTriangles mesh e := mem_incidentTriangles_iff.mpr ⟨hT, i, hi⟩
  rw [hT', Finset.mem_singleton] at hT_mem
  subst hT_mem
  simp only [jumpBrokenEdge, hT', Finset.sum_singleton, localBrokenPoly_pos _ hT,
    edgeIndexOf_eq_of_triangleEdge_eq hi]

/-- Boundary-vanishing discontinuous piecewise polynomial space $V_h^0$
(`\label{def:ss-broken-edge-ops}`): elements of `brokenPolySpace Omega mesh k` whose local
polynomial restriction vanishes identically on every boundary mesh edge. -/
def brokenZeroSpace {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (k : ℕ) :
    Submodule ℝ (brokenPolySpace Omega mesh k) where
  carrier := { v | ∀ e ∈ boundaryEdges (Omega : Set Vec2) mesh,
    ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ incidentTriangles mesh e),
      Set.EqOn (brokenPolyAt v (incidentTriangles_subset hT) : Vec2 → ℝ) 0 e }
  zero_mem' e _ T hT x _ := by
    have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
      fun _ hTm ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hTm
    rw [brokenPolyAt_zero hsub, Submodule.coe_zero]
  add_mem' {u v} hu hv e he T hT x hx := by
    have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
      fun _ hTm ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hTm
    rw [brokenPolyAt_add hsub, Submodule.coe_add, Pi.add_apply, hu e he T hT hx,
      hv e he T hT hx, Pi.zero_apply, add_zero]
  smul_mem' c v hv e he T hT x hx := by
    have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
      fun _ hTm ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hTm
    rw [brokenPolyAt_smul hsub, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      hv e he T hT hx, Pi.zero_apply, mul_zero]

theorem mem_brokenZeroSpace_iff {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    {v : brokenPolySpace Omega mesh k} :
    v ∈ brokenZeroSpace hconf hreg k ↔
      ∀ e ∈ boundaryEdges (Omega : Set Vec2) mesh,
        ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ incidentTriangles mesh e),
          Set.EqOn (brokenPolyAt v (incidentTriangles_subset hT) : Vec2 → ℝ) 0 e :=
  Iff.rfl

theorem eqOn_zero_brokenPolyAt_of_mem_brokenZeroSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    {v : brokenPolySpace Omega mesh k} (hv : v ∈ brokenZeroSpace hconf hreg k)
    {e : Set Vec2} (he : e ∈ boundaryEdges (Omega : Set Vec2) mesh)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (i : Fin 3) (hi : triangleEdge T i = e) :
    Set.EqOn (brokenPolyAt v hT : Vec2 → ℝ) 0 e :=
  (mem_brokenZeroSpace_iff hconf hreg).mp hv e he T (mem_incidentTriangles_iff.mpr ⟨hT, i, hi⟩)

theorem eqOn_zero_avgBrokenEdge_of_mem_brokenZeroSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    {v : brokenPolySpace Omega mesh k} (hv : v ∈ brokenZeroSpace hconf hreg k)
    {e : Set Vec2} (he : e ∈ boundaryEdges (Omega : Set Vec2) mesh) :
    Set.EqOn (avgBrokenEdge Omega mesh v e) 0 e := by
  classical
  obtain ⟨T, hT, i, hi⟩ := mem_meshEdges_iff.mp (boundaryEdges_subset_meshEdges he)
  intro x hx
  rw [avgBrokenEdge_boundaryEdge hconf hreg v he hT i hi x]
  exact eqOn_zero_brokenPolyAt_of_mem_brokenZeroSpace hconf hreg hv he hT i hi hx

theorem avgBrokenEdge_eq_of_mem_conformingLagrangeSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (w : conformingLagrangeSpace Omega mesh k)
    {e : Set Vec2} (he : e ∈ meshEdges mesh)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (i : Fin 3) (hi : triangleEdge T i = e) :
    let v : brokenPolySpace Omega mesh k :=
      ⟨TauCeti.W1p.value w.1, mem_conformingLagrangeSpace_iff.mp w.2⟩
    Set.EqOn (avgBrokenEdge Omega mesh v e) (brokenPolyAt v hT : Vec2 → ℝ) e := by
  classical
  intro v x hx
  by_cases hbd : e ∈ boundaryEdges (Omega : Set Vec2) mesh
  · exact avgBrokenEdge_boundaryEdge hconf hreg v hbd hT i hi x
  · have hint : e ∈ interiorEdges (Omega : Set Vec2) mesh :=
      mem_interiorEdges_iff.mpr ⟨he, fun hf ↦ hbd (mem_boundaryEdges_iff.mpr ⟨he, hf⟩)⟩
    obtain ⟨T₁, hT₁, T₂, hT₂, i₁, i₂, hne, hpair, hi₁, hi₂, _, _⟩ :=
      exists_two_triangles_of_mem_interiorEdges hconf hreg hint
    obtain ⟨u, hu, hval, hedge⟩ :=
      (mem_conformingLagrangeSpace_iff_eqOn_interiorEdge hconf hreg).mp w.2
    have hveq : (⟨u, hu⟩ : brokenPolySpace Omega mesh k) = v := Subtype.ext hval.symm
    have h12 : (brokenPolyAt v hT₁ : Vec2 → ℝ) x = (brokenPolyAt v hT₂ : Vec2 → ℝ) x := by
      have h0 := hedge e hint T₁ T₂ hpair hx
      rwa [hveq] at h0
    have hT_mem : T ∈ ({T₁, T₂} : Finset (Affine.Triangle ℝ Vec2)) := by
      rw [← hpair]; exact mem_incidentTriangles_iff.mpr ⟨hT, i, hi⟩
    rw [avgBrokenEdge_interiorEdge v hT₁ hT₂ hne hpair x]
    rcases Finset.mem_insert.mp hT_mem with rfl | hT2
    · rw [← h12]; ring
    · obtain rfl := Finset.mem_singleton.mp hT2; rw [h12]; ring

theorem jumpBrokenEdge_eq_zero_of_mem_conformingLagrangeSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (w : conformingLagrangeSpace Omega mesh k)
    {e : Set Vec2} (he : e ∈ interiorEdges (Omega : Set Vec2) mesh) :
    let v : brokenPolySpace Omega mesh k :=
      ⟨TauCeti.W1p.value w.1, mem_conformingLagrangeSpace_iff.mp w.2⟩
    Set.EqOn (jumpBrokenEdge Omega mesh v e) 0 e := by
  classical
  intro v x hx
  obtain ⟨T₁, hT₁, T₂, hT₂, i₁, i₂, hne, hpair, hi₁, hi₂, _, _⟩ :=
    exists_two_triangles_of_mem_interiorEdges hconf hreg he
  obtain ⟨u, hu, hval, hedge⟩ :=
    (mem_conformingLagrangeSpace_iff_eqOn_interiorEdge hconf hreg).mp w.2
  have hveq : (⟨u, hu⟩ : brokenPolySpace Omega mesh k) = v := Subtype.ext hval.symm
  have h12 : (brokenPolyAt v hT₁ : Vec2 → ℝ) x = (brokenPolyAt v hT₂ : Vec2 → ℝ) x := by
    have h0 := hedge e he T₁ T₂ hpair hx
    rwa [hveq] at h0
  have hopp := opposite_triangleNormal_of_shared_edge hconf hT₁ hT₂ hne (hi₁.trans hi₂.symm)
  rw [jumpBrokenEdge_interiorEdge v hT₁ hT₂ hne hpair hi₁ hi₂ x, ← h12, hopp, Pi.zero_apply,
    smul_neg, add_neg_cancel]

theorem mem_brokenZeroSpace_of_mem_conformingLagrangeZeroSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (w : conformingLagrangeZeroSpace Omega mesh k) :
    (⟨TauCeti.W1p.value (w.1 : TauCeti.W1p volume Omega 2), mem_conformingLagrangeSpace_iff.mp
      (mem_conformingLagrangeZeroSpace_iff.mp w.2)⟩ : brokenPolySpace Omega mesh k) ∈
      brokenZeroSpace hconf hreg k := by
  let v : brokenPolySpace Omega mesh k :=
    ⟨TauCeti.W1p.value (w.1 : TauCeti.W1p volume Omega 2),
      mem_conformingLagrangeSpace_iff.mp (mem_conformingLagrangeZeroSpace_iff.mp w.2)⟩
  change v ∈ brokenZeroSpace hconf hreg k
  obtain ⟨u, hu, hvu, hbd⟩ :=
    (mem_conformingLagrangeZeroSpace_iff_eqOn_boundaryEdge hconf hreg).mp w.2
  have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  rw [mem_brokenZeroSpace_iff]
  intro e he T hT
  have hv_coe : (v.1 : Vec2 → ℝ) = ((⟨u, hu⟩ : brokenPolySpace Omega mesh k).1 : Vec2 → ℝ) :=
    congrArg (fun z : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) ↦ (z : Vec2 → ℝ)) hvu
  have hbp : brokenPolyAt v (incidentTriangles_subset hT) =
      brokenPolyAt ⟨u, hu⟩ (incidentTriangles_subset hT) :=
    brokenPolyAt_unique hsub v (incidentTriangles_subset hT)
      (brokenPolyAt ⟨u, hu⟩ (incidentTriangles_subset hT)).2
      ((EventuallyEq.of_eq hv_coe).trans (brokenPolyAt_ae hsub ⟨u, hu⟩
        (incidentTriangles_subset hT)))
  rw [hbp]
  exact hbd e he T hT

end EdgeOperators

/-! ### 2. Elementwise and Global Weak Gradient $\nabla_w$ -/

section WeakGradientOperators

private lemma isBounded_openPolyhedron_triangle (T : Affine.Triangle ℝ Vec2) :
    IsBounded (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)) := by
  rw [← openTriangle_eq_openPolyhedron]; exact isBounded_openTriangle T

private lemma memLp_tri_cont {E : Type*} [NormedAddCommGroup E] (T : Affine.Triangle ℝ Vec2)
    {f : Vec2 → E} (hf : Continuous f) : MemLp f 2 (volume.restrict (openTriangle T)) := by
  have : IsFiniteMeasure (volume.restrict (openTriangle T)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure)
          (isBounded_openTriangle T).isCompact_closure.measure_lt_top⟩
  obtain ⟨M, hM⟩ :=
    (isBounded_openTriangle T).isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' (isOpen_openTriangle T).measurableSet).mpr
      (Eventually.of_forall fun x hx ↦ hM x (subset_closure hx)))

private lemma integrableOn_tri_cont (T : Affine.Triangle ℝ Vec2) {f : Vec2 → ℝ}
    (hf : Continuous f) : IntegrableOn f (openTriangle T) volume :=
  (hf.continuousOn.integrableOn_compact (isBounded_openTriangle T).isCompact_closure).mono_set
    subset_closure

private lemma integrableOn_edge_cont (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (triangleEdge T i) (μHE[1] : Measure Vec2) := by
  have hcomp : IsCompact (triangleEdge T i) := by
    rw [triangleEdge_def, segment_eq_image]
    exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have : IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (triangleEdge T i)) :=
    ⟨by rw [Measure.restrict_apply_univ, euclideanHausdorffMeasure_one_triangleEdge]
        exact ENNReal.ofReal_lt_top⟩
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  exact (MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' hcomp.measurableSet).mpr
      (Eventually.of_forall hM))).integrable le_rfl

private def lpOfPhysicalRTLM (T : Affine.Triangle ℝ Vec2) (k : ℕ) :
    physicalRTSpace k →ₗ[ℝ] Lp Vec2 2 (volume.restrict (openTriangle T)) where
  toFun τ := (memLp_tri_cont T (contDiff_of_mem_physicalRTSpace τ.2).continuous).toLp τ.1
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' c _ := MemLp.toLp_const_smul c _

private lemma lpOfPhysicalRTLM_ae (T : Affine.Triangle ℝ Vec2) (k : ℕ)
    (τ : physicalRTSpace k) :
    (lpOfPhysicalRTLM T k τ : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)] τ.1 :=
  (memLp_tri_cont T (contDiff_of_mem_physicalRTSpace τ.2).continuous).coeFn_toLp

private lemma lpOfPhysicalRTLM_injective (T : Affine.Triangle ℝ Vec2) (k : ℕ) :
    Function.Injective (lpOfPhysicalRTLM T k) := fun τ₁ τ₂ h ↦ by
  apply Subtype.ext
  refine physicalRTSpace_eq_of_aeEq_openTriangle (T := T) τ₁.2 τ₂.2 ?_
  filter_upwards [lpOfPhysicalRTLM_ae T k τ₁, lpOfPhysicalRTLM_ae T k τ₂] with x hx₁ hx₂
  rw [← hx₁, h, hx₂]

private lemma inner_lpOfPhysicalRTLM (T : Affine.Triangle ℝ Vec2) (k : ℕ)
    (τ₁ τ₂ : physicalRTSpace k) :
    ⟪lpOfPhysicalRTLM T k τ₁, lpOfPhysicalRTLM T k τ₂⟫_ℝ =
      ∫ x in openTriangle T, ⟪τ₁.1 x, τ₂.1 x⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpOfPhysicalRTLM_ae T k τ₁, lpOfPhysicalRTLM_ae T k τ₂] with x hx₁ hx₂
  rw [hx₁, hx₂]

private def weakGradRHSLinear {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {k : ℕ} (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    physicalRTSpace k →ₗ[ℝ] ℝ where
  toFun τ :=
    -(∫ x in openTriangle T, (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ.1 x) +
      ∑ i : Fin 3, ∫ y in triangleEdge T i,
        avgBrokenEdge Omega mesh v (triangleEdge T i) y *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2)
  map_add' τ₁ τ₂ := by
    have hp_cont := (contDiff_of_mem_polyFunSubmodule (brokenPolyAt v hT).2).continuous
    have hd1 := differentiable_of_mem_physicalRTSpace τ₁.2
    have hd2 := differentiable_of_mem_physicalRTSpace τ₂.2
    have hc1 := (contDiff_of_mem_polyFunSubmodule
      (divVec2_mem_polyFunSubmodule_of_mem_physicalRTSpace τ₁.2)).continuous
    have hc2 := (contDiff_of_mem_polyFunSubmodule
      (divVec2_mem_polyFunSubmodule_of_mem_physicalRTSpace τ₂.2)).continuous
    have hv_add : ∫ x in openTriangle T,
        (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 (τ₁ + τ₂).1 x =
        (∫ x in openTriangle T, (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ₁.1 x) +
          ∫ x in openTriangle T, (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ₂.1 x := by
      have hint1 : IntegrableOn (fun x ↦ (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ₁.1 x)
          (openTriangle T) volume := integrableOn_tri_cont T (hp_cont.mul hc1)
      have hint2 : IntegrableOn (fun x ↦ (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ₂.1 x)
          (openTriangle T) volume := integrableOn_tri_cont T (hp_cont.mul hc2)
      rw [← integral_add hint1 hint2]
      refine setIntegral_congr_fun (isOpen_openTriangle T).measurableSet fun x _ ↦ ?_
      rw [Submodule.coe_add, divVec2_add (hd1 x) (hd2 x), mul_add]
    have he_add : ∀ i : Fin 3,
        ∫ y in triangleEdge T i,
          avgBrokenEdge Omega mesh v (triangleEdge T i) y *
            ⟪(τ₁ + τ₂).1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) =
        (∫ y in triangleEdge T i,
          avgBrokenEdge Omega mesh v (triangleEdge T i) y *
            ⟪τ₁.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2)) +
        ∫ y in triangleEdge T i,
          avgBrokenEdge Omega mesh v (triangleEdge T i) y *
            ⟪τ₂.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) := fun i ↦ by
      have ha_cont := (contDiff_of_mem_polyFunSubmodule
        (avgBrokenEdge_mem_polyFunSubmodule Omega mesh v (triangleEdge T i))).continuous
      have ht1 := (contDiff_of_mem_physicalRTSpace τ₁.2).continuous
      have ht2 := (contDiff_of_mem_physicalRTSpace τ₂.2).continuous
      have hint1 : IntegrableOn (fun y ↦ avgBrokenEdge Omega mesh v (triangleEdge T i) y *
            ⟪τ₁.1 y, triangleNormal T i⟫_ℝ) (triangleEdge T i) (μHE[1] : Measure Vec2) :=
        integrableOn_edge_cont T i (ha_cont.mul (ht1.inner continuous_const))
      have hint2 : IntegrableOn (fun y ↦ avgBrokenEdge Omega mesh v (triangleEdge T i) y *
            ⟪τ₂.1 y, triangleNormal T i⟫_ℝ) (triangleEdge T i) (μHE[1] : Measure Vec2) :=
        integrableOn_edge_cont T i (ha_cont.mul (ht2.inner continuous_const))
      rw [← integral_add hint1 hint2]
      refine setIntegral_congr_fun (by
        rw [triangleEdge_def, segment_eq_image]
        exact (isCompact_Icc.image (((continuous_const.sub continuous_id).smul
          continuous_const).add (continuous_id.smul continuous_const))).measurableSet)
        fun y _ ↦ ?_
      rw [Submodule.coe_add, Pi.add_apply, inner_add_left, mul_add]
    simp_rw [hv_add, he_add, Finset.sum_add_distrib]
    ring
  map_smul' c τ := by
    simp only [RingHom.id_apply, smul_eq_mul]
    have hv_smul : ∫ x in openTriangle T,
        (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 (c • τ).1 x =
        c * ∫ x in openTriangle T, (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ.1 x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (isOpen_openTriangle T).measurableSet fun x _ ↦ ?_
      rw [SetLike.val_smul, divVec2_smul]; ring
    have he_smul : ∀ i : Fin 3,
        ∫ y in triangleEdge T i,
          avgBrokenEdge Omega mesh v (triangleEdge T i) y *
            ⟪(c • τ).1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) =
        c * ∫ y in triangleEdge T i,
          avgBrokenEdge Omega mesh v (triangleEdge T i) y *
            ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) := fun i ↦ by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (by
        rw [triangleEdge_def, segment_eq_image]
        exact (isCompact_Icc.image (((continuous_const.sub continuous_id).smul
          continuous_const).add (continuous_id.smul continuous_const))).measurableSet)
        fun y _ ↦ ?_
      rw [SetLike.val_smul, Pi.smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]; ring
    simp_rw [hv_smul, he_smul, ← Finset.mul_sum]
    ring

/-- **Elementwise Raviart–Thomas weak gradient $\nabla_w v|_T \in \mathrm{RT}_k(T)$**
(`\label{def:ss-weak-grad}`), uniquely determined on each element `T ∈ mesh` by integration by
parts against `physicalRTSpace k` using edge averages `avgBrokenEdge`. -/
@[irreducible]
def weakGradElem {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    physicalRTSpace k :=
  let eRT := LinearEquiv.ofInjective (lpOfPhysicalRTLM T k) (lpOfPhysicalRTLM_injective T k)
  let _ : FiniteDimensional ℝ (LinearMap.range (lpOfPhysicalRTLM T k)) := eRT.finiteDimensional
  let _ : CompleteSpace (LinearMap.range (lpOfPhysicalRTLM T k)) :=
    FiniteDimensional.completeSpace ℝ (LinearMap.range (lpOfPhysicalRTLM T k))
  let φ : LinearMap.range (lpOfPhysicalRTLM T k) →L[ℝ] ℝ :=
    ((weakGradRHSLinear v hT).comp eRT.symm.toLinearMap).toContinuousLinearMap
  eRT.symm ((InnerProductSpace.toDual ℝ (LinearMap.range (lpOfPhysicalRTLM T k))).symm φ)

/-- Defining variational identity for `weakGradElem` on `T ∈ mesh` against any
`τ ∈ physicalRTSpace k` (`\label{def:ss-weak-grad}`). -/
theorem setIntegral_inner_weakGradElem {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh)
    (τ : physicalRTSpace k) :
    ∫ x in openTriangle T, ⟪(weakGradElem v hT : Vec2 → Vec2) x, (τ : Vec2 → Vec2) x⟫_ℝ =
      -(∫ x in openTriangle T, (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ.1 x) +
        ∑ i : Fin 3, ∫ y in triangleEdge T i,
          avgBrokenEdge Omega mesh v (triangleEdge T i) y *
            ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) := by
  unfold weakGradElem
  set eRT := LinearEquiv.ofInjective (lpOfPhysicalRTLM T k) (lpOfPhysicalRTLM_injective T k)
  let _ : FiniteDimensional ℝ (LinearMap.range (lpOfPhysicalRTLM T k)) := eRT.finiteDimensional
  let _ : CompleteSpace (LinearMap.range (lpOfPhysicalRTLM T k)) :=
    FiniteDimensional.completeSpace ℝ (LinearMap.range (lpOfPhysicalRTLM T k))
  let φ : LinearMap.range (lpOfPhysicalRTLM T k) →L[ℝ] ℝ :=
    ((weakGradRHSLinear v hT).comp eRT.symm.toLinearMap).toContinuousLinearMap
  let r_R := (InnerProductSpace.toDual ℝ (LinearMap.range (lpOfPhysicalRTLM T k))).symm φ
  have hlhs : ∫ x in openTriangle T, ⟪(eRT.symm r_R : Vec2 → Vec2) x, τ.1 x⟫_ℝ =
      ⟪lpOfPhysicalRTLM T k (eRT.symm r_R), lpOfPhysicalRTLM T k τ⟫_ℝ :=
    (inner_lpOfPhysicalRTLM T k (eRT.symm r_R) τ).symm
  have heq_r : lpOfPhysicalRTLM T k (eRT.symm r_R) = r_R.1 :=
    congrArg Subtype.val (eRT.apply_symm_apply r_R)
  have heq_t : lpOfPhysicalRTLM T k τ = (eRT τ).1 := rfl
  rw [hlhs, heq_r, heq_t]
  change ⟪r_R, eRT τ⟫_ℝ = weakGradRHSLinear v hT τ
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  change ((weakGradRHSLinear v hT).comp eRT.symm.toLinearMap) (eRT τ) = weakGradRHSLinear v hT τ
  simp [LinearEquiv.symm_apply_apply]

theorem weakGradElem_unique {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {k : ℕ} (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh)
    {r : physicalRTSpace k}
    (hr : ∀ τ : physicalRTSpace k,
      ∫ x in openTriangle T, ⟪(r : Vec2 → Vec2) x, (τ : Vec2 → Vec2) x⟫_ℝ =
        -(∫ x in openTriangle T, (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ.1 x) +
          ∑ i : Fin 3, ∫ y in triangleEdge T i,
            avgBrokenEdge Omega mesh v (triangleEdge T i) y *
              ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2)) :
    r = weakGradElem v hT := by
  let d : physicalRTSpace k := r - weakGradElem v hT
  have hd_inner : ⟪lpOfPhysicalRTLM T k d, lpOfPhysicalRTLM T k d⟫_ℝ = 0 := by
    rw [inner_lpOfPhysicalRTLM]
    have hr_d := hr d
    have hw_d := setIntegral_inner_weakGradElem v hT d
    have hdiff := congrArg₂ (· - ·) hr_d hw_d
    rw [sub_self] at hdiff
    have hsub : (∫ x in openTriangle T, ⟪(r : Vec2 → Vec2) x, d.1 x⟫_ℝ) -
          (∫ x in openTriangle T, ⟪(weakGradElem v hT : Vec2 → Vec2) x, d.1 x⟫_ℝ) =
        ∫ x in openTriangle T, ⟪d.1 x, d.1 x⟫_ℝ := by
      have hc1 := (contDiff_of_mem_physicalRTSpace r.2).continuous
      have hc2 := (contDiff_of_mem_physicalRTSpace (weakGradElem v hT).2).continuous
      have hcd := (contDiff_of_mem_physicalRTSpace d.2).continuous
      rw [← integral_sub (integrableOn_tri_cont T (hc1.inner hcd))
        (integrableOn_tri_cont T (hc2.inner hcd))]
      refine setIntegral_congr_fun (isOpen_openTriangle T).measurableSet fun x _ ↦ ?_
      change ⟪r.1 x, d.1 x⟫_ℝ - ⟪(weakGradElem v hT).1 x, d.1 x⟫_ℝ =
        ⟪(r - weakGradElem v hT).1 x, d.1 x⟫_ℝ
      rw [Submodule.coe_sub, Pi.sub_apply, inner_sub_left]
    exact hsub.symm.trans hdiff
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hd_inner
  exact sub_eq_zero.mp (lpOfPhysicalRTLM_injective T k (hd_inner.trans (map_zero _).symm))

theorem weakGradElem_zero {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    weakGradElem (0 : brokenPolySpace Omega mesh k) hT = 0 := by
  refine (weakGradElem_unique (0 : brokenPolySpace Omega mesh k) hT fun τ ↦ ?_).symm
  simp only [Submodule.coe_zero, Pi.zero_apply, inner_zero_left, integral_zero,
    brokenPolyAt_zero hsub, zero_mul, neg_zero, avgBrokenEdge_zero _ _ hsub,
    Finset.sum_const_zero, add_zero]

theorem weakGradElem_add {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (u v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    weakGradElem (u + v) hT = weakGradElem u hT + weakGradElem v hT := by
  refine (weakGradElem_unique (u + v) hT fun τ ↦ ?_).symm
  have h1 := setIntegral_inner_weakGradElem u hT τ
  have h2 := setIntegral_inner_weakGradElem v hT τ
  have hwu := (contDiff_of_mem_physicalRTSpace (weakGradElem u hT).2).continuous
  have hwv := (contDiff_of_mem_physicalRTSpace (weakGradElem v hT).2).continuous
  have ht := (contDiff_of_mem_physicalRTSpace τ.2).continuous
  have hL : ∫ x in openTriangle T, ⟪((weakGradElem u hT + weakGradElem v hT :
        physicalRTSpace k) : Vec2 → Vec2) x, (τ : Vec2 → Vec2) x⟫_ℝ =
      (∫ x in openTriangle T, ⟪(weakGradElem u hT : Vec2 → Vec2) x, (τ : Vec2 → Vec2) x⟫_ℝ) +
        ∫ x in openTriangle T, ⟪(weakGradElem v hT : Vec2 → Vec2) x, (τ : Vec2 → Vec2) x⟫_ℝ := by
    have hfun : (fun x ↦ ⟪((weakGradElem u hT + weakGradElem v hT :
          physicalRTSpace k) : Vec2 → Vec2) x, (τ : Vec2 → Vec2) x⟫_ℝ) =
        fun x ↦ ⟪(weakGradElem u hT : Vec2 → Vec2) x, (τ : Vec2 → Vec2) x⟫_ℝ +
          ⟪(weakGradElem v hT : Vec2 → Vec2) x, (τ : Vec2 → Vec2) x⟫_ℝ := funext fun x ↦ by
      rw [Submodule.coe_add, Pi.add_apply, inner_add_left]
    rw [hfun, integral_add (integrableOn_tri_cont T (hwu.inner ht))
      (integrableOn_tri_cont T (hwv.inner ht))]
  have hV : ∫ x in openTriangle T, (brokenPolyAt (u + v) hT : Vec2 → ℝ) x * divVec2 τ.1 x =
      (∫ x in openTriangle T, (brokenPolyAt u hT : Vec2 → ℝ) x * divVec2 τ.1 x) +
        ∫ x in openTriangle T, (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ.1 x := by
    have hpu := (contDiff_of_mem_polyFunSubmodule (brokenPolyAt u hT).2).continuous
    have hpv := (contDiff_of_mem_polyFunSubmodule (brokenPolyAt v hT).2).continuous
    have hd := (contDiff_of_mem_polyFunSubmodule
      (divVec2_mem_polyFunSubmodule_of_mem_physicalRTSpace τ.2)).continuous
    have hfun : (fun x ↦ (brokenPolyAt (u + v) hT : Vec2 → ℝ) x * divVec2 τ.1 x) =
        fun x ↦ (brokenPolyAt u hT : Vec2 → ℝ) x * divVec2 τ.1 x +
          (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ.1 x := funext fun x ↦ by
      rw [brokenPolyAt_add hsub, Submodule.coe_add, Pi.add_apply, add_mul]
    have hint1 : IntegrableOn (fun x ↦ (brokenPolyAt u hT : Vec2 → ℝ) x * divVec2 τ.1 x)
        (openTriangle T) volume := integrableOn_tri_cont T (hpu.mul hd)
    have hint2 : IntegrableOn (fun x ↦ (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ.1 x)
        (openTriangle T) volume := integrableOn_tri_cont T (hpv.mul hd)
    rw [hfun, integral_add hint1 hint2]
  have hE : ∀ i : Fin 3,
      ∫ y in triangleEdge T i, avgBrokenEdge Omega mesh (u + v) (triangleEdge T i) y *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) =
        (∫ y in triangleEdge T i, avgBrokenEdge Omega mesh u (triangleEdge T i) y *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2)) +
        ∫ y in triangleEdge T i, avgBrokenEdge Omega mesh v (triangleEdge T i) y *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) := fun i ↦ by
    have hau := (contDiff_of_mem_polyFunSubmodule
      (avgBrokenEdge_mem_polyFunSubmodule Omega mesh u (triangleEdge T i))).continuous
    have hav := (contDiff_of_mem_polyFunSubmodule
      (avgBrokenEdge_mem_polyFunSubmodule Omega mesh v (triangleEdge T i))).continuous
    have hfun : (fun y ↦ avgBrokenEdge Omega mesh (u + v) (triangleEdge T i) y *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ) =
        fun y ↦ avgBrokenEdge Omega mesh u (triangleEdge T i) y *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ +
          avgBrokenEdge Omega mesh v (triangleEdge T i) y *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ := funext fun y ↦ by
      rw [avgBrokenEdge_add hsub, Pi.add_apply, add_mul]
    have hint1 : IntegrableOn (fun y ↦ avgBrokenEdge Omega mesh u (triangleEdge T i) y *
        ⟪τ.1 y, triangleNormal T i⟫_ℝ) (triangleEdge T i) (μHE[1] : Measure Vec2) :=
      integrableOn_edge_cont T i (hau.mul (ht.inner continuous_const))
    have hint2 : IntegrableOn (fun y ↦ avgBrokenEdge Omega mesh v (triangleEdge T i) y *
        ⟪τ.1 y, triangleNormal T i⟫_ℝ) (triangleEdge T i) (μHE[1] : Measure Vec2) :=
      integrableOn_edge_cont T i (hav.mul (ht.inner continuous_const))
    rw [hfun, integral_add hint1 hint2]
  rw [hL, hV]; simp_rw [hE, Finset.sum_add_distrib]; linarith

theorem weakGradElem_smul {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (c : ℝ) (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    weakGradElem (c • v) hT = c • weakGradElem v hT := by
  refine (weakGradElem_unique (c • v) hT fun τ ↦ ?_).symm
  have hL : ∫ x in openTriangle T,
        ⟪((c • weakGradElem v hT : physicalRTSpace k) : Vec2 → Vec2) x,
          (τ : Vec2 → Vec2) x⟫_ℝ =
      c * ∫ x in openTriangle T, ⟪(weakGradElem v hT : Vec2 → Vec2) x, (τ : Vec2 → Vec2) x⟫_ℝ := by
    have hfun : (fun x ↦ ⟪((c • weakGradElem v hT : physicalRTSpace k) : Vec2 → Vec2) x,
          (τ : Vec2 → Vec2) x⟫_ℝ) =
        fun x ↦ c * ⟪(weakGradElem v hT : Vec2 → Vec2) x, (τ : Vec2 → Vec2) x⟫_ℝ := by
      funext x
      rw [SetLike.val_smul, Pi.smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]
    rw [hfun, integral_const_mul]
  have hV : ∫ x in openTriangle T, (brokenPolyAt (c • v) hT : Vec2 → ℝ) x * divVec2 τ.1 x =
      c * ∫ x in openTriangle T, (brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ.1 x := by
    have hfun : (fun x ↦ (brokenPolyAt (c • v) hT : Vec2 → ℝ) x * divVec2 τ.1 x) =
        fun x ↦ c * ((brokenPolyAt v hT : Vec2 → ℝ) x * divVec2 τ.1 x) := funext fun x ↦ by
      rw [brokenPolyAt_smul hsub, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun, integral_const_mul]
  have hE : ∀ i : Fin 3,
      ∫ y in triangleEdge T i, avgBrokenEdge Omega mesh (c • v) (triangleEdge T i) y *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) =
        c * ∫ y in triangleEdge T i, avgBrokenEdge Omega mesh v (triangleEdge T i) y *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) := fun i ↦ by
    have hfun : (fun y ↦ avgBrokenEdge Omega mesh (c • v) (triangleEdge T i) y *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ) =
        fun y ↦ c * (avgBrokenEdge Omega mesh v (triangleEdge T i) y *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ) := funext fun y ↦ by
      have ha := congrFun (avgBrokenEdge_smul hsub c v (triangleEdge T i)) y
      rw [Pi.smul_apply, smul_eq_mul] at ha
      rw [ha]; ring
    rw [hfun, integral_const_mul]
  rw [hL, hV, setIntegral_inner_weakGradElem v hT τ]
  simp_rw [hE, ← Finset.mul_sum]; ring

theorem weakGradElem_sub {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (u v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    weakGradElem (u - v) hT = weakGradElem u hT - weakGradElem v hT := by
  rw [sub_eq_add_neg, weakGradElem_add hsub, ← neg_one_smul ℝ v, weakGradElem_smul hsub,
    neg_one_smul, sub_eq_add_neg]

private lemma memLp_ind_tri_vec2 {Omega : Opens Vec2} (T : Affine.Triangle ℝ Vec2)
    (hsub : openTriangle T ⊆ (Omega : Set Vec2)) {f : Vec2 → Vec2} (hf : Continuous f) :
    MemLp ((openTriangle T).indicator f) 2 (volume.restrict (Omega : Set Vec2)) := by
  rw [memLp_indicator_iff_restrict (isOpen_openTriangle T).nullMeasurableSet,
    Measure.restrict_restrict (isOpen_openTriangle T).measurableSet, Set.inter_eq_left.mpr hsub]
  exact memLp_tri_cont T hf

private def lpIndTriRT (Omega : Opens Vec2) {T : Affine.Triangle ℝ Vec2}
    (hsub : openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ} :
    physicalRTSpace k →ₗ[ℝ] Lp Vec2 2 (volume.restrict (Omega : Set Vec2)) where
  toFun τ :=
    (memLp_ind_tri_vec2 T hsub (contDiff_of_mem_physicalRTSpace τ.2).continuous).toLp
      ((openTriangle T).indicator τ.1)
  map_add' τ₁ τ₂ := by
    apply Lp.ext
    filter_upwards
      [(memLp_ind_tri_vec2 T hsub
          (contDiff_of_mem_physicalRTSpace (τ₁ + τ₂).2).continuous).coeFn_toLp,
        Lp.coeFn_add
          ((memLp_ind_tri_vec2 T hsub (contDiff_of_mem_physicalRTSpace τ₁.2).continuous).toLp
            ((openTriangle T).indicator τ₁.1))
          ((memLp_ind_tri_vec2 T hsub (contDiff_of_mem_physicalRTSpace τ₂.2).continuous).toLp
            ((openTriangle T).indicator τ₂.1)),
        (memLp_ind_tri_vec2 T hsub (contDiff_of_mem_physicalRTSpace τ₁.2).continuous).coeFn_toLp,
        (memLp_ind_tri_vec2 T hsub (contDiff_of_mem_physicalRTSpace τ₂.2).continuous).coeFn_toLp]
      with x h12 ha h1 h2
    rw [h12, ha, Pi.add_apply, h1, h2]
    by_cases hx : x ∈ openTriangle T <;> simp [hx]
  map_smul' c τ := by
    apply Lp.ext
    filter_upwards
      [(memLp_ind_tri_vec2 T hsub
          (contDiff_of_mem_physicalRTSpace (c • τ).2).continuous).coeFn_toLp,
        Lp.coeFn_smul c
          ((memLp_ind_tri_vec2 T hsub (contDiff_of_mem_physicalRTSpace τ.2).continuous).toLp
            ((openTriangle T).indicator τ.1)),
        (memLp_ind_tri_vec2 T hsub (contDiff_of_mem_physicalRTSpace τ.2).continuous).coeFn_toLp]
      with x hc hs h1
    dsimp only [RingHom.id_apply]
    rw [hc, hs, Pi.smul_apply, h1]
    by_cases hx : x ∈ openTriangle T <;> simp [hx]

private lemma lpIndTriRT_ae (Omega : Opens Vec2) {T : Affine.Triangle ℝ Vec2}
    (hsub : openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ} (τ : physicalRTSpace k) :
    (lpIndTriRT Omega hsub τ : Vec2 → Vec2) =ᵐ[volume.restrict (Omega : Set Vec2)]
      (openTriangle T).indicator τ.1 :=
  (memLp_ind_tri_vec2 T hsub (contDiff_of_mem_physicalRTSpace τ.2).continuous).coeFn_toLp

private lemma lp_coeFn_sum_vec2 {Omega : Opens Vec2} {ι : Type*} (s : Finset ι)
    (f : ι → Lp Vec2 2 (volume.restrict (Omega : Set Vec2))) :
    (⇑(∑ i ∈ s, f i) : Vec2 → Vec2) =ᵐ[volume.restrict (Omega : Set Vec2)]
      ∑ i ∈ s, (f i : Vec2 → Vec2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero Vec2 2 _
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx hix
    rw [hx, Pi.add_apply, Pi.add_apply, hix]

private def weakGradLM {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (k : ℕ) :
    brokenPolySpace Omega mesh k →ₗ[ℝ] Lp Vec2 2 (volume.restrict (Omega : Set Vec2)) where
  toFun v := ∑ T ∈ mesh.attach,
    lpIndTriRT Omega (openTriangle_subset_of_isConformingTriangulation2D hconf hreg T.2)
      (weakGradElem v T.2)
  map_add' u v := by
    have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
      fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [weakGradElem_add hsub, map_add]
  map_smul' c v := by
    have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
      fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [weakGradElem_smul hsub, map_smul]

/-- **Global weak gradient operator $\nabla_w$** (`\label{def:ss-weak-grad}`): bounded linear
operator `weakGradL hconf hreg k : brokenPolySpace Omega mesh k →L[ℝ] Lp Vec2 2
(volume.restrict ↑Omega)` assembling `weakGradElem v hT` elementwise across `mesh`. -/
@[irreducible]
def weakGradL {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (k : ℕ) :
    brokenPolySpace Omega mesh k →L[ℝ] Lp Vec2 2 (volume.restrict (Omega : Set Vec2)) :=
  have _ : FiniteDimensional ℝ (brokenPolySpace Omega mesh k) :=
    finiteDimensional_brokenPolySpace hconf hreg k
  (weakGradLM hconf hreg k).toContinuousLinearMap

/-- On each open element `openTriangle T` (`T ∈ mesh`), `weakGradL hconf hreg k v` agrees almost
everywhere with `weakGradElem v hT`. -/
theorem weakGradL_ae {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    (weakGradL hconf hreg k v : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)]
      (weakGradElem v hT : Vec2 → Vec2) := by
  classical
  have hsub := openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  have hcoe : (weakGradL hconf hreg k v : Lp Vec2 2 (volume.restrict (Omega : Set Vec2))) =
      ∑ T' ∈ mesh.attach,
        lpIndTriRT Omega (openTriangle_subset_of_isConformingTriangulation2D hconf hreg T'.2)
          (weakGradElem v T'.2) := by
    unfold weakGradL; rfl
  rw [hcoe]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (lp_coeFn_sum_vec2 mesh.attach _),
    ae_restrict_of_ae_restrict_of_subset hsub ((ae_ball_iff mesh.attach.countable_toSet).mpr
      (fun (T' : mesh) _ ↦ lpIndTriRT_ae Omega
        (openTriangle_subset_of_isConformingTriangulation2D hconf hreg T'.2)
        (weakGradElem v T'.2))),
    ae_restrict_mem (isOpen_openTriangle T).measurableSet] with x hsum hxi hxT
  rw [hsum, Finset.sum_apply, Finset.sum_congr rfl fun T' hT' ↦ hxi T' hT',
    ← Finset.add_sum_erase _ _ (Finset.mem_attach mesh ⟨T, hT⟩), Set.indicator_of_mem hxT]
  have hother : ∑ T' ∈ mesh.attach.erase ⟨T, hT⟩,
      (openTriangle T'.1).indicator (weakGradElem v T'.2 : Vec2 → Vec2) x = 0 :=
    Finset.sum_eq_zero fun T' hT' ↦ Set.indicator_of_notMem (fun hxT' ↦ Set.disjoint_left.mp
      (hconf.2.1 T hT T'.1 T'.2 (fun heq ↦ Finset.ne_of_mem_erase hT' (Subtype.ext heq.symm)))
      hxT hxT') _
  rw [hother, add_zero]

/-- Elementwise decomposition of `⟪g, weakGradL hconf hreg k v⟫_ℝ` for any
`g : Lp Vec2 2 (volume.restrict ↑Omega)`. -/
theorem inner_weakGradL_eq_sum {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (g : Lp Vec2 2 (volume.restrict (Omega : Set Vec2)))
    (v : brokenPolySpace Omega mesh k) :
    ⟪g, weakGradL hconf hreg k v⟫_ℝ = ∑ T ∈ mesh.attach,
      ∫ x in openTriangle T.1, ⟪(g : Vec2 → Vec2) x, (weakGradElem v T.2 : Vec2 → Vec2) x⟫_ℝ := by
  rw [L2.inner_def]
  have hint : IntegrableOn
      (fun x ↦ ⟪(g : Vec2 → Vec2) x, (weakGradL hconf hreg k v : Vec2 → Vec2) x⟫_ℝ)
      (Omega : Set Vec2) volume := L2.integrable_inner (𝕜 := ℝ) g (weakGradL hconf hreg k v)
  rw [setIntegral_openTriangle_sum_eq hconf hreg hint, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae ?_
  filter_upwards [weakGradL_ae hconf hreg v T.2] with x hx
  rw [hx]

/-- Elementwise decomposition of `⟪weakGradL hconf hreg k u, weakGradL hconf hreg k v⟫_ℝ`
(`\label{def:ss-weak-grad}`). -/
theorem setIntegral_inner_weakGradL_eq {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (u v : brokenPolySpace Omega mesh k) :
    ⟪weakGradL hconf hreg k u, weakGradL hconf hreg k v⟫_ℝ = ∑ T ∈ mesh.attach,
      ∫ x in openTriangle T.1,
        ⟪(weakGradElem u T.2 : Vec2 → Vec2) x, (weakGradElem v T.2 : Vec2 → Vec2) x⟫_ℝ := by
  rw [inner_weakGradL_eq_sum hconf hreg]
  refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae ?_
  filter_upwards [weakGradL_ae hconf hreg u T.2] with x hx
  rw [hx]

end WeakGradientOperators

/-! ### 3. Divergence Duality and Conforming Gradient Agreement -/

section WeakGradientIdentities

/-- Boundary and inter-element cancellation identity (`\label{lem:ss-weak-grad-div-duality}`):
for any `q ∈ globalRTSpace Omega mesh k` and `v ∈ brokenZeroSpace hconf hreg k`,
`∑ T ∈ mesh.attach, ∑ i : Fin 3, ∫_{e_i} {v} (q · n_i) = 0`. -/
theorem sum_edge_avg_inner_normal_globalRT_eq_zero {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (q : globalRTSpace Omega mesh k) {v : brokenPolySpace Omega mesh k}
    (hv : v ∈ brokenZeroSpace hconf hreg k) :
    ∑ T ∈ mesh.attach, ∑ i : Fin 3, ∫ y in triangleEdge T.1 i,
      avgBrokenEdge Omega mesh v (triangleEdge T.1 i) y *
        ⟪(globalRTAt q T.2 : Vec2 → Vec2) y, triangleNormal T.1 i⟫_ℝ
          ∂(μHE[1] : Measure Vec2) = 0 := by
  classical
  let q_loc : Affine.Triangle ℝ Vec2 → Vec2 → Vec2 := fun T ↦
    if hT : T ∈ mesh then (globalRTAt q hT : Vec2 → Vec2) else 0
  have hq_loc_mem : ∀ T ∈ mesh, q_loc T ∈ physicalRTSpace k := fun T hT ↦ by
    dsimp only [q_loc]; rw [dite_eq_left hT]; exact (globalRTAt q hT).2
  have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  have hjump := (mem_globalRTSpace_iff_normal_jump_eq_zero hconf hreg hq_loc_mem).mp
    ⟨q, q.2, fun T hT ↦ by
      dsimp only [q_loc]; rw [dite_eq_left hT]
      exact ⟨globalRTAt_ae hsub q hT, div_globalRTSpace_ae hsub q hT⟩⟩
  let F : Affine.Triangle ℝ Vec2 → Fin 3 → ℝ := fun T i ↦
    ∫ y in triangleEdge T i,
      avgBrokenEdge Omega mesh v (triangleEdge T i) y *
        ⟪q_loc T y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2)
  have hsum_F : ∑ T ∈ mesh.attach, ∑ i : Fin 3, ∫ y in triangleEdge T.1 i,
        avgBrokenEdge Omega mesh v (triangleEdge T.1 i) y *
          ⟪(globalRTAt q T.2 : Vec2 → Vec2) y, triangleNormal T.1 i⟫_ℝ
            ∂(μHE[1] : Measure Vec2) =
      ∑ T ∈ mesh, ∑ i : Fin 3, F T i := by
    rw [← Finset.sum_attach mesh (fun T ↦ ∑ i : Fin 3, F T i)]
    refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [F, q_loc]; rw [dite_eq_left T.2]
  rw [hsum_F, sum_triangleEdge_eq_boundary_add_interior Omega mesh F]
  have hbnd0 : ∑ e ∈ boundaryEdges (Omega : Set Vec2) mesh,
      ∑ T ∈ incidentTriangles mesh e, F T (edgeIndexOf T e) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun T hT ↦ ?_
    obtain ⟨_, i, hi⟩ := mem_incidentTriangles_iff.mp hT
    have he_eq : triangleEdge T (edgeIndexOf T e) = e := triangleEdge_edgeIndexOf ⟨i, hi⟩
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [he_eq] at hy ⊢
    rw [eqOn_zero_avgBrokenEdge_of_mem_brokenZeroSpace hconf hreg hv he hy, Pi.zero_apply,
      zero_mul]
  have hint0 : ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
      ∑ T ∈ incidentTriangles mesh e, F T (edgeIndexOf T e) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    obtain ⟨T₁, hT₁, T₂, hT₂, i₁, i₂, hne, hpair, hi₁, hi₂, _, hadd⟩ :=
      sum_incidentTriangles_interiorEdge_eq_add hconf hreg F he
    rw [hadd]
    have ha_cont := (contDiff_of_mem_polyFunSubmodule
      (avgBrokenEdge_mem_polyFunSubmodule Omega mesh v e)).continuous
    have hq1_cont := (contDiff_of_mem_physicalRTSpace (hq_loc_mem T₁ hT₁)).continuous
    have hq2_cont := (contDiff_of_mem_physicalRTSpace (hq_loc_mem T₂ hT₂)).continuous
    have hint1 : IntegrableOn (fun y ↦ avgBrokenEdge Omega mesh v e y *
        ⟪q_loc T₁ y, triangleNormal T₁ i₁⟫_ℝ) e (μHE[1] : Measure Vec2) := by
      have hc : Continuous fun y ↦ avgBrokenEdge Omega mesh v (triangleEdge T₁ i₁) y *
          ⟪q_loc T₁ y, triangleNormal T₁ i₁⟫_ℝ :=
        hi₁ ▸ (ha_cont.mul (hq1_cont.inner continuous_const))
      exact hi₁ ▸ integrableOn_edge_cont T₁ i₁ hc
    have hint2 : IntegrableOn (fun y ↦ avgBrokenEdge Omega mesh v e y *
        ⟪q_loc T₂ y, triangleNormal T₂ i₂⟫_ℝ) e (μHE[1] : Measure Vec2) := by
      have hc : Continuous fun y ↦ avgBrokenEdge Omega mesh v (triangleEdge T₂ i₂) y *
          ⟪q_loc T₂ y, triangleNormal T₂ i₂⟫_ℝ :=
        hi₂ ▸ (ha_cont.mul (hq2_cont.inner continuous_const))
      exact hi₂ ▸ integrableOn_edge_cont T₂ i₂ hc
    change (∫ y in triangleEdge T₁ i₁, avgBrokenEdge Omega mesh v (triangleEdge T₁ i₁) y *
        ⟪q_loc T₁ y, triangleNormal T₁ i₁⟫_ℝ ∂(μHE[1] : Measure Vec2)) +
      (∫ y in triangleEdge T₂ i₂, avgBrokenEdge Omega mesh v (triangleEdge T₂ i₂) y *
        ⟪q_loc T₂ y, triangleNormal T₂ i₂⟫_ℝ ∂(μHE[1] : Measure Vec2)) = 0
    rw [hi₁, hi₂, ← integral_add hint1 hint2]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hj := hjump e he T₁ hT₁ T₂ hT₂ i₁ i₂ hne hpair hi₁ hi₂ y hy
    calc avgBrokenEdge Omega mesh v e y * ⟪q_loc T₁ y, triangleNormal T₁ i₁⟫_ℝ +
          avgBrokenEdge Omega mesh v e y * ⟪q_loc T₂ y, triangleNormal T₂ i₂⟫_ℝ
        = avgBrokenEdge Omega mesh v e y *
            (⟪q_loc T₁ y, triangleNormal T₁ i₁⟫_ℝ + ⟪q_loc T₂ y, triangleNormal T₂ i₂⟫_ℝ) := by
          ring
      _ = 0 := by rw [hj, mul_zero]
  rw [hbnd0, hint0, add_zero]

/-- **Conforming-divergence / weak-gradient duality** (`\label{lem:ss-weak-grad-div-duality}`):
for every `τ : HDiv2D Omega` and `v ∈ brokenZeroSpace hconf hreg k`,
`-(∫ x in ↑Omega, HDiv2D.div τ x * (v.1 : Vec2 → ℝ) x) =
⟪HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1, weakGradL hconf hreg k v⟫_ℝ`. -/
theorem setIntegral_div_mul_broken_eq_inner_weakGrad {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hOb : IsBounded (Omega : Set Vec2)) {k : ℕ}
    (τ : HDiv2D Omega) {v : brokenPolySpace Omega mesh k}
    (hv : v ∈ brokenZeroSpace hconf hreg k) :
    -(∫ x in (Omega : Set Vec2), HDiv2D.div τ x * (v.1 : Vec2 → ℝ) x) =
      ⟪HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1, weakGradL hconf hreg k v⟫_ℝ := by
  have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  let Qτ := hDivRTProjL k hconf hreg hOb τ
  have hint_om : IntegrableOn (fun x ↦ HDiv2D.div τ x * (v.1 : Vec2 → ℝ) x)
      (Omega : Set Vec2) volume := (Lp.memLp (HDiv2D.div τ)).integrable_mul (Lp.memLp v.1)
  have hdiv_om : ∫ x in (Omega : Set Vec2), HDiv2D.div τ x * (v.1 : Vec2 → ℝ) x =
      ∑ T ∈ mesh.attach, ∫ x in openTriangle T.1,
        (brokenPolyAt v T.2 : Vec2 → ℝ) x * divVec2 (globalRTAt Qτ T.2 : Vec2 → Vec2) x := by
    rw [setIntegral_openTriangle_sum_eq hconf hreg hint_om, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have h1 : ∫ x in openTriangle T.1, HDiv2D.div τ x * (v.1 : Vec2 → ℝ) x =
        ∫ x in openTriangle T.1, HDiv2D.div τ x * (brokenPolyAt v T.2 : Vec2 → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [brokenPolyAt_ae hsub v T.2] with x hx; rw [hx]
    have h2 : ∫ x in openTriangle T.1, HDiv2D.div Qτ.1 x * (brokenPolyAt v T.2 : Vec2 → ℝ) x =
        ∫ x in openTriangle T.1,
          (brokenPolyAt v T.2 : Vec2 → ℝ) x * divVec2 (globalRTAt Qτ T.2 : Vec2 → Vec2) x := by
      refine integral_congr_ae ?_
      filter_upwards [div_globalRTSpace_ae hsub Qτ T.2] with x hx
      rw [hx, mul_comm]
    exact h1.trans ((setIntegral_div_hDivRTProjL_mul k hconf hreg hOb τ T.2
      (brokenPolyAt v T.2).2).symm.trans h2)
  have hedge0 : ∑ T ∈ mesh.attach, ∑ i : Fin 3, ∫ y in triangleEdge T.1 i,
        avgBrokenEdge Omega mesh v (triangleEdge T.1 i) y *
          ⟪(globalRTAt Qτ T.2 : Vec2 → Vec2) y, triangleNormal T.1 i⟫_ℝ
            ∂(μHE[1] : Measure Vec2) = 0 :=
    sum_edge_avg_inner_normal_globalRT_eq_zero hconf hreg Qτ hv
  have hinner_Q : ⟪HDiv2D.val Qτ.1, weakGradL hconf hreg k v⟫_ℝ =
      ∑ T ∈ mesh.attach, ∫ x in openTriangle T.1,
        ⟪(weakGradElem v T.2 : Vec2 → Vec2) x, (globalRTAt Qτ T.2 : Vec2 → Vec2) x⟫_ℝ := by
    rw [inner_weakGradL_eq_sum hconf hreg]
    refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae ?_
    filter_upwards [globalRTAt_ae hsub Qτ T.2] with x hx
    rw [hx, real_inner_comm]
  have hinner_Q' : ⟪HDiv2D.val Qτ.1, weakGradL hconf hreg k v⟫_ℝ =
      ∑ T ∈ mesh.attach,
        (-(∫ x in openTriangle T.1,
            (brokenPolyAt v T.2 : Vec2 → ℝ) x * divVec2 (globalRTAt Qτ T.2 : Vec2 → Vec2) x) +
          ∑ i : Fin 3, ∫ y in triangleEdge T.1 i,
            avgBrokenEdge Omega mesh v (triangleEdge T.1 i) y *
              ⟪(globalRTAt Qτ T.2 : Vec2 → Vec2) y, triangleNormal T.1 i⟫_ℝ
                ∂(μHE[1] : Measure Vec2)) := by
    rw [hinner_Q]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    exact setIntegral_inner_weakGradElem v T.2 (globalRTAt Qτ T.2)
  rw [hinner_Q', Finset.sum_add_distrib, hedge0, add_zero, Finset.sum_neg_distrib, hdiv_om]

private lemma setIntegral_openTriangle_grad_inner_eq (T : Affine.Triangle ℝ Vec2)
    {p : Vec2 → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) {v : Vec2 → Vec2} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ∫ x in openTriangle T, ⟪∇ p x, v x⟫_ℝ =
      -(∫ x in openTriangle T, p x * divVec2 v x) +
        ∑ i : Fin 3, ∫ y in triangleEdge T i,
          p y * ⟪v y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) := by
  have hgg := TauCeti.setIntegral_openPolyhedron_trace_fderiv (norm_triangleNormal T)
    (pairwise_ne_triangleNormal T) (triangleOffset T) (isBounded_openPolyhedron_triangle T)
    (Φ := fun x ↦ p x • v x) ((hp.of_le (by simp)).smul (hv.of_le (by simp)))
  rw [← openTriangle_eq_openPolyhedron, finrank_euclideanSpace_fin] at hgg
  have htr : ∀ x : Vec2,
      LinearMap.trace ℝ Vec2 (fderiv ℝ (fun y ↦ p y • v y) x : Vec2 →ₗ[ℝ] Vec2) =
        p x * divVec2 v x + ⟪∇ p x, v x⟫_ℝ := fun x ↦ by
    rw [trace_fderiv_smul (hp.of_le (by simp)) (hv.of_le (by simp)) x, real_inner_comm]
  have hgg' : ∫ x in openTriangle T, (p x * divVec2 v x + ⟪∇ p x, v x⟫_ℝ) =
      ∑ i : Fin 3, ∫ y in triangleEdge T i,
        p y * ⟪v y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) := by
    convert hgg using 1
    · exact setIntegral_congr_fun (isOpen_openTriangle T).measurableSet fun x _ ↦ (htr x).symm
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [polyhedronFacet_triangle_eq_triangleEdge]
      refine setIntegral_congr_fun (by
        rw [triangleEdge_def, segment_eq_image]
        exact (isCompact_Icc.image (((continuous_const.sub continuous_id).smul
          continuous_const).add (continuous_id.smul continuous_const))).measurableSet)
        fun y _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
  have hp_c := hp.continuous
  have hv_c := hv.continuous
  have hd_c : Continuous (divVec2 v) := by
    have hsum : divVec2 v = fun x ↦ ∑ i : Fin 2,
        ⟪EuclideanSpace.single i (1 : ℝ), fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
      ext x
      rw [divVec2_def, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
      simp [EuclideanSpace.basisFun_apply]
    have hterm : ∀ i : Fin 2, Continuous fun x ↦
        ⟪EuclideanSpace.single i (1 : ℝ), fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ :=
      fun i ↦ continuous_const.inner ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)
    rw [hsum]
    simp only [Fin.sum_univ_two]
    exact (hterm 0).add (hterm 1)
  have hg_c : Continuous (∇ p) :=
    (InnerProductSpace.toDual ℝ Vec2).symm.continuous.comp (hp.continuous_fderiv (by simp))
  have hint1 : IntegrableOn (fun x ↦ p x * divVec2 v x) (openTriangle T) volume :=
    integrableOn_tri_cont T (hp_c.mul hd_c)
  have hint2 : IntegrableOn (fun x ↦ ⟪∇ p x, v x⟫_ℝ) (openTriangle T) volume :=
    integrableOn_tri_cont T (hg_c.inner hv_c)
  rw [integral_add hint1 hint2] at hgg'
  linarith

/-- On each triangle `T ∈ mesh`, the local weak gradient of a conforming finite element function
`w ∈ conformingLagrangeSpace Omega mesh k` coincides identically with `∇ (w|_T)`
(`\label{lem:ss-weak-grad-conforming}`). -/
theorem weakGradElem_eq_gradient_of_mem_conformingLagrangeSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (w : conformingLagrangeSpace Omega mesh k)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    let v : brokenPolySpace Omega mesh k :=
      ⟨TauCeti.W1p.value w.1, mem_conformingLagrangeSpace_iff.mp w.2⟩
    (weakGradElem v hT : Vec2 → Vec2) = ∇ (brokenPolyAt v hT : Vec2 → ℝ) := by
  intro v
  let p := brokenPolyAt v hT
  have hp_rt : ∇ (p : Vec2 → ℝ) ∈ physicalRTSpace k := by
    by_cases hk : 1 ≤ k
    · exact physicalRTSpace_mono (Nat.pred_le k)
        (physicalBDMSpace_le_physicalRTSpace (k - 1)
          (gradient_mem_physicalBDMSpace_pred_of_mem_polyFunSubmodule hk p.2))
    · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
      subst hk0
      rw [gradient_eq_zero_of_mem_polyFunSubmodule_zero p.2]
      exact Submodule.zero_mem _
  have huniq : (⟨∇ (p : Vec2 → ℝ), hp_rt⟩ : physicalRTSpace k) = weakGradElem v hT := by
    refine weakGradElem_unique v hT fun τ ↦ ?_
    have hdiv := setIntegral_openTriangle_grad_inner_eq T (contDiff_of_mem_polyFunSubmodule p.2)
      (contDiff_of_mem_physicalRTSpace τ.2)
    refine hdiv.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
    refine integral_congr_ae ((ae_restrict_iff' (by
      rw [triangleEdge_def, segment_eq_image]
      exact (isCompact_Icc.image (((continuous_const.sub continuous_id).smul
        continuous_const).add (continuous_id.smul continuous_const))).measurableSet)).mpr ?_)
    refine Eventually.of_forall fun y hy ↦ ?_
    have havg := avgBrokenEdge_eq_of_mem_conformingLagrangeSpace hconf hreg w
      (mem_meshEdges_iff.mpr ⟨T, hT, i, rfl⟩) hT i rfl hy
    exact congrArg (· * ⟪τ.1 y, triangleNormal T i⟫_ℝ) havg.symm
  exact congrArg Subtype.val huniq.symm

/-- **Conforming weak gradient identity** (`\label{lem:ss-weak-grad-conforming}`): for any
`w ∈ conformingLagrangeSpace Omega mesh k`,
`weakGradL hconf hreg k ⟨TauCeti.W1p.value w.1, ...⟩ = TauCeti.W1p.gradient w.1`. -/
theorem weakGradL_eq_gradient_of_mem_conformingLagrangeSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (w : conformingLagrangeSpace Omega mesh k) :
    weakGradL hconf hreg k ⟨TauCeti.W1p.value w.1, mem_conformingLagrangeSpace_iff.mp w.2⟩ =
      TauCeti.W1p.gradient w.1 := by
  let v : brokenPolySpace Omega mesh k :=
    ⟨TauCeti.W1p.value w.1, mem_conformingLagrangeSpace_iff.mp w.2⟩
  let diff : Lp Vec2 2 (volume.restrict (Omega : Set Vec2)) :=
    weakGradL hconf hreg k v - TauCeti.W1p.gradient w.1
  have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  have h_diff_norm : ‖diff‖ ^ 2 = 0 := by
    have hint : IntegrableOn (fun x ↦ ‖(diff : Vec2 → Vec2) x‖ ^ 2)
        (Omega : Set Vec2) volume := by
      rw [IntegrableOn]
      simpa using (Lp.memLp diff).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_openTriangle_sum_eq hconf hreg hint]
    refine Finset.sum_eq_zero fun T hT ↦ integral_eq_zero_of_ae ?_
    have h1 := ae_restrict_of_ae_restrict_of_subset (hsub T hT)
      (Lp.coeFn_sub (weakGradL hconf hreg k v) (TauCeti.W1p.gradient w.1))
    have h2 := weakGradL_ae hconf hreg v hT
    have h3 := gradient_ae_eq_of_mem_conformingLagrangeSpace hconf hreg w.2 hT
    have h4 := weakGradElem_eq_gradient_of_mem_conformingLagrangeSpace hconf hreg w hT
    filter_upwards [h1, h2, h3] with x hs hw hg
    change ‖((weakGradL hconf hreg k v - TauCeti.W1p.gradient w.1 :
      Lp Vec2 2 (volume.restrict (Omega : Set Vec2))) : Vec2 → Vec2) x‖ ^ 2 = 0
    rw [hs, Pi.sub_apply, hw, h4, hg, sub_self, norm_zero, sq, mul_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h_diff_norm))

end WeakGradientIdentities

end FiniteElement.SimplicialSobolev

end
