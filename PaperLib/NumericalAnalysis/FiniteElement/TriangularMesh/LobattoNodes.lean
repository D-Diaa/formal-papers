/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Basic
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

/-!
# Edge Gauss–Lobatto–Legendre Interpolation Nodes on Conformal Triangular Meshes

This module develops finite-element Gauss–Lobatto–Legendre (GLL) boundary-node geometry on
planar conformal triangular meshes, built on
`PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Basic` and
`PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `FiniteElement.segmentGLLNode`: the `j`-th order-`k` GLL node along a directed planar segment
  `[u, v]`.
* `FiniteElement.edgeEndpoints`: canonical endpoint representative for an unordered edge in
  `Sym2 (EuclideanSpace ℝ (Fin 2))`.
* `FiniteElement.edgeGLLNode`: the `j`-th order-`k` GLL node along an unordered edge `e`.
* `FiniteElement.triBoundaryGLLSet`: the finite set of all order-`k` boundary GLL nodes on a
  nondegenerate planar triangle `T`.

## Main results

* `FiniteElement.gaussLobattoUnitNodes_rev`, `FiniteElement.segmentGLLNode_rev`,
  `FiniteElement.segmentGLLNode_injective`: reflection symmetry of unit-interval GLL nodes,
  reversal invariance of directed segment GLL nodes, and injectivity on nondegenerate segments.
* `FiniteElement.edgeGLLNode_eq_or_rev`, `FiniteElement.edgeGLLNode_mem_segment`,
  `FiniteElement.edgeGLLNode_mem_openSegment`, `FiniteElement.edgeGLLNode_injective`:
  orientation independence, segment inclusion, and injectivity for unordered edge GLL nodes.
* `FiniteElement.mem_closedSimplex_edgeGLLNode_iff`, `FiniteElement.eq_of_edgeGLLNode_eq`:
  an interior GLL node on an edge `e` of a conformal triangulation lies in `(F t).closedSimplex`
  if and only if `t ∈ edgeIncidentTriangles F e`, and uniquely determines its host edge `e`.
* `FiniteElement.card_triBoundaryGLLSet`: exact boundary nodal count
  `(triBoundaryGLLSet k T).card = 3 * k` for every `1 ≤ k`.

## References

* B. Fornberg, *A Practical Guide to Pseudospectral Methods*, Cambridge University Press, 1996,
  `doi:10.1017/cbo9780511626357`.
* J. S. Hesthaven, *From Electrostatics to Almost Optimal Nodal Sets for Polynomial Interpolation
  in a Simplex*, SIAM J. Numer. Anal. **35** (1998), 655–676, `doi:10.1137/s003614299630587x`.
* M. G. Blyth and C. Pozrikidis, *A Lobatto interpolation grid over the triangle*, IMA J. Appl.
  Math. **71** (2006), 153–169, `doi:10.1093/imamat/hxh077`.
* T. Warburton, *An explicit construction of interpolation nodes on the simplex*, J. Eng. Math.
  **56** (2006), 247–262, `doi:10.1007/s10665-006-9086-6`.
* G. H. Golub and G. Meurant, *Matrices, Moments and Quadrature with Applications*, Princeton
  University Press, 2009, `doi:10.1515/9781400833887`.
* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer, 2020,
  `doi:10.1007/978-3-030-56341-7`.
-/

public section

namespace FiniteElement

open scoped Polynomial

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

section EdgeGLLNodes

/-! ### Reflection Symmetry and Segment GLL Nodes -/

private lemma gaussLobattoUnitNodes_mem_Ioo {k : ℕ} {j : Fin (k + 1)}
    (hj0 : 0 < j.val) (hjk : j.val < k) :
    Quadrature.gaussLobattoUnitNodes k j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hk : 1 ≤ k := by omega
  refine ⟨?_, ?_⟩
  · rw [← Quadrature.gaussLobattoUnitNodes_zero k]
    exact Quadrature.strictMono_gaussLobattoUnitNodes hk (Fin.lt_def.mpr hj0)
  · rw [← Quadrature.gaussLobattoUnitNodes_last hk]
    exact Quadrature.strictMono_gaussLobattoUnitNodes hk (Fin.lt_def.mpr hjk)

private lemma eval_deriv_shiftedLegendreReal_one_sub (m : ℕ) (x : ℝ) :
    (Quadrature.shiftedLegendreReal (m + 1)).derivative.eval (1 - x) =
      (-1 : ℝ) ^ m * (Quadrature.shiftedLegendreReal (m + 1)).derivative.eval x := by
  set P : ℝ[X] := Quadrature.shiftedLegendreReal (m + 1)
  have hcomp_Z := Polynomial.neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq (m + 1)
  have hcomp_R : (-1 : ℝ[X]) ^ (m + 1) * P.comp (1 - Polynomial.X) = P := by
    have hm := congrArg (Polynomial.map (Int.castRingHom ℝ)) hcomp_Z
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X] at hm
    rwa [← Quadrature.shiftedLegendreReal_def] at hm
  have hcast : (-1 : ℝ[X]) ^ (m + 1) = Polynomial.C ((-1 : ℝ) ^ (m + 1)) := by
    rw [← map_one Polynomial.C, ← map_neg, ← map_pow]
  rw [hcast] at hcomp_R
  have hder := congrArg Polynomial.derivative hcomp_R
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_comp, Polynomial.derivative_sub,
    Polynomial.derivative_one, Polynomial.derivative_X, zero_sub] at hder
  have heval := congrArg (Polynomial.eval x) hder
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_neg] at heval
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) = 1 := by
    calc (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) * (-1 : ℝ)
        = ((-1 : ℝ) * (-1 : ℝ)) ^ (m + 1) := by rw [pow_succ (-1 : ℝ) m, mul_pow]; ring
      _ = 1 := by norm_num
  linear_combination (-1 : ℝ) ^ m * heval - P.derivative.eval (1 - x) * hsign

private lemma eval_deriv_shiftedLegendreReal_gaussLobattoUnitNodes {m : ℕ} {r : Fin (m + 2)}
    (hr0 : 0 < r.val) (hrm : r.val < m + 1) :
    (Quadrature.shiftedLegendreReal (m + 1)).derivative.eval
      (Quadrature.gaussLobattoUnitNodes (m + 1) r) = 0 := by
  have hroot := Quadrature.eval_lobattoPoly_gaussLobattoUnitNodes (Nat.succ_pos m) r
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, mul_eq_zero] at hroot
  obtain ⟨hlt0, hlt1⟩ := gaussLobattoUnitNodes_mem_Ioo hr0 hrm
  rcases hroot with (h0 | h1) | hd
  · exact absurd h0 hlt0.ne'
  · exact absurd h1 (sub_pos.mpr hlt1).ne'
  · exact hd

/-- Reflection symmetry of `Quadrature.gaussLobattoUnitNodes`: for `1 ≤ k` and `j : Fin (k + 1)`,
`gaussLobattoUnitNodes k (Fin.rev j) = 1 - gaussLobattoUnitNodes k j`. -/
theorem gaussLobattoUnitNodes_rev {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) :
    Quadrature.gaussLobattoUnitNodes k j.rev = 1 - Quadrature.gaussLobattoUnitNodes k j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hrev_val : j.rev.val = m + 1 - j.val := by simp [Fin.rev]
  -- Step 1: Handle the endpoints `j = 0` and `j = Fin.last (m + 1)` directly.
  by_cases hj0 : j.val = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    have hrev_eq : j.rev = Fin.last (m + 1) := Fin.ext (by simp [Fin.rev, hj0])
    rw [hrev_eq, hj_eq, Quadrature.gaussLobattoUnitNodes_zero,
      Quadrature.gaussLobattoUnitNodes_last (Nat.succ_pos m), sub_zero]
  · by_cases hjm : j.val = m + 1
    · have hj_eq : j = Fin.last (m + 1) := Fin.ext hjm
      have hrev_eq : j.rev = 0 := Fin.ext (by simp [Fin.rev, hjm])
      rw [hrev_eq, hj_eq, Quadrature.gaussLobattoUnitNodes_zero,
        Quadrature.gaussLobattoUnitNodes_last (Nat.succ_pos m), sub_self]
    · -- Step 2: Identify the reflected and original interior node tuples via root uniqueness.
      have hrev0 : j.rev.val ≠ 0 := by omega
      have hrevm : j.rev.val ≠ m + 1 := by omega
      have hex := Quadrature.existsUnique_strictMono_roots_derivative_shiftedLegendreReal
        (Nat.succ_pos m)
      set ζ : Fin m → ℝ := fun i ↦
        1 - Quadrature.gaussLobattoUnitNodes (m + 1) ⟨i.rev.val + 1, by omega⟩
      have hζ_Ioo : ∀ i : Fin m, ζ i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
        obtain ⟨h0, h1⟩ := gaussLobattoUnitNodes_mem_Ioo (k := m + 1)
          (j := ⟨i.rev.val + 1, by omega⟩) (Nat.succ_pos _) (by dsimp [Fin.rev]; omega)
        exact ⟨sub_pos.mpr h1, sub_lt_self 1 h0⟩
      have hζ_mono : StrictMono ζ := fun a b hab ↦ by
        dsimp only [ζ]
        refine sub_lt_sub_left ?_ 1
        exact Quadrature.strictMono_gaussLobattoUnitNodes (Nat.succ_pos m)
          (Fin.lt_def.mpr (by have : a.val < b.val := Fin.lt_def.mp hab; dsimp [Fin.rev]; omega))
      have hζ_root : ∀ i : Fin m,
          (Quadrature.shiftedLegendreReal (m + 1)).derivative.eval (ζ i) = 0 := fun i ↦ by
        dsimp only [ζ]
        rw [eval_deriv_shiftedLegendreReal_one_sub,
          eval_deriv_shiftedLegendreReal_gaussLobattoUnitNodes (r := ⟨i.rev.val + 1, by omega⟩)
            (Nat.succ_pos _) (by dsimp [Fin.rev]; omega), mul_zero]
      have hζ_eq : ζ = hex.choose := hex.choose_spec.2 ζ ⟨hζ_mono, hζ_Ioo, hζ_root⟩
      let η : Fin m → ℝ := fun i ↦ Quadrature.gaussLobattoUnitNodes (m + 1) ⟨i.val + 1, by omega⟩
      have hη_mono : StrictMono η := fun a b hab ↦
        Quadrature.strictMono_gaussLobattoUnitNodes (Nat.succ_pos m)
          (Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hab)))
      have hη_Ioo : ∀ i : Fin m, η i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦
        gaussLobattoUnitNodes_mem_Ioo (Nat.succ_pos _) (by
          change i.val + 1 < m + 1; exact Nat.succ_lt_succ i.isLt)
      have hη_root : ∀ i : Fin m,
          (Quadrature.shiftedLegendreReal (m + 1)).derivative.eval (η i) = 0 := fun i ↦
        eval_deriv_shiftedLegendreReal_gaussLobattoUnitNodes (Nat.succ_pos _) (by
          change i.val + 1 < m + 1; exact Nat.succ_lt_succ i.isLt)
      have hη_eq : η = hex.choose := hex.choose_spec.2 η ⟨hη_mono, hη_Ioo, hη_root⟩
      -- Step 3: Evaluate `ζ = η` at the interior index corresponding to `j.rev`.
      have hj_eq : j.rev = ⟨(j.rev.val - 1) + 1, by omega⟩ := Fin.ext (by
        change j.rev.val = j.rev.val - 1 + 1; omega)
      have hres := congrFun (hζ_eq.trans hη_eq.symm) ⟨j.rev.val - 1, by
        have := j.rev.isLt; omega⟩
      dsimp only [ζ, η] at hres
      rw [← hj_eq] at hres
      have hidx : (⟨(⟨j.rev.val - 1, by have := j.rev.isLt; omega⟩ : Fin m).rev.val + 1,
          by omega⟩ : Fin (m + 2)) = j := by
        ext; simp only [Fin.val_rev]; omega
      rw [hidx] at hres
      exact hres.symm

/-- The `j`-th Gauss–Lobatto–Legendre point on the directed segment `[u, v]` for order `k`. -/
@[expose] noncomputable def segmentGLLNode (u v : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (j : Fin (k + 1)) : EuclideanSpace ℝ (Fin 2) :=
  AffineMap.lineMap u v (Quadrature.gaussLobattoUnitNodes k j)

/-- Definitional unfolding of `segmentGLLNode`. -/
theorem segmentGLLNode_def (u v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (j : Fin (k + 1)) :
    segmentGLLNode u v k j = AffineMap.lineMap u v (Quadrature.gaussLobattoUnitNodes k j) := rfl

/-- The initial (`j = 0`) GLL node on `[u, v]` equals `u`. -/
@[simp, grind =]
theorem segmentGLLNode_zero (u v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    segmentGLLNode u v k 0 = u := by
  rw [segmentGLLNode_def, Quadrature.gaussLobattoUnitNodes_zero, AffineMap.lineMap_apply_zero]

/-- The terminal (`j = Fin.last k`) GLL node on `[u, v]` equals `v` for `1 ≤ k`. -/
@[simp, grind =]
theorem segmentGLLNode_last (u v : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 1 ≤ k) :
    segmentGLLNode u v k (Fin.last k) = v := by
  rw [segmentGLLNode_def, Quadrature.gaussLobattoUnitNodes_last hk, AffineMap.lineMap_apply_one]

/-- Every GLL node on `[u, v]` lies in the closed segment `segment ℝ u v`. -/
theorem segmentGLLNode_mem_segment (u v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (j : Fin (k + 1)) :
    segmentGLLNode u v k j ∈ segment ℝ u v := by
  rw [segment_eq_image_lineMap]
  exact ⟨Quadrature.gaussLobattoUnitNodes k j, Quadrature.gaussLobattoUnitNodes_mem_Icc k j, rfl⟩

/-- Every interior GLL node (`0 < j < k`) on `[u, v]` lies in `openSegment ℝ u v`. -/
theorem segmentGLLNode_mem_openSegment (u v : EuclideanSpace ℝ (Fin 2))
    {k : ℕ} {j : Fin (k + 1)} (hj0 : 0 < j.val) (hjk : j.val < k) :
    segmentGLLNode u v k j ∈ openSegment ℝ u v := by
  rw [openSegment_eq_image_lineMap]
  exact ⟨Quadrature.gaussLobattoUnitNodes k j, gaussLobattoUnitNodes_mem_Ioo hj0 hjk, rfl⟩

/-- Reversing the segment orientation reverses the order of the GLL nodes (`1 ≤ k`). -/
theorem segmentGLLNode_rev (u v : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (k + 1)) : segmentGLLNode v u k j.rev = segmentGLLNode u v k j := by
  rw [segmentGLLNode_def, segmentGLLNode_def, gaussLobattoUnitNodes_rev hk,
    AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, sub_sub_cancel]
  abel

/-- The GLL node map `j ↦ segmentGLLNode u v k j` is injective whenever `u ≠ v`. -/
theorem segmentGLLNode_injective {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) (k : ℕ) :
    Function.Injective (segmentGLLNode u v k) := fun i j hij ↦ by
  rw [segmentGLLNode_def, segmentGLLNode_def] at hij
  exact Quadrature.injective_gaussLobattoUnitNodes k (AffineMap.lineMap_injective ℝ huv hij)

/-! ### Unordered Edge GLL Nodes and Conformal Uniqueness -/

/-- Canonical unordered-pair endpoint selector on `Sym2 (EuclideanSpace ℝ (Fin 2))` using
`Classical.choose` on `Quot.exists_rep`. -/
@[expose] noncomputable def edgeEndpoints (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  Classical.choose (Quot.exists_rep e)

/-- The pair selected by `edgeEndpoints e` represents the unordered edge `e`. -/
theorem edgeEndpoints_spec (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    s((edgeEndpoints e).1, (edgeEndpoints e).2) = e :=
  Classical.choose_spec (Quot.exists_rep e)

/-- The `j`-th Gauss–Lobatto–Legendre interpolation point along an unordered edge `e`. -/
@[expose] noncomputable def edgeGLLNode (e : Sym2 (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (j : Fin (k + 1)) : EuclideanSpace ℝ (Fin 2) :=
  segmentGLLNode (edgeEndpoints e).1 (edgeEndpoints e).2 k j

/-- Definitional unfolding of `edgeGLLNode`. -/
theorem edgeGLLNode_def (e : Sym2 (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (j : Fin (k + 1)) :
    edgeGLLNode e k j = segmentGLLNode (edgeEndpoints e).1 (edgeEndpoints e).2 k j := rfl

/-- On an unordered edge `s(u, v)`, `edgeGLLNode s(u, v) k j` agrees with `segmentGLLNode u v k`
at either `j` or `j.rev` (`1 ≤ k`). -/
theorem edgeGLLNode_eq_or_rev {u v : EuclideanSpace ℝ (Fin 2)} {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (k + 1)) :
    edgeGLLNode s(u, v) k j = segmentGLLNode u v k j ∨
      edgeGLLNode s(u, v) k j = segmentGLLNode u v k j.rev := by
  have hrep := edgeEndpoints_spec s(u, v)
  rw [Sym2.eq_iff] at hrep
  rcases hrep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [edgeGLLNode_def, h1, h2]
  · right
    rw [edgeGLLNode_def, h1, h2]
    have hrev := segmentGLLNode_rev u v hk j.rev
    rw [Fin.rev_rev] at hrev
    exact hrev

/-- Every GLL node on an unordered edge `s(u, v)` lies in `segment ℝ u v`. -/
theorem edgeGLLNode_mem_segment {u v : EuclideanSpace ℝ (Fin 2)} (k : ℕ) (j : Fin (k + 1)) :
    edgeGLLNode s(u, v) k j ∈ segment ℝ u v := by
  have hrep := edgeEndpoints_spec s(u, v)
  rw [Sym2.eq_iff] at hrep
  rcases hrep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [edgeGLLNode_def, h1, h2]; exact segmentGLLNode_mem_segment u v k j
  · rw [edgeGLLNode_def, h1, h2, segment_symm]; exact segmentGLLNode_mem_segment v u k j

/-- Every interior GLL node (`0 < j < k`) on `s(u, v)` lies in `openSegment ℝ u v`. -/
theorem edgeGLLNode_mem_openSegment (u v : EuclideanSpace ℝ (Fin 2))
    {k : ℕ} {j : Fin (k + 1)} (hj0 : 0 < j.val) (hjk : j.val < k) :
    edgeGLLNode s(u, v) k j ∈ openSegment ℝ u v := by
  have hrep := edgeEndpoints_spec s(u, v)
  rw [Sym2.eq_iff] at hrep
  rcases hrep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [edgeGLLNode_def, h1, h2]; exact segmentGLLNode_mem_openSegment u v hj0 hjk
  · rw [edgeGLLNode_def, h1, h2, openSegment_symm]
    exact segmentGLLNode_mem_openSegment v u hj0 hjk

/-- The unordered edge GLL node map `j ↦ edgeGLLNode s(u, v) k j` is injective when `u ≠ v`. -/
theorem edgeGLLNode_injective {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) (k : ℕ) :
    Function.Injective (edgeGLLNode s(u, v) k) := by
  have hrep := edgeEndpoints_spec s(u, v)
  rw [Sym2.eq_iff] at hrep
  have hne : (edgeEndpoints s(u, v)).1 ≠ (edgeEndpoints s(u, v)).2 := by
    rcases hrep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact huv
    · rw [h1, h2]; exact huv.symm
  exact segmentGLLNode_injective hne k

private lemma mem_closedSimplex_segment_mem_edge_of_openSegment
    (T : Affine.Triangle ℝ Vec2) {u v x : Vec2}
    (huv : s(u, v) ∈ SimplexSpline.triEdgeSet T) (hx : x ∈ openSegment ℝ u v) :
    x ∈ T.closedSimplex ∧ x ∉ SimplexSpline.triVertexSet T := by
  have hseg := SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ huv
  refine ⟨hseg.2.2.2 (openSegment_subset_segment ℝ u v hx), fun hv ↦ ?_⟩
  obtain ⟨i, hi⟩ := (mem_triEdgeSet_iff_exists_opposite T).mp huv
  have hx_edge : x ∈ openSegment ℝ (T.points (i + 1)) (T.points (i + 2)) := by
    rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx
    · rwa [openSegment_symm]
  obtain ⟨m, hm⟩ := (SimplexSpline.mem_triVertexSet_iff_exists T).mp hv
  rw [openSegment_eq_image_lineMap] at hx_edge
  obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := hx_edge
  have hxm : barycentricCoord T m x = 1 := by
    rw [← hm, barycentricCoord_apply_vertex, ite_eq_left rfl]
  have hline : barycentricCoord T m x =
      (1 - s) * barycentricCoord T m (T.points (i + 1)) +
        s * barycentricCoord T m (T.points (i + 2)) := by
    rw [← hxs, (barycentricCoord T m).apply_lineMap, AffineMap.lineMap_apply_module,
      smul_eq_mul, smul_eq_mul]
  rw [hxm, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex] at hline
  by_cases hm1 : m = i + 1
  · subst hm1
    have hne : (i + 1 : Fin 3) ≠ i + 2 := by fin_cases i <;> decide
    rw [ite_eq_left rfl, ite_eq_right hne] at hline; linarith
  · by_cases hm2 : m = i + 2
    · subst hm2
      rw [ite_eq_right hm1, ite_eq_left rfl] at hline; linarith
    · rw [ite_eq_right hm1, ite_eq_right hm2] at hline; linarith

private lemma eq_point_of_two_bary_zero (T : Affine.Triangle ℝ Vec2) {x : Vec2}
    (hx : x ∈ T.closedSimplex) {i₁ i₂ m : Fin 3} (hij : i₁ ≠ i₂) (hm1 : m ≠ i₁) (hm2 : m ≠ i₂)
    (hb₁ : barycentricCoord T i₁ x = 0) (hb₂ : barycentricCoord T i₂ x = 0) :
    x = T.points m := by
  have hsum := sum_barycentricCoord T x
  have h3 : (Finset.univ : Finset (Fin 3)) = {i₁, i₂, m} := by
    ext r
    revert hij hm1 hm2
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases m <;> fin_cases r <;> decide
  rw [h3, Finset.sum_insert (by simp [hij, hm1.symm]),
    Finset.sum_insert (by simp [hm2.symm]), Finset.sum_singleton, hb₁, hb₂, zero_add,
    zero_add] at hsum
  have hb_nonneg := (mem_closedSimplex_planarTriangle_iff_barycentricCoord_nonneg T).mp hx
  have hothers : ∀ r : Fin 3, r ≠ m → barycentricCoord T r x = 0 := fun r hr ↦ by
    have hle : ∑ q ∈ (Finset.univ : Finset (Fin 3)).erase m, barycentricCoord T q x = 0 := by
      have hs := sum_barycentricCoord T x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hsum] at hs
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hb_nonneg q).mp hle r
      (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
  have hself := (simplexAffineBasis T).affineCombination_coord_eq_self x
  simp_rw [← barycentricCoord_def, simplexAffineBasis_def] at hself
  rw [← hself, Finset.affineCombination_eq_linear_combination _ _ _ (sum_barycentricCoord T x),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ m), hsum, one_smul,
    Finset.sum_eq_zero (fun r hr ↦ by rw [hothers r (Finset.mem_erase.mp hr).1, zero_smul]),
    add_zero]

private lemma barycentricCoord_eq_zero_on_opposite_edge (T : Affine.Triangle ℝ Vec2)
    {i : Fin 3} {u v x : Vec2} (hi : s(T.points (i + 1), T.points (i + 2)) = s(u, v))
    (hx : x ∈ segment ℝ u v) : barycentricCoord T i x = 0 := by
  have hne1 : i ≠ i + 1 := by fin_cases i <;> decide
  have hne2 : i ≠ i + 2 := by fin_cases i <;> decide
  have hx_seg : x ∈ segment ℝ (T.points (i + 1)) (T.points (i + 2)) := by
    rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx
    · rwa [segment_symm]
  exact affineMap_eq_on_segment (g := 0)
    (by rw [barycentricCoord_apply_vertex, ite_eq_right hne1]; rfl)
    (by rw [barycentricCoord_apply_vertex, ite_eq_right hne2]; rfl) hx_seg

private lemma mem_triVertexSet_of_mem_two_opposite_edges (T : Affine.Triangle ℝ Vec2) {x : Vec2}
    (hx : x ∈ T.closedSimplex) {i₁ i₂ : Fin 3} (hij : i₁ ≠ i₂)
    {u₁ v₁ u₂ v₂ : Vec2}
    (hi₁ : s(T.points (i₁ + 1), T.points (i₁ + 2)) = s(u₁, v₁))
    (hi₂ : s(T.points (i₂ + 1), T.points (i₂ + 2)) = s(u₂, v₂))
    (hx₁ : x ∈ segment ℝ u₁ v₁) (hx₂ : x ∈ segment ℝ u₂ v₂) :
    x ∈ SimplexSpline.triVertexSet T := by
  have hex : ∃ m : Fin 3, m ≠ i₁ ∧ m ≠ i₂ := by
    revert hij; fin_cases i₁ <;> fin_cases i₂ <;> decide
  obtain ⟨m, hm1, hm2⟩ := hex
  have hpt := eq_point_of_two_bary_zero T hx hij hm1 hm2
    (barycentricCoord_eq_zero_on_opposite_edge T hi₁ hx₁)
    (barycentricCoord_eq_zero_on_opposite_edge T hi₂ hx₂)
  exact hpt ▸ SimplexSpline.point_mem_triVertexSet T m

/-- **Conformal edge containment of an interior GLL node**: if `e` is an edge of `F` and
`0 < j < k`, then `edgeGLLNode e k j ∈ (F t).closedSimplex` iff `t ∈ edgeIncidentTriangles F e`. -/
theorem mem_closedSimplex_edgeGLLNode_iff {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ SimplexSpline.triEdges F)
    {k : ℕ} {j : Fin (k + 1)} (hj0 : 0 < j.val) (hjk : j.val < k) (t : ι) :
    edgeGLLNode e k j ∈ (F t).closedSimplex ↔ t ∈ edgeIncidentTriangles F e := by
  induction e using Sym2.ind with
  | _ u v =>
    constructor
    · intro hx
      rw [mem_edgeIncidentTriangles_iff]
      obtain ⟨t₀, ht₀⟩ := (SimplexSpline.mem_triEdges_iff F).mp he
      by_cases hteq : t = t₀
      · exact hteq ▸ ht₀
      · have hopen := edgeGLLNode_mem_openSegment u v hj0 hjk
        have ht₀_info := mem_closedSimplex_segment_mem_edge_of_openSegment (F t₀) ht₀ hopen
        have hinter : edgeGLLNode s(u, v) k j ∈ (F t₀).closedSimplex ∩ (F t).closedSimplex :=
          ⟨ht₀_info.1, hx⟩
        rcases hF t₀ t (Ne.symm hteq) with hemp | ⟨w, hw₀, -, hw⟩ | ⟨a, b, hab₀, hab, hseg⟩
        · rw [hemp] at hinter; exact False.elim hinter
        · exact False.elim (ht₀_info.2 ((Set.mem_singleton_iff.mp (hw ▸ hinter)).symm ▸ hw₀))
        · obtain ⟨i₀, hi₀⟩ := (mem_triEdgeSet_iff_exists_opposite (F t₀)).mp ht₀
          obtain ⟨j₀, hj₀⟩ := (mem_triEdgeSet_iff_exists_opposite (F t₀)).mp hab₀
          have hab_eq : s(u, v) = s(a, b) := by
            by_contra hne_e
            have hij : i₀ ≠ j₀ := fun hij ↦ hne_e (hi₀.symm.trans (hij ▸ hj₀))
            exact ht₀_info.2 (mem_triVertexSet_of_mem_two_opposite_edges (F t₀) ht₀_info.1 hij
              hi₀ hj₀ (openSegment_subset_segment ℝ u v hopen) (hseg ▸ hinter))
          exact hab_eq ▸ hab
    · intro ht
      exact (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _
        ((mem_edgeIncidentTriangles_iff F).mp ht)).2.2.2 (edgeGLLNode_mem_segment k j)

/-- **Uniqueness of interior edge GLL nodes**: in a conformal triangulation `F`, if an interior
GLL node (`0 < j₁ < k`) on edge `e₁ ∈ triEdges F` coincides with ANY GLL node on edge
`e₂ ∈ triEdges F`, then `e₁ = e₂`. -/
theorem eq_of_edgeGLLNode_eq {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))} (he₁ : e₁ ∈ SimplexSpline.triEdges F)
    (he₂ : e₂ ∈ SimplexSpline.triEdges F) {k : ℕ}
    {j₁ j₂ : Fin (k + 1)} (hj₁0 : 0 < j₁.val) (hj₁k : j₁.val < k)
    (heq : edgeGLLNode e₁ k j₁ = edgeGLLNode e₂ k j₂) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      by_contra hne
      obtain ⟨t₂, ht₂⟩ := (SimplexSpline.mem_triEdges_iff F).mp he₂
      have hopen₁ := edgeGLLNode_mem_openSegment u₁ v₁ hj₁0 hj₁k
      have hmem₂ : edgeGLLNode s(u₁, v₁) k j₁ ∈ (F t₂).closedSimplex := by
        rw [heq]; exact (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ ht₂).2.2.2
          (edgeGLLNode_mem_segment k j₂)
      have ht₂_edge := (mem_edgeIncidentTriangles_iff F).mp
        ((mem_closedSimplex_edgeGLLNode_iff hF he₁ hj₁0 hj₁k t₂).mp hmem₂)
      obtain ⟨i₁, hi₁⟩ := (mem_triEdgeSet_iff_exists_opposite (F t₂)).mp ht₂_edge
      obtain ⟨i₂, hi₂⟩ := (mem_triEdgeSet_iff_exists_opposite (F t₂)).mp ht₂
      have hij : i₁ ≠ i₂ := fun hij ↦ hne (hi₁.symm.trans (hij ▸ hi₂))
      exact (mem_closedSimplex_segment_mem_edge_of_openSegment (F t₂) ht₂_edge hopen₁).2
        (mem_triVertexSet_of_mem_two_opposite_edges (F t₂) hmem₂ hij hi₁ hi₂
          (edgeGLLNode_mem_segment k j₁) (heq ▸ edgeGLLNode_mem_segment k j₂))

/-! ### Triangle Boundary GLL Nodal Set -/

/-- The finite set of all `3 * k` Gauss–Lobatto–Legendre boundary interpolation nodes on a planar
triangle `T` (`1 ≤ k`), obtained as the union of all `k + 1` GLL nodes across the `3` edges of
`T`. -/
@[expose] noncomputable def triBoundaryGLLSet (k : ℕ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  @Finset.biUnion (Fin 3) (EuclideanSpace ℝ (Fin 2))
    (Classical.decEq (EuclideanSpace ℝ (Fin 2))) Finset.univ fun i ↦
      @Finset.image (Fin (k + 1)) (EuclideanSpace ℝ (Fin 2))
        (Classical.decEq (EuclideanSpace ℝ (Fin 2)))
        (segmentGLLNode (T.points (i + 1)) (T.points (i + 2)) k) Finset.univ

/-- Definitional unfolding of `triBoundaryGLLSet`. -/
theorem triBoundaryGLLSet_def (k : ℕ) (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triBoundaryGLLSet k T =
      @Finset.biUnion (Fin 3) (EuclideanSpace ℝ (Fin 2))
        (Classical.decEq (EuclideanSpace ℝ (Fin 2))) Finset.univ fun i ↦
          @Finset.image (Fin (k + 1)) (EuclideanSpace ℝ (Fin 2))
            (Classical.decEq (EuclideanSpace ℝ (Fin 2)))
            (segmentGLLNode (T.points (i + 1)) (T.points (i + 2)) k) Finset.univ := rfl

/-- Membership characterization for `triBoundaryGLLSet k T`. -/
@[simp, grind =]
theorem mem_triBoundaryGLLSet_iff {k : ℕ} {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ triBoundaryGLLSet k T ↔
      ∃ (i : Fin 3) (j : Fin (k + 1)),
        segmentGLLNode (T.points (i + 1)) (T.points (i + 2)) k j = x := by
  rw [triBoundaryGLLSet_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]

/-- Exact boundary GLL nodal count on a triangle: `(triBoundaryGLLSet k T).card = 3 * k` for
every `1 ≤ k`. -/
theorem card_triBoundaryGLLSet {k : ℕ} (hk : 1 ≤ k)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (triBoundaryGLLSet k T).card = 3 * k := by
  classical
  -- Step 1: Partition the index set into endpoints and the `k - 1` interior indices.
  let intIdx : Finset (Fin (k + 1)) := (Finset.univ.erase 0).erase (Fin.last k)
  have h0_ne_last : (0 : Fin (k + 1)) ≠ Fin.last k := fun h ↦ by
    have hv := congrArg Fin.val h; simp [Fin.last] at hv; omega
  have hintIdx_card : intIdx.card = k - 1 := by
    have hmem : Fin.last k ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0 :=
      Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hintIdx_bounds : ∀ j ∈ intIdx, 0 < j.val ∧ j.val < k := fun j hj ↦ by
    have hne_last : j ≠ Fin.last k := (Finset.mem_erase.mp hj).1
    have hne_zero : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj_ne0 : j.val ≠ 0 := fun h ↦ hne_zero (Fin.ext h)
    have hj_nel : j.val ≠ k := fun h ↦ hne_last (Fin.ext h)
    exact ⟨Nat.pos_of_ne_zero hj_ne0, by have := j.isLt; omega⟩
  -- Step 2: Decompose `triBoundaryGLLSet k T` into vertices and interior edge nodes.
  set E_set : Fin 3 → Finset Vec2 := fun i ↦
    intIdx.image (segmentGLLNode (T.points (i + 1)) (T.points (i + 2)) k)
  have hsplit : triBoundaryGLLSet k T =
      SimplexSpline.triVertexSet T ∪ (Finset.univ : Finset (Fin 3)).biUnion E_set := by
    ext x
    simp only [mem_triBoundaryGLLSet_iff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_image, true_and, E_set]
    constructor
    · rintro ⟨i, j, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0; left; rw [segmentGLLNode_zero]; exact SimplexSpline.point_mem_triVertexSet T _
      · by_cases hjl : j = Fin.last k
        · subst hjl; left; rw [segmentGLLNode_last _ _ hk]
          exact SimplexSpline.point_mem_triVertexSet T _
        · right; exact ⟨i, j, Finset.mem_erase.mpr ⟨hjl, Finset.mem_erase.mpr ⟨hj0,
            Finset.mem_univ j⟩⟩, rfl⟩
    · rintro (hxV | ⟨i, j, _, rfl⟩)
      · obtain ⟨m, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists T).mp hxV
        refine ⟨m + 2, 0, ?_⟩
        rw [segmentGLLNode_zero]
        congr 1; fin_cases m <;> decide
      · exact ⟨i, j, rfl⟩
  -- Step 3: Verify vertex-interior disjointness and pairwise edge-interior disjointness.
  have hE_disj_V : Disjoint (SimplexSpline.triVertexSet T)
      ((Finset.univ : Finset (Fin 3)).biUnion E_set) := by
    rw [Finset.disjoint_left]
    intro x hxV hxE
    obtain ⟨i, -, hxEi⟩ := Finset.mem_biUnion.mp hxE
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxEi
    obtain ⟨hj0, hjk⟩ := hintIdx_bounds j hj
    exact (mem_closedSimplex_segment_mem_edge_of_openSegment T
      ((mem_triEdgeSet_iff_exists_opposite T).mpr ⟨i, rfl⟩)
      (segmentGLLNode_mem_openSegment (T.points (i + 1)) (T.points (i + 2)) hj0 hjk)).2 hxV
  have hE_pair : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint E_set := by
    intro i _ j _ hij
    change Disjoint (E_set i) (E_set j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨m₂, hm₂, hx₂⟩ := Finset.mem_image.mp hxj
    obtain ⟨hm₁0, hm₁k⟩ := hintIdx_bounds m₁ hm₁
    obtain ⟨hm₂0, hm₂k⟩ := hintIdx_bounds m₂ hm₂
    have hopen₁ := segmentGLLNode_mem_openSegment (T.points (i + 1)) (T.points (i + 2)) hm₁0 hm₁k
    have hopen₂ := segmentGLLNode_mem_openSegment (T.points (j + 1)) (T.points (j + 2)) hm₂0 hm₂k
    have hseg₁ := openSegment_subset_segment ℝ _ _ hopen₁
    have hseg₂ : segmentGLLNode (T.points (i + 1)) (T.points (i + 2)) k m₁ ∈
        segment ℝ (T.points (j + 1)) (T.points (j + 2)) :=
      hx₂ ▸ openSegment_subset_segment ℝ _ _ hopen₂
    have hclosed := (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _
      ((mem_triEdgeSet_iff_exists_opposite T).mpr ⟨i, rfl⟩)).2.2.2 hseg₁
    exact (mem_closedSimplex_segment_mem_edge_of_openSegment T
      ((mem_triEdgeSet_iff_exists_opposite T).mpr ⟨i, rfl⟩) hopen₁).2
      (mem_triVertexSet_of_mem_two_opposite_edges T hclosed hij rfl rfl hseg₁ hseg₂)
  -- Step 4: Sum the cardinalities `3 + 3 * (k - 1) = 3 * k`.
  have hE_card : ∀ i : Fin 3, (E_set i).card = k - 1 := fun i ↦ by
    dsimp only [E_set]
    have hne : T.points (i + 1) ≠ T.points (i + 2) :=
      T.independent.injective.ne (by fin_cases i <;> decide)
    rw [Finset.card_image_of_injective _ (segmentGLLNode_injective hne k), hintIdx_card]
  rw [hsplit, Finset.card_union_of_disjoint hE_disj_V, SimplexSpline.card_triVertexSet_eq_three,
    Finset.card_biUnion (fun i hi j hj hij ↦ hE_pair hi hj hij)]
  simp_rw [hE_card]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

end EdgeGLLNodes

end FiniteElement
