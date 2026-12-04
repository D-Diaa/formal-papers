module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.DiscreteHeightGluing
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalEntropy
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalLower
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalMaximizer
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalUniqueness
public import PaperLib.Combinatorics.Tiling.Lozenge.KasteleynCorrelation
public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension
public import Mathlib.Order.Filter.CountablyGenerated
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Boundary Convergence and Interior Connectedness Dichotomy for Lozenge Variational LLN

This module establishes the boundary-convergence and topological interior-filling foundations for
the unconditional Cohn--Kenyon--Propp Variational Law of Large Numbers strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lattice-ray near-boundary height control (`exists_near_boundary_height_bound`)**: bounds
   `|H v - h_disc b|` for any vertex `v ∈ D.vertices` by the triangular-lattice distance to any
   boundary vertex `b₀`, valid on arbitrary (even non-convex or slit) domains.
2. **Uniform boundary convergence (`eventually_uniform_boundary_of_isCountablyGenerated`)**:
   upgrades pointwise boundary convergence along any countably generated filter `l ≤ atTop` (with
   eventually nonempty discrete boundary) to uniform convergence on `(D n).boundaryVertices`.
3. **Topological interior-filling dichotomy (`exists_interior_connected_dichotomy`)**: on any
   nonempty bounded open preconnected region `R`, constructs a thickened path-connected open set
   `U ⊆ closure U ⊆ R` containing a compact `K ⊆ R` such that for large `n`, `D.vertices` either
   fills all of `U_n` with interior vertices or is completely disjoint from `U_n`.
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Combinatorics.Grid Filter MeasureTheory Real Set SimpleGraph Topology

/-! ### 1. Lattice Geometry, Nonempty Boundaries, and Near-Boundary Height Control -/

private lemma nonempty_compl_of_isBounded {R : Set (ℝ × ℝ)} (hbdd : Bornology.IsBounded R) :
    Rᶜ.Nonempty := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨(max C 0 + 1, 0), fun hmem ↦ ?_⟩
  have h := hC hmem
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at h
  simp only [Real.norm_eq_abs, abs_zero] at h
  have hge : max C 0 + 1 ≤ max |max C 0 + 1| 0 := (le_abs_self _).trans (le_max_left _ _)
  linarith [le_max_left C 0]

private lemma nonempty_frontier_of_isOpen_isBounded {R : Set (ℝ × ℝ)}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty) :
    (frontier R).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hclopen : IsClopen R :=
    ⟨by rw [← frontier_subset_iff_isClosed, hempty]; exact empty_subset R, hopen⟩
  have huniv : R = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hne_R.ne_empty
  obtain ⟨x, hx⟩ := nonempty_compl_of_isBounded hbdd
  exact hx (huniv.symm ▸ mem_univ x)

private lemma boundaryVertices_nonempty_of_vertices_nonempty {D : LozengeDomain}
    (hne : D.vertices.Nonempty) : D.boundaryVertices.Nonempty := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image D.vertices Prod.fst hne
  refine ⟨v, LozengeDomain.mem_boundaryVertices.mpr ⟨hv, fun hint ↦ ?_⟩⟩
  have hv1 : (v.1 + 1, v.2) ∈ D.vertices :=
    D.subset_vertices_of_mem_white hint.1
      (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl)))
  have hle := hmax (v.1 + 1, v.2) hv1
  dsimp only at hle
  omega

private lemma exists_triangle_of_isInteriorVertex_adj {D : LozengeDomain} {u w : ℤ × ℤ}
    (hint : D.IsInteriorVertex u) (hadj : triangularLatticeGraph.Adj u w) :
    ((∃ t ∈ D.whiteTriangles, u ∈ whiteTriangleVertices t ∧ w ∈ whiteTriangleVertices t) ∨
      (∃ t ∈ D.blueTriangles, u ∈ blueTriangleVertices t ∧ w ∈ blueTriangleVertices t)) ∧
      w ∈ D.vertices := by
  rw [← mem_triangularNeighbors, triangularNeighbors_def] at hadj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hadj
  rcases hint with ⟨hw0, hw1, hw2, hb0, hb1, hb2⟩
  rcases hadj with rfl | rfl | rfl | rfl | rfl | rfl
  · have hu' : u ∈ whiteTriangleVertices u := mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl))
    have hw' : (u.1 + 1, u.2) ∈ whiteTriangleVertices u :=
      mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl))
    exact ⟨Or.inl ⟨u, hw0, hu', hw'⟩, D.subset_vertices_of_mem_white hw0 hw'⟩
  · have hu' : u ∈ whiteTriangleVertices (u.1 - 1, u.2) := by
      rw [mem_whiteTriangleVertices]; exact Or.inr (Or.inr (Prod.ext (by simp) rfl))
    have hw' : (u.1 - 1, u.2) ∈ whiteTriangleVertices (u.1 - 1, u.2) :=
      mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl))
    exact ⟨Or.inl ⟨(u.1 - 1, u.2), hw2, hu', hw'⟩, D.subset_vertices_of_mem_white hw2 hw'⟩
  · have hu' : u ∈ whiteTriangleVertices (u.1, u.2 + 1) := by
      rw [mem_whiteTriangleVertices]; exact Or.inl (Prod.ext rfl (by simp))
    have hw' : (u.1, u.2 + 1) ∈ whiteTriangleVertices (u.1, u.2 + 1) :=
      mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl))
    exact ⟨Or.inl ⟨(u.1, u.2 + 1), hw1, hu', hw'⟩, D.subset_vertices_of_mem_white hw1 hw'⟩
  · have hu' : u ∈ whiteTriangleVertices u := mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl))
    have hw' : (u.1, u.2 - 1) ∈ whiteTriangleVertices u :=
      mem_whiteTriangleVertices.mpr (Or.inl rfl)
    exact ⟨Or.inl ⟨u, hw0, hu', hw'⟩, D.subset_vertices_of_mem_white hw0 hw'⟩
  · have hu' : u ∈ blueTriangleVertices u := mem_blueTriangleVertices.mpr (Or.inl rfl)
    have hw' : (u.1 + 1, u.2 + 1) ∈ blueTriangleVertices u :=
      mem_blueTriangleVertices.mpr (Or.inr (Or.inr rfl))
    exact ⟨Or.inr ⟨u, hb0, hu', hw'⟩, D.subset_vertices_of_mem_blue hb0 hw'⟩
  · have hu' : u ∈ blueTriangleVertices (u.1 - 1, u.2 - 1) := by
      rw [mem_blueTriangleVertices]
      exact Or.inr (Or.inr (Prod.ext (by simp) (by simp)))
    have hw' : (u.1 - 1, u.2 - 1) ∈ blueTriangleVertices (u.1 - 1, u.2 - 1) :=
      mem_blueTriangleVertices.mpr (Or.inl rfl)
    exact ⟨Or.inr ⟨(u.1 - 1, u.2 - 1), hb2, hu', hw'⟩, D.subset_vertices_of_mem_blue hb2 hw'⟩

private lemma abs_sub_le_one_of_isDomainHeight_isInteriorVertex {D : LozengeDomain}
    {H : (ℤ × ℤ) → ℤ} (hH : IsDomainHeight D H) {u w : ℤ × ℤ}
    (hint : D.IsInteriorVertex u) (hadj : triangularLatticeGraph.Adj u w) :
    |H u - H w| ≤ 1 ∧ w ∈ D.vertices := by
  have ⟨htri, hw_mem⟩ := exists_triangle_of_isInteriorVertex_adj hint hadj
  have hreal : |(H u : ℝ) - (H w : ℝ)| ≤ 1 := by
    have hnorm : triangularRealNorm (toShiftedReal u - toShiftedReal w) = 1 :=
      (triangularLatticeGraph_adj_iff_toShiftedReal u w).mp hadj
    rw [isDomainHeight_iff] at hH
    rcases htri with ⟨t, ht, hu', hw'⟩ | ⟨t, ht, hu', hw'⟩
    · rw [← hnorm]
      exact (hH.1 t ht).abs_sub_le_triangularRealNorm_of_adj
        (Finset.mem_coe.mpr hu') (Finset.mem_coe.mpr hw') hadj
    · rw [← hnorm]
      exact (hH.2 t ht).abs_sub_le_triangularRealNorm_of_adj
        (Finset.mem_coe.mpr hu') (Finset.mem_coe.mpr hw') hadj
  exact ⟨by exact_mod_cast hreal, hw_mem⟩

private lemma isDiscreteHeightOn_of_interior_subset {D : LozengeDomain} {H : (ℤ × ℤ) → ℤ}
    {S : Set (ℤ × ℤ)} (hH : IsDomainHeight D H) (hS : ∀ u ∈ S, D.IsInteriorVertex u) :
    IsDiscreteHeightOn S H := by
  rw [isDomainHeight_iff] at hH
  rw [isDiscreteHeightOn_iff]
  intro v hv
  have hint := hS v hv
  have hstep : ∀ d : ℤ × ℤ, triangularNorm d = 1 →
      discreteAsymGauge d = 1 → discreteAsymGauge (-d) = 0 →
      v + d ∈ S → H (v + d) - H v = 0 ∨ H (v + d) - H v = 1 := fun d hn hd1 hd0 _ ↦ by
    have hadj : triangularLatticeGraph.Adj v (v + d) := by
      rw [triangularLatticeGraph_adj, triangularDist_def, sub_add_cancel_left, triangularNorm_neg]
      exact hn
    have htri := (exists_triangle_of_isInteriorVertex_adj hint hadj).1
    have h1r : (H (v + d) : ℝ) - (H v : ℝ) ≤
        ((discreteAsymGauge ((v + d) - v) : ℤ) : ℝ) := by
      rw [discreteAsymGauge_cast_eq_asymmetricSlopeGauge]
      rcases htri with ⟨t, ht, hv', hvd'⟩ | ⟨t, ht, hv', hvd'⟩
      · exact (hH.1 t ht).sub_le_asymmetricSlopeGauge_of_adj
          (Finset.mem_coe.mpr hvd') (Finset.mem_coe.mpr hv') hadj.symm
      · exact (hH.2 t ht).sub_le_asymmetricSlopeGauge_of_adj
          (Finset.mem_coe.mpr hvd') (Finset.mem_coe.mpr hv') hadj.symm
    have h2r : (H v : ℝ) - (H (v + d) : ℝ) ≤
        ((discreteAsymGauge (v - (v + d)) : ℤ) : ℝ) := by
      rw [discreteAsymGauge_cast_eq_asymmetricSlopeGauge]
      rcases htri with ⟨t, ht, hv', hvd'⟩ | ⟨t, ht, hv', hvd'⟩
      · exact (hH.1 t ht).sub_le_asymmetricSlopeGauge_of_adj
          (Finset.mem_coe.mpr hv') (Finset.mem_coe.mpr hvd') hadj
      · exact (hH.2 t ht).sub_le_asymmetricSlopeGauge_of_adj
          (Finset.mem_coe.mpr hv') (Finset.mem_coe.mpr hvd') hadj
    rw [add_sub_cancel_left, hd1] at h1r
    rw [sub_add_cancel_left, hd0] at h2r
    have h1 : H (v + d) - H v ≤ 1 := by exact_mod_cast h1r
    have h2 : H v - H (v + d) ≤ 0 := by exact_mod_cast h2r
    omega
  exact ⟨hstep (1, 0) (by decide) discreteAsymGauge_one_zero discreteAsymGauge_neg_one_zero,
    hstep (0, -1) (by decide) discreteAsymGauge_zero_neg_one discreteAsymGauge_zero_one,
    hstep (1, 1) (by decide) discreteAsymGauge_one_one discreteAsymGauge_neg_one_neg_one⟩

private lemma exists_boundary_bound_of_walk {D : LozengeDomain} {H : (ℤ × ℤ) → ℤ}
    (hH : IsDomainHeight D H) {u b₀ : ℤ × ℤ} (p : triangularLatticeGraph.Walk u b₀)
    (hu : u ∈ D.vertices) (hb₀ : b₀ ∈ D.boundaryVertices) :
    ∃ b ∈ D.boundaryVertices,
      |H u - H b| ≤ (p.length : ℤ) ∧ triangularDist u b ≤ p.length := by
  induction p with
  | nil =>
    exact ⟨_, hb₀, by simp, by simp⟩
  | @cons x y z hadj q ih =>
    by_cases hx : x ∈ D.boundaryVertices
    · exact ⟨x, hx, by simp only [sub_self, abs_zero]; positivity, by simp⟩
    · have hint : D.IsInteriorVertex x := by
        by_contra hnot
        exact hx (LozengeDomain.mem_boundaryVertices.mpr ⟨hu, hnot⟩)
      have ⟨hstep, hy⟩ := abs_sub_le_one_of_isDomainHeight_isInteriorVertex hH hint hadj
      obtain ⟨b, hb, hHb, hdist⟩ := ih hy hb₀
      refine ⟨b, hb, ?_, ?_⟩
      · have htri : |H x - H b| ≤ |H x - H y| + |H y - H b| := by
          simpa [sub_add_sub_cancel] using abs_add_le (H x - H y) (H y - H b)
        simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · have hxy : triangularDist x y = 1 := triangularLatticeGraph_adj.mp hadj
        have htri := triangularDist_triangle x y b
        simp only [Walk.length_cons]
        omega

/-- **Lattice-ray near-boundary height control**: on any `LozengeDomain` `D` (without convexity or
boundary-regularity assumptions), any domain height `H` matching `h_disc` on `D.boundaryVertices`,
any vertex `v ∈ D.vertices`, and any boundary vertex `b₀ ∈ D.boundaryVertices`, there exists a
boundary vertex `b ∈ D.boundaryVertices` with `|H v - h_disc b| ≤ triangularDist v b₀` and
`triangularDist v b ≤ triangularDist v b₀`. -/
theorem exists_near_boundary_height_bound
    {D : LozengeDomain} {H h_disc : (ℤ × ℤ) → ℤ}
    (hH : IsDomainHeight D H)
    (hbd : ∀ b ∈ D.boundaryVertices, H b = h_disc b)
    {b₀ v : ℤ × ℤ} (hb₀ : b₀ ∈ D.boundaryVertices) (hv : v ∈ D.vertices) :
    ∃ b ∈ D.boundaryVertices,
      |H v - h_disc b| ≤ (Combinatorics.Grid.triangularDist v b₀ : ℤ) ∧
      Combinatorics.Grid.triangularDist v b ≤ Combinatorics.Grid.triangularDist v b₀ := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq_triangularDist v b₀
  obtain ⟨b, hb, hHb, hdist⟩ := exists_boundary_bound_of_walk hH p hv hb₀
  rw [hbd b hb, hp] at hHb
  rw [hp] at hdist
  exact ⟨b, hb, hHb, hdist⟩

private lemma walk_hit_boundary_or_height_bound {D : LozengeDomain} {H : (ℤ × ℤ) → ℤ}
    (hH : IsDomainHeight D H) {u v : ℤ × ℤ} (p : triangularLatticeGraph.Walk u v)
    (hu : u ∈ D.vertices) :
    |H u - H v| ≤ (p.length : ℤ) ∨
      ∃ (b : ℤ × ℤ) (q : triangularLatticeGraph.Walk b v),
        b ∈ D.boundaryVertices ∧ |H u - H b| ≤ ((p.length - q.length : ℕ) : ℤ) ∧
          q.length ≤ p.length := by
  induction p with
  | nil => exact Or.inl (by simp)
  | @cons x y z hadj q ih =>
    by_cases hx : x ∈ D.boundaryVertices
    · exact Or.inr ⟨x, Walk.cons hadj q, hx, by simp, le_rfl⟩
    · have hint : D.IsInteriorVertex x := by
        by_contra hnot
        exact hx (LozengeDomain.mem_boundaryVertices.mpr ⟨hu, hnot⟩)
      have ⟨hstep, hy⟩ := abs_sub_le_one_of_isDomainHeight_isInteriorVertex hH hint hadj
      rcases ih hy with hle | ⟨b, q', hb, hHb, hqlen⟩
      · left
        have htri : |H x - H z| ≤ |H x - H y| + |H y - H z| := by
          simpa [sub_add_sub_cancel] using abs_add_le (H x - H y) (H y - H z)
        simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · right
        refine ⟨b, q', hb, ?_, by simp only [Walk.length_cons]; omega⟩
        have htri : |H x - H b| ≤ |H x - H y| + |H y - H b| := by
          simpa [sub_add_sub_cancel] using abs_add_le (H x - H y) (H y - H b)
        have hsub : (Walk.cons hadj q).length - q'.length = (q.length - q'.length) + 1 := by
          simp only [Walk.length_cons]; omega
        rw [hsub, Nat.cast_add, Nat.cast_one]
        omega

private lemma triangularRealNorm_smul_of_nonneg' {c : ℝ} (hc : 0 ≤ c) (u : ℝ × ℝ) :
    triangularRealNorm (c • u) = c * triangularRealNorm u := by
  rw [triangularRealNorm_def, triangularRealNorm_def, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc,
    mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]

private lemma rescaled_triangularDist_eq {n : ℕ} (u v : ℤ × ℤ) :
    (n : ℝ)⁻¹ * (triangularDist u v : ℝ) =
      triangularRealNorm ((n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal v) := by
  rw [← smul_sub, triangularRealNorm_smul_of_nonneg' (inv_nonneg.mpr (Nat.cast_nonneg n)),
    ← triangularDist_cast_eq_triangularRealNorm]

private lemma rescaled_abs_sub_le_triangularRealNorm_add_two_eta
    {R : Set (ℝ × ℝ)} {H_star : (ℝ × ℝ) → ℝ} (hstar : IsAdmissibleHeight R H_star)
    {D : LozengeDomain} {H : (ℤ × ℤ) → ℤ} {n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hH : IsDomainHeight D H)
    (hsub : ∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∈ closure R)
    (hbd_err : ∀ b ∈ D.boundaryVertices,
      |(n : ℝ)⁻¹ * (H b : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b)| ≤ η)
    {u v : ℤ × ℤ} (hu : u ∈ D.vertices) (hv : v ∈ D.vertices) :
    |(n : ℝ)⁻¹ * (H u : ℝ) - (n : ℝ)⁻¹ * (H v : ℝ)| ≤
      triangularRealNorm ((n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal v) + 2 * η := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  obtain ⟨p, hp⟩ := exists_walk_length_eq_triangularDist u v
  rcases walk_hit_boundary_or_height_bound hH p hu with hdirect | ⟨b₁, q₁, hb₁, hHb₁, hq₁_le⟩
  · have hcast : |(H u : ℝ) - (H v : ℝ)| ≤ (triangularDist u v : ℝ) := by
      rw [← hp]; exact_mod_cast hdirect
    calc |(n : ℝ)⁻¹ * (H u : ℝ) - (n : ℝ)⁻¹ * (H v : ℝ)|
        = (n : ℝ)⁻¹ * |(H u : ℝ) - (H v : ℝ)| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hn_nn]
      _ ≤ (n : ℝ)⁻¹ * (triangularDist u v : ℝ) := mul_le_mul_of_nonneg_left hcast hn_nn
      _ = triangularRealNorm ((n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal v) :=
          rescaled_triangularDist_eq u v
      _ ≤ triangularRealNorm ((n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal v) +
            2 * η := by linarith
  · rcases walk_hit_boundary_or_height_bound hH q₁.reverse hv with
      hrev | ⟨b₂, q₂, hb₂, hHb₂, hq₂_le⟩
    · rw [Walk.length_reverse] at hrev
      have htri : |H u - H v| ≤ (triangularDist u v : ℤ) := by
        have habs : |H u - H v| ≤ |H u - H b₁| + |H b₁ - H v| := by
          simpa [sub_add_sub_cancel] using abs_add_le (H u - H b₁) (H b₁ - H v)
        rw [abs_sub_comm (H b₁) (H v)] at habs
        rw [← hp]; omega
      have hcast : |(H u : ℝ) - (H v : ℝ)| ≤ (triangularDist u v : ℝ) := by exact_mod_cast htri
      calc |(n : ℝ)⁻¹ * (H u : ℝ) - (n : ℝ)⁻¹ * (H v : ℝ)|
          = (n : ℝ)⁻¹ * |(H u : ℝ) - (H v : ℝ)| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hn_nn]
        _ ≤ (n : ℝ)⁻¹ * (triangularDist u v : ℝ) := mul_le_mul_of_nonneg_left hcast hn_nn
        _ = triangularRealNorm ((n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal v) :=
            rescaled_triangularDist_eq u v
        _ ≤ triangularRealNorm ((n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal v) +
              2 * η := by linarith
    · rw [Walk.length_reverse] at hHb₂ hq₂_le
      have h1 : |(n : ℝ)⁻¹ * (H u : ℝ) - (n : ℝ)⁻¹ * (H b₁ : ℝ)| ≤
          (n : ℝ)⁻¹ * ((p.length - q₁.length : ℕ) : ℝ) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hn_nn]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hHb₁) hn_nn
      have h2 : |(n : ℝ)⁻¹ * (H v : ℝ) - (n : ℝ)⁻¹ * (H b₂ : ℝ)| ≤
          (n : ℝ)⁻¹ * ((q₁.length - q₂.length : ℕ) : ℝ) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hn_nn]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hHb₂) hn_nn
      have hdist_b : (triangularDist b₁ b₂ : ℝ) ≤ (q₂.length : ℝ) := by
        rw [triangularDist_comm]; exact_mod_cast triangularDist_le_walk_length q₂
      have hstar_b : |H_star ((n : ℝ)⁻¹ • toShiftedReal b₁) -
            H_star ((n : ℝ)⁻¹ • toShiftedReal b₂)| ≤ (n : ℝ)⁻¹ * (q₂.length : ℝ) := by
        calc |H_star ((n : ℝ)⁻¹ • toShiftedReal b₁) - H_star ((n : ℝ)⁻¹ • toShiftedReal b₂)|
            ≤ triangularRealNorm ((n : ℝ)⁻¹ • toShiftedReal b₁ - (n : ℝ)⁻¹ • toShiftedReal b₂) :=
              hstar.1 _ (hsub b₁ (LozengeDomain.mem_boundaryVertices.mp hb₁).1)
                _ (hsub b₂ (LozengeDomain.mem_boundaryVertices.mp hb₂).1)
          _ = (n : ℝ)⁻¹ * (triangularDist b₁ b₂ : ℝ) := (rescaled_triangularDist_eq b₁ b₂).symm
          _ ≤ (n : ℝ)⁻¹ * (q₂.length : ℝ) := mul_le_mul_of_nonneg_left hdist_b hn_nn
      have hb_diff : |(n : ℝ)⁻¹ * (H b₁ : ℝ) - (n : ℝ)⁻¹ * (H b₂ : ℝ)| ≤
          (n : ℝ)⁻¹ * (q₂.length : ℝ) + 2 * η := by
        have he1 := hbd_err b₁ hb₁
        have he2 := hbd_err b₂ hb₂
        have ht1 : |(n : ℝ)⁻¹ * (H b₁ : ℝ) - (n : ℝ)⁻¹ * (H b₂ : ℝ)| ≤
            |(n : ℝ)⁻¹ * (H b₁ : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b₁)| +
            |H_star ((n : ℝ)⁻¹ • toShiftedReal b₁) - H_star ((n : ℝ)⁻¹ • toShiftedReal b₂)| +
            |H_star ((n : ℝ)⁻¹ • toShiftedReal b₂) - (n : ℝ)⁻¹ * (H b₂ : ℝ)| := by
          have ha := abs_add_le
            ((n : ℝ)⁻¹ * (H b₁ : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b₁))
            (H_star ((n : ℝ)⁻¹ • toShiftedReal b₁) - (n : ℝ)⁻¹ * (H b₂ : ℝ))
          have hb' := abs_add_le
            (H_star ((n : ℝ)⁻¹ • toShiftedReal b₁) - H_star ((n : ℝ)⁻¹ • toShiftedReal b₂))
            (H_star ((n : ℝ)⁻¹ • toShiftedReal b₂) - (n : ℝ)⁻¹ * (H b₂ : ℝ))
          simp only [sub_add_sub_cancel] at ha hb'
          linarith
        rw [abs_sub_comm (H_star ((n : ℝ)⁻¹ • toShiftedReal b₂))] at ht1
        linarith
      have htot : |(n : ℝ)⁻¹ * (H u : ℝ) - (n : ℝ)⁻¹ * (H v : ℝ)| ≤
          |(n : ℝ)⁻¹ * (H u : ℝ) - (n : ℝ)⁻¹ * (H b₁ : ℝ)| +
          |(n : ℝ)⁻¹ * (H b₁ : ℝ) - (n : ℝ)⁻¹ * (H b₂ : ℝ)| +
          |(n : ℝ)⁻¹ * (H b₂ : ℝ) - (n : ℝ)⁻¹ * (H v : ℝ)| := by
        have ha := abs_add_le
          ((n : ℝ)⁻¹ * (H u : ℝ) - (n : ℝ)⁻¹ * (H b₁ : ℝ))
          ((n : ℝ)⁻¹ * (H b₁ : ℝ) - (n : ℝ)⁻¹ * (H v : ℝ))
        have hb' := abs_add_le
          ((n : ℝ)⁻¹ * (H b₁ : ℝ) - (n : ℝ)⁻¹ * (H b₂ : ℝ))
          ((n : ℝ)⁻¹ * (H b₂ : ℝ) - (n : ℝ)⁻¹ * (H v : ℝ))
        simp only [sub_add_sub_cancel] at ha hb'
        linarith
      rw [abs_sub_comm ((n : ℝ)⁻¹ * (H b₂ : ℝ))] at htot
      have hsum_nat : ((p.length - q₁.length : ℕ) : ℝ) + (q₂.length : ℝ) +
          ((q₁.length - q₂.length : ℕ) : ℝ) = (triangularDist u v : ℝ) := by
        rw [← hp]
        exact_mod_cast (show (p.length - q₁.length) + q₂.length + (q₁.length - q₂.length) =
          p.length by omega)
      rw [← rescaled_triangularDist_eq u v, ← hsum_nat, mul_add, mul_add]
      linarith

/-! ### 2. Uniform Boundary Convergence Along Countably Generated Filters -/

private lemma infDist_le_hausdorffDist_of_finset_img
    {R : Set (ℝ × ℝ)} (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) (n : ℕ) :
    let img := (fun v : ℤ × ℤ ↦ (n : ℝ)⁻¹ • toShiftedReal v) '' (S : Set (ℤ × ℤ))
    Metric.hausdorffEDist img (frontier R) ≠ ⊤ := by
  intro img
  have hfront_ne : (frontier R).Nonempty :=
    nonempty_frontier_of_isOpen_isBounded hopen hbdd hne_R
  have hfront_bdd : Bornology.IsBounded (frontier R) := hbdd.closure.subset frontier_subset_closure
  have himg_ne : img.Nonempty := hS.to_set.image _
  have himg_bdd : Bornology.IsBounded img := (S.finite_toSet.image _).isBounded
  exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded himg_ne hfront_ne himg_bdd hfront_bdd

/-- **Uniform boundary convergence**: for any countably generated filter `l ≤ atTop`, if
`(D n).boundaryVertices` are eventually nonempty, `(D n).vertices` lie inside `n • closure R`,
`(D n).boundaryVertices` converge in Hausdorff distance to `frontier R`, and
`n⁻¹ h_disc n v_n → h v` along every convergent boundary sequence, then `n⁻¹ h_disc n` converges
uniformly to `H_star` on `(D n).boundaryVertices`. -/
theorem eventually_uniform_boundary_of_isCountablyGenerated
    (l : Filter ℕ) [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (D : ℕ → LozengeDomain) (h_disc : ℕ → (ℤ × ℤ) → ℤ)
    (R : Set (ℝ × ℝ)) (h H_star : (ℝ × ℝ) → ℝ)
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hstar_mem : H_star ∈ admissibleExtensions R h)
    (hdom : ∀ᶠ n in l, 1 ≤ n ∧
      ∀ v ∈ (D n).vertices, ((n : ℝ)⁻¹ • toShiftedReal v) ∈ closure R)
    (hne_bd : ∀ᶠ n in l, ((D n).boundaryVertices).Nonempty)
    (hhaus : Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
      ((fun v : ℤ × ℤ ↦ (n : ℝ)⁻¹ • toShiftedReal v) ''
        ((D n).boundaryVertices : Set (ℤ × ℤ))) (frontier R)) l (𝓝 0))
    (hbdy : ∀ (v : ℝ × ℝ), v ∈ frontier R → ∀ (v_seq : ℕ → ℤ × ℤ),
      (∀ᶠ n in l, v_seq n ∈ (D n).boundaryVertices) →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • toShiftedReal (v_seq n)) l (𝓝 v) →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (h_disc n (v_seq n) : ℝ)) l (𝓝 (h v))) :
    ∀ {η : ℝ}, 0 < η → ∀ᶠ n in l, ∀ v ∈ (D n).boundaryVertices,
      |(n : ℝ)⁻¹ * (h_disc n v : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal v)| ≤ η := by
  intro η hη
  by_contra hnot
  have hfreq : ∃ᶠ n in l, ∃ v ∈ (D n).boundaryVertices,
      η < |(n : ℝ)⁻¹ * (h_disc n v : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal v)| := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun n hn ↦ by push Not at hn; exact hn
  obtain ⟨E, hE_basis, hE_anti⟩ := l.exists_antitone_basis
  have hfront_ne : (frontier R).Nonempty :=
    nonempty_frontier_of_isOpen_isBounded hopen hbdd hne_R
  let img : ℕ → Set (ℝ × ℝ) := fun n ↦
    (fun v : ℤ × ℤ ↦ (n : ℝ)⁻¹ • toShiftedReal v) '' ((D n).boundaryVertices : Set (ℤ × ℤ))
  have hstep : ∀ (k prev : ℕ), ∃ n : ℕ, prev < n ∧ n ∈ E k ∧ 1 ≤ n ∧
      (∀ v ∈ (D n).vertices, ((n : ℝ)⁻¹ • toShiftedReal v) ∈ closure R) ∧
      ((D n).boundaryVertices).Nonempty ∧
      Metric.hausdorffDist (img n) (frontier R) < 1 / ((k : ℝ) + 1) ∧
      ∃ b ∈ (D n).boundaryVertices,
        η < |(n : ℝ)⁻¹ * (h_disc n b : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b)| := by
    intro k prev
    have hev_prev : ∀ᶠ n in l, prev < n := hl (eventually_gt_atTop prev)
    have hev_E : ∀ᶠ n in l, n ∈ E k := hE_basis.mem_of_mem (trivial : True)
    have hev_h : ∀ᶠ n in l, Metric.hausdorffDist (img n) (frontier R) < 1 / ((k : ℝ) + 1) :=
      (tendsto_order.mp hhaus).2 _ (by positivity)
    have hall := hfreq.and_eventually
      (hev_prev.and (hev_E.and (hdom.and (hne_bd.and hev_h))))
    obtain ⟨n, hbad, hlt, hnE, ⟨hn1, hsub⟩, hne_b, hhd⟩ := hall.exists
    exact ⟨n, hlt, hnE, hn1, hsub, hne_b, hhd, hbad⟩
  let seq : ℕ → ℕ := Nat.rec (hstep 0 0).choose (fun k prev ↦ (hstep (k + 1) prev).choose)
  have hseq_spec : ∀ k : ℕ,
      seq k ∈ E k ∧ 1 ≤ seq k ∧
      (∀ v ∈ (D (seq k)).vertices, ((Nat.cast (seq k) : ℝ)⁻¹ • toShiftedReal v) ∈ closure R) ∧
      ((D (seq k)).boundaryVertices).Nonempty ∧
      Metric.hausdorffDist (img (seq k)) (frontier R) < 1 / ((k : ℝ) + 1) ∧
      ∃ b ∈ (D (seq k)).boundaryVertices,
        η < |((Nat.cast (seq k) : ℝ)⁻¹) * (h_disc (seq k) b : ℝ) -
          H_star ((Nat.cast (seq k) : ℝ)⁻¹ • toShiftedReal b)| := by
    intro k
    cases k with
    | zero => exact (hstep 0 0).choose_spec.2
    | succ k => exact (hstep (k + 1) (seq k)).choose_spec.2
  have hseq_mono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep (k + 1) (seq k)).choose_spec.1
  choose b_seq hb_mem hb_bad using fun k ↦ (hseq_spec k).2.2.2.2.2
  let z_seq : ℕ → ℝ × ℝ := fun k ↦ (Nat.cast (seq k) : ℝ)⁻¹ • toShiftedReal (b_seq k)
  have hz_cl : ∀ k : ℕ, z_seq k ∈ closure R := fun k ↦
    (hseq_spec k).2.2.1 (b_seq k) (LozengeDomain.mem_boundaryVertices.mp (hb_mem k)).1
  obtain ⟨w, hw_cl, φ, hφ_mono, hφ_tend⟩ := hbdd.isCompact_closure.tendsto_subseq hz_cl
  have hw_front : w ∈ frontier R := by
    rw [isClosed_frontier.mem_iff_infDist_zero hfront_ne]
    have hinf_le : ∀ m : ℕ, Metric.infDist (z_seq (φ m)) (frontier R) ≤ 1 / ((φ m : ℝ) + 1) := by
      intro m
      have hne_m := (hseq_spec (φ m)).2.2.2.1
      have hfin := infDist_le_hausdorffDist_of_finset_img hopen hbdd hne_R hne_m (seq (φ m))
      have hz_img : z_seq (φ m) ∈ img (seq (φ m)) :=
        ⟨b_seq (φ m), Finset.mem_coe.mpr (hb_mem (φ m)), rfl⟩
      exact (Metric.infDist_le_hausdorffDist_of_mem hz_img hfin).trans
        (hseq_spec (φ m)).2.2.2.2.1.le
    have hinf_tend : Tendsto (fun m ↦ Metric.infDist (z_seq (φ m)) (frontier R))
        atTop (𝓝 (Metric.infDist w (frontier R))) :=
      (Metric.continuous_infDist_pt (frontier R)).continuousAt.tendsto.comp hφ_tend
    have hzero_tend : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact h1.comp hφ_mono.tendsto_atTop
    exact le_antisymm (le_of_tendsto_of_tendsto' hinf_tend hzero_tend hinf_le)
      Metric.infDist_nonneg
  have hv_ex : ∀ n : ℕ, ∃ v : ℤ × ℤ,
      (∀ m : ℕ, seq (φ m) = n → v = b_seq (φ m)) ∧
      ((¬ ∃ m : ℕ, seq (φ m) = n) → ((D n).boundaryVertices).Nonempty →
        v ∈ (D n).boundaryVertices ∧
          ∀ b ∈ (D n).boundaryVertices,
            Dist.dist ((n : ℝ)⁻¹ • toShiftedReal v) w ≤
              Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w) := by
    intro n
    rcases Classical.em (∃ m : ℕ, seq (φ m) = n) with ⟨m, hm_eq⟩ | hm
    · refine ⟨b_seq (φ m), fun m' hm' ↦ ?_, fun hno _ ↦ absurd ⟨m, hm_eq⟩ hno⟩
      have huniq : m = m' := (hseq_mono.comp hφ_mono).injective (hm_eq.trans hm'.symm)
      rw [huniq]
    · by_cases hne : ((D n).boundaryVertices).Nonempty
      · obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image (D n).boundaryVertices
          (fun b ↦ Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w) hne
        exact ⟨v, fun m hm_eq ↦ absurd ⟨m, hm_eq⟩ hm, fun _ _ ↦ ⟨hv_mem, hv_min⟩⟩
      · exact ⟨(0, 0), fun m hm_eq ↦ absurd ⟨m, hm_eq⟩ hm, fun _ h ↦ absurd h hne⟩
  choose v_seq hv_sub hv_else using hv_ex
  have hv_eq_sub : ∀ m : ℕ, v_seq (seq (φ m)) = b_seq (φ m) := fun m ↦ hv_sub _ m rfl
  have hv_mem : ∀ᶠ n in l, v_seq n ∈ (D n).boundaryVertices := by
    filter_upwards [hne_bd] with n hne
    rcases Classical.em (∃ m : ℕ, seq (φ m) = n) with ⟨m, rfl⟩ | hm
    · rw [hv_eq_sub m]; exact hb_mem (φ m)
    · exact (hv_else n hm hne).1
  have hv_tend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • toShiftedReal (v_seq n)) l (𝓝 w) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hφ_tend) δ hδ)
    have hev_gt : ∀ᶠ n in l, seq (φ M) < n := hl (eventually_gt_atTop (seq (φ M)))
    have hev_hd : ∀ᶠ n in l, Metric.hausdorffDist (img n) (frontier R) < δ :=
      (tendsto_order.mp hhaus).2 δ hδ
    filter_upwards [hev_gt, hev_hd, hne_bd] with n hgt hhd hne
    rcases Classical.em (∃ m : ℕ, seq (φ m) = n) with ⟨m, rfl⟩ | hm
    · have hMlt : M < m := (hseq_mono.comp hφ_mono).lt_iff_lt.mp hgt
      rw [hv_eq_sub m]
      exact hM m hMlt.le
    · have hmin := (hv_else n hm hne).2
      have hfin := infDist_le_hausdorffDist_of_finset_img hopen hbdd hne_R hne n
      have hfin' : Metric.hausdorffEDist (frontier R) (img n) ≠ ⊤ := by
        rwa [Metric.hausdorffEDist_comm]
      have hinf_lt : Metric.infDist w (img n) < δ := by
        calc Metric.infDist w (img n)
            ≤ Metric.hausdorffDist (frontier R) (img n) :=
              Metric.infDist_le_hausdorffDist_of_mem hw_front hfin'
          _ = Metric.hausdorffDist (img n) (frontier R) := Metric.hausdorffDist_comm
          _ < δ := hhd
      obtain ⟨y, ⟨b', hb', rfl⟩, hy⟩ := (Metric.infDist_lt_iff (hne.to_set.image _)).mp hinf_lt
      exact (hmin b' (Finset.mem_coe.mp hb')).trans_lt (by rwa [_root_.dist_comm])
  have hdisc_tend := hbdy w hw_front v_seq hv_mem hv_tend
  have hev_disc : ∀ᶠ n : ℕ in l, |(n : ℝ)⁻¹ * (h_disc n (v_seq n) : ℝ) - h w| < η / 2 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hdisc_tend) (η / 2) (half_pos hη)
  obtain ⟨K, -, hKE⟩ := hE_basis.mem_iff.mp hev_disc
  have hH_tend : Tendsto (fun m ↦ H_star (z_seq (φ m))) atTop (𝓝 (h w)) := by
    rw [← hstar_mem.2 w hw_front]
    exact (hstar_mem.1.continuousOn_closure.continuousWithinAt hw_cl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
        (Eventually.of_forall fun m ↦ hz_cl (φ m)))
  obtain ⟨M', hM'⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hH_tend) (η / 2) (half_pos hη))
  set m := max K M'
  set N := seq (φ m)
  have hmK : K ≤ φ m := (le_max_left K M').trans (hφ_mono.id_le m)
  have h1 : |(Nat.cast N : ℝ)⁻¹ * (h_disc N (b_seq (φ m)) : ℝ) - h w| < η / 2 := by
    rw [← hv_eq_sub m]
    exact hKE (hE_anti hmK (hseq_spec (φ m)).1)
  have h2 : |H_star (z_seq (φ m)) - h w| < η / 2 := by
    simpa [Real.dist_eq] using hM' m (le_max_right K M')
  have h3 : η < |(Nat.cast N : ℝ)⁻¹ * (h_disc N (b_seq (φ m)) : ℝ) - H_star (z_seq (φ m))| :=
    hb_bad (φ m)
  have htri : |(Nat.cast N : ℝ)⁻¹ * (h_disc N (b_seq (φ m)) : ℝ) - H_star (z_seq (φ m))| ≤
      |(Nat.cast N : ℝ)⁻¹ * (h_disc N (b_seq (φ m)) : ℝ) - h w| +
        |H_star (z_seq (φ m)) - h w| := by
    rw [abs_sub_comm (H_star (z_seq (φ m))) (h w)]
    simpa [sub_add_sub_cancel] using abs_add_le
      ((Nat.cast N : ℝ)⁻¹ * (h_disc N (b_seq (φ m)) : ℝ) - h w)
      (h w - H_star (z_seq (φ m)))
  linarith

/-! ### 3. Topological Interior-Filling Connectedness Dichotomy -/

private lemma exists_open_pathConnected_thickening
    {R K : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hconn : IsPreconnected R)
    (hx₀ : x₀ ∈ R) (hK_comp : IsCompact K) (hKR : K ⊆ R) (hx₀K : x₀ ∈ K) :
    ∃ (U : Set (ℝ × ℝ)) (r_U : ℝ),
      0 < r_U ∧ IsOpen U ∧ IsPathConnected U ∧ K ⊆ U ∧ U ⊆ R ∧ closure U ⊆ R ∧
      ∀ z ∈ U, Metric.closedBall z r_U ⊆ R := by
  have hR_path : IsPathConnected R :=
    (hopen.isConnected_iff_isPathConnected).mp ⟨⟨x₀, hx₀⟩, hconn⟩
  have hball : ∀ z : ℝ × ℝ, ∃ ρ > 0, z ∈ K → Metric.closedBall z ρ ⊆ R := fun z ↦ by
    by_cases hz : z ∈ K
    · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen z (hKR hz)
      exact ⟨ρ / 2, half_pos hρ_pos, fun _ ↦
        (Metric.closedBall_subset_ball (by linarith)).trans hρ_sub⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hz⟩
  choose ρ hρ_pos hρ_sub using hball
  obtain ⟨F, hFK, hF_fin, hF_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun z _ ↦ Metric.isOpen_ball (x := z) (ε := ρ z))
    (fun z hz ↦ Set.mem_biUnion hz (Metric.mem_ball_self (hρ_pos z)))
  have hpath : ∀ z : ℝ × ℝ, ∃ γ : Path x₀ z, z ∈ K → ∀ t : unitInterval, γ t ∈ R := fun z ↦ by
    by_cases hz : z ∈ K
    · obtain ⟨γ, hγ⟩ := hR_path.joinedIn x₀ hx₀ z (hKR hz)
      exact ⟨γ, fun _ ↦ hγ⟩
    · exact ⟨{ toFun := fun t ↦ (1 - (t : ℝ)) • x₀ + (t : ℝ) • z
               continuous_toFun :=
                 ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
                   (continuous_subtype_val.smul continuous_const)
               source' := by simp
               target' := by simp }, fun h ↦ absurd h hz⟩
  choose γ hγ_in using hpath
  let C_comp : Set (ℝ × ℝ) :=
    (⋃ z ∈ F, Metric.closedBall z (ρ z)) ∪ (⋃ z ∈ F, Set.range (γ z))
  have hC_comp : IsCompact C_comp :=
    (hF_fin.isCompact_biUnion fun z _ ↦ isCompact_closedBall z (ρ z)).union
      (hF_fin.isCompact_biUnion fun z _ ↦ isCompact_range (γ z).continuous)
  have hKC : K ⊆ C_comp := fun z hz ↦ by
    obtain ⟨c, hcF, hzc⟩ := Set.mem_iUnion₂.mp (hF_cov hz)
    exact Or.inl (Set.mem_biUnion hcF (Metric.ball_subset_closedBall hzc))
  have hCR : C_comp ⊆ R := by
    rintro y (hy | hy)
    · obtain ⟨c, hcF, hyc⟩ := Set.mem_iUnion₂.mp hy
      exact hρ_sub c (hFK hcF) hyc
    · obtain ⟨c, hcF, t, rfl⟩ := Set.mem_iUnion₂.mp hy
      exact hγ_in c (hFK hcF) t
  have hRc_ne : Rᶜ.Nonempty := nonempty_compl_of_isBounded hbdd
  obtain ⟨z_min, hz_min, hmin⟩ := hC_comp.exists_isMinOn ⟨x₀, hKC hx₀K⟩
    (Metric.continuous_infDist_pt Rᶜ).continuousOn
  have hm_pos : 0 < Metric.infDist z_min Rᶜ := by
    have hne0 : Metric.infDist z_min Rᶜ ≠ 0 := by
      intro h0
      exact (hopen.isClosed_compl.mem_iff_infDist_zero hRc_ne).mpr h0 (hCR hz_min)
    exact lt_of_le_of_ne Metric.infDist_nonneg hne0.symm
  let r_U : ℝ := Metric.infDist z_min Rᶜ / 4
  have hr_pos : 0 < r_U := by positivity
  let U : Set (ℝ × ℝ) := Metric.thickening r_U C_comp
  have hU_open : IsOpen U := Metric.isOpen_thickening
  have hCU : C_comp ⊆ U := fun z hz ↦
    Metric.mem_thickening_iff.mpr ⟨z, hz, by simpa [_root_.dist_self] using hr_pos⟩
  have hballU : ∀ y ∈ U, Metric.closedBall y r_U ⊆ R := by
    intro y hy w hw
    obtain ⟨z, hzC, hyz⟩ := Metric.mem_thickening_iff.mp hy
    by_contra hwR
    have hinf_le : Metric.infDist z Rᶜ ≤ Dist.dist z w := Metric.infDist_le_dist_of_mem hwR
    have htri : Dist.dist z w ≤ Dist.dist z y + Dist.dist y w := dist_triangle z y w
    rw [_root_.dist_comm z y] at htri
    rw [Metric.mem_closedBall, _root_.dist_comm] at hw
    have hle_min : Metric.infDist z_min Rᶜ ≤ Metric.infDist z Rᶜ := hmin hzC
    have hr_eq : r_U = Metric.infDist z_min Rᶜ / 4 := rfl
    linarith
  have hUR : U ⊆ R := fun y hy ↦ hballU y hy (Metric.mem_closedBall_self hr_pos.le)
  have hclU : closure U ⊆ R := by
    intro y hy
    obtain ⟨y', hy'U, hy'd⟩ := Metric.mem_closure_iff.mp hy r_U hr_pos
    exact hballU y' hy'U (Metric.mem_closedBall.mpr hy'd.le)
  have hU_path : IsPathConnected U := by
    refine ⟨x₀, hCU (hKC hx₀K), fun y hyU ↦ ?_⟩
    obtain ⟨z, hzC, hyz⟩ := Metric.mem_thickening_iff.mp hyU
    have hball_sub : Metric.ball z r_U ⊆ U := fun w hw ↦
      Metric.mem_thickening_iff.mpr ⟨z, hzC, hw⟩
    have hzy : JoinedIn U z y :=
      ((convex_ball z r_U).isPathConnected ⟨z, Metric.mem_ball_self hr_pos⟩).joinedIn
        z (Metric.mem_ball_self hr_pos) y hyz |>.mono hball_sub
    have hx₀z : JoinedIn U x₀ z := by
      rcases hzC with hzB | hzG
      · obtain ⟨c, hcF, hzc⟩ := Set.mem_iUnion₂.mp hzB
        have hγ_sub : Set.range (γ c) ⊆ U := fun p hp ↦ hCU (Or.inr (Set.mem_biUnion hcF hp))
        have hx₀c : JoinedIn U x₀ c := ⟨γ c, fun t ↦ hγ_sub ⟨t, rfl⟩⟩
        have hB_sub : Metric.closedBall c (ρ c) ⊆ U := fun p hp ↦
          hCU (Or.inl (Set.mem_biUnion hcF hp))
        have hcz : JoinedIn U c z :=
          ((convex_closedBall c (ρ c)).isPathConnected
            ⟨c, Metric.mem_closedBall_self (hρ_pos c).le⟩).joinedIn
            c (Metric.mem_closedBall_self (hρ_pos c).le) z hzc |>.mono hB_sub
        exact hx₀c.trans hcz
      · obtain ⟨c, hcF, t₀, rfl⟩ := Set.mem_iUnion₂.mp hzG
        have hγ_sub : Set.range (γ c) ⊆ U := fun p hp ↦ hCU (Or.inr (Set.mem_biUnion hcF hp))
        let σ : Path x₀ (γ c t₀) :=
          { toFun := fun t ↦ γ c ⟨(t : ℝ) * (t₀ : ℝ),
              ⟨mul_nonneg t.2.1 t₀.2.1, by nlinarith [t.2.1, t.2.2, t₀.2.1, t₀.2.2]⟩⟩
            continuous_toFun := (γ c).continuous.comp (Continuous.subtype_mk
              (continuous_subtype_val.mul continuous_const) _)
            source' := by simp
            target' := by simp }
        exact ⟨σ, fun t ↦ hγ_sub ⟨_, rfl⟩⟩
    exact hx₀z.trans hzy
  exact ⟨U, r_U, hr_pos, hU_open, hU_path, hKC.trans hCU, hUR, hclU, hballU⟩

private lemma mem_vertices_iff_of_walk_disjoint_boundary {D : LozengeDomain} {u v : ℤ × ℤ}
    (p : triangularLatticeGraph.Walk u v)
    (hdisj : ∀ w ∈ p.support, w ∉ D.boundaryVertices) :
    u ∈ D.vertices ↔ v ∈ D.vertices := by
  induction p with
  | nil => exact Iff.rfl
  | @cons x y z hadj q ih =>
    have hx_nb : x ∉ D.boundaryVertices := hdisj x (by simp)
    have hy_nb : y ∉ D.boundaryVertices := hdisj y (by simp)
    have hxy : x ∈ D.vertices ↔ y ∈ D.vertices := by
      constructor
      · intro hx
        have hint : D.IsInteriorVertex x := by
          by_contra hnot; exact hx_nb (LozengeDomain.mem_boundaryVertices.mpr ⟨hx, hnot⟩)
        exact (exists_triangle_of_isInteriorVertex_adj hint hadj).2
      · intro hy
        have hint : D.IsInteriorVertex y := by
          by_contra hnot; exact hy_nb (LozengeDomain.mem_boundaryVertices.mpr ⟨hy, hnot⟩)
        exact (exists_triangle_of_isInteriorVertex_adj hint hadj.symm).2
    exact hxy.trans (ih fun w hw ↦ hdisj w (by simp [hw]))

private lemma round_to_lattice_dist {n : ℕ} (hn : 0 < (n : ℝ)) (z : ℝ × ℝ) :
    let u : ℤ × ℤ := (⌊(n : ℝ) * z.1 + 1 / 2⌋, ⌊(n : ℝ) * z.2⌋)
    Dist.dist ((n : ℝ)⁻¹ • toShiftedReal u) z < (n : ℝ)⁻¹ := by
  intro u
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, smul_eq_mul, toShiftedReal_fst, toShiftedReal_snd]
  have h1a := Int.sub_one_lt_floor ((n : ℝ) * z.1 + 1 / 2)
  have h1b := Int.floor_le ((n : ℝ) * z.1 + 1 / 2)
  have h2a := Int.sub_one_lt_floor ((n : ℝ) * z.2)
  have h2b := Int.floor_le ((n : ℝ) * z.2)
  have h1 : |(n : ℝ)⁻¹ * ((u.1 : ℝ) - 1 / 2) - z.1| < (n : ℝ)⁻¹ := by
    rw [abs_lt]
    constructor
    · rw [← mul_lt_mul_iff_right₀ hn]; field_simp; dsimp only [u]; linarith
    · rw [← mul_lt_mul_iff_right₀ hn]; field_simp; dsimp only [u]; linarith
  have h2 : |(n : ℝ)⁻¹ * (u.2 : ℝ) - z.2| < (n : ℝ)⁻¹ := by
    rw [abs_lt]
    constructor
    · rw [← mul_lt_mul_iff_right₀ hn]; field_simp; dsimp only [u]; linarith
    · rw [← mul_lt_mul_iff_right₀ hn]; field_simp; dsimp only [u]; linarith
  exact max_lt h1 h2

private lemma exists_short_walk_of_coord_diff_le_one {p q : ℤ × ℤ}
    (h1 : |p.1 - q.1| ≤ 1) (h2 : |p.2 - q.2| ≤ 1) :
    ∃ w : triangularLatticeGraph.Walk p q,
      ∀ x ∈ w.support, x = p ∨ x = q ∨ triangularLatticeGraph.Adj p x := by
  by_cases hpq : p = q
  · subst hpq; exact ⟨Walk.nil, fun x hx ↦ Or.inl (by simpa using hx)⟩
  · by_cases hadj : triangularLatticeGraph.Adj p q
    · exact ⟨Walk.cons hadj Walk.nil, fun x hx ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)⟩
    · have hcase : (q = (p.1 + 1, p.2 - 1)) ∨ (q = (p.1 - 1, p.2 + 1)) := by
        rw [triangularLatticeGraph_adj, triangularDist_def, triangularNorm_def] at hadj
        rw [abs_le] at h1 h2
        rcases p with ⟨x₁, y₁⟩; rcases q with ⟨x₂, y₂⟩
        simp only [Prod.mk_sub_mk, Prod.mk.injEq] at hadj h1 h2 hpq ⊢
        omega
      rcases hcase with rfl | rfl
      · have ha1 : triangularLatticeGraph.Adj p (p.1 + 1, p.2) := by
          rw [triangularLatticeGraph_adj, triangularDist_def, triangularNorm_def]; simp
        have ha2 : triangularLatticeGraph.Adj (p.1 + 1, p.2) (p.1 + 1, p.2 - 1) := by
          rw [triangularLatticeGraph_adj, triangularDist_def, triangularNorm_def]; simp
        refine ⟨Walk.cons ha1 (Walk.cons ha2 Walk.nil), fun x hx ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ha1)
        · exact Or.inr (Or.inl rfl)
      · have ha1 : triangularLatticeGraph.Adj p (p.1 - 1, p.2) := by
          rw [triangularLatticeGraph_adj, triangularDist_def, triangularNorm_def]; simp
        have ha2 : triangularLatticeGraph.Adj (p.1 - 1, p.2) (p.1 - 1, p.2 + 1) := by
          rw [triangularLatticeGraph_adj, triangularDist_def, triangularNorm_def]; simp
        refine ⟨Walk.cons ha1 (Walk.cons ha2 Walk.nil), fun x hx ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ha1)
        · exact Or.inr (Or.inl rfl)

private lemma exists_lattice_walk_along_path {U : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {u : ℤ × ℤ} {n : ℕ}
    (hn : 0 < (n : ℝ))
    (hpath : JoinedIn U x₀ ((n : ℝ)⁻¹ • toShiftedReal u)) :
    let v₀ : ℤ × ℤ := (⌊(n : ℝ) * x₀.1 + 1 / 2⌋, ⌊(n : ℝ) * x₀.2⌋)
    ∃ p : triangularLatticeGraph.Walk v₀ u,
      ∀ w ∈ p.support, ∃ z ∈ U, Dist.dist ((n : ℝ)⁻¹ • toShiftedReal w) z ≤ 2 * (n : ℝ)⁻¹ := by
  intro v₀
  obtain ⟨γ, hγU⟩ := hpath
  have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (1 / (2 * (n : ℝ))) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := Nat.le_zero.mp h0
    rw [hm0, Nat.cast_zero] at hm
    linarith [div_pos one_pos hδ_pos]
  let tPt : ℕ → unitInterval := fun j ↦
    ⟨min 1 ((j : ℝ) / (m : ℝ)),
      ⟨le_min zero_le_one (div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg m)), min_le_left _ _⟩⟩
  let latPt : ℕ → ℤ × ℤ := fun j ↦
    (⌊(n : ℝ) * (γ (tPt j)).1 + 1 / 2⌋, ⌊(n : ℝ) * (γ (tPt j)).2⌋)
  have hlat0 : latPt 0 = v₀ := by
    have ht0 : tPt 0 = 0 := Subtype.ext (by simp [tPt])
    simp [latPt, ht0, v₀]
  have hlatm : latPt m = u := by
    have htm : tPt m = 1 := Subtype.ext (by
      simp only [tPt, Set.Icc.coe_one, min_eq_left_iff]
      rw [div_self (Nat.cast_ne_zero.mpr hm_pos.ne')])
    simp only [latPt, htm, Path.target]
    have h1 : (n : ℝ) * ((n : ℝ)⁻¹ • toShiftedReal u).1 + 1 / 2 = (u.1 : ℝ) := by
      rw [Prod.smul_fst, smul_eq_mul, toShiftedReal_fst]; field_simp; ring
    have h2 : (n : ℝ) * ((n : ℝ)⁻¹ • toShiftedReal u).2 = (u.2 : ℝ) := by
      rw [Prod.smul_snd, smul_eq_mul, toShiftedReal_snd]; field_simp
    apply Prod.ext
    · dsimp only; rw [h1, Int.floor_intCast]
    · dsimp only; rw [h2, Int.floor_intCast]
  have hstep : ∀ j < m, ∃ w : triangularLatticeGraph.Walk (latPt j) (latPt (j + 1)),
      ∀ x ∈ w.support, ∃ z ∈ U, Dist.dist ((n : ℝ)⁻¹ • toShiftedReal x) z ≤ 2 * (n : ℝ)⁻¹ := by
    intro j hj
    have ht_dist : Dist.dist (tPt j) (tPt (j + 1)) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have htj : (tPt j : ℝ) = (j : ℝ) / (m : ℝ) := min_eq_right ((div_le_one
        (Nat.cast_pos.mpr hm_pos)).mpr (by exact_mod_cast hj.le))
      have htj1 : (tPt (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) / (m : ℝ) := min_eq_right ((div_le_one
        (Nat.cast_pos.mpr hm_pos)).mpr (by exact_mod_cast hj))
      rw [htj, htj1]
      have hdiff : (j : ℝ) / (m : ℝ) - ((j + 1 : ℕ) : ℝ) / (m : ℝ) = -(1 / (m : ℝ)) := by
        push_cast; field_simp; ring
      rw [hdiff, abs_neg, abs_of_pos (div_pos one_pos (Nat.cast_pos.mpr hm_pos))]
      exact (div_lt_comm₀ (Nat.cast_pos.mpr hm_pos) hδ_pos).mpr hm
    have hγ_dist : Dist.dist (γ (tPt j)) (γ (tPt (j + 1))) < 1 / (2 * (n : ℝ)) := hδ ht_dist
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hγ_dist
    have hd1 : |(γ (tPt j)).1 - (γ (tPt (j + 1))).1| < 1 / (2 * (n : ℝ)) :=
      lt_of_le_of_lt (le_max_left _ _) hγ_dist
    have hd2 : |(γ (tPt j)).2 - (γ (tPt (j + 1))).2| < 1 / (2 * (n : ℝ)) :=
      lt_of_le_of_lt (le_max_right _ _) hγ_dist
    have hfloor_diff : ∀ a b : ℝ, |a - b| < 1 / 2 → |⌊a⌋ - ⌊b⌋| ≤ 1 := fun a b hab ↦ by
      have ha1 := Int.sub_one_lt_floor a; have ha2 := Int.floor_le a
      have hb1 := Int.sub_one_lt_floor b; have hb2 := Int.floor_le b
      rw [abs_lt] at hab; rw [abs_le]
      have hup : ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) < (2 : ℤ) := by push_cast; linarith
      have hlo : ((-2 : ℤ) : ℝ) < ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) := by push_cast; linarith
      have hup' : ⌊a⌋ - ⌊b⌋ < 2 := by exact_mod_cast hup
      have hlo' : -2 < ⌊a⌋ - ⌊b⌋ := by exact_mod_cast hlo
      omega
    have hc1 : |(latPt j).1 - (latPt (j + 1)).1| ≤ 1 := by
      refine hfloor_diff _ _ ?_
      have hmul : |(n : ℝ) * (γ (tPt j)).1 + 1 / 2 - ((n : ℝ) * (γ (tPt (j + 1))).1 + 1 / 2)| =
          (n : ℝ) * |(γ (tPt j)).1 - (γ (tPt (j + 1))).1| := by
        rw [show (n : ℝ) * (γ (tPt j)).1 + 1 / 2 - ((n : ℝ) * (γ (tPt (j + 1))).1 + 1 / 2) =
          (n : ℝ) * ((γ (tPt j)).1 - (γ (tPt (j + 1))).1) by ring, abs_mul, abs_of_pos hn]
      rw [hmul]
      calc (n : ℝ) * |(γ (tPt j)).1 - (γ (tPt (j + 1))).1|
          < (n : ℝ) * (1 / (2 * (n : ℝ))) := mul_lt_mul_of_pos_left hd1 hn
        _ = 1 / 2 := by field_simp
    have hc2 : |(latPt j).2 - (latPt (j + 1)).2| ≤ 1 := by
      refine hfloor_diff _ _ ?_
      have hmul : |(n : ℝ) * (γ (tPt j)).2 - (n : ℝ) * (γ (tPt (j + 1))).2| =
          (n : ℝ) * |(γ (tPt j)).2 - (γ (tPt (j + 1))).2| := by
        rw [← mul_sub, abs_mul, abs_of_pos hn]
      rw [hmul]
      calc (n : ℝ) * |(γ (tPt j)).2 - (γ (tPt (j + 1))).2|
          < (n : ℝ) * (1 / (2 * (n : ℝ))) := mul_lt_mul_of_pos_left hd2 hn
        _ = 1 / 2 := by field_simp
    obtain ⟨w, hw⟩ := exists_short_walk_of_coord_diff_le_one hc1 hc2
    refine ⟨w, fun x hx ↦ ?_⟩
    rcases hw x hx with rfl | rfl | hadj
    · exact ⟨γ (tPt j), hγU (tPt j), (round_to_lattice_dist hn (γ (tPt j))).le.trans (by
        have : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn.le; linarith)⟩
    · exact ⟨γ (tPt (j + 1)), hγU (tPt (j + 1)),
        (round_to_lattice_dist hn (γ (tPt (j + 1)))).le.trans (by
          have : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn.le; linarith)⟩
    · refine ⟨γ (tPt j), hγU (tPt j), ?_⟩
      have hdx : Dist.dist ((n : ℝ)⁻¹ • toShiftedReal x) ((n : ℝ)⁻¹ • toShiftedReal (latPt j)) ≤
          (n : ℝ)⁻¹ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.smul_fst, Prod.smul_snd,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          toShiftedReal_fst, toShiftedReal_snd, toShiftedReal_fst, toShiftedReal_snd]
        rw [triangularLatticeGraph_adj, triangularDist_def, triangularNorm_def] at hadj
        have h1 : |(x.1 : ℝ) - ((latPt j).1 : ℝ)| ≤ 1 := by
          have hz : (-1 : ℤ) ≤ x.1 - (latPt j).1 ∧ x.1 - (latPt j).1 ≤ 1 := by
            simp only [Prod.fst_sub, Prod.snd_sub] at hadj; omega
          rw [abs_le]
          exact ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩
        have h2 : |(x.2 : ℝ) - ((latPt j).2 : ℝ)| ≤ 1 := by
          have hz : (-1 : ℤ) ≤ x.2 - (latPt j).2 ∧ x.2 - (latPt j).2 ≤ 1 := by
            simp only [Prod.fst_sub, Prod.snd_sub] at hadj; omega
          rw [abs_le]
          exact ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩
        have h1' : |(n : ℝ)⁻¹ * ((x.1 : ℝ) - 1 / 2) - (n : ℝ)⁻¹ * (((latPt j).1 : ℝ) - 1 / 2)| ≤
            (n : ℝ)⁻¹ := by
          rw [show (n : ℝ)⁻¹ * ((x.1 : ℝ) - 1 / 2) - (n : ℝ)⁻¹ * (((latPt j).1 : ℝ) - 1 / 2) =
            (n : ℝ)⁻¹ * ((x.1 : ℝ) - ((latPt j).1 : ℝ)) by ring, abs_mul,
            abs_of_pos (inv_pos.mpr hn)]
          simpa using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn.le)
        have h2' : |(n : ℝ)⁻¹ * (x.2 : ℝ) - (n : ℝ)⁻¹ * ((latPt j).2 : ℝ)| ≤ (n : ℝ)⁻¹ := by
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn)]
          simpa using mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hn.le)
        exact max_le h1' h2'
      linarith [dist_triangle ((n : ℝ)⁻¹ • toShiftedReal x) ((n : ℝ)⁻¹ • toShiftedReal (latPt j))
        (γ (tPt j)), round_to_lattice_dist hn (γ (tPt j))]
  have hchain : ∀ k ≤ m, ∃ p : triangularLatticeGraph.Walk (latPt 0) (latPt k),
      ∀ w ∈ p.support, ∃ z ∈ U, Dist.dist ((n : ℝ)⁻¹ • toShiftedReal w) z ≤ 2 * (n : ℝ)⁻¹ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Walk.nil, fun w hw ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact ⟨γ (tPt 0), hγU (tPt 0), (round_to_lattice_dist hn (γ (tPt 0))).le.trans (by
        have : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn.le; linarith)⟩
    | succ k ih =>
      intro hk
      obtain ⟨p₁, hp₁⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨p₂, hp₂⟩ := hstep k hk
      refine ⟨p₁.append p₂, fun w hw ↦ ?_⟩
      rw [Walk.support_append, List.mem_append] at hw
      rcases hw with hw₁ | hw₂
      · exact hp₁ w hw₁
      · exact hp₂ w (List.mem_of_mem_tail hw₂)
  obtain ⟨p, hp⟩ := hchain m le_rfl
  exact ⟨p.copy hlat0 hlatm, fun w hw ↦ hp w (by simpa [Walk.support_copy] using hw)⟩

/-- **Topological interior-filling connectedness dichotomy**: for any nonempty bounded open
preconnected region `R ⊆ ℝ × ℝ`, base point `x₀ ∈ R`, and compact `K ⊆ R` containing `x₀`, there
exist a path-connected open set `U` and `r_U > 0` with `K ⊆ U ⊆ closure U ⊆ R` and
`∀ z ∈ U, closedBall z r_U ⊆ R` such that for every `n` with `4 < r_U * n` and every
`D : LozengeDomain` lying in `n • closure R` whose boundary stays within `r_U / 2` of `frontier R`,
either `v₀ ∈ D.vertices` and `U_n` consists entirely of interior vertices of `D`, or
`v₀ ∉ D.vertices` and `U_n` is completely disjoint from `D.vertices`. -/
theorem exists_interior_connected_dichotomy
    {R K : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hconn : IsPreconnected R)
    (hx₀ : x₀ ∈ R) (hK_comp : IsCompact K) (hKR : K ⊆ R) (hx₀K : x₀ ∈ K) :
    ∃ (U : Set (ℝ × ℝ)) (r_U : ℝ),
      0 < r_U ∧ IsOpen U ∧ IsPathConnected U ∧ K ⊆ U ∧ U ⊆ R ∧ closure U ⊆ R ∧
      (∀ z ∈ U, Metric.closedBall z r_U ⊆ R) ∧
      ∀ (n : ℕ) (D : LozengeDomain),
        4 < r_U * (n : ℝ) →
        (∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∈ closure R) →
        (∀ b ∈ D.boundaryVertices, ∃ w ∈ frontier R,
          Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_U / 2) →
        let v₀ : ℤ × ℤ := (⌊(n : ℝ) * x₀.1 + 1 / 2⌋, ⌊(n : ℝ) * x₀.2⌋)
        (v₀ ∈ D.vertices ∧
          ∀ u : ℤ × ℤ, (n : ℝ)⁻¹ • toShiftedReal u ∈ U →
            u ∈ D.vertices ∧ D.IsInteriorVertex u) ∨
        (v₀ ∉ D.vertices ∧
          ∀ u : ℤ × ℤ, (n : ℝ)⁻¹ • toShiftedReal u ∈ U → u ∉ D.vertices) := by
  obtain ⟨U, r_U, hr_pos, hU_open, hU_path, hKU, hUR, hclU, hballU⟩ :=
    exists_open_pathConnected_thickening hopen hbdd hconn hx₀ hK_comp hKR hx₀K
  refine ⟨U, r_U, hr_pos, hU_open, hU_path, hKU, hUR, hclU, hballU, fun n D hrn _ hbd_near ↦ ?_⟩
  intro v₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra h0; push Not at h0
    have : r_U * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr_pos.le h0
    linarith
  have h2n_lt : 2 * (n : ℝ)⁻¹ < r_U / 2 := by
    rw [← mul_lt_mul_iff_right₀ hn_pos]
    field_simp
    linarith
  have hnot_bd : ∀ w : ℤ × ℤ, (∃ z ∈ U, Dist.dist ((n : ℝ)⁻¹ • toShiftedReal w) z ≤ 2 * (n : ℝ)⁻¹) →
      w ∉ D.boundaryVertices := by
    rintro w ⟨z, hzU, hdz⟩ hwb
    obtain ⟨w', hw'_front, hdw'⟩ := hbd_near w hwb
    have hzw' : Dist.dist z w' < r_U := by
      have htri := dist_triangle z ((n : ℝ)⁻¹ • toShiftedReal w) w'
      rw [_root_.dist_comm z ((n : ℝ)⁻¹ • toShiftedReal w)] at htri
      linarith
    have hw'_inR : w' ∈ R :=
      hballU z hzU (Metric.mem_closedBall.mpr (by rw [_root_.dist_comm]; exact hzw'.le))
    have hw'_notR : w' ∉ R := by
      have h2 := hw'_front.2
      rwa [hopen.interior_eq] at h2
    exact hw'_notR hw'_inR
  have hiff : ∀ u : ℤ × ℤ, (n : ℝ)⁻¹ • toShiftedReal u ∈ U →
      (v₀ ∈ D.vertices ↔ u ∈ D.vertices) := by
    intro u huU
    obtain ⟨p, hp⟩ := exists_lattice_walk_along_path hn_pos
      (hU_path.joinedIn x₀ (hKU hx₀K) ((n : ℝ)⁻¹ • toShiftedReal u) huU)
    exact mem_vertices_iff_of_walk_disjoint_boundary p fun w hw ↦ hnot_bd w (hp w hw)
  by_cases hv₀ : v₀ ∈ D.vertices
  · left
    refine ⟨hv₀, fun u huU ↦ ?_⟩
    have hu_mem : u ∈ D.vertices := (hiff u huU).mp hv₀
    have hu_nb : u ∉ D.boundaryVertices :=
      hnot_bd u ⟨(n : ℝ)⁻¹ • toShiftedReal u, huU, by rw [_root_.dist_self]; positivity⟩
    exact ⟨hu_mem, by
      by_contra hnot; exact hu_nb (LozengeDomain.mem_boundaryVertices.mpr ⟨hu_mem, hnot⟩)⟩
  · right
    exact ⟨hv₀, fun u huU hu_mem ↦ hv₀ ((hiff u huU).mpr hu_mem)⟩

end PaperLib.Combinatorics.LozengeTiling
