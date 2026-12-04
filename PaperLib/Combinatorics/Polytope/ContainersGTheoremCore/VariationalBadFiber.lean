module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.DiscreteHeightGluing
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalEntropy
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalLower
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalMaximizer
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalUniqueness
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalUpperLLN
public import PaperLib.Combinatorics.Tiling.Lozenge.KasteleynCorrelation
public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension

import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.SurfaceTensionConvexity
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Exponential Upper Bound for Bad Boundary-Height Fibers in Lozenge Tilings

This module proves an unconditional exponential upper bound on the cardinality of dimer coverings
whose height functions agree with a fixed exterior profile `H₀` outside a compact subset `K ⊆ R`
and deviate by more than `ε` from a variational entropy maximizer `H_star` somewhere in `D`,
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exponential bad-fiber bound (`exists_bad_fiber_exp_upper_bound`)**: whenever `H_star` has a
   strict variational entropy gap `γ > 0` against all admissible extensions deviating by at least
   `ε / 4` on `closure R`, the number of bad dimer coverings in any fixed exterior-height fiber is
   bounded by `exp (n² (lozengeEntropy R H_star - γ / 2))` for all sufficiently large `n` and
   sufficiently small boundary geometric/height tolerances `r_bd, η_bd > 0`.
2. **Concrete hexagon witness (`exists_bad_fiber_exp_upper_bound_continuumUnitHexagon`)**:
   instantiates the bound on `continuumUnitHexagon` with `hexagonLowerWitness` and its unique
   entropy maximizer.
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Combinatorics.Grid Filter MeasureTheory Real Set SimpleGraph Topology

/-! ### 1. Private Helpers on Discrete Heights, Walks, and Compatibility -/

private lemma nonempty_frontier_of_isOpen_isBounded {R : Set (ℝ × ℝ)}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty) :
    (frontier R).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hclopen : IsClopen R :=
    ⟨by rw [← frontier_subset_iff_isClosed, hempty]; exact empty_subset R, hopen⟩
  have huniv : R = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hne_R.ne_empty
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ℝ × ℝ)
  have h := hC (huniv.symm ▸ mem_univ (max C 0 + 1, (0 : ℝ)))
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at h
  simp only [Real.norm_eq_abs, abs_zero] at h
  have hge : max C 0 + 1 ≤ max |max C 0 + 1| 0 := (le_abs_self _).trans (le_max_left _ _)
  linarith [le_max_left C 0]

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
      rw [mem_blueTriangleVertices]; exact Or.inr (Or.inr (Prod.ext (by simp) (by simp)))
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
    rcases htri with ⟨t, ht, hu', hw'⟩ | ⟨t, ht, hu', hw'⟩ <;> rw [← hnorm]
    · exact (hH.1 t ht).abs_sub_le_triangularRealNorm_of_adj
        (Finset.mem_coe.mpr hu') (Finset.mem_coe.mpr hw') hadj
    · exact (hH.2 t ht).abs_sub_le_triangularRealNorm_of_adj
        (Finset.mem_coe.mpr hu') (Finset.mem_coe.mpr hw') hadj
  exact ⟨by exact_mod_cast hreal, hw_mem⟩

private lemma isDiscreteHeightOn_of_interior_subset {D : LozengeDomain} {H : (ℤ × ℤ) → ℤ}
    {S : Set (ℤ × ℤ)} (hH : IsDomainHeight D H) (hS : ∀ u ∈ S, D.IsInteriorVertex u) :
    IsDiscreteHeightOn S H := by
  rw [isDomainHeight_iff] at hH; rw [isDiscreteHeightOn_iff]
  intro v hv
  have hint := hS v hv
  have hstep : ∀ d : ℤ × ℤ, triangularNorm d = 1 →
      discreteAsymGauge d = 1 → discreteAsymGauge (-d) = 0 →
      v + d ∈ S → H (v + d) - H v = 0 ∨ H (v + d) - H v = 1 := fun d hn hd1 hd0 _ ↦ by
    have hadj : triangularLatticeGraph.Adj v (v + d) := by
      rw [triangularLatticeGraph_adj, triangularDist_def, sub_add_cancel_left, triangularNorm_neg]
      exact hn
    have htri := (exists_triangle_of_isInteriorVertex_adj hint hadj).1
    have h1r : (H (v + d) : ℝ) - (H v : ℝ) ≤ ((discreteAsymGauge ((v + d) - v) : ℤ) : ℝ) := by
      rw [discreteAsymGauge_cast_eq_asymmetricSlopeGauge]
      rcases htri with ⟨t, ht, hv', hvd'⟩ | ⟨t, ht, hv', hvd'⟩
      · exact (hH.1 t ht).sub_le_asymmetricSlopeGauge_of_adj
          (Finset.mem_coe.mpr hvd') (Finset.mem_coe.mpr hv') hadj.symm
      · exact (hH.2 t ht).sub_le_asymmetricSlopeGauge_of_adj
          (Finset.mem_coe.mpr hvd') (Finset.mem_coe.mpr hv') hadj.symm
    have h2r : (H v : ℝ) - (H (v + d) : ℝ) ≤ ((discreteAsymGauge (v - (v + d)) : ℤ) : ℝ) := by
      rw [discreteAsymGauge_cast_eq_asymmetricSlopeGauge]
      rcases htri with ⟨t, ht, hv', hvd'⟩ | ⟨t, ht, hv', hvd'⟩
      · exact (hH.1 t ht).sub_le_asymmetricSlopeGauge_of_adj
          (Finset.mem_coe.mpr hv') (Finset.mem_coe.mpr hvd') hadj
      · exact (hH.2 t ht).sub_le_asymmetricSlopeGauge_of_adj
          (Finset.mem_coe.mpr hv') (Finset.mem_coe.mpr hvd') hadj
    rw [add_sub_cancel_left, hd1] at h1r; rw [sub_add_cancel_left, hd0] at h2r
    have h1 : H (v + d) - H v ≤ 1 := by exact_mod_cast h1r
    have h2 : H v - H (v + d) ≤ 0 := by exact_mod_cast h2r
    omega
  exact ⟨hstep (1, 0) (by decide) discreteAsymGauge_one_zero discreteAsymGauge_neg_one_zero,
    hstep (0, -1) (by decide) discreteAsymGauge_zero_neg_one discreteAsymGauge_zero_one,
    hstep (1, 1) (by decide) discreteAsymGauge_one_one discreteAsymGauge_neg_one_neg_one⟩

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
        by_contra hnot; exact hx (LozengeDomain.mem_boundaryVertices.mpr ⟨hu, hnot⟩)
      have ⟨hstep, hy⟩ := abs_sub_le_one_of_isDomainHeight_isInteriorVertex hH hint hadj
      rcases ih hy with hle | ⟨b, q', hb, hHb, hqlen⟩
      · left
        have htri : |H x - H z| ≤ |H x - H y| + |H y - H z| := by
          simpa [sub_add_sub_cancel] using abs_add_le (H x - H y) (H y - H z)
        simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega
      · right
        refine ⟨b, q', hb, ?_, by simp only [Walk.length_cons]; omega⟩
        have htri : |H x - H b| ≤ |H x - H y| + |H y - H b| := by
          simpa [sub_add_sub_cancel] using abs_add_le (H x - H y) (H y - H b)
        have hsub : (Walk.cons hadj q).length - q'.length = (q.length - q'.length) + 1 := by
          simp only [Walk.length_cons]; omega
        rw [hsub, Nat.cast_add, Nat.cast_one]; omega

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
      _ ≤ _ := by linarith
  · rcases walk_hit_boundary_or_height_bound hH q₁.reverse hv with
      hrev | ⟨b₂, q₂, hb₂, hHb₂, hq₂_le⟩
    · rw [Walk.length_reverse] at hrev
      have htri : |H u - H v| ≤ (triangularDist u v : ℤ) := by
        have habs : |H u - H v| ≤ |H u - H b₁| + |H b₁ - H v| := by
          simpa [sub_add_sub_cancel] using abs_add_le (H u - H b₁) (H b₁ - H v)
        rw [abs_sub_comm (H b₁) (H v)] at habs; rw [← hp]; omega
      have hcast : |(H u : ℝ) - (H v : ℝ)| ≤ (triangularDist u v : ℝ) := by exact_mod_cast htri
      calc |(n : ℝ)⁻¹ * (H u : ℝ) - (n : ℝ)⁻¹ * (H v : ℝ)|
          = (n : ℝ)⁻¹ * |(H u : ℝ) - (H v : ℝ)| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hn_nn]
        _ ≤ (n : ℝ)⁻¹ * (triangularDist u v : ℝ) := mul_le_mul_of_nonneg_left hcast hn_nn
        _ = triangularRealNorm ((n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal v) :=
            rescaled_triangularDist_eq u v
        _ ≤ _ := by linarith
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
        have he1 := hbd_err b₁ hb₁; have he2 := hbd_err b₂ hb₂
        have ha := abs_add_le ((n : ℝ)⁻¹ * (H b₁ : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b₁))
          (H_star ((n : ℝ)⁻¹ • toShiftedReal b₁) - (n : ℝ)⁻¹ * (H b₂ : ℝ))
        have hb' := abs_add_le
          (H_star ((n : ℝ)⁻¹ • toShiftedReal b₁) - H_star ((n : ℝ)⁻¹ • toShiftedReal b₂))
          (H_star ((n : ℝ)⁻¹ • toShiftedReal b₂) - (n : ℝ)⁻¹ * (H b₂ : ℝ))
        simp only [sub_add_sub_cancel] at ha hb'
        rw [abs_sub_comm (H_star ((n : ℝ)⁻¹ • toShiftedReal b₂))] at hb'
        linarith
      have ha := abs_add_le ((n : ℝ)⁻¹ * (H u : ℝ) - (n : ℝ)⁻¹ * (H b₁ : ℝ))
        ((n : ℝ)⁻¹ * (H b₁ : ℝ) - (n : ℝ)⁻¹ * (H v : ℝ))
      have hb' := abs_add_le ((n : ℝ)⁻¹ * (H b₁ : ℝ) - (n : ℝ)⁻¹ * (H b₂ : ℝ))
        ((n : ℝ)⁻¹ * (H b₂ : ℝ) - (n : ℝ)⁻¹ * (H v : ℝ))
      simp only [sub_add_sub_cancel] at ha hb'
      rw [abs_sub_comm ((n : ℝ)⁻¹ * (H b₂ : ℝ))] at hb'
      have hsum_nat : ((p.length - q₁.length : ℕ) : ℝ) + (q₂.length : ℝ) +
          ((q₁.length - q₂.length : ℕ) : ℝ) = (triangularDist u v : ℝ) := by
        rw [← hp]
        exact_mod_cast (show (p.length - q₁.length) + q₂.length + (q₁.length - q₂.length) =
          p.length by omega)
      rw [← rescaled_triangularDist_eq u v, ← hsum_nat, mul_add, mul_add]
      linarith

private lemma isHeightCompatible_congr_on_vertices {D : LozengeDomain} {M : DimerCovering D}
    {H₁ H₂ : (ℤ × ℤ) → ℤ} (heq : ∀ v ∈ D.vertices, H₁ v = H₂ v)
    (h : D.IsHeightCompatible M H₁) : D.IsHeightCompatible M H₂ := by
  rw [LozengeDomain.isHeightCompatible_iff] at h ⊢
  intro w
  have hw := fun u hu ↦ heq u (D.subset_vertices_of_mem_white w.2 hu)
  have hb := fun u hu ↦ heq u (D.subset_vertices_of_mem_blue (M.1 w).2 hu)
  have e0 := hw w.1 (mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl)))
  have e1 := hw (w.1.1, w.1.2 - 1) (mem_whiteTriangleVertices.mpr (Or.inl rfl))
  have e2 := hw (w.1.1 + 1, w.1.2) (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl)))
  rw [isLozengeHeightCompatible_def]
  rcases (isLozengeHeightCompatible_def w.1 (M.1 w).1 H₁).mp (h w) with
    ⟨hbm, a1, a2, a3⟩ | ⟨hbm, a1, a2, a3⟩ | ⟨hbm, a1, a2, a3⟩
  · have e3 := hb (w.1.1 + 1, w.1.2 + 1)
      (by rw [hbm]; exact mem_blueTriangleVertices.mpr (Or.inr (Or.inr rfl)))
    exact Or.inl ⟨hbm, by omega, by omega, by omega⟩
  · have e3 := hb (w.1.1 + 1, w.1.2 - 1)
      (by rw [hbm]; exact mem_blueTriangleVertices.mpr (Or.inr (Or.inl rfl)))
    exact Or.inr (Or.inl ⟨hbm, by omega, by omega, by omega⟩)
  · have e3 := hb (w.1.1 - 1, w.1.2 - 1)
      (by rw [hbm]; exact mem_blueTriangleVertices.mpr (Or.inl rfl))
    exact Or.inr (Or.inr ⟨hbm, by omega, by omega, by omega⟩)

/-! ### 2. Extensions, Compactness of Bad Profiles, and Entropy Monotonicity -/

private noncomputable def extendCl (R : Set (ℝ × ℝ)) (f : C(closure R, ℝ)) : (ℝ × ℝ) → ℝ := by
  classical
  exact fun u ↦ if hu : u ∈ closure R then f ⟨u, hu⟩ else 0

private lemma extendCl_of_mem {R : Set (ℝ × ℝ)} (f : C(closure R, ℝ)) {u : ℝ × ℝ}
    (hu : u ∈ closure R) : extendCl R f u = f ⟨u, hu⟩ := by
  classical
  simp [extendCl, hu]

private lemma isAdmissibleHeight_subset {U R : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ}
    (hUR : U ⊆ R) (hH : IsAdmissibleHeight R H) : IsAdmissibleHeight U H := by
  rw [isAdmissibleHeight_iff] at hH ⊢
  exact ⟨fun u hu v hv ↦ hH.1 u (closure_mono hUR hu) v (closure_mono hUR hv),
    ae_restrict_of_ae_restrict_of_subset hUR hH.2⟩

private lemma lozengeEntropy_mono_subset {U R : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ}
    (hbdd : Bornology.IsBounded R) (hUR : U ⊆ R) :
    lozengeEntropy U H ≤ lozengeEntropy R H := by
  rw [lozengeEntropy_def, lozengeEntropy_def]
  exact setIntegral_mono_set (integrableOn_lozengeSurfaceTension_gradientPair hbdd H)
    (Eventually.of_forall fun _ ↦ lozengeSurfaceTension_nonneg _) (Eventually.of_forall hUR)

private noncomputable def discreteMcShaneFun {R : Set (ℝ × ℝ)} {D : LozengeDomain}
    (hD_ne : D.vertices.Nonempty) (n : ℕ) (H : (ℤ × ℤ) → ℤ) (x : closure R) : ℝ :=
  D.vertices.inf' hD_ne fun u ↦
    (n : ℝ)⁻¹ * (H u : ℝ) + triangularRealNorm (x.1 - (n : ℝ)⁻¹ • toShiftedReal u)

private lemma discreteMcShaneFun_abs_sub_le {R : Set (ℝ × ℝ)} {D : LozengeDomain}
    (hD_ne : D.vertices.Nonempty) (n : ℕ) (H : (ℤ × ℤ) → ℤ) (x y : closure R) :
    |discreteMcShaneFun hD_ne n H x - discreteMcShaneFun hD_ne n H y| ≤
      triangularRealNorm (x.1 - y.1) := by
  have hle : ∀ a b : closure R,
      discreteMcShaneFun hD_ne n H a - discreteMcShaneFun hD_ne n H b ≤
        triangularRealNorm (a.1 - b.1) := by
    intro a b
    suffices discreteMcShaneFun hD_ne n H a - triangularRealNorm (a.1 - b.1) ≤
        discreteMcShaneFun hD_ne n H b by linarith
    refine Finset.le_inf' hD_ne _ fun u hu ↦ ?_
    have h1 : discreteMcShaneFun hD_ne n H a ≤ (n : ℝ)⁻¹ * (H u : ℝ) +
        triangularRealNorm (a.1 - (n : ℝ)⁻¹ • toShiftedReal u) :=
      Finset.inf'_le (f := fun u ↦ (n : ℝ)⁻¹ * (H u : ℝ) +
        triangularRealNorm (a.1 - (n : ℝ)⁻¹ • toShiftedReal u)) hu
    have h2 : triangularRealNorm (a.1 - (n : ℝ)⁻¹ • toShiftedReal u) ≤
        triangularRealNorm (a.1 - b.1) +
          triangularRealNorm (b.1 - (n : ℝ)⁻¹ • toShiftedReal u) := by
      simpa [sub_add_sub_cancel] using
        triangularRealNorm_add_le (a.1 - b.1) (b.1 - (n : ℝ)⁻¹ • toShiftedReal u)
    linarith
  rw [abs_le]
  refine ⟨?_, hle x y⟩
  have := hle y x
  rw [show y.1 - x.1 = -(x.1 - y.1) by abel, triangularRealNorm_neg] at this
  linarith

private noncomputable def discreteMcShaneCl {R : Set (ℝ × ℝ)} {D : LozengeDomain}
    (hD_ne : D.vertices.Nonempty) (n : ℕ) (H : (ℤ × ℤ) → ℤ) : C(closure R, ℝ) :=
  ⟨discreteMcShaneFun hD_ne n H,
    (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ by
      rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
      exact_mod_cast (discreteMcShaneFun_abs_sub_le hD_ne n H x y).trans
        (triangularRealNorm_le_two_mul_norm (x.1 - y.1))).continuous⟩

private lemma discreteMcShaneCl_close {R : Set (ℝ × ℝ)} {H_star : (ℝ × ℝ) → ℝ}
    (hstar : IsAdmissibleHeight R H_star) {D : LozengeDomain} (hD_ne : D.vertices.Nonempty)
    {n : ℕ} {H : (ℤ × ℤ) → ℤ} {η : ℝ} (hη : 0 ≤ η) (hH : IsDomainHeight D H)
    (hsub : ∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∈ closure R)
    (hbd_err : ∀ b ∈ D.boundaryVertices,
      |(n : ℝ)⁻¹ * (H b : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b)| ≤ η)
    {u : ℤ × ℤ} (hu : u ∈ D.vertices) :
    |discreteMcShaneCl hD_ne n H ⟨(n : ℝ)⁻¹ • toShiftedReal u, hsub u hu⟩ -
      (n : ℝ)⁻¹ * (H u : ℝ)| ≤ 2 * η := by
  have hup : discreteMcShaneFun hD_ne n H ⟨(n : ℝ)⁻¹ • toShiftedReal u, hsub u hu⟩ ≤
      (n : ℝ)⁻¹ * (H u : ℝ) := by
    have hle : discreteMcShaneFun hD_ne n H ⟨(n : ℝ)⁻¹ • toShiftedReal u, hsub u hu⟩ ≤
        (n : ℝ)⁻¹ * (H u : ℝ) +
          triangularRealNorm ((n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal u) :=
      Finset.inf'_le (f := fun v ↦ (n : ℝ)⁻¹ * (H v : ℝ) +
        triangularRealNorm ((n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal v)) hu
    simpa only [sub_self, triangularRealNorm_zero, add_zero] using hle
  have hlo : (n : ℝ)⁻¹ * (H u : ℝ) - 2 * η ≤
      discreteMcShaneFun hD_ne n H ⟨(n : ℝ)⁻¹ • toShiftedReal u, hsub u hu⟩ := by
    refine Finset.le_inf' hD_ne _ fun v hv ↦ ?_
    have hdiff := (abs_le.mp (rescaled_abs_sub_le_triangularRealNorm_add_two_eta
      hstar hη hH hsub hbd_err hu hv)).2
    linarith
  change |discreteMcShaneFun hD_ne n H ⟨(n : ℝ)⁻¹ • toShiftedReal u, hsub u hu⟩ - _| ≤ _
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma isCompact_boundedTriangularLipschitz {R : Set (ℝ × ℝ)}
    (w₀ : closure R) (M : ℝ) :
    IsCompact {f : C(closure R, ℝ) |
      (∀ u v : closure R, |f u - f v| ≤ triangularRealNorm (u.1 - v.1)) ∧ |f w₀| ≤ M} := by
  let S : Set C(closure R, ℝ) :=
    {f | (∀ u v : closure R, |f u - f v| ≤ triangularRealNorm (u.1 - v.1)) ∧ |f w₀| ≤ M}
  let P : Set (closure R → ℝ) :=
    {g | (∀ u v : closure R, |g u - g v| ≤ triangularRealNorm (u.1 - v.1)) ∧ |g w₀| ≤ M}
  have himg : ContinuousMap.toFun '' S = P := by
    ext g; simp only [mem_image, S, P, mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · rintro ⟨hlip_tri, hbd⟩
      have hlip : LipschitzWith 2 g := by
        refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
        rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
        exact_mod_cast (hlip_tri u v).trans (triangularRealNorm_le_two_mul_norm (u.1 - v.1))
      exact ⟨⟨g, hlip.continuous⟩, ⟨hlip_tri, hbd⟩, rfl⟩
  have hP_closed : IsClosed P := by
    have h1 : IsClosed
        {g : closure R → ℝ | ∀ u v : closure R, |g u - g v| ≤ triangularRealNorm (u.1 - v.1)} := by
      simp_rw [ofPred_forall]
      exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
        isClosed_le (((continuous_apply u).sub (continuous_apply v)).abs) continuous_const
    exact h1.inter (isClosed_le (continuous_apply w₀).abs continuous_const)
  have hP_sub : P ⊆ Set.pi Set.univ fun u : closure R ↦
      Icc (-M - triangularRealNorm (u.1 - w₀.1)) (M + triangularRealNorm (u.1 - w₀.1)) := by
    intro g hg u _
    have hstep := abs_le.mp (hg.1 u w₀); have hw := abs_le.mp hg.2
    exact ⟨by linarith, by linarith⟩
  have hS1 : IsCompact (ContinuousMap.toFun '' S) := by
    rw [himg]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hP_closed hP_sub
  have hS2 : Equicontinuous ((↑) : S → closure R → ℝ) := by
    intro u; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / 2, by positivity, fun v hv f ↦ ?_⟩
    have htri := f.2.1 v u; have hnorm := triangularRealNorm_le_two_mul_norm (v.1 - u.1)
    rw [Real.dist_eq, abs_sub_comm]; rw [Subtype.dist_eq, dist_eq_norm] at hv; linarith
  exact ArzelaAscoli.isCompact_of_equicontinuous S hS1 hS2

private lemma isCompact_badAdmissibleSet {R : Set (ℝ × ℝ)} {h H_star : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hstar_mem : H_star ∈ admissibleExtensions R h) (c : ℝ) :
    IsCompact {f : C(closure R, ℝ) |
      extendCl R f ∈ admissibleExtensions R h ∧ ∃ z : closure R, c ≤ |f z - H_star z.1|} := by
  have : CompactSpace (closure R) := isCompact_iff_compactSpace.mp hbdd.isCompact_closure
  have hcomp_adm : IsCompact (admissibleContinuousMapSet R h) :=
    isCompact_admissibleContinuousMapSet_of_isOpen_nonempty hopen hne_R hbdd h
  have hsub : {f : C(closure R, ℝ) |
      extendCl R f ∈ admissibleExtensions R h ∧ ∃ z : closure R, c ≤ |f z - H_star z.1|} ⊆
      admissibleContinuousMapSet R h := by
    rintro f ⟨hf_adm, _⟩; rw [mem_admissibleContinuousMapSet]
    refine ⟨fun u v ↦ ?_, fun w hw ↦ ?_⟩
    · have := hf_adm.1.1 u.1 u.2 v.1 v.2
      rwa [extendCl_of_mem f u.2, extendCl_of_mem f v.2] at this
    · have := hf_adm.2 w.1 hw; rwa [extendCl_of_mem f w.2] at this
  refine hcomp_adm.of_isClosed_subset (IsSeqClosed.isClosed ?_) hsub
  intro f_n f hf_mem htend
  have hunif : TendstoUniformlyOn (fun n ↦ extendCl R (f_n n)) (extendCl R f) atTop (closure R)
    := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have heq1 : (fun i (x : closure R) ↦ extendCl R (f_n i) x.1) = fun i x ↦ f_n i x :=
      funext fun i ↦ funext fun x ↦ extendCl_of_mem (f_n i) x.2
    have heq2 : (extendCl R f) ∘ ((↑) : closure R → ℝ × ℝ) = ⇑f :=
      funext fun u ↦ extendCl_of_mem f u.2
    rw [heq1, heq2]; exact ContinuousMap.tendsto_iff_tendstoUniformly.mp htend
  refine ⟨mem_admissibleExtensions_of_tendstoUniformlyOn hopen (fun n ↦ (hf_mem n).1) hunif, ?_⟩
  choose z_n hz_n using fun n ↦ (hf_mem n).2
  obtain ⟨z_lim, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (z_n n))
  refine ⟨z_lim, ?_⟩
  have hfn_z : Tendsto (fun k ↦ f_n (φ k) (z_n (φ k))) atTop (𝓝 (f z_lim)) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (htend.comp hφ_mono.tendsto_atTop)
      (δ / 2) (half_pos hδ)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp ((f.continuous.tendsto z_lim).comp hφ_tend)
      (δ / 2) (half_pos hδ)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have h1 : dist (f_n (φ k) (z_n (φ k))) (f (z_n (φ k))) < δ / 2 :=
      (ContinuousMap.dist_apply_le_dist _).trans_lt (hK₁ k ((le_max_left _ _).trans hk))
    have h2 : dist (f (z_n (φ k))) (f z_lim) < δ / 2 := hK₂ k ((le_max_right _ _).trans hk)
    linarith [dist_triangle (f_n (φ k) (z_n (φ k))) (f (z_n (φ k))) (f z_lim)]
  have hstar_z : Tendsto (fun k ↦ H_star (z_n (φ k)).1) atTop (𝓝 (H_star z_lim.1)) :=
    (hstar_mem.1.continuousOn_closure.domRestrict.tendsto z_lim).comp hφ_tend
  exact ge_of_tendsto' (hfn_z.sub hstar_z).abs fun k ↦ hz_n (φ k)

/-! ### 3. Local Asymmetric Gauge Bound, Admissibility, and Compactness Cover -/

private lemma gradientPair_mem_closedSlopeTriangle_of_local_asymmetricSlopeGauge
    {R : Set (ℝ × ℝ)} (hopen : IsOpen R) {H : (ℝ × ℝ) → ℝ}
    (hLip : ∀ u ∈ closure R, ∀ v ∈ closure R, |H u - H v| ≤ triangularRealNorm (u - v))
    (hlocal : ∀ z ∈ R, ∃ r > 0,
      ∀ x ∈ Ioo (z.1 - r) (z.1 + r) ×ˢ Ioo (z.2 - r) (z.2 + r),
      ∀ y ∈ Ioo (z.1 - r) (z.1 + r) ×ˢ Ioo (z.2 - r) (z.2 + r),
        H x - H y ≤ asymmetricSlopeGauge (x - y)) :
    ∀ᵐ z ∂(volume.restrict R), gradientPair H z ∈ closedSlopeTriangle := by
  have hLip2 : LipschitzOnWith 2 H (closure R) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact_mod_cast (hLip u hu v hv).trans (triangularRealNorm_le_two_mul_norm (u - v))
  obtain ⟨G, hG_lip, hHG⟩ := hLip2.extend_real
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hdiff_ae : ∀ᵐ z ∂(volume.restrict R), DifferentiableAt ℝ H z := by
    have hG_ae : ∀ᵐ z ∂(volume.restrict R), DifferentiableAt ℝ G z :=
      ae_restrict_of_ae (hG_lip.ae_differentiableAt_of_real (μ := volume))
    filter_upwards [hG_ae, ae_restrict_mem hopen.measurableSet] with z hdiff hz
    have heq : H =ᶠ[𝓝 z] G := by
      filter_upwards [hopen.mem_nhds hz] with x hx; exact hHG (subset_closure hx)
    exact heq.differentiableAt_iff.mpr hdiff
  filter_upwards [hdiff_ae, ae_restrict_mem hopen.measurableSet] with z hdiff hz
  obtain ⟨r, hr_pos, hbox⟩ := hlocal z hz
  have hQ_open : IsOpen (Ioo (z.1 - r) (z.1 + r) ×ˢ Ioo (z.2 - r) (z.2 + r)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hzQ : z ∈ Ioo (z.1 - r) (z.1 + r) ×ˢ Ioo (z.2 - r) (z.2 + r) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hdir : ∀ d : ℝ × ℝ, fderiv ℝ H z d ≤ asymmetricSlopeGauge d := by
    intro d
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (H (z + t • d) - H z))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ H z d)) := by
      refine hdiff.hasFDerivAt.hasFDerivWithinAt.lim (s := Set.univ)
        (by simpa using hid.smul_const d) (Eventually.of_forall fun _ ↦ trivial) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have hmem_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        z + t • d ∈ Ioo (z.1 - r) (z.1 + r) ×ˢ Ioo (z.2 - r) (z.2 + r) := by
      have hcont : Continuous (fun t : ℝ ↦ z + t • d) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
        (hQ_open.mem_nhds (by simpa using hzQ))
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin, hmem_ev] with t (ht : 0 < t) htd
    have hstep := hbox (z + t • d) htd z hzQ
    rw [add_sub_cancel_left] at hstep
    rw [smul_eq_mul]
    exact (inv_mul_le_iff₀ ht).mpr (hstep.trans_eq (asymmetricSlopeGauge_smul_of_nonneg ht.le d))
  have hx_pos := hdir (1, 0); have hx_neg := hdir (-1, 0)
  have hs_pos := hdir (0, 1); have hs_neg := hdir (0, -1); have hxs_neg := hdir (-1, -1)
  simp only [asymmetricSlopeGauge_def] at hx_pos hx_neg hs_pos hs_neg hxs_neg
  have hneg10 : (-1, (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  have hneg01 : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hneg11 : ((-1 : ℝ), (-1 : ℝ)) = -((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hneg10, map_neg] at hx_neg; rw [hneg01, map_neg] at hs_neg
  rw [hneg11, map_sub, map_neg] at hxs_neg
  norm_num at hx_pos hx_neg hs_pos hs_neg hxs_neg
  rw [mem_closedSlopeTriangle, gradientPair_fst, gradientPair_snd]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma tendsto_rescaled_floor {n : ℕ → ℕ}
    (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop) (x : ℝ × ℝ) :
    Tendsto (fun k ↦ ((n k : ℝ)⁻¹ •
      toShiftedReal (⌊(n k : ℝ) * x.1 + 1 / 2⌋, ⌊(n k : ℝ) * x.2⌋))) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hn.eventually_gt_atTop (1 / ε))
  refine ⟨K, fun k hk ↦ ?_⟩
  have hnk_gt : 1 / ε < (n k : ℝ) := hK k hk
  have hnk_pos : (0 : ℝ) < (n k : ℝ) := lt_trans (by positivity) hnk_gt
  have hinv_lt : (n k : ℝ)⁻¹ < ε := by
    rw [inv_lt_comm₀ hnk_pos hε]; simpa [one_div] using hnk_gt
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst, toShiftedReal_snd]
  have hf1_le := Int.floor_le ((n k : ℝ) * x.1 + 1 / 2)
  have hf1_lt := Int.lt_floor_add_one ((n k : ℝ) * x.1 + 1 / 2)
  have hf2_le := Int.floor_le ((n k : ℝ) * x.2)
  have hf2_lt := Int.lt_floor_add_one ((n k : ℝ) * x.2)
  refine max_lt ?_ ?_
  · have hnum : |(⌊(n k : ℝ) * x.1 + 1 / 2⌋ : ℝ) - 1 / 2 - (n k : ℝ) * x.1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have heq : (n k : ℝ)⁻¹ * ((⌊(n k : ℝ) * x.1 + 1 / 2⌋ : ℝ) - 1 / 2) - x.1 =
        (n k : ℝ)⁻¹ * ((⌊(n k : ℝ) * x.1 + 1 / 2⌋ : ℝ) - 1 / 2 - (n k : ℝ) * x.1) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hnk_pos)]
    calc (n k : ℝ)⁻¹ * |(⌊(n k : ℝ) * x.1 + 1 / 2⌋ : ℝ) - 1 / 2 - (n k : ℝ) * x.1|
        ≤ (n k : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hnk_pos.le)
      _ < ε := by linarith
  · have hnum : |(⌊(n k : ℝ) * x.2⌋ : ℝ) - (n k : ℝ) * x.2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have heq : (n k : ℝ)⁻¹ * (⌊(n k : ℝ) * x.2⌋ : ℝ) - x.2 =
        (n k : ℝ)⁻¹ * ((⌊(n k : ℝ) * x.2⌋ : ℝ) - (n k : ℝ) * x.2) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hnk_pos)]
    calc (n k : ℝ)⁻¹ * |(⌊(n k : ℝ) * x.2⌋ : ℝ) - (n k : ℝ) * x.2|
        ≤ (n k : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hnk_pos.le)
      _ < ε := by linarith

private lemma box_sub_le_asymmetricSlopeGauge_of_subseq
    {R K : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hconn : IsPreconnected R)
    (hx₀ : x₀ ∈ R) (hK_comp : IsCompact K) (hKR : K ⊆ R) (hx₀K : x₀ ∈ K)
    {n : ℕ → ℕ} {D : ℕ → LozengeDomain} {H : ℕ → (ℤ × ℤ) → ℤ}
    {g : ℕ → C(closure R, ℝ)} {g_lim : C(closure R, ℝ)}
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hn_ge : ∀ k, k + 1 ≤ n k)
    (hD_sub : ∀ k, ∀ v ∈ (D k).vertices, (n k : ℝ)⁻¹ • toShiftedReal v ∈ closure R)
    (hbd_in : ∀ k, ∀ b ∈ (D k).boundaryVertices, ∃ w ∈ frontier R,
      Dist.dist ((n k : ℝ)⁻¹ • toShiftedReal b) w < 1 / ((k : ℝ) + 1))
    (hv₀ : ∀ k, (⌊(n k : ℝ) * x₀.1 + 1 / 2⌋, ⌊(n k : ℝ) * x₀.2⌋) ∈ (D k).vertices)
    (hH_dom : ∀ k, IsDomainHeight (D k) (H k))
    (hg_close : ∀ k, ∀ u (hu : u ∈ (D k).vertices),
      |g k ⟨(n k : ℝ)⁻¹ • toShiftedReal u, hD_sub k u hu⟩ -
        (n k : ℝ)⁻¹ * (H k u : ℝ)| ≤ 2 / ((k : ℝ) + 1))
    (hg_tend : Tendsto (fun j ↦ g (φ j)) atTop (𝓝 g_lim))
    {z : ℝ × ℝ} {r : ℝ}
    (hclQ_sub : Icc (z.1 - r) (z.1 + r) ×ˢ Icc (z.2 - r) (z.2 + r) ⊆ R) :
    ∀ x ∈ Ioo (z.1 - r) (z.1 + r) ×ˢ Ioo (z.2 - r) (z.2 + r),
    ∀ y ∈ Ioo (z.1 - r) (z.1 + r) ×ˢ Ioo (z.2 - r) (z.2 + r),
      extendCl R g_lim x - extendCl R g_lim y ≤ asymmetricSlopeGauge (x - y) := by
  classical
  have : CompactSpace (closure R) := isCompact_iff_compactSpace.mp hbdd.isCompact_closure
  let clQ : Set (ℝ × ℝ) := Icc (z.1 - r) (z.1 + r) ×ˢ Icc (z.2 - r) (z.2 + r)
  obtain ⟨U', r', hr'_pos, _, _, hK'U', _, _, _, hdich⟩ :=
    exists_interior_connected_dichotomy hopen hbdd hconn hx₀
      (hK_comp.union (isCompact_Icc.prod isCompact_Icc)) (union_subset hKR hclQ_sub) (Or.inl hx₀K)
  intro x hx y hy
  have hxR : x ∈ R := hclQ_sub ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hyR : y ∈ R := hclQ_sub ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩
  rw [extendCl_of_mem g_lim (subset_closure hxR), extendCl_of_mem g_lim (subset_closure hyR)]
  let u_seq : ℕ → ℤ × ℤ := fun j ↦ (⌊(n (φ j) : ℝ) * x.1 + 1 / 2⌋, ⌊(n (φ j) : ℝ) * x.2⌋)
  let v_seq : ℕ → ℤ × ℤ := fun j ↦ (⌊(n (φ j) : ℝ) * y.1 + 1 / 2⌋, ⌊(n (φ j) : ℝ) * y.2⌋)
  have hnφ_tend : Tendsto (fun j ↦ (n (φ j) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ by
      have h1 : j ≤ φ j := hφ_mono.id_le j; have h2 := hn_ge (φ j)
      exact_mod_cast (show j ≤ n (φ j) by omega)) tendsto_natCast_atTop_atTop
  have hφ_real_tend : Tendsto (fun j ↦ ((φ j : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ by
      have h1 : j ≤ φ j := hφ_mono.id_le j; exact_mod_cast (show j ≤ φ j + 1 by omega))
      tendsto_natCast_atTop_atTop
  have hu_tend := tendsto_rescaled_floor hnφ_tend x
  have hv_tend := tendsto_rescaled_floor hnφ_tend y
  have hQ_open : IsOpen (Ioo (z.1 - r) (z.1 + r) ×ˢ Ioo (z.2 - r) (z.2 + r)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hev_fill : ∀ᶠ j in atTop,
      u_seq j ∈ (D (φ j)).vertices ∧ v_seq j ∈ (D (φ j)).vertices ∧
      (n (φ j) : ℝ)⁻¹ * (H (φ j) (u_seq j) : ℝ) - (n (φ j) : ℝ)⁻¹ * (H (φ j) (v_seq j) : ℝ) ≤
        asymmetricSlopeGauge ((n (φ j) : ℝ)⁻¹ • toShiftedReal (u_seq j) -
          (n (φ j) : ℝ)⁻¹ • toShiftedReal (v_seq j)) := by
    have hev_r : ∀ᶠ j in atTop, 1 / ((φ j : ℝ) + 1) < r' / 2 := by
      filter_upwards [hφ_real_tend.eventually_gt_atTop (2 / r')] with j hj
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (φ j : ℝ) + 1) (by norm_num : (0 : ℝ) < 2)]
      have := (div_lt_iff₀ hr'_pos).mp hj; linarith
    have hev_4 : ∀ᶠ j in atTop, 4 < r' * (n (φ j) : ℝ) := by
      filter_upwards [hnφ_tend.eventually_gt_atTop (4 / r')] with j hj
      have := (div_lt_iff₀ hr'_pos).mp hj; linarith
    filter_upwards [hev_r, hev_4, hu_tend (hQ_open.mem_nhds hx),
      hv_tend (hQ_open.mem_nhds hy)] with j hjr hj4 hju hjv
    have hbd_j : ∀ b ∈ (D (φ j)).boundaryVertices, ∃ w ∈ frontier R,
        Dist.dist ((n (φ j) : ℝ)⁻¹ • toShiftedReal b) w < r' / 2 := fun b hb ↦ by
      obtain ⟨w, hw, hdw⟩ := hbd_in (φ j) b hb; exact ⟨w, hw, hdw.trans hjr⟩
    have hfill : ∀ u : ℤ × ℤ, (n (φ j) : ℝ)⁻¹ • toShiftedReal u ∈ U' →
        u ∈ (D (φ j)).vertices ∧ (D (φ j)).IsInteriorVertex u := by
      rcases hdich (n (φ j)) (D (φ j)) hj4 (hD_sub (φ j)) hbd_j with
        ⟨_, hall⟩ | ⟨hnot, _⟩
      · exact hall
      · exact absurd (hv₀ (φ j)) hnot
    have hnj_pos : (0 : ℝ) < (n (φ j) : ℝ) := by
      have hge1 : 1 ≤ n (φ j) := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (hn_ge (φ j))
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hge1)
    let Box : Set (ℤ × ℤ) :=
      Icc ⌈(n (φ j) : ℝ) * (z.1 - r) + 1 / 2⌉ ⌊(n (φ j) : ℝ) * (z.1 + r) + 1 / 2⌋ ×ˢ
      Icc ⌈(n (φ j) : ℝ) * (z.2 - r)⌉ ⌊(n (φ j) : ℝ) * (z.2 + r)⌋
    have hBox_clQ : ∀ w ∈ Box, (n (φ j) : ℝ)⁻¹ • toShiftedReal w ∈ clQ := by
      rintro w ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
      have h1l' : (n (φ j) : ℝ) * (z.1 - r) + 1 / 2 ≤ (w.1 : ℝ) :=
        (Int.le_ceil _).trans (by exact_mod_cast h1l)
      have h1u' : (w.1 : ℝ) ≤ (n (φ j) : ℝ) * (z.1 + r) + 1 / 2 :=
        (by exact_mod_cast h1u : (w.1 : ℝ) ≤ _).trans (Int.floor_le _)
      have h2l' : (n (φ j) : ℝ) * (z.2 - r) ≤ (w.2 : ℝ) :=
        (Int.le_ceil _).trans (by exact_mod_cast h2l)
      have h2u' : (w.2 : ℝ) ≤ (n (φ j) : ℝ) * (z.2 + r) :=
        (by exact_mod_cast h2u : (w.2 : ℝ) ≤ _).trans (Int.floor_le _)
      simp only [clQ, mem_prod, mem_Icc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        toShiftedReal_fst, toShiftedReal_snd]
      exact ⟨⟨(le_inv_mul_iff₀ hnj_pos).mpr (by linarith),
        (inv_mul_le_iff₀ hnj_pos).mpr (by linarith)⟩,
        ⟨(le_inv_mul_iff₀ hnj_pos).mpr (by linarith),
        (inv_mul_le_iff₀ hnj_pos).mpr (by linarith)⟩⟩
    have hBox_disc : IsDiscreteHeightOn Box (H (φ j)) :=
      isDiscreteHeightOn_of_interior_subset (hH_dom (φ j)) fun w hw ↦
        (hfill w (hK'U' (Or.inr (hBox_clQ w hw)))).2
    have hmem_box : ∀ w : ℤ × ℤ,
        (n (φ j) : ℝ)⁻¹ • toShiftedReal w ∈
          Ioo (z.1 - r) (z.1 + r) ×ˢ Ioo (z.2 - r) (z.2 + r) → w ∈ Box := by
      rintro w ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst,
        toShiftedReal_snd] at h1l h1u h2l h2u
      have := (lt_inv_mul_iff₀ hnj_pos).mp h1l; have := (inv_mul_lt_iff₀ hnj_pos).mp h1u
      have := (lt_inv_mul_iff₀ hnj_pos).mp h2l; have := (inv_mul_lt_iff₀ hnj_pos).mp h2u
      exact ⟨⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩,
        ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩⟩
    have hu_box := hmem_box (u_seq j) hju; have hv_box := hmem_box (v_seq j) hjv
    have hgauge_real : (H (φ j) (u_seq j) : ℝ) - (H (φ j) (v_seq j) : ℝ) ≤
        asymmetricSlopeGauge (toShiftedReal (u_seq j) - toShiftedReal (v_seq j)) := by
      rw [← discreteAsymGauge_cast_eq_asymmetricSlopeGauge]
      exact_mod_cast isDiscreteHeightOn_box_iff_sub_le_discreteAsymGauge.mp hBox_disc
        (u_seq j) hu_box (v_seq j) hv_box
    refine ⟨(hfill (u_seq j) (hK'U' (Or.inr (hBox_clQ _ hu_box)))).1,
      (hfill (v_seq j) (hK'U' (Or.inr (hBox_clQ _ hv_box)))).1, ?_⟩
    rw [← smul_sub, asymmetricSlopeGauge_smul_of_nonneg (inv_nonneg.mpr hnj_pos.le), ← mul_sub]
    exact mul_le_mul_of_nonneg_left hgauge_real (inv_nonneg.mpr hnj_pos.le)
  have hpt_tend : ∀ (w_seq : ℕ → ℤ × ℤ) (w : ℝ × ℝ) (hwR : w ∈ R),
      Tendsto (fun j ↦ (n (φ j) : ℝ)⁻¹ • toShiftedReal (w_seq j)) atTop (𝓝 w) →
      (∀ᶠ j in atTop, w_seq j ∈ (D (φ j)).vertices) →
      Tendsto (fun j ↦ (n (φ j) : ℝ)⁻¹ * (H (φ j) (w_seq j) : ℝ)) atTop
        (𝓝 (g_lim ⟨w, subset_closure hwR⟩)) := by
    intro w_seq w hwR hw_tend hw_mem
    rw [Metric.tendsto_atTop]; intro δ hδ
    let p_seq : ℕ → closure R := fun j ↦
      if h : (n (φ j) : ℝ)⁻¹ • toShiftedReal (w_seq j) ∈ closure R then ⟨_, h⟩
      else ⟨w, subset_closure hwR⟩
    have hp_tend : Tendsto p_seq atTop (𝓝 ⟨w, subset_closure hwR⟩) := by
      rw [tendsto_subtype_rng]
      refine hw_tend.congr' ?_
      filter_upwards [hw_tend (hopen.mem_nhds hwR)] with j hj
      have hcl : (n (φ j) : ℝ)⁻¹ • toShiftedReal (w_seq j) ∈ closure R := subset_closure hj
      simp only [p_seq, hcl, ↓reduceDIte]
    have hev_g : ∀ᶠ j in atTop, dist (g (φ j)) g_lim < δ / 3 := by
      obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hg_tend (δ / 3) (by positivity)
      exact eventually_atTop.mpr ⟨J₁, hJ₁⟩
    have hev_lim : ∀ᶠ j in atTop,
        dist (g_lim (p_seq j)) (g_lim ⟨w, subset_closure hwR⟩) < δ / 3 := by
      obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp
        ((g_lim.continuous.tendsto ⟨w, subset_closure hwR⟩).comp hp_tend) (δ / 3) (by positivity)
      exact eventually_atTop.mpr ⟨J₂, hJ₂⟩
    have hev_c : ∀ᶠ j in atTop, 2 / ((φ j : ℝ) + 1) < δ / 3 := by
      filter_upwards [hφ_real_tend.eventually_gt_atTop (6 / δ)] with j hj
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (φ j : ℝ) + 1) (by norm_num : (0 : ℝ) < 3)]
      have := (div_lt_iff₀ hδ).mp hj; linarith
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hev_g.and (hev_lim.and (hev_c.and hw_mem)))
    refine ⟨J, fun j hj ↦ ?_⟩
    obtain ⟨h1, h2, h3, hmem⟩ := hJ j hj
    have hcl := hD_sub (φ j) (w_seq j) hmem
    have hp_eq : p_seq j = ⟨(n (φ j) : ℝ)⁻¹ • toShiftedReal (w_seq j), hcl⟩ := by
      simp only [p_seq, hcl, ↓reduceDIte]
    rw [hp_eq] at h2
    have h4 : dist ((n (φ j) : ℝ)⁻¹ * (H (φ j) (w_seq j) : ℝ)) (g (φ j) ⟨_, hcl⟩) ≤
        2 / ((φ j : ℝ) + 1) := by
      rw [Real.dist_eq, abs_sub_comm]; exact hg_close (φ j) (w_seq j) hmem
    have h5 : dist (g (φ j) ⟨_, hcl⟩) (g_lim ⟨_, hcl⟩) < δ / 3 :=
      (ContinuousMap.dist_apply_le_dist _).trans_lt h1
    have ht1 := dist_triangle ((n (φ j) : ℝ)⁻¹ * (H (φ j) (w_seq j) : ℝ))
      (g (φ j) ⟨_, hcl⟩) (g_lim ⟨w, subset_closure hwR⟩)
    have ht2 := dist_triangle (g (φ j) ⟨_, hcl⟩) (g_lim ⟨_, hcl⟩) (g_lim ⟨w, subset_closure hwR⟩)
    linarith
  have hdiff_tend := (hpt_tend u_seq x hxR hu_tend (hev_fill.mono fun _ h ↦ h.1)).sub
    (hpt_tend v_seq y hyR hv_tend (hev_fill.mono fun _ h ↦ h.2.1))
  have hgauge_tend : Tendsto (fun j ↦ asymmetricSlopeGauge
      ((n (φ j) : ℝ)⁻¹ • toShiftedReal (u_seq j) - (n (φ j) : ℝ)⁻¹ • toShiftedReal (v_seq j)))
      atTop (𝓝 (asymmetricSlopeGauge (x - y))) := by
    have hcont : Continuous asymmetricSlopeGauge := by
      rw [show asymmetricSlopeGauge = fun v : ℝ × ℝ ↦ max 0 (max v.1 (v.1 - v.2)) from
        funext asymmetricSlopeGauge_def]
      exact continuous_const.max (continuous_fst.max (continuous_fst.sub continuous_snd))
    exact (hcont.tendsto (x - y)).comp (hu_tend.sub hv_tend)
  exact le_of_tendsto_of_tendsto hdiff_tend hgauge_tend (hev_fill.mono fun _ h ↦ h.2.2)

private lemma exists_admissible_limit_of_bad_seq
    {R K : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {h H_star : (ℝ × ℝ) → ℝ} {ε : ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hconn : IsPreconnected R)
    (hx₀ : x₀ ∈ R) (hK_comp : IsCompact K) (hKR : K ⊆ R) (hx₀K : x₀ ∈ K)
    (hstar_mem : H_star ∈ admissibleExtensions R h) (hε : 0 < ε)
    {n : ℕ → ℕ} {D : ℕ → LozengeDomain} {h_disc H : ℕ → (ℤ × ℤ) → ℤ} {v_bad : ℕ → ℤ × ℤ}
    (hn_ge : ∀ k, k + 1 ≤ n k)
    (hD_sub : ∀ k, ∀ v ∈ (D k).vertices, (n k : ℝ)⁻¹ • toShiftedReal v ∈ closure R)
    (hbd_in : ∀ k, ∀ b ∈ (D k).boundaryVertices, ∃ w ∈ frontier R,
      Dist.dist ((n k : ℝ)⁻¹ • toShiftedReal b) w < 1 / ((k : ℝ) + 1))
    (hbd_out : ∀ k, ∀ w ∈ frontier R, ∃ b ∈ (D k).boundaryVertices,
      Dist.dist ((n k : ℝ)⁻¹ • toShiftedReal b) w < 1 / ((k : ℝ) + 1))
    (hbd_err : ∀ k, ∀ b ∈ (D k).boundaryVertices,
      |(n k : ℝ)⁻¹ * (h_disc k b : ℝ) - H_star ((n k : ℝ)⁻¹ • toShiftedReal b)| ≤
        1 / ((k : ℝ) + 1))
    (hv₀ : ∀ k, (⌊(n k : ℝ) * x₀.1 + 1 / 2⌋, ⌊(n k : ℝ) * x₀.2⌋) ∈ (D k).vertices)
    (hH_dom : ∀ k, IsDomainHeight (D k) (H k))
    (hH_bd : ∀ k, ∀ b ∈ (D k).boundaryVertices, H k b = h_disc k b)
    (hv_bad : ∀ k, v_bad k ∈ (D k).vertices)
    (hH_bad : ∀ k,
      |(n k : ℝ)⁻¹ * (H k (v_bad k) : ℝ) - H_star ((n k : ℝ)⁻¹ • toShiftedReal (v_bad k))| > ε) :
    ∃ (g_lim : C(closure R, ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      extendCl R g_lim ∈ admissibleExtensions R h ∧
      (∃ z_lim : closure R, ε / 4 ≤ |g_lim z_lim - H_star z_lim.1|) ∧
      ∀ η > 0, ∀ᶠ j in atTop, ∀ u (hu : u ∈ (D (φ j)).vertices),
        |(n (φ j) : ℝ)⁻¹ * (H (φ j) u : ℝ) -
          g_lim ⟨(n (φ j) : ℝ)⁻¹ • toShiftedReal u, hD_sub (φ j) u hu⟩| < η := by
  have : CompactSpace (closure R) := isCompact_iff_compactSpace.mp hbdd.isCompact_closure
  have hD_ne : ∀ k, (D k).vertices.Nonempty := fun k ↦ ⟨_, hv₀ k⟩
  let g : ℕ → C(closure R, ℝ) := fun k ↦ discreteMcShaneCl (hD_ne k) (n k) (H k)
  have hg_tri : ∀ k (x y : closure R), |g k x - g k y| ≤ triangularRealNorm (x.1 - y.1) :=
    fun k x y ↦ discreteMcShaneFun_abs_sub_le (hD_ne k) (n k) (H k) x y
  have hg_close : ∀ k, ∀ u (hu : u ∈ (D k).vertices),
      |g k ⟨(n k : ℝ)⁻¹ • toShiftedReal u, hD_sub k u hu⟩ -
        (n k : ℝ)⁻¹ * (H k u : ℝ)| ≤ 2 / ((k : ℝ) + 1) := by
    intro k u hu
    have hbd_H : ∀ b ∈ (D k).boundaryVertices,
        |(n k : ℝ)⁻¹ * (H k b : ℝ) - H_star ((n k : ℝ)⁻¹ • toShiftedReal b)| ≤
          1 / ((k : ℝ) + 1) := fun b hb ↦ by rw [hH_bd k b hb]; exact hbd_err k b hb
    have hcl := discreteMcShaneCl_close hstar_mem.1 (hD_ne k)
      (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)) (hH_dom k) (hD_sub k) hbd_H hu
    linarith [show 2 * (1 / ((k : ℝ) + 1)) = 2 / ((k : ℝ) + 1) by ring]
  obtain ⟨w₀, hw₀⟩ := nonempty_frontier_of_isOpen_isBounded hopen hbdd hne_R
  let w₀_cl : closure R := ⟨w₀, hw₀.1⟩
  have hg_bdy_err : ∀ k (w : ℝ × ℝ) (hw : w ∈ frontier R),
      |g k ⟨w, hw.1⟩ - H_star w| ≤ 7 / ((k : ℝ) + 1) := by
    intro k w hw
    obtain ⟨b, hb, hdb⟩ := hbd_out k w hw
    have hbV : b ∈ (D k).vertices := (LozengeDomain.mem_boundaryVertices.mp hb).1
    let b_cl : closure R := ⟨(n k : ℝ)⁻¹ • toShiftedReal b, hD_sub k b hbV⟩
    have hdb' : Dist.dist b_cl.1 w < 1 / ((k : ℝ) + 1) := hdb
    have h2eq : 2 * (1 / ((k : ℝ) + 1)) = 2 / ((k : ℝ) + 1) := by ring
    have h1 : |g k ⟨w, hw.1⟩ - g k b_cl| ≤ 2 / ((k : ℝ) + 1) := by
      have htri := hg_tri k ⟨w, hw.1⟩ b_cl
      have hnorm := triangularRealNorm_le_two_mul_norm (w - b_cl.1)
      rw [← dist_eq_norm, _root_.dist_comm] at hnorm; linarith
    have h2 : |g k b_cl - (n k : ℝ)⁻¹ * (H k b : ℝ)| ≤ 2 / ((k : ℝ) + 1) := hg_close k b hbV
    have h3 : |(n k : ℝ)⁻¹ * (H k b : ℝ) - H_star b_cl.1| ≤ 1 / ((k : ℝ) + 1) := by
      rw [hH_bd k b hb]; exact hbd_err k b hb
    have h4 : |H_star b_cl.1 - H_star w| ≤ 2 / ((k : ℝ) + 1) := by
      have htri := hstar_mem.1.1 b_cl.1 b_cl.2 w hw.1
      have hnorm := triangularRealNorm_le_two_mul_norm (b_cl.1 - w)
      rw [← dist_eq_norm] at hnorm; linarith
    have ha := abs_add_le (g k ⟨w, hw.1⟩ - g k b_cl) (g k b_cl - H_star w)
    have hb' := abs_add_le (g k b_cl - (n k : ℝ)⁻¹ * (H k b : ℝ))
      ((n k : ℝ)⁻¹ * (H k b : ℝ) - H_star w)
    have hc := abs_add_le ((n k : ℝ)⁻¹ * (H k b : ℝ) - H_star b_cl.1)
      (H_star b_cl.1 - H_star w)
    simp only [sub_add_sub_cancel] at ha hb' hc
    have h7eq : 2 / ((k : ℝ) + 1) + 2 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) +
        2 / ((k : ℝ) + 1) = 7 / ((k : ℝ) + 1) := by ring
    linarith
  have hg_mem_comp : ∀ k, g k ∈ {f : C(closure R, ℝ) |
      (∀ u v : closure R, |f u - f v| ≤ triangularRealNorm (u.1 - v.1)) ∧
        |f w₀_cl| ≤ |H_star w₀| + 7} := fun k ↦ by
    refine ⟨hg_tri k, ?_⟩
    have h7 : 7 / ((k : ℝ) + 1) ≤ 7 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; nlinarith
    have hdiff := (hg_bdy_err k w₀ hw₀).trans h7
    have := abs_add_le (g k w₀_cl - H_star w₀) (H_star w₀)
    simp only [sub_add_cancel] at this; linarith
  obtain ⟨g_lim, hg_lim_mem, φ, hφ_mono, hg_tend⟩ :=
    (isCompact_boundedTriangularLipschitz w₀_cl (|H_star w₀| + 7)).tendsto_subseq hg_mem_comp
  have hφ_real_tend : Tendsto (fun j ↦ ((φ j : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ by
      have h1 : j ≤ φ j := hφ_mono.id_le j; exact_mod_cast (show j ≤ φ j + 1 by omega))
      tendsto_natCast_atTop_atTop
  have hglim_bdy : ∀ w ∈ frontier R, extendCl R g_lim w = h w := by
    intro w hw
    rw [extendCl_of_mem g_lim hw.1, ← hstar_mem.2 w hw]
    have hpt : Tendsto (fun j ↦ g (φ j) ⟨w, hw.1⟩) atTop (𝓝 (g_lim ⟨w, hw.1⟩)) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hg_tend δ hδ
      exact ⟨J, fun j hj ↦ (ContinuousMap.dist_apply_le_dist _).trans_lt (hJ j hj)⟩
    have hzero : Tendsto (fun j ↦ 7 / ((φ j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (7 : ℝ))).div_atTop hφ_real_tend
    have hle0 : |g_lim ⟨w, hw.1⟩ - H_star w| ≤ 0 :=
      le_of_tendsto_of_tendsto (hpt.sub tendsto_const_nhds).abs hzero
        (Eventually.of_forall fun j ↦ hg_bdy_err (φ j) w hw)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  have hglim_lip : ∀ u ∈ closure R, ∀ v ∈ closure R,
      |extendCl R g_lim u - extendCl R g_lim v| ≤ triangularRealNorm (u - v) := by
    intro u hu v hv; rw [extendCl_of_mem g_lim hu, extendCl_of_mem g_lim hv]
    exact hg_lim_mem.1 ⟨u, hu⟩ ⟨v, hv⟩
  have hglim_adm : extendCl R g_lim ∈ admissibleExtensions R h := by
    refine ⟨⟨hglim_lip, ?_⟩, hglim_bdy⟩
    refine gradientPair_mem_closedSlopeTriangle_of_local_asymmetricSlopeGauge hopen hglim_lip ?_
    intro z hz
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hopen z hz
    refine ⟨ρ / 2, half_pos hρ_pos, ?_⟩
    have hclQ_sub : Icc (z.1 - ρ / 2) (z.1 + ρ / 2) ×ˢ Icc (z.2 - ρ / 2) (z.2 + ρ / 2) ⊆ R := by
      rintro w ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩; apply hball
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    exact box_sub_le_asymmetricSlopeGauge_of_subseq hopen hbdd hconn hx₀ hK_comp hKR hx₀K
      hφ_mono hn_ge hD_sub hbd_in hv₀ hH_dom hg_close hg_tend hclQ_sub
  let z_bad : ℕ → closure R := fun j ↦
    ⟨(n (φ j) : ℝ)⁻¹ • toShiftedReal (v_bad (φ j)), hD_sub (φ j) (v_bad (φ j)) (hv_bad (φ j))⟩
  obtain ⟨z_lim, _, ψ, hψ_mono, hz_tend⟩ :=
    isCompact_univ.tendsto_subseq (fun j ↦ mem_univ (z_bad j))
  have hglim_far : ε / 4 ≤ |g_lim z_lim - H_star z_lim.1| := by
    have hgz : Tendsto (fun i ↦ g (φ (ψ i)) (z_bad (ψ i))) atTop (𝓝 (g_lim z_lim)) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨I₁, hI₁⟩ := Metric.tendsto_atTop.mp (hg_tend.comp hψ_mono.tendsto_atTop)
        (δ / 2) (half_pos hδ)
      obtain ⟨I₂, hI₂⟩ := Metric.tendsto_atTop.mp
        ((g_lim.continuous.tendsto z_lim).comp hz_tend) (δ / 2) (half_pos hδ)
      refine ⟨max I₁ I₂, fun i hi ↦ ?_⟩
      have h1 : dist (g (φ (ψ i)) (z_bad (ψ i))) (g_lim (z_bad (ψ i))) < δ / 2 :=
        (ContinuousMap.dist_apply_le_dist _).trans_lt (hI₁ i ((le_max_left _ _).trans hi))
      have h2 : dist (g_lim (z_bad (ψ i))) (g_lim z_lim) < δ / 2 :=
        hI₂ i ((le_max_right _ _).trans hi)
      linarith [dist_triangle (g (φ (ψ i)) (z_bad (ψ i))) (g_lim (z_bad (ψ i))) (g_lim z_lim)]
    have hsz : Tendsto (fun i ↦ H_star (z_bad (ψ i)).1) atTop (𝓝 (H_star z_lim.1)) :=
      (hstar_mem.1.continuousOn_closure.domRestrict.tendsto z_lim).comp hz_tend
    have hzero : Tendsto (fun i ↦ 2 / ((φ (ψ i) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (hφ_real_tend.comp hψ_mono.tendsto_atTop)
    have hle_lim : ε ≤ |g_lim z_lim - H_star z_lim.1| + 0 := by
      refine ge_of_tendsto ((hgz.sub hsz).abs.add hzero) (Eventually.of_forall fun i ↦ ?_)
      have h1 := hH_bad (φ (ψ i))
      have h2 := hg_close (φ (ψ i)) (v_bad (φ (ψ i))) (hv_bad (φ (ψ i)))
      have htri := abs_add_le
        ((n (φ (ψ i)) : ℝ)⁻¹ * (H (φ (ψ i)) (v_bad (φ (ψ i))) : ℝ) -
          g (φ (ψ i)) (z_bad (ψ i)))
        (g (φ (ψ i)) (z_bad (ψ i)) - H_star (z_bad (ψ i)).1)
      simp only [sub_add_sub_cancel] at htri
      rw [abs_sub_comm] at h2; linarith
    linarith
  refine ⟨g_lim, φ, hφ_mono, hglim_adm, ⟨z_lim, hglim_far⟩, fun η hη ↦ ?_⟩
  have hev_g : ∀ᶠ j in atTop, dist (g (φ j)) g_lim < η / 2 := by
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hg_tend (η / 2) (half_pos hη)
    exact eventually_atTop.mpr ⟨J, hJ⟩
  have hev_c : ∀ᶠ j in atTop, 2 / ((φ j : ℝ) + 1) < η / 2 := by
    filter_upwards [hφ_real_tend.eventually_gt_atTop (4 / η)] with j hj
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (φ j : ℝ) + 1) (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hη).mp hj; linarith
  filter_upwards [hev_g, hev_c] with j hjg hjc u hu
  let u_cl : closure R := ⟨(n (φ j) : ℝ)⁻¹ • toShiftedReal u, hD_sub (φ j) u hu⟩
  have h1 : |(n (φ j) : ℝ)⁻¹ * (H (φ j) u : ℝ) - g (φ j) u_cl| ≤ 2 / ((φ j : ℝ) + 1) := by
    rw [abs_sub_comm]; exact hg_close (φ j) u hu
  have h2 : |g (φ j) u_cl - g_lim u_cl| < η / 2 := by
    have hdu := (ContinuousMap.dist_apply_le_dist u_cl).trans_lt hjg
    rwa [Real.dist_eq] at hdu
  have htri := abs_add_le
    ((n (φ j) : ℝ)⁻¹ * (H (φ j) u : ℝ) - g (φ j) u_cl) (g (φ j) u_cl - g_lim u_cl)
  simp only [sub_add_sub_cancel] at htri; linarith

private lemma exists_uniform_cover_bad_heights
    {R K U : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {h H_star : (ℝ × ℝ) → ℝ} {r_U ε : ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hconn : IsPreconnected R)
    (hx₀ : x₀ ∈ R) (hK_comp : IsCompact K) (hKR : K ⊆ R) (hx₀K : x₀ ∈ K)
    (hstar_mem : H_star ∈ admissibleExtensions R h)
    (hr_U_pos : 0 < r_U) (hUR : U ⊆ R)
    (hdich_U : ∀ (n : ℕ) (D : LozengeDomain),
      4 < r_U * (n : ℝ) →
      (∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∈ closure R) →
      (∀ b ∈ D.boundaryVertices, ∃ w ∈ frontier R,
        Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_U / 2) →
      let v₀ : ℤ × ℤ := (⌊(n : ℝ) * x₀.1 + 1 / 2⌋, ⌊(n : ℝ) * x₀.2⌋)
      (v₀ ∈ D.vertices ∧
        ∀ u : ℤ × ℤ, (n : ℝ)⁻¹ • toShiftedReal u ∈ U →
          u ∈ D.vertices ∧ D.IsInteriorVertex u) ∨
      (v₀ ∉ D.vertices ∧
        ∀ u : ℤ × ℤ, (n : ℝ)⁻¹ • toShiftedReal u ∈ U → u ∉ D.vertices))
    (hε : 0 < ε)
    (F : Finset C(closure R, ℝ)) (δ : C(closure R, ℝ) → ℝ)
    (hδ_pos : ∀ f ∈ F, 0 < δ f)
    (hcov : ∀ g : C(closure R, ℝ),
      extendCl R g ∈ admissibleExtensions R h →
      (∃ z : closure R, ε / 4 ≤ |g z - H_star z.1|) →
      ∃ f ∈ F, ∀ z : closure R, |g z - f z| < δ f / 2) :
    ∃ (r_bd η_bd : ℝ) (N_cov : ℕ), 0 < r_bd ∧ 0 < η_bd ∧
      ∀ (n : ℕ), N_cov ≤ n →
        ∀ (D : LozengeDomain) (h_disc H : (ℤ × ℤ) → ℤ),
          (∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∈ closure R) →
          (∀ b ∈ D.boundaryVertices, ∃ w ∈ frontier R,
            Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_bd) →
          (∀ w ∈ frontier R, ∃ b ∈ D.boundaryVertices,
            Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_bd) →
          (∀ b ∈ D.boundaryVertices,
            |(n : ℝ)⁻¹ * (h_disc b : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b)| ≤ η_bd) →
          (⌊(n : ℝ) * x₀.1 + 1 / 2⌋, ⌊(n : ℝ) * x₀.2⌋) ∈ D.vertices →
          IsDomainHeight D H →
          (∀ b ∈ D.boundaryVertices, H b = h_disc b) →
          (∃ v ∈ D.vertices,
            |(n : ℝ)⁻¹ * (H v : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal v)| > ε) →
          ∃ f ∈ F, ∀ u : ℤ × ℤ, (n : ℝ)⁻¹ • toShiftedReal u ∈ U →
            |(n : ℝ)⁻¹ * (H u : ℝ) - extendCl R f ((n : ℝ)⁻¹ • toShiftedReal u)| ≤ δ f := by
  classical
  by_contra hno; push Not at hno
  have hpick : ∀ k : ℕ, ∃ (n : ℕ) (D : LozengeDomain) (h_disc H : (ℤ × ℤ) → ℤ) (v_bad : ℤ × ℤ),
      k + 1 ≤ n ∧
      (∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∈ closure R) ∧
      (∀ b ∈ D.boundaryVertices, ∃ w ∈ frontier R,
        Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < 1 / ((k : ℝ) + 1)) ∧
      (∀ w ∈ frontier R, ∃ b ∈ D.boundaryVertices,
        Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < 1 / ((k : ℝ) + 1)) ∧
      (∀ b ∈ D.boundaryVertices,
        |(n : ℝ)⁻¹ * (h_disc b : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b)| ≤
          1 / ((k : ℝ) + 1)) ∧
      (⌊(n : ℝ) * x₀.1 + 1 / 2⌋, ⌊(n : ℝ) * x₀.2⌋) ∈ D.vertices ∧
      IsDomainHeight D H ∧
      (∀ b ∈ D.boundaryVertices, H b = h_disc b) ∧
      v_bad ∈ D.vertices ∧
      |(n : ℝ)⁻¹ * (H v_bad : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal v_bad)| > ε ∧
      ∀ f ∈ F, ∃ u : ℤ × ℤ, (n : ℝ)⁻¹ • toShiftedReal u ∈ U ∧
        δ f < |(n : ℝ)⁻¹ * (H u : ℝ) - extendCl R f ((n : ℝ)⁻¹ • toShiftedReal u)| := fun k ↦ by
    obtain ⟨n, hn, D, h_disc, H, hsub, hin, hout, herr, hv₀, hdom, hbd, ⟨v, hv, hvb⟩, hfail⟩ :=
      hno (1 / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1)) (k + 1) (by positivity) (by positivity)
    exact ⟨n, D, h_disc, H, v, hn, hsub, hin, hout, herr, hv₀, hdom, hbd, hv, hvb, hfail⟩
  choose n D h_disc H v_bad hn_ge hD_sub hbd_in hbd_out hbd_err hv₀ hH_dom hH_bd hv_bad
    hH_bad hfail using hpick
  obtain ⟨g_lim, φ, hφ_mono, hglim_adm, hglim_far, hglim_close⟩ :=
    exists_admissible_limit_of_bad_seq hopen hbdd hne_R hconn hx₀ hK_comp hKR hx₀K hstar_mem
      hε hn_ge hD_sub hbd_in hbd_out hbd_err hv₀ hH_dom hH_bd hv_bad hH_bad
  obtain ⟨f, hfF, hdist_f⟩ := hcov g_lim hglim_adm hglim_far
  have hφ_real_tend : Tendsto (fun j ↦ ((φ j : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ by
      have h1 : j ≤ φ j := hφ_mono.id_le j; exact_mod_cast (show j ≤ φ j + 1 by omega))
      tendsto_natCast_atTop_atTop
  have hnφ_tend : Tendsto (fun j ↦ (n (φ j) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ by
      have h1 : j ≤ φ j := hφ_mono.id_le j; have h2 := hn_ge (φ j)
      exact_mod_cast (show j ≤ n (φ j) by omega)) tendsto_natCast_atTop_atTop
  have hev_rU : ∀ᶠ j in atTop, 1 / ((φ j : ℝ) + 1) < r_U / 2 := by
    filter_upwards [hφ_real_tend.eventually_gt_atTop (2 / r_U)] with j hj
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (φ j : ℝ) + 1) (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hr_U_pos).mp hj; linarith
  have hev_4 : ∀ᶠ j in atTop, 4 < r_U * (n (φ j) : ℝ) := by
    filter_upwards [hnφ_tend.eventually_gt_atTop (4 / r_U)] with j hj
    have := (div_lt_iff₀ hr_U_pos).mp hj; linarith
  obtain ⟨j, hjc, hjr, hj4⟩ :=
    ((hglim_close (δ f / 2) (half_pos (hδ_pos f hfF))).and (hev_rU.and hev_4)).exists
  obtain ⟨u, huU, hufail⟩ := hfail (φ j) f hfF
  have huV : u ∈ (D (φ j)).vertices := by
    have hbd_j : ∀ b ∈ (D (φ j)).boundaryVertices, ∃ w ∈ frontier R,
        Dist.dist ((n (φ j) : ℝ)⁻¹ • toShiftedReal b) w < r_U / 2 := fun b hb ↦ by
      obtain ⟨w, hw, hdw⟩ := hbd_in (φ j) b hb; exact ⟨w, hw, hdw.trans hjr⟩
    rcases hdich_U (n (φ j)) (D (φ j)) hj4 (hD_sub (φ j)) hbd_j with
      ⟨_, hall⟩ | ⟨hnot, _⟩
    · exact (hall u huU).1
    · exact absurd (hv₀ (φ j)) hnot
  let u_cl : closure R := ⟨(n (φ j) : ℝ)⁻¹ • toShiftedReal u, subset_closure (hUR huU)⟩
  have h1 := hjc u huV; have h2 := hdist_f u_cl
  have htri : |(n (φ j) : ℝ)⁻¹ * (H (φ j) u : ℝ) - extendCl R f u_cl.1| ≤
      |(n (φ j) : ℝ)⁻¹ * (H (φ j) u : ℝ) - g_lim u_cl| + |g_lim u_cl - f u_cl| := by
    rw [extendCl_of_mem f u_cl.2]
    simpa [sub_add_sub_cancel] using
      abs_add_le ((n (φ j) : ℝ)⁻¹ * (H (φ j) u : ℝ) - g_lim u_cl) (g_lim u_cl - f u_cl)
  linarith

/-! ### 4. Main Bad-Fiber Exponential Bound and Concrete Hexagon Witness -/

private lemma finite_target_heights {U : Set (ℝ × ℝ)} {V : Finset (ℤ × ℤ)} {n : ℕ}
    (hn : 0 < n) (hVU : ∀ v ∈ V, (n : ℝ)⁻¹ • toShiftedReal v ∈ U)
    (H_cont : (ℝ × ℝ) → ℝ) (δ : ℝ) :
    Finite {g : V → ℤ //
      ∃ H : (ℤ × ℤ) → ℤ, (∀ v : V, H v.1 = g v) ∧
        IsDiscreteHeightOn {u : ℤ × ℤ | (n : ℝ)⁻¹ • toShiftedReal u ∈ U} H ∧
        ∀ u ∈ {u : ℤ × ℤ | (n : ℝ)⁻¹ • toShiftedReal u ∈ U},
          |(n : ℝ)⁻¹ * (H u : ℝ) - H_cont ((n : ℝ)⁻¹ • toShiftedReal u)| ≤ δ} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let lo : V → ℤ := fun v ↦ ⌊(n : ℝ) * (H_cont ((n : ℝ)⁻¹ • toShiftedReal v.1) - δ)⌋
  let hi : V → ℤ := fun v ↦ ⌈(n : ℝ) * (H_cont ((n : ℝ)⁻¹ • toShiftedReal v.1) + δ)⌉
  let φ : {g : V → ℤ //
      ∃ H : (ℤ × ℤ) → ℤ, (∀ v : V, H v.1 = g v) ∧
        IsDiscreteHeightOn {u : ℤ × ℤ | (n : ℝ)⁻¹ • toShiftedReal u ∈ U} H ∧
        ∀ u ∈ {u : ℤ × ℤ | (n : ℝ)⁻¹ • toShiftedReal u ∈ U},
          |(n : ℝ)⁻¹ * (H u : ℝ) - H_cont ((n : ℝ)⁻¹ • toShiftedReal u)| ≤ δ} →
      (v : V) → Set.Icc (lo v) (hi v) := fun g v ↦
    ⟨g.1 v, by
      obtain ⟨H, hHg, _, hnear⟩ := g.2
      have h1 := abs_le.mp (hnear v.1 (hVU v.1 v.2)); rw [hHg v] at h1
      have hmul : (n : ℝ) * ((n : ℝ)⁻¹ * (g.1 v : ℝ)) = (g.1 v : ℝ) := by
        rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      have hlo := (mul_le_mul_iff_right₀ hn_pos).mpr h1.1
      have hhi := (mul_le_mul_iff_right₀ hn_pos).mpr h1.2
      exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩⟩
  have hfin_cod : Finite ((v : V) → Set.Icc (lo v) (hi v)) := by
    have : ∀ v : V, Finite (Set.Icc (lo v) (hi v)) := fun v ↦ Set.finite_Icc (lo v) (hi v)
    exact Pi.finite
  exact Finite.of_injective φ fun g₁ g₂ heq ↦
    Subtype.ext (funext fun v ↦ congrArg Subtype.val (congrFun heq v))

/-- **Exponential upper bound on bad exterior-height fibers**: on any nonempty, bounded,
preconnected open region `R ⊆ ℝ × ℝ` with compact `K ⊆ R` containing `x₀`, if an admissible
extension `H_star` has a uniform variational entropy gap `γ > 0` against all admissible extensions
deviating by at least `ε / 4` on `closure R`, then for all sufficiently small boundary geometric
and height tolerances `r_bd, η_bd > 0` and all sufficiently large `n`, the number of dimer
coverings matching a fixed exterior height `H₀` outside `K` while deviating from `H_star` by more
than `ε` somewhere in `D` is at most `exp (n² (lozengeEntropy R H_star - γ / 2))`. -/
theorem exists_bad_fiber_exp_upper_bound
    {R K : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {h H_star : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hconn : IsPreconnected R)
    (hx₀ : x₀ ∈ R) (hK_comp : IsCompact K) (hKR : K ⊆ R) (hx₀K : x₀ ∈ K)
    (hstar_mem : H_star ∈ admissibleExtensions R h)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (hgap : ∀ H ∈ admissibleExtensions R h,
      (∃ z ∈ closure R, ε / 4 ≤ |H z - H_star z|) →
        lozengeEntropy R H ≤ lozengeEntropy R H_star - γ) :
    ∃ (r_bd η_bd : ℝ) (N₀ : ℕ), 0 < r_bd ∧ 0 < η_bd ∧
      ∀ (n : ℕ), N₀ ≤ n →
        ∀ (D : LozengeDomain) (h_disc H₀ : (ℤ × ℤ) → ℤ),
          (∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∈ closure R) →
          (∀ b ∈ D.boundaryVertices, ∃ w ∈ frontier R,
            Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_bd) →
          (∀ w ∈ frontier R, ∃ b ∈ D.boundaryVertices,
            Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_bd) →
          (∀ b ∈ D.boundaryVertices,
            |(n : ℝ)⁻¹ * (h_disc b : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b)| ≤ η_bd) →
          (⌊(n : ℝ) * x₀.1 + 1 / 2⌋, ⌊(n : ℝ) * x₀.2⌋) ∈ D.vertices →
          (Nat.card {M : DimerCovering D //
              ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H ∧
                (∀ b ∈ D.boundaryVertices, H b = h_disc b) ∧
                (∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∉ K → H v = H₀ v) ∧
                (∃ v ∈ D.vertices,
                  |(n : ℝ)⁻¹ * (H v : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal v)| > ε)} : ℝ) ≤
            Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - γ / 2)) := by
  classical
  have : CompactSpace (closure R) := isCompact_iff_compactSpace.mp hbdd.isCompact_closure
  obtain ⟨U, r_U, hr_U_pos, hU_open, _, hKU, hUR, _, _, hdich_U⟩ :=
    exists_interior_connected_dichotomy hopen hbdd hconn hx₀ hK_comp hKR hx₀K
  have hU_bdd : Bornology.IsBounded U := hbdd.subset hUR
  let BadAdm : Set C(closure R, ℝ) :=
    {f | extendCl R f ∈ admissibleExtensions R h ∧ ∃ z : closure R, ε / 4 ≤ |f z - H_star z.1|}
  have hBad_comp : IsCompact BadAdm :=
    isCompact_badAdmissibleSet hopen hbdd hne_R hstar_mem (ε / 4)
  have hloc_bound : ∀ f ∈ BadAdm, ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ (n : ℕ), N ≤ n → ∀ (V : Finset (ℤ × ℤ)),
        (∀ v ∈ V, (n : ℝ)⁻¹ • toShiftedReal v ∈ K) →
        let U_n : Set (ℤ × ℤ) := {u : ℤ × ℤ | (n : ℝ)⁻¹ • toShiftedReal u ∈ U}
        (Nat.card {g : V → ℤ //
            ∃ H : (ℤ × ℤ) → ℤ, (∀ v : V, H v.1 = g v) ∧
              IsDiscreteHeightOn U_n H ∧
              ∀ u ∈ U_n, |(n : ℝ)⁻¹ * (H u : ℝ) -
                extendCl R f ((n : ℝ)⁻¹ • toShiftedReal u)| ≤ δ} : ℝ) ≤
          Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - 3 * γ / 4)) := by
    intro f hf; obtain ⟨hf_adm, ⟨z, hz⟩⟩ := hf
    have hHU : IsAdmissibleHeight U (extendCl R f) := isAdmissibleHeight_subset hUR hf_adm.1
    have hent_le : lozengeEntropy U (extendCl R f) ≤ lozengeEntropy R H_star - γ :=
      (lozengeEntropy_mono_subset hbdd hUR).trans
        (hgap (extendCl R f) hf_adm ⟨z.1, z.2, by rwa [extendCl_of_mem f z.2]⟩)
    obtain ⟨δ, hδ_pos, hev⟩ := eventually_card_discreteHeights_near_cont_le
      hU_open hU_bdd hK_comp hKU hHU (show 0 < γ / 4 by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨δ, N, hδ_pos, fun n hn V hVK ↦ (hN n hn V hVK).trans (Real.exp_le_exp.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  let δ_fn : C(closure R, ℝ) → ℝ := fun f ↦
    if hf : f ∈ BadAdm then (hloc_bound f hf).choose else 1
  let N_fn : C(closure R, ℝ) → ℕ := fun f ↦
    if hf : f ∈ BadAdm then (hloc_bound f hf).choose_spec.choose else 0
  have hδ_pos : ∀ f ∈ BadAdm, 0 < δ_fn f := fun f hf ↦ by
    simp only [δ_fn, hf, ↓reduceDIte]; exact (hloc_bound f hf).choose_spec.choose_spec.1
  have hN_spec : ∀ f ∈ BadAdm, ∀ (n : ℕ), N_fn f ≤ n → ∀ (V : Finset (ℤ × ℤ)),
      (∀ v ∈ V, (n : ℝ)⁻¹ • toShiftedReal v ∈ K) →
      let U_n : Set (ℤ × ℤ) := {u : ℤ × ℤ | (n : ℝ)⁻¹ • toShiftedReal u ∈ U}
      (Nat.card {g : V → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ v : V, H v.1 = g v) ∧
            IsDiscreteHeightOn U_n H ∧
            ∀ u ∈ U_n, |(n : ℝ)⁻¹ * (H u : ℝ) -
              extendCl R f ((n : ℝ)⁻¹ • toShiftedReal u)| ≤ δ_fn f} : ℝ) ≤
        Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - 3 * γ / 4)) := fun f hf ↦ by
    simp only [δ_fn, N_fn, hf, ↓reduceDIte]; exact (hloc_bound f hf).choose_spec.choose_spec.2
  obtain ⟨F_set, hF_sub_set, hF_fin, hF_cov_set⟩ := hBad_comp.elim_finite_subcover_image
    (fun f _ ↦ Metric.isOpen_ball) (fun f hf ↦
      mem_biUnion hf (Metric.mem_ball_self (half_pos (hδ_pos f hf))))
  let F : Finset C(closure R, ℝ) := hF_fin.toFinset
  have hF_sub : ∀ f ∈ F, f ∈ BadAdm := fun f hf ↦ hF_sub_set (hF_fin.mem_toFinset.mp hf)
  have hF_cov : ∀ g : C(closure R, ℝ),
      extendCl R g ∈ admissibleExtensions R h →
      (∃ z : closure R, ε / 4 ≤ |g z - H_star z.1|) →
      ∃ f ∈ F, ∀ z : closure R, |g z - f z| < δ_fn f / 2 := by
    intro g hg_adm hg_far
    have hmem := hF_cov_set ⟨hg_adm, hg_far⟩
    simp only [mem_iUnion, Metric.mem_ball] at hmem
    obtain ⟨f, hfF, hdist⟩ := hmem
    refine ⟨f, hF_fin.mem_toFinset.mpr hfF, fun z ↦ ?_⟩
    have hdu := (ContinuousMap.dist_apply_le_dist z).trans_lt hdist
    rwa [Real.dist_eq] at hdu
  obtain ⟨r_cov, η_bd, N_cov, hr_cov_pos, hη_pos, hcover⟩ :=
    exists_uniform_cover_bad_heights hopen hbdd hne_R hconn hx₀ hK_comp hKR hx₀K hstar_mem
      hr_U_pos hUR hdich_U hε F δ_fn (fun f hf ↦ hδ_pos f (hF_sub f hf)) hF_cov
  let r_bd : ℝ := min r_cov (r_U / 2)
  let N_F : ℕ := F.sup N_fn
  let N_exp : ℕ := Nat.ceil ((F.card : ℝ) * (4 / γ)) + 1
  let N_U : ℕ := Nat.floor (4 / r_U) + 1
  let N₀ : ℕ := max (max N_cov N_U) (max N_F N_exp)
  refine ⟨r_bd, η_bd, N₀, lt_min hr_cov_pos (half_pos hr_U_pos), hη_pos, ?_⟩
  intro n hn D h_disc H₀ hD_sub hbd_in hbd_out hbd_err hv₀
  have hn_cov : N_cov ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn_U : N_U ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_F : N_F ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_exp : N_exp ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hn_exp
  have h4_lt : 4 < r_U * (n : ℝ) := by
    have h1 : 4 / r_U < (N_U : ℝ) := by
      simp only [N_U, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (4 / r_U)
    have h2 : 4 / r_U < (n : ℝ) := lt_of_lt_of_le h1 (by exact_mod_cast hn_U)
    have := (div_lt_iff₀ hr_U_pos).mp h2; linarith
  have hbd_in_cov : ∀ b ∈ D.boundaryVertices, ∃ w ∈ frontier R,
      Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_cov := fun b hb ↦ by
    obtain ⟨w, hw, hdw⟩ := hbd_in b hb; exact ⟨w, hw, lt_of_lt_of_le hdw (min_le_left _ _)⟩
  have hbd_out_cov : ∀ w ∈ frontier R, ∃ b ∈ D.boundaryVertices,
      Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_cov := fun w hw ↦ by
    obtain ⟨b, hb, hdb⟩ := hbd_out w hw; exact ⟨b, hb, lt_of_lt_of_le hdb (min_le_left _ _)⟩
  have hbd_in_U : ∀ b ∈ D.boundaryVertices, ∃ w ∈ frontier R,
      Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_U / 2 := fun b hb ↦ by
    obtain ⟨w, hw, hdw⟩ := hbd_in b hb; exact ⟨w, hw, lt_of_lt_of_le hdw (min_le_right _ _)⟩
  have hfill_U : ∀ u : ℤ × ℤ, (n : ℝ)⁻¹ • toShiftedReal u ∈ U →
      u ∈ D.vertices ∧ D.IsInteriorVertex u := by
    rcases hdich_U n D h4_lt hD_sub hbd_in_U with ⟨_, hall⟩ | ⟨hnot, _⟩
    · exact hall
    · exact absurd hv₀ hnot
  let V_K : Finset (ℤ × ℤ) := D.vertices.filter fun v ↦ (n : ℝ)⁻¹ • toShiftedReal v ∈ K
  have hVK : ∀ v ∈ V_K, (n : ℝ)⁻¹ • toShiftedReal v ∈ K := fun v hv ↦ (Finset.mem_filter.mp hv).2
  let U_n : Set (ℤ × ℤ) := {u : ℤ × ℤ | (n : ℝ)⁻¹ • toShiftedReal u ∈ U}
  let BadFiber := {M : DimerCovering D //
    ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H ∧
      (∀ b ∈ D.boundaryVertices, H b = h_disc b) ∧
      (∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∉ K → H v = H₀ v) ∧
      (∃ v ∈ D.vertices,
        |(n : ℝ)⁻¹ * (H v : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal v)| > ε)}
  let Target : {f // f ∈ F} → Type := fun f ↦
    {g : V_K → ℤ //
      ∃ H : (ℤ × ℤ) → ℤ, (∀ v : V_K, H v.1 = g v) ∧
        IsDiscreteHeightOn U_n H ∧
        ∀ u ∈ U_n, |(n : ℝ)⁻¹ * (H u : ℝ) -
          extendCl R f.1 ((n : ℝ)⁻¹ • toShiftedReal u)| ≤ δ_fn f.1}
  have hfin_target : ∀ f : {f // f ∈ F}, Finite (Target f) := fun f ↦
    finite_target_heights hn_pos (fun v hv ↦ hKU (hVK v hv)) (extendCl R f.1) (δ_fn f.1)
  have hfin_sigma : Finite (Σ f : {f // f ∈ F}, Target f) := by
    have : Finite {f // f ∈ F} := Finset.finite_toSet F
    exact Finite.instSigma
  have hmap_ex : ∀ M : BadFiber, ∃ p : Σ f : {f // f ∈ F}, Target f,
      ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M.1 H ∧
        (∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∉ K → H v = H₀ v) ∧
        (∀ v : V_K, H v.1 = p.2.1 v) := by
    intro M; obtain ⟨H, hcompat, hbd, hout, hbad⟩ := M.2
    have hdom := isDomainHeight_of_isHeightCompatible hcompat
    have hdisc : IsDiscreteHeightOn U_n H :=
      isDiscreteHeightOn_of_interior_subset hdom fun u hu ↦ (hfill_U u hu).2
    obtain ⟨f, hfF, hnear⟩ := hcover n hn_cov D h_disc H hD_sub hbd_in_cov hbd_out_cov
      hbd_err hv₀ hdom hbd hbad
    exact ⟨⟨⟨f, hfF⟩, ⟨fun v : V_K ↦ H v.1, ⟨H, fun _ ↦ rfl, hdisc, hnear⟩⟩⟩,
      H, hcompat, hout, fun _ ↦ rfl⟩
  choose Φ H_of hcompat_of hout_of hrest_of using hmap_ex
  have hΦ_inj : Function.Injective Φ := by
    intro M₁ M₂ hEq
    have hrest_eq : ∀ v : V_K, H_of M₁ v.1 = H_of M₂ v.1 := fun v ↦ by
      rw [hrest_of M₁ v, hrest_of M₂ v]
      exact congrArg (fun p : Σ f : {f // f ∈ F}, Target f ↦ p.2.1 v) hEq
    have hHall : ∀ v ∈ D.vertices, H_of M₁ v = H_of M₂ v := by
      intro v hv
      by_cases hvK : (n : ℝ)⁻¹ • toShiftedReal v ∈ K
      · exact hrest_eq ⟨v, Finset.mem_filter.mpr ⟨hv, hvK⟩⟩
      · rw [hout_of M₁ v hv hvK, hout_of M₂ v hv hvK]
    have hcompat₂ : D.IsHeightCompatible M₂.1 (H_of M₁) :=
      isHeightCompatible_congr_on_vertices (fun v hv ↦ (hHall v hv).symm) (hcompat_of M₂)
    obtain ⟨_, _, huniq⟩ := existsUnique_dimerCovering_of_isDomainHeight
      (hcompat_of M₁) (isDomainHeight_of_isHeightCompatible (hcompat_of M₁)) (fun _ _ ↦ rfl)
    exact Subtype.ext ((huniq M₁.1 (hcompat_of M₁)).trans (huniq M₂.1 hcompat₂).symm)
  have hcard_le : (Nat.card BadFiber : ℝ) ≤ ∑ f ∈ F.attach, (Nat.card (Target f) : ℝ) := by
    have hnat : Nat.card BadFiber ≤ ∑ f ∈ F.attach, Nat.card (Target f) := by
      calc Nat.card BadFiber
          ≤ Nat.card (Σ f : {f // f ∈ F}, Target f) := Nat.card_le_card_of_injective Φ hΦ_inj
        _ = ∑ f : {f // f ∈ F}, Nat.card (Target f) := Nat.card_sigma
        _ = ∑ f ∈ F.attach, Nat.card (Target f) := rfl
    exact_mod_cast hnat
  have hsum_le : ∑ f ∈ F.attach, (Nat.card (Target f) : ℝ) ≤
      (F.card : ℝ) * Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - 3 * γ / 4)) := by
    calc ∑ f ∈ F.attach, (Nat.card (Target f) : ℝ)
        ≤ ∑ _f ∈ F.attach, Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - 3 * γ / 4)) :=
          Finset.sum_le_sum fun f _ ↦
            hN_spec f.1 (hF_sub f.1 f.2) n ((Finset.le_sup (f := N_fn) f.2).trans hn_F) V_K hVK
      _ = (F.card : ℝ) * Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - 3 * γ / 4)) := by
          simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  have hF_exp : (F.card : ℝ) ≤ Real.exp (((n : ℝ) ^ 2) * (γ / 4)) := by
    have hn_ge_ceil : (F.card : ℝ) * (4 / γ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn_exp)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hmul : (F.card : ℝ) ≤ (n : ℝ) * (γ / 4) := by
      have h := mul_le_mul_of_nonneg_right hn_ge_ceil (show 0 ≤ γ / 4 by linarith)
      have hsimp : (F.card : ℝ) * (4 / γ) * (γ / 4) = (F.card : ℝ) := by field_simp
      linarith
    have hsq : (n : ℝ) * (γ / 4) ≤ ((n : ℝ) ^ 2) * (γ / 4) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    linarith [Real.add_one_le_exp (((n : ℝ) ^ 2) * (γ / 4))]
  calc (Nat.card BadFiber : ℝ)
      ≤ (F.card : ℝ) * Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - 3 * γ / 4)) :=
        hcard_le.trans hsum_le
    _ ≤ Real.exp (((n : ℝ) ^ 2) * (γ / 4)) *
          Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - 3 * γ / 4)) :=
        mul_le_mul_of_nonneg_right hF_exp (Real.exp_nonneg _)
    _ = Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - γ / 2)) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Non-degenerate concrete instantiation of `exists_bad_fiber_exp_upper_bound` on
`continuumUnitHexagon` with `hexagonLowerWitness`, its unique strictly positive entropy maximizer,
and the compact interior ball `Metric.closedBall (0, 0) (1 / 4)`. -/
theorem exists_bad_fiber_exp_upper_bound_continuumUnitHexagon
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H_star : (ℝ × ℝ) → ℝ) (γ r_bd η_bd : ℝ) (N₀ : ℕ),
      H_star ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness ∧
      0 < lozengeEntropy continuumUnitHexagon H_star ∧
      0 < γ ∧ 0 < r_bd ∧ 0 < η_bd ∧
      ∀ (n : ℕ), N₀ ≤ n →
        ∀ (D : LozengeDomain) (h_disc H₀ : (ℤ × ℤ) → ℤ),
          (∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∈ closure continuumUnitHexagon) →
          (∀ b ∈ D.boundaryVertices, ∃ w ∈ frontier continuumUnitHexagon,
            Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_bd) →
          (∀ w ∈ frontier continuumUnitHexagon, ∃ b ∈ D.boundaryVertices,
            Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_bd) →
          (∀ b ∈ D.boundaryVertices,
            |(n : ℝ)⁻¹ * (h_disc b : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b)| ≤ η_bd) →
          ((0 : ℤ), (0 : ℤ)) ∈ D.vertices →
          (Nat.card {M : DimerCovering D //
              ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H ∧
                (∀ b ∈ D.boundaryVertices, H b = h_disc b) ∧
                (∀ v ∈ D.vertices,
                  (n : ℝ)⁻¹ • toShiftedReal v ∉ Metric.closedBall (0, 0) (1 / 4) →
                    H v = H₀ v) ∧
                (∃ v ∈ D.vertices,
                  |(n : ℝ)⁻¹ * (H v : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal v)| > ε)} : ℝ) ≤
            Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy continuumUnitHexagon H_star - γ / 2)) := by
  have hopen : IsOpen continuumUnitHexagon := by
    have hcont : Continuous triangularRealNorm := by
      rw [show triangularRealNorm = fun u : ℝ × ℝ ↦ max (max |u.1| |u.2|) |u.1 - u.2| from
        funext triangularRealNorm_def]
      exact (continuous_fst.abs.max continuous_snd.abs).max (continuous_fst.sub continuous_snd).abs
    exact isOpen_Iio.preimage hcont
  have hbdd : Bornology.IsBounded continuumUnitHexagon :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨1, fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have hlt : triangularRealNorm u < 1 := hu; rw [triangularRealNorm_def] at hlt
      simpa [Real.norm_eq_abs] using max_le
        (((le_max_left _ _).trans (le_max_left _ _)).trans hlt.le)
        (((le_max_right _ _).trans (le_max_left _ _)).trans hlt.le)⟩
  have hx₀ : ((0 : ℝ), (0 : ℝ)) ∈ continuumUnitHexagon := by
    change triangularRealNorm (0, 0) < 1; rw [triangularRealNorm_def]; norm_num
  have hne_R : continuumUnitHexagon.Nonempty := ⟨(0, 0), hx₀⟩
  have hconv : Convex ℝ continuumUnitHexagon := by
    intro u hu v hv a b ha hb hab
    change triangularRealNorm (a • u + b • v) < 1
    have hu' : triangularRealNorm u < 1 := hu; have hv' : triangularRealNorm v < 1 := hv
    have htri : triangularRealNorm (a • u + b • v) ≤
        a * triangularRealNorm u + b * triangularRealNorm v :=
      (triangularRealNorm_add_le (a • u) (b • v)).trans_eq
        (by rw [triangularRealNorm_smul_of_nonneg' ha, triangularRealNorm_smul_of_nonneg' hb])
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · linarith [mul_lt_mul_of_pos_left hu' ha_pos, mul_le_mul_of_nonneg_left hv'.le hb]
  have hK_comp : IsCompact (Metric.closedBall ((0 : ℝ), (0 : ℝ)) (1 / 4)) :=
    isCompact_closedBall _ _
  have hKR : Metric.closedBall ((0 : ℝ), (0 : ℝ)) (1 / 4) ⊆ continuumUnitHexagon := by
    intro u hu; rw [Metric.mem_closedBall] at hu
    change Dist.dist u (0 : ℝ × ℝ) ≤ 1 / 4 at hu; rw [dist_zero_right] at hu
    change triangularRealNorm u < 1; linarith [triangularRealNorm_le_two_mul_norm u]
  have hx₀K : ((0 : ℝ), (0 : ℝ)) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) (1 / 4) :=
    Metric.mem_closedBall_self (by norm_num)
  obtain ⟨H_star, hstar_mem, hstar_max, _, hstar_pos⟩ :=
    exists_unique_lozengeEntropy_maximizer_continuumUnitHexagon
  obtain ⟨γ, hγ_pos, hgap⟩ := exists_lozengeEntropy_gap_of_dist_ge
    hopen hbdd hne_R hconv.isPreconnected hstar_mem hstar_max (show 0 < ε / 4 by linarith)
  obtain ⟨r_bd, η_bd, N₀, hr_pos, hη_pos, hbound⟩ :=
    exists_bad_fiber_exp_upper_bound hopen hbdd hne_R hconv.isPreconnected hx₀
      hK_comp hKR hx₀K hstar_mem hε hγ_pos hgap
  refine ⟨H_star, γ, r_bd, η_bd, N₀, hstar_mem, hstar_pos, hγ_pos, hr_pos, hη_pos, ?_⟩
  intro n hn D h_disc H₀ hsub hin hout herr h00
  have hv₀ : (⌊(n : ℝ) * ((0 : ℝ), (0 : ℝ)).1 + 1 / 2⌋,
      ⌊(n : ℝ) * ((0 : ℝ), (0 : ℝ)).2⌋) ∈ D.vertices := by
    have hfl : (⌊(1 / 2 : ℝ)⌋ : ℤ) = 0 := by norm_num
    rw [mul_zero, zero_add, hfl, Int.floor_zero]
    exact h00
  exact hbound n hn D h_disc H₀ hsub hin hout herr hv₀

end PaperLib.Combinatorics.LozengeTiling
