/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.FourManifold.Trisection
public import PaperLib.Meta.Megatheorem
public import TauCeti.Geometry.Manifold.Orientation.Basic

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.Orientation.Sphere

/-!
# Gay–Kirby Balanced Trisection Existence Theorem

This module isolates the Gay–Kirby balanced trisection existence theorem
(`PaperLib.LowDimTopology.FourManifold.gay_kirby_balanced_trisection_existence`) for closed,
connected, oriented smooth $4$-manifolds, together with standard-Lean-axioms compactness,
closedness, non-compactness sharpness, and $4$-sphere orientation checks, as well as immediate
balanced and topological-invariance corollaries.

## Main results

Inside `namespace PaperLib.LowDimTopology.FourManifold`:

* `compactness_and_closed_sectors_of_gayKirbyTrisection`: standard-Lean-axioms verification that
  any Gay–Kirby trisection of a Hausdorff space forces ambient compactness, closed sectors and
  pairwise intersections, and a compact central surface.
* `sharpness_noncompact_euclideanSpace_four_trisection`: standard-Lean-axioms sharpness check
  showing $\mathbb{R}^4$ admits no Gay–Kirby trisection, whereas the closed unit $4$-ball is
  homeomorphic to `fourDimOneHandlebody 0`.
* `sphere_four_orientable_manifold`: standard-Lean-axioms verification that the unit $4$-sphere
  $S^4 \subseteq \mathbb{R}^5$ satisfies all manifold and orientability hypotheses of the existence
  theorem.
* `gay_kirby_balanced_trisection_existence`: `megatheorem` asserting that every closed,
  connected, oriented smooth $4$-manifold $X$ admits a balanced $(g; k, k, k)$-trisection with
  $k \le g$.
* `exists_balanced_gayKirbyTrisection_isBalanced`: `@[megatheorem_corollary]` producing a
  balanced $(g; k, k, k)$-trisection `T` with `k ≤ g ∧ T.IsBalanced`.
* `exists_balanced_gayKirbyTrisection_of_homeomorph`: `@[megatheorem_corollary]` transporting
  balanced trisection existence along any homeomorphism `X ≃ₜ Y`.
* `exists_balanced_gayKirbyTrisection_sphere_four`: `@[megatheorem_corollary]` instantiating
  balanced trisection existence on the unit $4$-sphere $S^4$.

## References

* D. Gay and R. Kirby, *Trisecting 4-manifolds*, *Geom. Topol.* **20** (2016), no. 6, 3097–3132,
  Theorem 1, `doi:10.2140/gt.2016.20.3097`.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace PaperLib.LowDimTopology.FourManifold

universe u v

/-! ### 1. Standard-Axiom Base Cases, Sharpness, and $4$-Sphere Witness -/

section BaseCasesAndSharpness

/-- Every Gay–Kirby $(g; k_1, k_2, k_3)$-trisection of a Hausdorff space $X$ forces $X$ to be
compact, every sector $X_i$ and pairwise handlebody intersection $X_i \cap X_j$ ($i \neq j$) to
be closed in $X$, and the central genus-$g$ surface $X_0 \cap X_1 \cap X_2$ to be compact,
proved under standard Lean axioms. -/
theorem compactness_and_closed_sectors_of_gayKirbyTrisection
    {X : Type u} [TopologicalSpace X] [T2Space X] {g k₁ k₂ k₃ : ℕ}
    (T : GayKirbyTrisection X g k₁ k₂ k₃) :
    CompactSpace X ∧
      (∀ i : Fin 3, IsClosed (T.sector i)) ∧
      (∀ i j : Fin 3, i ≠ j → IsClosed (T.sector i ∩ T.sector j)) ∧
      IsCompact (T.sector 0 ∩ T.sector 1 ∩ T.sector 2) := by
  have hcomp : CompactSpace X := T.isCompactSpace
  have hsec : ∀ i : Fin 3, IsClosed (T.sector i) := fun i ↦ T.isClosed_sector i
  have hinter : ∀ i j : Fin 3, i ≠ j → IsClosed (T.sector i ∩ T.sector j) :=
    fun i j hij ↦ (T.isCompact_inter hij).isClosed
  exact ⟨hcomp, hsec, hinter, T.isCompact_central⟩

/-- Compactness sharpness under standard Lean axioms: Euclidean $4$-space $\mathbb{R}^4$ is
non-compact and therefore admits no Gay–Kirby $(g; k_1, k_2, k_3)$-trisection for any
$g, k_1, k_2, k_3 \in \mathbb{N}$, whereas the closed unit $4$-ball in $\mathbb{R}^4$ is
homeomorphic to `fourDimOneHandlebody 0`. -/
theorem sharpness_noncompact_euclideanSpace_four_trisection (g k₁ k₂ k₃ : ℕ) :
    IsEmpty (GayKirbyTrisection (EuclideanSpace ℝ (Fin 4)) g k₁ k₂ k₃) ∧
      Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        fourDimOneHandlebody 0) := by
  have hempty : IsEmpty (GayKirbyTrisection (EuclideanSpace ℝ (Fin 4)) g k₁ k₂ k₃) := by
    refine ⟨fun T ↦ ?_⟩
    have hcomp : CompactSpace (EuclideanSpace ℝ (Fin 4)) := T.isCompactSpace
    exact noncompact_univ (EuclideanSpace ℝ (Fin 4)) (@CompactSpace.isCompact_univ _ _ hcomp)
  exact ⟨hempty, nonempty_homeomorph_closedBall_fourDimOneHandlebody_zero⟩

/-- Standard-Lean-axioms verification that the unit $4$-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1` is a Hausdorff, compact, connected, orientable
smooth $4$-manifold modelled on `EuclideanSpace ℝ (Fin 4)`. -/
theorem sphere_four_orientable_manifold :
    ∃ (_ : T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
      (_ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
      (_ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)),
      IsManifold (𝓡 4) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∧
        TauCeti.Orientable (𝓡 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 5)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hconn : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  exact ⟨inferInstance, inferInstance, hconn, inferInstance, inferInstance,
    TauCeti.orientable_sphere⟩

end BaseCasesAndSharpness

/-! ### 2. Gay–Kirby Balanced Trisection Existence Pillar and Corollaries -/

section PublishedPillar

/-- **Gay–Kirby Balanced Trisection Existence Theorem** (D. Gay and R. Kirby, *Trisecting
4-manifolds*, *Geom. Topol.* **20** (2016), no. 6, 3097–3132, Theorem 1,
`doi:10.2140/gt.2016.20.3097`): every closed, connected, oriented smooth $4$-manifold $X$
admits a balanced $(g; k, k, k)$-trisection with $k \le g$.

Justification: Constructing a balanced trisection on an arbitrary closed, connected, oriented
smooth $4$-manifold requires generic Morse $2$-function (wrinkled fibration) singularity
theory over $\mathbb{R}^2$, Cerf-theoretic fold/cusp simplification into three handlebody
sectors meeting along a central genus-$g$ surface, and stabilization to equalize sector genera,
comprising > 5,000 lines of differential-topological machinery absent from Mathlib and
TauCeti. -/
megatheorem gay_kirby_balanced_trisection_existence
    (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
    [TauCeti.Orientable (𝓡 4) X] :
    ∃ g k : ℕ, k ≤ g ∧ Nonempty (GayKirbyTrisection X g k k k)

/-- Every closed, connected, oriented smooth $4$-manifold $X$ admits a balanced
$(g; k, k, k)$-trisection with $k \le g$ satisfying `GayKirbyTrisection.IsBalanced`. -/
@[megatheorem_corollary]
theorem exists_balanced_gayKirbyTrisection_isBalanced
    (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
    [TauCeti.Orientable (𝓡 4) X] :
    ∃ g k : ℕ, ∃ T : GayKirbyTrisection X g k k k, k ≤ g ∧ T.IsBalanced := by
  obtain ⟨g, k, hkg, ⟨T⟩⟩ := gay_kirby_balanced_trisection_existence X
  exact ⟨g, k, T, hkg, T.isBalanced_same⟩

/-- Any topological space $Y$ homeomorphic to a closed, connected, oriented smooth
$4$-manifold $X$ inherits a balanced $(g; k, k, k)$-trisection with $k \le g$. -/
@[megatheorem_corollary]
theorem exists_balanced_gayKirbyTrisection_of_homeomorph
    {X : Type u} {Y : Type v} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
    [IsManifold (𝓡 4) ∞ X] [TauCeti.Orientable (𝓡 4) X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ∃ g k : ℕ, ∃ T : GayKirbyTrisection Y g k k k, k ≤ g ∧ T.IsBalanced := by
  obtain ⟨g, k, hkg, ⟨T⟩⟩ := gay_kirby_balanced_trisection_existence X
  exact ⟨g, k, T.mapHomeomorph e, hkg, (T.mapHomeomorph e).isBalanced_same⟩

/-- Application of the Gay–Kirby balanced trisection existence theorem to the unit $4$-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`. -/
@[megatheorem_corollary]
theorem exists_balanced_gayKirbyTrisection_sphere_four :
    ∃ g k : ℕ, k ≤ g ∧
      Nonempty (GayKirbyTrisection (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) g k k k) := by
  obtain ⟨_, _, hconn, hchart, hmfld, hori⟩ := sphere_four_orientable_manifold
  exact @gay_kirby_balanced_trisection_existence
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    inferInstance inferInstance inferInstance hconn hchart hmfld hori

end PublishedPillar

end PaperLib.LowDimTopology.FourManifold
