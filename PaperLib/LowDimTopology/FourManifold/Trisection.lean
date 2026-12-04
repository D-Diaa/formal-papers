/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LowDimTopology.Handlebody.Basic

/-!
# Four-Dimensional 1-Handlebodies and Gay–Kirby Trisections

This module formalizes the topological foundations of standard $4$-dimensional orientable
$1$-handlebodies and Gay–Kirby $(g; k_1, k_2, k_3)$-trisections of topological spaces under
standard Lean axioms.

## Main definitions

* `PaperLib.LowDimTopology.FourManifold.fourDimOneHandlebody`: standard $4$-dimensional
  $1$-handlebody $\natural^k(S^1 \times B^3)$, modeled as `TauCeti.handlebody k ×ˢ [-1, 1]`.
* `PaperLib.LowDimTopology.FourManifold.GayKirbyTrisection`: topological Gay–Kirby
  $(g; k_1, k_2, k_3)$-trisection of a space `X` into three sectors homeomorphic to
  `fourDimOneHandlebody kᵢ` with pairwise disjoint interiors, pairwise intersections
  homeomorphic to `TauCeti.handlebody g`, and triple intersection homeomorphic to
  `frontier (TauCeti.handlebody g)`.
* `PaperLib.LowDimTopology.FourManifold.GayKirbyTrisection.IsBalanced`: balance predicate
  `k₁ = k₂ ∧ k₂ = k₃`.
* `PaperLib.LowDimTopology.FourManifold.GayKirbyTrisection.mapHomeomorph`: transport of a
  trisection along a homeomorphism `X ≃ₜ Y`.
* `PaperLib.LowDimTopology.FourManifold.GayKirbyTrisection.rotateSectors`: cyclic permutation of
  the three sectors from $(g; k_1, k_2, k_3)$ to $(g; k_2, k_3, k_1)$.

## Main results

* `PaperLib.LowDimTopology.FourManifold.fourDimOneHandlebody_def`,
  `PaperLib.LowDimTopology.FourManifold.mem_fourDimOneHandlebody_iff`,
  `PaperLib.LowDimTopology.FourManifold.isCompact_fourDimOneHandlebody`,
  `PaperLib.LowDimTopology.FourManifold.isClosed_fourDimOneHandlebody`,
  `PaperLib.LowDimTopology.FourManifold.fourDimOneHandlebody_zero`,
  `PaperLib.LowDimTopology.FourManifold.nonempty_homeomorph_closedBall_fourDimOneHandlebody_zero`:
  compactness, closedness, and $k = 0$ closed $4$-ball identification for `fourDimOneHandlebody`.
* `PaperLib.LowDimTopology.FourManifold.GayKirbyTrisection.isBalanced_iff`,
  `PaperLib.LowDimTopology.FourManifold.GayKirbyTrisection.isBalanced_same`,
  `PaperLib.LowDimTopology.FourManifold.GayKirbyTrisection.isBalanced_rotateSectors_iff`:
  balance characterizations and invariance under cyclic sector rotation.
* `PaperLib.LowDimTopology.FourManifold.GayKirbyTrisection.isCompact_sector`,
  `PaperLib.LowDimTopology.FourManifold.GayKirbyTrisection.isClosed_sector`,
  `PaperLib.LowDimTopology.FourManifold.GayKirbyTrisection.isCompact_inter`,
  `PaperLib.LowDimTopology.FourManifold.GayKirbyTrisection.isCompact_central`,
  `PaperLib.LowDimTopology.FourManifold.GayKirbyTrisection.isCompactSpace`:
  compactness and closedness of sectors, pairwise intersections, central surface, and ambient
  space.
* `PaperLib.LowDimTopology.FourManifold.isEmpty_gayKirbyTrisection_euclideanSpace_four`:
  sharpness witness showing Euclidean $4$-space admits no Gay–Kirby trisection.

## References

* D. Gay and R. Kirby, *Trisecting 4-manifolds*, *Geom. Topol.* **20** (2016), no. 6, 3097–3132,
  doi:10.2140/gt.2016.20.3097.
-/

public section

noncomputable section

open Metric Set Topology

namespace PaperLib.LowDimTopology.FourManifold

universe u v

/-- The standard $4$-dimensional orientable $1$-handlebody $\natural^k(S^1 \times B^3)$, modeled
inside $(\mathbb{C} \times \mathbb{R}) \times \mathbb{R}$ as `TauCeti.handlebody k ×ˢ [-1, 1]`. -/
def fourDimOneHandlebody (k : ℕ) : Set ((ℂ × ℝ) × ℝ) :=
  TauCeti.handlebody k ×ˢ Icc (-1) 1

/-- Definitional unfolding of `fourDimOneHandlebody`. -/
theorem fourDimOneHandlebody_def (k : ℕ) :
    fourDimOneHandlebody k = TauCeti.handlebody k ×ˢ Icc (-1) 1 := by
  rfl

/-- Membership characterization for `fourDimOneHandlebody`. -/
@[grind =]
theorem mem_fourDimOneHandlebody_iff {k : ℕ} {x : (ℂ × ℝ) × ℝ} :
    x ∈ fourDimOneHandlebody k ↔ x.1 ∈ TauCeti.handlebody k ∧ x.2 ∈ Icc (-1) 1 :=
  Iff.rfl

/-- Every standard $4$-dimensional $1$-handlebody is compact. -/
theorem isCompact_fourDimOneHandlebody (k : ℕ) : IsCompact (fourDimOneHandlebody k) :=
  (TauCeti.isCompact_handlebody k).prod isCompact_Icc

/-- Every standard $4$-dimensional $1$-handlebody is closed in `(ℂ × ℝ) × ℝ`. -/
theorem isClosed_fourDimOneHandlebody (k : ℕ) : IsClosed (fourDimOneHandlebody k) :=
  (isCompact_fourDimOneHandlebody k).isClosed

/-- The genus-$0$ $4$-dimensional $1$-handlebody is the closed unit ball in `(ℂ × ℝ) × ℝ`. -/
theorem fourDimOneHandlebody_zero :
    fourDimOneHandlebody 0 = closedBall (0 : (ℂ × ℝ) × ℝ) 1 := by
  rw [fourDimOneHandlebody_def, TauCeti.handlebody_zero,
    show Icc (-1 : ℝ) 1 = closedBall (0 : ℝ) 1 by rw [Real.closedBall_eq_Icc]; norm_num,
    closedBall_prod_same]
  rfl

/-- The closed unit $4$-ball in `EuclideanSpace ℝ (Fin 4)` is homeomorphic to
`fourDimOneHandlebody 0`. -/
theorem nonempty_homeomorph_closedBall_fourDimOneHandlebody_zero :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ fourDimOneHandlebody 0) := by
  have hfin :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Module.finrank ℝ ((ℂ × ℝ) × ℝ) := by
    simp [Complex.finrank_real_complex]
  exact ⟨(TauCeti.closedBallHomeomorphOfFinrankEq hfin).trans
    (Homeomorph.setCongr fourDimOneHandlebody_zero.symm)⟩

/-- **Gay–Kirby $(g; k_1, k_2, k_3)$-trisection** of a topological space $X$ (Gay and Kirby 2016,
*Geom. Topol.* 20, Definition 1): a cover $X = X_0 \cup X_1 \cup X_2$ by three subspaces with
pairwise disjoint interiors such that $X_i \cong \natural^{k_i}(S^1 \times B^3)$, each pairwise
intersection $X_i \cap X_j$ ($i \neq j$) is homeomorphic to the genus-$g$ $3$-dimensional
handlebody `TauCeti.handlebody g`, and the triple intersection $X_0 \cap X_1 \cap X_2$ is
homeomorphic to the closed genus-$g$ central surface `frontier (TauCeti.handlebody g)`. -/
@[ext]
structure GayKirbyTrisection (X : Type u) [TopologicalSpace X] (g k₁ k₂ k₃ : ℕ) where
  /-- The three $4$-dimensional sectors $X_0, X_1, X_2 \subseteq X$. -/
  sector : Fin 3 → Set X
  /-- The three sectors cover $X$. -/
  iUnion_sector : (⋃ i : Fin 3, sector i) = Set.univ
  /-- Distinct sectors have disjoint open interiors in $X$. -/
  pairwise_disjoint_interior :
    Pairwise fun i j ↦ Disjoint (interior (sector i)) (interior (sector j))
  /-- Each sector $X_i$ is homeomorphic to the $4$-dimensional $1$-handlebody of genus $k_i$. -/
  sector_homeomorph : ∀ i : Fin 3,
    Nonempty (↥(sector i) ≃ₜ fourDimOneHandlebody (![k₁, k₂, k₃] i))
  /-- Each off-diagonal intersection $X_i \cap X_j$ is homeomorphic to `TauCeti.handlebody g`. -/
  inter_homeomorph : ∀ i j : Fin 3, i ≠ j →
    Nonempty (↥(sector i ∩ sector j) ≃ₜ TauCeti.handlebody g)
  /-- The triple intersection $X_0 \cap X_1 \cap X_2$ is homeomorphic to the closed genus-$g$
  surface `frontier (TauCeti.handlebody g)`. -/
  central_homeomorph :
    Nonempty (↥(sector 0 ∩ sector 1 ∩ sector 2) ≃ₜ frontier (TauCeti.handlebody g))

namespace GayKirbyTrisection

variable {X : Type u} [TopologicalSpace X] {g k₁ k₂ k₃ : ℕ}

/-- A $(g; k_1, k_2, k_3)$-trisection is **balanced** when $k_1 = k_2 = k_3$. -/
def IsBalanced (_ : GayKirbyTrisection X g k₁ k₂ k₃) : Prop :=
  k₁ = k₂ ∧ k₂ = k₃

/-- Unfolding characterization of `GayKirbyTrisection.IsBalanced`. -/
@[grind =]
theorem isBalanced_iff (T : GayKirbyTrisection X g k₁ k₂ k₃) :
    T.IsBalanced ↔ k₁ = k₂ ∧ k₂ = k₃ :=
  Iff.rfl

/-- Every $(g; k_1, k_1, k_1)$-trisection is balanced. -/
theorem isBalanced_same (T : GayKirbyTrisection X g k₁ k₁ k₁) : T.IsBalanced :=
  ⟨rfl, rfl⟩

/-- Every sector of a `GayKirbyTrisection` is compact. -/
theorem isCompact_sector (T : GayKirbyTrisection X g k₁ k₂ k₃) (i : Fin 3) :
    IsCompact (T.sector i) := by
  obtain ⟨e⟩ := T.sector_homeomorph i
  have hcomp : CompactSpace (fourDimOneHandlebody (![k₁, k₂, k₃] i)) :=
    isCompact_iff_compactSpace.mp (isCompact_fourDimOneHandlebody _)
  have hdom : CompactSpace ↥(T.sector i) := e.symm.compactSpace
  simpa using isCompact_range (continuous_subtype_val : Continuous (Subtype.val : T.sector i → X))

/-- In a Hausdorff space, every sector of a `GayKirbyTrisection` is closed. -/
theorem isClosed_sector [T2Space X] (T : GayKirbyTrisection X g k₁ k₂ k₃) (i : Fin 3) :
    IsClosed (T.sector i) :=
  (T.isCompact_sector i).isClosed

/-- Every pairwise handlebody intersection $X_i \cap X_j$ ($i \neq j$) is compact. -/
theorem isCompact_inter (T : GayKirbyTrisection X g k₁ k₂ k₃) {i j : Fin 3} (hij : i ≠ j) :
    IsCompact (T.sector i ∩ T.sector j) := by
  obtain ⟨e⟩ := T.inter_homeomorph i j hij
  have hcomp : CompactSpace (TauCeti.handlebody g) :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_handlebody g)
  have hdom : CompactSpace ↥(T.sector i ∩ T.sector j) := e.symm.compactSpace
  simpa using isCompact_range
    (continuous_subtype_val : Continuous (Subtype.val : ↥(T.sector i ∩ T.sector j) → X))

/-- The central genus-$g$ surface $X_0 \cap X_1 \cap X_2$ is compact. -/
theorem isCompact_central (T : GayKirbyTrisection X g k₁ k₂ k₃) :
    IsCompact (T.sector 0 ∩ T.sector 1 ∩ T.sector 2) := by
  obtain ⟨e⟩ := T.central_homeomorph
  have hfr : IsCompact (frontier (TauCeti.handlebody g)) :=
    (TauCeti.isCompact_handlebody g).of_isClosed_subset isClosed_frontier
      (frontier_subset_iff_isClosed.mpr (TauCeti.isClosed_handlebody g))
  have hcomp : CompactSpace (frontier (TauCeti.handlebody g)) :=
    isCompact_iff_compactSpace.mp hfr
  have hdom : CompactSpace ↥(T.sector 0 ∩ T.sector 1 ∩ T.sector 2) := e.symm.compactSpace
  have hrc := isCompact_range
    (continuous_subtype_val :
      Continuous (Subtype.val : ↥(T.sector 0 ∩ T.sector 1 ∩ T.sector 2) → X))
  rwa [Subtype.range_coe] at hrc

/-- Push a `GayKirbyTrisection` forward along any homeomorphism `e : X ≃ₜ Y`. -/
def mapHomeomorph {Y : Type v} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (T : GayKirbyTrisection X g k₁ k₂ k₃) : GayKirbyTrisection Y g k₁ k₂ k₃ where
  sector i := e '' T.sector i
  iUnion_sector := by
    rw [← image_iUnion, T.iUnion_sector, image_univ, e.surjective.range_eq]
  pairwise_disjoint_interior i j hij := by
    dsimp only
    rw [← e.image_interior, ← e.image_interior, disjoint_iff_inter_eq_empty,
      ← image_inter e.injective, (T.pairwise_disjoint_interior hij).inter_eq, image_empty]
  sector_homeomorph i := by
    obtain ⟨h⟩ := T.sector_homeomorph i
    exact ⟨(e.image (T.sector i)).symm.trans h⟩
  inter_homeomorph i j hij := by
    obtain ⟨h⟩ := T.inter_homeomorph i j hij
    have heq : e '' T.sector i ∩ e '' T.sector j = e '' (T.sector i ∩ T.sector j) :=
      (image_inter e.injective).symm
    exact ⟨(Homeomorph.setCongr heq).trans ((e.image _).symm.trans h)⟩
  central_homeomorph := by
    obtain ⟨h⟩ := T.central_homeomorph
    have heq : (e '' T.sector 0 ∩ e '' T.sector 1) ∩ e '' T.sector 2 =
        e '' (T.sector 0 ∩ T.sector 1 ∩ T.sector 2) := by
      rw [← image_inter e.injective, ← image_inter e.injective]
    exact ⟨(Homeomorph.setCongr heq).trans ((e.image _).symm.trans h)⟩

/-- Cyclic permutation $(X_0, X_1, X_2) \mapsto (X_1, X_2, X_0)$ sends a $(g; k_1, k_2, k_3)$-
trisection to a $(g; k_2, k_3, k_1)$-trisection. -/
def rotateSectors (T : GayKirbyTrisection X g k₁ k₂ k₃) :
    GayKirbyTrisection X g k₂ k₃ k₁ where
  sector := ![T.sector 1, T.sector 2, T.sector 0]
  iUnion_sector := by
    rw [← T.iUnion_sector]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exacts [⟨1, hi⟩, ⟨2, hi⟩, ⟨0, hi⟩],
      fun ⟨i, hi⟩ ↦ by fin_cases i; exacts [⟨2, hi⟩, ⟨0, hi⟩, ⟨1, hi⟩]⟩
  pairwise_disjoint_interior i j hij := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact T.pairwise_disjoint_interior (by decide)
    · exact T.pairwise_disjoint_interior (by decide)
    · exact T.pairwise_disjoint_interior (by decide)
    · exact (hij rfl).elim
    · exact T.pairwise_disjoint_interior (by decide)
    · exact T.pairwise_disjoint_interior (by decide)
    · exact T.pairwise_disjoint_interior (by decide)
    · exact (hij rfl).elim
  sector_homeomorph i := by
    fin_cases i
    · exact T.sector_homeomorph 1
    · exact T.sector_homeomorph 2
    · exact T.sector_homeomorph 0
  inter_homeomorph i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact T.inter_homeomorph 1 2 (by decide)
    · exact T.inter_homeomorph 1 0 (by decide)
    · exact T.inter_homeomorph 2 1 (by decide)
    · exact T.inter_homeomorph 2 0 (by decide)
    · exact T.inter_homeomorph 0 1 (by decide)
    · exact T.inter_homeomorph 0 2 (by decide)
  central_homeomorph := by
    obtain ⟨h⟩ := T.central_homeomorph
    have heq : (![T.sector 1, T.sector 2, T.sector 0] 0 ∩
        ![T.sector 1, T.sector 2, T.sector 0] 1) ∩
        ![T.sector 1, T.sector 2, T.sector 0] 2 =
        T.sector 0 ∩ T.sector 1 ∩ T.sector 2 := by
      ext x
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mem_inter_iff]
      tauto
    exact ⟨(Homeomorph.setCongr heq).trans h⟩

/-- Cyclic sector rotation preserves balance of a Gay–Kirby trisection. -/
theorem isBalanced_rotateSectors_iff (T : GayKirbyTrisection X g k₁ k₂ k₃) :
    T.rotateSectors.IsBalanced ↔ T.IsBalanced :=
  ⟨fun ⟨h₂₃, h₃₁⟩ ↦ ⟨(h₂₃.trans h₃₁).symm, h₂₃⟩,
    fun ⟨h₁₂, h₂₃⟩ ↦ ⟨h₂₃, (h₁₂.trans h₂₃).symm⟩⟩

/-- Every space admitting a Gay–Kirby trisection is compact. -/
theorem isCompactSpace (T : GayKirbyTrisection X g k₁ k₂ k₃) : CompactSpace X := by
  rw [← isCompact_univ_iff, ← T.iUnion_sector]
  exact isCompact_iUnion fun i ↦ T.isCompact_sector i

end GayKirbyTrisection

/-- Euclidean $4$-space $\mathbb{R}^4$ is non-compact and therefore admits no Gay–Kirby
trisection. -/
theorem isEmpty_gayKirbyTrisection_euclideanSpace_four (g k₁ k₂ k₃ : ℕ) :
    IsEmpty (GayKirbyTrisection (EuclideanSpace ℝ (Fin 4)) g k₁ k₂ k₃) :=
  ⟨fun T ↦ noncompact_univ (EuclideanSpace ℝ (Fin 4))
    (@CompactSpace.isCompact_univ _ _ T.isCompactSpace)⟩

end PaperLib.LowDimTopology.FourManifold
