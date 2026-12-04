/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Geometric Quantization Energy and Voronoi Combinatorics

This module develops metric-space Voronoi combinatorics, Delone `n^{-1/d}` scaling, and
measure-theoretic power-`r` quantization energy functionals for finite point configurations on
pseudometric measure spaces and compact `C¹` Riemannian manifolds.

On any pseudometric space `(X, dist)` and finite configuration `Y : Finset X`, we define strict
empty-circumcircle Voronoi adjacency (`PaperLib.Metric.IsVoronoiNeighbor`), the finite neighbor
set (`PaperLib.Metric.voronoiNeighborSet`), edge-count degree (`PaperLib.Metric.voronoiEdgeCount`),
degree-`k` Voronoi defect count (`PaperLib.Metric.voronoiDefectCount`), and Voronoi vertices
incident to at least three closed Voronoi cells (`PaperLib.Metric.voronoiVertexCells`,
`PaperLib.Metric.IsVoronoiVertex`), together with their invariance under isometric equivalences.

On any pseudometric measurable space `(M, μ)`, we define the extended `[0, ∞]`-valued power-`r`
quantization energy `PaperLib.Metric.eQuantizationEnergy` via Lebesgue `lintegral`, avoiding
non-integrability zero collapse on non-compact or heavy-tailed spaces, together with optimal
`n`-point quantization minimizers (`PaperLib.Metric.IsQuantizationMinimizer`) and Delone
`n^{-1/d}` scaling (`PaperLib.Metric.HasDeloneScaling`). On compact pseudometric spaces equipped
with a finite measure `μ`, we define the real-valued power-`r` quantization energy
`PaperLib.Metric.quantizationEnergy`, establish its exact equivalence with `eQuantizationEnergy`
for `r ≥ 0`, prove subset monotonicity for `r ≥ 0`, Voronoi-cell decomposition under null
bisectors, existence of `n`-point minimizers, monotonicity in `n`, strict positivity on infinite
metric spaces with open-positive finite measures, and the empirical Voronoi measure variance
`PaperLib.Metric.voronoiMeasureVariance`. Finally, we specialize these constructions to `C¹`
Riemannian manifolds (`PaperLib.Manifold.voronoiAreaVariance`,
`PaperLib.Manifold.exists_isQuantizationMinimizer_riemannianVolume`) and relate them to the
intrinsic Riemannian distance via `IsRiemannianManifold`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Metric.IsVoronoiNeighbor`, `PaperLib.Metric.voronoiNeighborSet`,
  `PaperLib.Metric.voronoiEdgeCount`, `PaperLib.Metric.voronoiDefectCount`: strict Voronoi
  neighbor relation, neighbor set, cell edge degree, and degree-`k` defect count on a
  pseudometric space, with isometric invariance.
* `PaperLib.Metric.voronoiVertexCells`, `PaperLib.Metric.IsVoronoiVertex`: incident Voronoi cell
  set and three-cell Voronoi vertex predicate.
* `PaperLib.Metric.HasDeloneScaling`, `PaperLib.Metric.hasDeloneScaling_two_iff`,
  `PaperLib.Metric.singleton_separation_and_covering_le_diam`: Delone `n^{-1/d}` scaling, `d = 2`
  specialization, and the `n = 1` compact diameter bound.
* `PaperLib.Metric.eQuantizationEnergy`, `PaperLib.Metric.quantizationEnergy`,
  `PaperLib.Metric.IsQuantizationMinimizer`: extended and compact finite-measure power-`r`
  quantization energy functionals and optimal `n`-point configurations.
* `PaperLib.Metric.exists_isQuantizationMinimizer_of_le_enatCard`,
  `PaperLib.Metric.exists_isQuantizationMinimizer`,
  `PaperLib.Metric.quantizationEnergy_mono_subset`,
  `PaperLib.Metric.quantizationEnergy_eq_sum_voronoiCell`,
  `PaperLib.Metric.quantizationEnergy_pos_of_infinite`: existence, monotonicity, Voronoi-cell
  splitting, and positivity of quantization energy.
* `PaperLib.Metric.voronoiMeasureVariance`, `PaperLib.Manifold.voronoiAreaVariance`,
  `PaperLib.Manifold.eQuantizationEnergy_riemannianVolume_eq_lintegral_riemannianEDist`,
  `PaperLib.Manifold.quantizationEnergy_riemannianVolume_eq_integral_riemannianEDist`:
  Voronoi measure/volume variance and intrinsic Riemannian distance specializations.

## References

* L. Fejes Tóth, *Sur la représentation d'une population infinie par un nombre fini d'éléments*,
  Acta Math. Acad. Sci. Hungar. **10** (1959), 299--304, DOI `10.1007/bf02024494`.
* S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*, Lecture
  Notes in Math. **1730**, Springer, 2000, DOI `10.1007/bfb0103945`.
* P. M. Gruber, *Optimum quantization and its applications*, Adv. Math. **186** (2004), no. 2,
  456--497, DOI `10.1016/j.aim.2003.07.017`.
-/

public section

noncomputable section

open Bundle Function MeasureTheory Set
open scoped ENNReal Manifold NNReal Topology

universe u v

namespace PaperLib

open _root_.Metric (IsDelaunayPair diam dist_le_diam_of_mem isClosed_voronoiCell
  isDelaunayPair_iff iUnion_voronoiCell_of_finite mem_voronoiCell_iff voronoiCell
  voronoiCell_image_isometryEquiv voronoiCell_singleton_self)

/-! ### Metric-space Voronoi neighbor, defect, and vertex combinatorics -/

namespace Metric

section VoronoiCombinatorics

variable {X : Type u} [PseudoMetricSpace X] {X' : Type v} [PseudoMetricSpace X']

/-- Two distinct sites `y, y' ∈ Y` are **strict Voronoi neighbors** if there exists a witness point
`x : X` equidistant from `y` and `y'` and strictly closer to `y` than to every other site in `Y`.
-/
def IsVoronoiNeighbor (Y : Finset X) (y y' : X) : Prop :=
  y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
    ∃ x : X, dist x y = dist x y' ∧ ∀ z ∈ Y, z ≠ y → z ≠ y' → dist x y < dist x z

/-- Equivalence characterization of `PaperLib.Metric.IsVoronoiNeighbor`. -/
theorem isVoronoiNeighbor_iff {Y : Finset X} {y y' : X} :
    IsVoronoiNeighbor Y y y' ↔
      y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
        ∃ x : X, dist x y = dist x y' ∧ ∀ z ∈ Y, z ≠ y → z ≠ y' → dist x y < dist x z :=
  Iff.rfl

/-- Left membership projection for `PaperLib.Metric.IsVoronoiNeighbor`. -/
theorem IsVoronoiNeighbor.left_mem {Y : Finset X} {y y' : X} (h : IsVoronoiNeighbor Y y y') :
    y ∈ Y :=
  h.1

/-- Right membership projection for `PaperLib.Metric.IsVoronoiNeighbor`. -/
theorem IsVoronoiNeighbor.right_mem {Y : Finset X} {y y' : X} (h : IsVoronoiNeighbor Y y y') :
    y' ∈ Y :=
  h.2.1

/-- Distinctness projection for `PaperLib.Metric.IsVoronoiNeighbor`. -/
theorem IsVoronoiNeighbor.ne {Y : Finset X} {y y' : X} (h : IsVoronoiNeighbor Y y y') :
    y ≠ y' :=
  h.2.2.1

/-- No point is a Voronoi neighbor of itself. -/
theorem not_isVoronoiNeighbor_self (Y : Finset X) (y : X) : ¬ IsVoronoiNeighbor Y y y :=
  fun h ↦ h.ne rfl

/-- `PaperLib.Metric.IsVoronoiNeighbor` is symmetric in `y` and `y'`. -/
theorem IsVoronoiNeighbor.symm {Y : Finset X} {y y' : X} (h : IsVoronoiNeighbor Y y y') :
    IsVoronoiNeighbor Y y' y := by
  rcases h with ⟨hy, hy', hne, x, hdist, hlt⟩
  exact ⟨hy', hy, hne.symm, x, hdist.symm, fun z hz hzy' hzy ↦ hdist ▸ hlt z hz hzy hzy'⟩

/-- Commutativity equivalence for `PaperLib.Metric.IsVoronoiNeighbor`. -/
theorem isVoronoiNeighbor_comm {Y : Finset X} {y y' : X} :
    IsVoronoiNeighbor Y y y' ↔ IsVoronoiNeighbor Y y' y :=
  ⟨IsVoronoiNeighbor.symm, IsVoronoiNeighbor.symm⟩

/-- If `y` and `y'` are Voronoi neighbors in `Y`, their closed Voronoi cells intersect. -/
theorem IsVoronoiNeighbor.nonempty_inter_voronoiCell {Y : Finset X} {y y' : X}
    (h : IsVoronoiNeighbor Y y y') :
    (voronoiCell (Y : Set X) y ∩ voronoiCell (Y : Set X) y').Nonempty := by
  rcases h with ⟨-, -, -, x, hdist, hlt⟩
  refine ⟨x, mem_voronoiCell_iff.2 fun z hz ↦ ?_, mem_voronoiCell_iff.2 fun z hz ↦ ?_⟩
  · by_cases hzy : z = y
    · subst hzy; exact le_rfl
    · by_cases hzy' : z = y'
      · subst hzy'; exact hdist.le
      · exact (hlt z hz hzy hzy').le
  · rw [← hdist]
    by_cases hzy : z = y
    · subst hzy; exact le_rfl
    · by_cases hzy' : z = y'
      · subst hzy'; exact hdist.le
      · exact (hlt z hz hzy hzy').le

/-- Every strict Voronoi neighbor pair is a Delaunay pair. -/
theorem IsVoronoiNeighbor.isDelaunayPair {Y : Finset X} {y y' : X}
    (h : IsVoronoiNeighbor Y y y') : IsDelaunayPair (Y : Set X) y y' :=
  isDelaunayPair_iff.2 ⟨h.left_mem, h.right_mem, h.ne, h.nonempty_inter_voronoiCell⟩

/-- `PaperLib.Metric.IsVoronoiNeighbor` is invariant under isometric equivalences `e : X ≃ᵢ X'`. -/
theorem isVoronoiNeighbor_map_isometryEquiv_iff (e : X ≃ᵢ X') {Y : Finset X} {y y' : X} :
    IsVoronoiNeighbor (Y.map e.toEmbedding) (e y) (e y') ↔ IsVoronoiNeighbor Y y y' := by
  constructor
  · rintro ⟨hy, hy', hne, x', hx', hlt'⟩
    have hy0 : y ∈ Y := by simpa using hy
    have hy0' : y' ∈ Y := by simpa using hy'
    have hne0 : y ≠ y' := fun h ↦ hne (congrArg e h)
    refine ⟨hy0, hy0', hne0, e.symm x', ?_, fun z hz hzy hzy' ↦ ?_⟩
    · rw [← e.dist_eq, ← e.dist_eq (e.symm x') y', e.apply_symm_apply]
      exact hx'
    · have hz' : e z ∈ Y.map e.toEmbedding := Finset.mem_map.2 ⟨z, hz, rfl⟩
      have := hlt' (e z) hz' (e.injective.ne hzy) (e.injective.ne hzy')
      rwa [← e.dist_eq (e.symm x') y, ← e.dist_eq (e.symm x') z, e.apply_symm_apply]
  · rintro ⟨hy, hy', hne, x, hx, hlt⟩
    refine ⟨Finset.mem_map.2 ⟨y, hy, rfl⟩, Finset.mem_map.2 ⟨y', hy', rfl⟩, e.injective.ne hne,
      e x, by simpa [e.dist_eq] using hx, fun z' hz' hzy hzy' ↦ ?_⟩
    rcases Finset.mem_map.1 hz' with ⟨z, hz, rfl⟩
    have h1 : e.toEmbedding z = e z := rfl
    rw [h1] at hzy hzy' ⊢
    have := hlt z hz (fun h ↦ hzy (congrArg e h)) (fun h ↦ hzy' (congrArg e h))
    simpa [e.dist_eq] using this

/-- The finite set of strict Voronoi neighbors of `y` in `Y`. -/
def voronoiNeighborSet (Y : Finset X) (y : X) : Finset X :=
  @Finset.filter X (fun y' ↦ IsVoronoiNeighbor Y y y') (Classical.decPred _) Y

/-- Unapplied definition lemma for `PaperLib.Metric.voronoiNeighborSet`. -/
theorem voronoiNeighborSet_def (Y : Finset X) (y : X) :
    voronoiNeighborSet Y y =
      @Finset.filter X (fun y' ↦ IsVoronoiNeighbor Y y y') (Classical.decPred _) Y :=
  (rfl)

@[simp]
theorem mem_voronoiNeighborSet {Y : Finset X} {y y' : X} :
    y' ∈ voronoiNeighborSet Y y ↔ IsVoronoiNeighbor Y y y' := by
  classical
  rw [voronoiNeighborSet, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨h.right_mem, h⟩⟩

/-- Every Voronoi neighbor of `y` belongs to `Y`. -/
theorem voronoiNeighborSet_subset (Y : Finset X) (y : X) : voronoiNeighborSet Y y ⊆ Y := by
  classical
  exact Finset.filter_subset _ Y

/-- `y` does not belong to `voronoiNeighborSet Y y`. -/
theorem notMem_voronoiNeighborSet_self (Y : Finset X) (y : X) : y ∉ voronoiNeighborSet Y y := by
  simp [not_isVoronoiNeighbor_self]

/-- If `y ∉ Y`, its Voronoi neighbor set in `Y` is empty. -/
theorem voronoiNeighborSet_eq_empty_of_notMem {Y : Finset X} {y : X} (hy : y ∉ Y) :
    voronoiNeighborSet Y y = ∅ :=
  Finset.eq_empty_iff_forall_notMem.2 fun _ h ↦ hy (mem_voronoiNeighborSet.1 h).left_mem

/-- Equivariance of `PaperLib.Metric.voronoiNeighborSet` under isometric equivalences
`e : X ≃ᵢ X'`. -/
theorem voronoiNeighborSet_map_isometryEquiv (e : X ≃ᵢ X') (Y : Finset X) (y : X) :
    voronoiNeighborSet (Y.map e.toEmbedding) (e y) =
      (voronoiNeighborSet Y y).map e.toEmbedding := by
  ext z
  constructor
  · intro hz
    have hmem : z ∈ Y.map e.toEmbedding := voronoiNeighborSet_subset _ _ hz
    rcases Finset.mem_map.1 hmem with ⟨w, -, rfl⟩
    rw [mem_voronoiNeighborSet] at hz
    change IsVoronoiNeighbor (Y.map e.toEmbedding) (e y) (e w) at hz
    rw [isVoronoiNeighbor_map_isometryEquiv_iff] at hz
    exact Finset.mem_map.2 ⟨w, mem_voronoiNeighborSet.2 hz, rfl⟩
  · rintro hz
    rcases Finset.mem_map.1 hz with ⟨w, hw, rfl⟩
    rw [mem_voronoiNeighborSet]
    change IsVoronoiNeighbor (Y.map e.toEmbedding) (e y) (e w)
    exact (isVoronoiNeighbor_map_isometryEquiv_iff e).2 (mem_voronoiNeighborSet.1 hw)

/-- The Voronoi cell edge degree of `y` in `Y`, defined as `(voronoiNeighborSet Y y).card`. -/
def voronoiEdgeCount (Y : Finset X) (y : X) : ℕ :=
  (voronoiNeighborSet Y y).card

/-- Unapplied definition lemma for `PaperLib.Metric.voronoiEdgeCount`. -/
theorem voronoiEdgeCount_def (Y : Finset X) (y : X) :
    voronoiEdgeCount Y y = (voronoiNeighborSet Y y).card :=
  (rfl)

/-- If `y ∉ Y`, then `voronoiEdgeCount Y y = 0`. -/
theorem voronoiEdgeCount_eq_zero_of_notMem {Y : Finset X} {y : X} (hy : y ∉ Y) :
    voronoiEdgeCount Y y = 0 := by
  rw [voronoiEdgeCount, voronoiNeighborSet_eq_empty_of_notMem hy, Finset.card_empty]

/-- Invariance of `PaperLib.Metric.voronoiEdgeCount` under isometric equivalences `e : X ≃ᵢ X'`. -/
@[simp]
theorem voronoiEdgeCount_map_isometryEquiv (e : X ≃ᵢ X') (Y : Finset X) (y : X) :
    voronoiEdgeCount (Y.map e.toEmbedding) (e y) = voronoiEdgeCount Y y := by
  rw [voronoiEdgeCount, voronoiNeighborSet_map_isometryEquiv, Finset.card_map, voronoiEdgeCount]

/-- Number of degree-`k` Voronoi defect sites `y ∈ Y` satisfying `voronoiEdgeCount Y y ≠ k`. -/
def voronoiDefectCount (k : ℕ) (Y : Finset X) : ℕ :=
  (Y.filter fun y ↦ voronoiEdgeCount Y y ≠ k).card

/-- Unapplied definition lemma for `PaperLib.Metric.voronoiDefectCount`. -/
theorem voronoiDefectCount_def (k : ℕ) (Y : Finset X) :
    voronoiDefectCount k Y = (Y.filter fun y ↦ voronoiEdgeCount Y y ≠ k).card :=
  (rfl)

@[simp]
theorem voronoiDefectCount_empty (k : ℕ) : voronoiDefectCount k (∅ : Finset X) = 0 := by
  simp [voronoiDefectCount]

/-- The degree-`k` Voronoi defect count of `Y` is at most `Y.card`. -/
theorem voronoiDefectCount_le_card (k : ℕ) (Y : Finset X) : voronoiDefectCount k Y ≤ Y.card :=
  Finset.card_filter_le _ _

/-- Invariance of `PaperLib.Metric.voronoiDefectCount` under isometric equivalences
`e : X ≃ᵢ X'`. -/
@[simp]
theorem voronoiDefectCount_map_isometryEquiv (e : X ≃ᵢ X') (k : ℕ) (Y : Finset X) :
    voronoiDefectCount k (Y.map e.toEmbedding) = voronoiDefectCount k Y := by
  rw [voronoiDefectCount, Finset.filter_map, Finset.card_map, voronoiDefectCount]
  congr 1
  ext y
  rw [Finset.mem_filter, Finset.mem_filter]
  exact and_congr_right fun _ ↦ not_congr <| by
    change voronoiEdgeCount (Y.map e.toEmbedding) (e y) = k ↔ voronoiEdgeCount Y y = k
    rw [voronoiEdgeCount_map_isometryEquiv]

/-- The subset of sites `y ∈ Y` whose closed Voronoi cell contains `v`. -/
def voronoiVertexCells (Y : Finset X) (v : X) : Finset X :=
  @Finset.filter X (fun y ↦ v ∈ voronoiCell (Y : Set X) y) (Classical.decPred _) Y

/-- Unapplied definition lemma for `PaperLib.Metric.voronoiVertexCells`. -/
theorem voronoiVertexCells_def (Y : Finset X) (v : X) :
    voronoiVertexCells Y v =
      @Finset.filter X (fun y ↦ v ∈ voronoiCell (Y : Set X) y) (Classical.decPred _) Y :=
  (rfl)

@[simp]
theorem mem_voronoiVertexCells {Y : Finset X} {v y : X} :
    y ∈ voronoiVertexCells Y v ↔ y ∈ Y ∧ v ∈ voronoiCell (Y : Set X) y := by
  classical
  exact Finset.mem_filter

/-- A point `v : X` is a **Voronoi vertex** of `Y` if `v` belongs to at least three closed Voronoi
cells of sites in `Y`. -/
def IsVoronoiVertex (Y : Finset X) (v : X) : Prop :=
  3 ≤ (voronoiVertexCells Y v).card

@[simp]
theorem isVoronoiVertex_iff {Y : Finset X} {v : X} :
    IsVoronoiVertex Y v ↔ 3 ≤ (voronoiVertexCells Y v).card :=
  Iff.rfl

/-- Equivariance of `PaperLib.Metric.voronoiVertexCells` under isometric equivalences
`e : X ≃ᵢ X'`. -/
theorem voronoiVertexCells_map_isometryEquiv (e : X ≃ᵢ X') (Y : Finset X) (v : X) :
    voronoiVertexCells (Y.map e.toEmbedding) (e v) =
      (voronoiVertexCells Y v).map e.toEmbedding := by
  have hcoe : ((Y.map e.toEmbedding : Finset X') : Set X') = e '' (Y : Set X) := by
    ext z; simp
  ext z
  constructor
  · intro hz
    rcases mem_voronoiVertexCells.1 hz with ⟨hzY, hzv⟩
    rcases Finset.mem_map.1 hzY with ⟨y, hyY, rfl⟩
    change e v ∈ voronoiCell ((Y.map e.toEmbedding : Finset X') : Set X') (e y) at hzv
    rw [hcoe, voronoiCell_image_isometryEquiv] at hzv
    rcases hzv with ⟨w, hw, hw_eq⟩
    cases e.injective hw_eq
    exact Finset.mem_map.2 ⟨y, mem_voronoiVertexCells.2 ⟨hyY, hw⟩, rfl⟩
  · intro hz
    rcases Finset.mem_map.1 hz with ⟨y, hy, rfl⟩
    rcases mem_voronoiVertexCells.1 hy with ⟨hyY, hyv⟩
    refine mem_voronoiVertexCells.2 ⟨Finset.mem_map.2 ⟨y, hyY, rfl⟩, ?_⟩
    change e v ∈ voronoiCell ((Y.map e.toEmbedding : Finset X') : Set X') (e y)
    rw [hcoe, voronoiCell_image_isometryEquiv]
    exact ⟨v, hyv, rfl⟩

/-- Invariance of `PaperLib.Metric.IsVoronoiVertex` under isometric equivalences `e : X ≃ᵢ X'`. -/
theorem isVoronoiVertex_map_isometryEquiv_iff (e : X ≃ᵢ X') {Y : Finset X} {v : X} :
    IsVoronoiVertex (Y.map e.toEmbedding) (e v) ↔ IsVoronoiVertex Y v := by
  rw [isVoronoiVertex_iff, voronoiVertexCells_map_isometryEquiv, Finset.card_map,
    isVoronoiVertex_iff]

end VoronoiCombinatorics

/-! ### Delone `n^{-1/d}` scaling and compact base case -/

section DeloneMetric

variable {M : Type u} [PseudoMetricSpace M]

/-- A sequence of finite configurations `Y : ℕ → Finset M` satisfies **Delone `n^{-1/d}` scaling**
if there exist uniform constants `C, C' > 0` such that for every `n ≥ 1`, distinct points of `Y n`
are separated by at least `C / (n : ℝ) ^ (1 / d)` and `Y n` is a `(C' / (n : ℝ) ^ (1 / d))`-net
in `M`. -/
def HasDeloneScaling (d : ℝ) (Y : ℕ → Finset M) : Prop :=
  ∃ C > 0, ∃ C' > 0, ∀ n : ℕ, 1 ≤ n →
    (∀ y ∈ Y n, ∀ y' ∈ Y n, y ≠ y' → C / (n : ℝ) ^ (1 / d) ≤ dist y y') ∧
      (∀ x : M, ∃ y ∈ Y n, dist y x ≤ C' / (n : ℝ) ^ (1 / d))

/-- Equivalence characterization of `PaperLib.Metric.HasDeloneScaling`. -/
theorem hasDeloneScaling_iff {d : ℝ} {Y : ℕ → Finset M} :
    HasDeloneScaling d Y ↔
      ∃ C > 0, ∃ C' > 0, ∀ n : ℕ, 1 ≤ n →
        (∀ y ∈ Y n, ∀ y' ∈ Y n, y ≠ y' → C / (n : ℝ) ^ (1 / d) ≤ dist y y') ∧
          (∀ x : M, ∃ y ∈ Y n, dist y x ≤ C' / (n : ℝ) ^ (1 / d)) :=
  Iff.rfl

/-- In dimension `d = 2`, `HasDeloneScaling 2 Y` is equivalent to `n^{-1/2}` Delone scaling in
terms of `Real.sqrt n`. -/
theorem hasDeloneScaling_two_iff {Y : ℕ → Finset M} :
    HasDeloneScaling 2 Y ↔
      ∃ C > 0, ∃ C' > 0, ∀ n : ℕ, 1 ≤ n →
        (∀ y ∈ Y n, ∀ y' ∈ Y n, y ≠ y' → C / Real.sqrt n ≤ dist y y') ∧
          (∀ x : M, ∃ y ∈ Y n, dist y x ≤ C' / Real.sqrt n) := by
  simp_rw [HasDeloneScaling, ← Real.sqrt_eq_rpow]

/-- **Base case `n = 1` on compact pseudometric spaces.** Any singleton `{y₀}` on a compact
pseudometric space vacuously satisfies pairwise separation at every threshold `c` and has covering
radius bounded above by `Metric.diam (Set.univ : Set M)`. -/
theorem singleton_separation_and_covering_le_diam [CompactSpace M] (y₀ : M) (c : ℝ) :
    (∀ y ∈ ({y₀} : Finset M), ∀ y' ∈ ({y₀} : Finset M), y ≠ y' → c ≤ dist y y') ∧
      (∀ x : M, ∃ y ∈ ({y₀} : Finset M), dist y x ≤ diam (Set.univ : Set M)) := by
  refine ⟨fun y hy y' hy' hne ↦ ?_, fun x ↦ ⟨y₀, Finset.mem_singleton_self y₀, ?_⟩⟩
  · rw [Finset.mem_singleton] at hy hy'
    exact False.elim (hne (hy.trans hy'.symm))
  · exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y₀) (mem_univ x)

end DeloneMetric

/-! ### Measure-theoretic quantization energy, minimizers, and Voronoi variance -/

section ExtendedQuantization

variable {M : Type u} [PseudoMetricSpace M] [MeasurableSpace M]

/-- The extended `[0, ∞]`-valued power-`r` **quantization energy** of a finite configuration
`Y : Finset M` with respect to a measure `μ : Measure M`:
`∫⁻ x : M, (min_{y ∈ Y} edist x y) ^ r ∂μ` when `Y` is nonempty, and `⊤` when `Y = ∅`. -/
def eQuantizationEnergy (μ : Measure M) (r : ℝ) (Y : Finset M) : ℝ≥0∞ :=
  if h : Y.Nonempty then ∫⁻ x : M, (Y.inf' h fun y ↦ edist x y) ^ r ∂μ else ⊤

/-- Unapplied definition lemma for `PaperLib.Metric.eQuantizationEnergy`. -/
theorem eQuantizationEnergy_def (μ : Measure M) (r : ℝ) (Y : Finset M) :
    eQuantizationEnergy μ r Y =
      if h : Y.Nonempty then ∫⁻ x : M, (Y.inf' h fun y ↦ edist x y) ^ r ∂μ else ⊤ :=
  (rfl)

@[simp]
theorem eQuantizationEnergy_empty (μ : Measure M) (r : ℝ) :
    eQuantizationEnergy μ r (∅ : Finset M) = ⊤ := by
  simp [eQuantizationEnergy]

/-- Integral formula for `PaperLib.Metric.eQuantizationEnergy` on a nonempty configuration `Y`. -/
theorem eQuantizationEnergy_of_nonempty (μ : Measure M) (r : ℝ) {Y : Finset M} (h : Y.Nonempty) :
    eQuantizationEnergy μ r Y = ∫⁻ x : M, (Y.inf' h fun y ↦ edist x y) ^ r ∂μ := by
  simp [eQuantizationEnergy, h]

@[simp]
theorem eQuantizationEnergy_singleton (μ : Measure M) (r : ℝ) (y₀ : M) :
    eQuantizationEnergy μ r ({y₀} : Finset M) = ∫⁻ x : M, edist x y₀ ^ r ∂μ := by
  simp [eQuantizationEnergy]

/-- **Subset monotonicity of extended quantization energy.** For `r ≥ 0`, adding sites to a finite
configuration can only decrease `eQuantizationEnergy μ r`. -/
theorem eQuantizationEnergy_mono_subset (μ : Measure M) {r : ℝ} (hr : 0 ≤ r) {Y₁ Y₂ : Finset M}
    (hsub : Y₁ ⊆ Y₂) :
    eQuantizationEnergy μ r Y₂ ≤ eQuantizationEnergy μ r Y₁ := by
  by_cases hY₁ : Y₁.Nonempty
  · have hY₂ : Y₂.Nonempty := hY₁.mono hsub
    rw [eQuantizationEnergy_of_nonempty μ r hY₂, eQuantizationEnergy_of_nonempty μ r hY₁]
    refine lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hr
    exact Finset.le_inf' hY₁ _ fun y hy ↦ Finset.inf'_le _ (hsub hy)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hY₁, eQuantizationEnergy_empty]
    exact le_top

/-- **Voronoi-cell decomposition of extended quantization energy.** When `Y` is nonempty and all
pairwise equidistant bisectors `{x : M | dist x y = dist x y'}` (`y ≠ y'` in `Y`) have zero
`μ`-measure, `eQuantizationEnergy μ r Y` splits as the sum of single-site extended moments over
the closed Voronoi cells of `Y`. -/
theorem eQuantizationEnergy_eq_sum_voronoiCell [OpensMeasurableSpace M] (μ : Measure M)
    (r : ℝ) {Y : Finset M} (hY : Y.Nonempty)
    (hbis : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → μ {x : M | dist x y = dist x y'} = 0) :
    eQuantizationEnergy μ r Y =
      ∑ y ∈ Y, ∫⁻ x in voronoiCell (Y : Set M) y, edist x y ^ r ∂μ := by
  rw [eQuantizationEnergy_of_nonempty μ r hY]
  have hunion : (⋃ y ∈ Y, voronoiCell (Y : Set M) y) = Set.univ := by
    simpa using iUnion_voronoiCell_of_finite Y.finite_toSet (Finset.coe_nonempty.2 hY)
  have hdisj : Set.Pairwise (Y : Set M) (AEDisjoint μ on voronoiCell (Y : Set M)) := by
    intro y hy y' hy' hne
    refine measure_mono_null (fun x hx ↦ ?_) (hbis y hy y' hy' hne)
    exact le_antisymm (mem_voronoiCell_iff.1 hx.1 y' hy') (mem_voronoiCell_iff.1 hx.2 y hy)
  have hmeas : ∀ y ∈ Y, NullMeasurableSet (voronoiCell (Y : Set M) y) μ :=
    fun y _ ↦ (isClosed_voronoiCell (Y : Set M) y).measurableSet.nullMeasurableSet
  rw [← setLIntegral_univ, ← hunion, lintegral_biUnion_finset₀ hdisj hmeas]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  refine setLIntegral_congr_fun (isClosed_voronoiCell (Y : Set M) y).measurableSet fun x hx ↦ ?_
  have hinf : (Y.inf' hY fun z ↦ edist x z) = edist x y :=
    le_antisymm (Finset.inf'_le _ hy) (Finset.le_inf' hY _ fun z hz ↦ by
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (mem_voronoiCell_iff.1 hx z hz))
  rw [hinf]

/-- A finite configuration `Y : Finset M` is an **`n`-point quantization minimizer** at exponent
`r` with respect to `μ` if `Y.card = n` and `Y` minimizes `eQuantizationEnergy μ r` among all
nonempty configurations of cardinality at most `n`. -/
def IsQuantizationMinimizer (μ : Measure M) (r : ℝ) (n : ℕ) (Y : Finset M) : Prop :=
  Y.card = n ∧
    ∀ Z : Finset M, Z.Nonempty → Z.card ≤ n →
      eQuantizationEnergy μ r Y ≤ eQuantizationEnergy μ r Z

/-- Equivalence characterization of `PaperLib.Metric.IsQuantizationMinimizer`. -/
theorem isQuantizationMinimizer_iff {μ : Measure M} {r : ℝ} {n : ℕ} {Y : Finset M} :
    IsQuantizationMinimizer μ r n Y ↔
      Y.card = n ∧
        ∀ Z : Finset M, Z.Nonempty → Z.card ≤ n →
          eQuantizationEnergy μ r Y ≤ eQuantizationEnergy μ r Z :=
  Iff.rfl

/-- **Monotonicity of minimal extended quantization energy in the number of points.** If
`1 ≤ m ≤ n`, any `n`-point minimizer has extended quantization energy at most that of any
`m`-point minimizer. -/
theorem eQuantizationEnergy_minimizer_le {μ : Measure M} {r : ℝ} {m n : ℕ} {Ym Yn : Finset M}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hYm : IsQuantizationMinimizer μ r m Ym)
    (hYn : IsQuantizationMinimizer μ r n Yn) :
    eQuantizationEnergy μ r Yn ≤ eQuantizationEnergy μ r Ym := by
  have hcard := hYm.1
  exact hYn.2 Ym (Finset.card_pos.1 (by omega)) (hcard.le.trans hmn)

/-- Any two `n`-point quantization minimizers (`1 ≤ n`) achieve the same extended quantization
energy. -/
theorem eQuantizationEnergy_eq_of_isQuantizationMinimizer {μ : Measure M} {r : ℝ} {n : ℕ}
    {Y₁ Y₂ : Finset M} (hn : 1 ≤ n) (h₁ : IsQuantizationMinimizer μ r n Y₁)
    (h₂ : IsQuantizationMinimizer μ r n Y₂) :
    eQuantizationEnergy μ r Y₁ = eQuantizationEnergy μ r Y₂ :=
  le_antisymm (eQuantizationEnergy_minimizer_le hn le_rfl h₂ h₁)
    (eQuantizationEnergy_minimizer_le hn le_rfl h₁ h₂)

end ExtendedQuantization

private lemma continuous_inf_dist {α : Type*} [TopologicalSpace α] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun a : α ↦ s.inf' hs fun i ↦ g i a := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hg i (Finset.mem_singleton_self i)
  | cons i t hit ht ih =>
    have hgi : Continuous (g i) := hg i (Finset.mem_cons_self i t)
    have hgt : Continuous fun a : α ↦ t.inf' ht fun j ↦ g j a :=
      ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj)
    have heq : (fun a : α ↦ (Finset.cons i t hit).inf' (Finset.cons_nonempty hit) fun j ↦ g j a) =
        fun a : α ↦ min (g i a) (t.inf' ht fun j ↦ g j a) := by
      ext a
      rw [Finset.inf'_cons ht]
    rw [heq]
    exact hgi.min hgt

private lemma inf'_edist_eq_ofReal_inf'_dist {M : Type u} [PseudoMetricSpace M]
    {Y : Finset M} (hY : Y.Nonempty) (x : M) :
    (Y.inf' hY fun y ↦ edist x y) = ENNReal.ofReal (Y.inf' hY fun y ↦ dist x y) := by
  classical
  induction hY using Finset.Nonempty.cons_induction with
  | singleton a => simp [edist_dist]
  | cons a t hat ht ih =>
    rw [Finset.inf'_cons ht, Finset.inf'_cons ht, ih, edist_dist,
      (Monotone.map_min ENNReal.ofReal_mono).symm]

section RealQuantization

variable {M : Type u} [PseudoMetricSpace M] [MeasurableSpace M] (μ : Measure M)

/-- The real-valued power-`r` **quantization energy** of a finite configuration `Y : Finset M` with
respect to a measure `μ`: `∫ x : M, (min_{y ∈ Y} dist x y) ^ r ∂μ` when `Y` is nonempty, and `0`
when `Y = ∅`. Most informative when `(min_{y ∈ Y} dist x y) ^ r` is `μ`-integrable (for example
when `M` is compact, `μ` is finite, and `r ≥ 0`). -/
def quantizationEnergy (r : ℝ) (Y : Finset M) : ℝ :=
  if h : Y.Nonempty then ∫ x : M, (Y.inf' h fun y ↦ dist x y) ^ r ∂μ else 0

/-- Unapplied definition lemma for `PaperLib.Metric.quantizationEnergy`. -/
theorem quantizationEnergy_def (r : ℝ) (Y : Finset M) :
    quantizationEnergy μ r Y =
      if h : Y.Nonempty then ∫ x : M, (Y.inf' h fun y ↦ dist x y) ^ r ∂μ else 0 :=
  (rfl)

@[simp]
theorem quantizationEnergy_empty (r : ℝ) : quantizationEnergy μ r (∅ : Finset M) = 0 := by
  simp [quantizationEnergy]

/-- Integral formula for `PaperLib.Metric.quantizationEnergy` on a nonempty configuration `Y`. -/
theorem quantizationEnergy_of_nonempty (r : ℝ) {Y : Finset M} (h : Y.Nonempty) :
    quantizationEnergy μ r Y = ∫ x : M, (Y.inf' h fun y ↦ dist x y) ^ r ∂μ := by
  simp [quantizationEnergy, h]

@[simp]
theorem quantizationEnergy_singleton (r : ℝ) (y₀ : M) :
    quantizationEnergy μ r ({y₀} : Finset M) = ∫ x : M, dist x y₀ ^ r ∂μ := by
  simp [quantizationEnergy]

/-- The real-valued quantization energy is always nonnegative. -/
theorem quantizationEnergy_nonneg (r : ℝ) (Y : Finset M) : 0 ≤ quantizationEnergy μ r Y := by
  by_cases h : Y.Nonempty
  · rw [quantizationEnergy_of_nonempty μ r h]
    refine integral_nonneg fun x ↦ Real.rpow_nonneg ?_ r
    exact Finset.le_inf' h _ fun _ _ ↦ dist_nonneg
  · simp [quantizationEnergy, h]

end RealQuantization

section CompactFiniteMeasure

variable {M : Type u} [PseudoMetricSpace M] [CompactSpace M] [MeasurableSpace M]
  (μ : Measure M) [IsFiniteMeasure μ]

private lemma integrable_inf_dist_rpow [OpensMeasurableSpace M] {r : ℝ} (hr : 0 ≤ r)
    {Y : Finset M} (hY : Y.Nonempty) :
    Integrable (fun x : M ↦ (Y.inf' hY fun y ↦ dist x y) ^ r) μ :=
  ((continuous_inf_dist hY fun _ _ ↦ continuous_id.dist continuous_const).rpow_const
    fun _ ↦ Or.inr hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- For `r ≥ 0` and nonempty `Y` on a compact open-measurable space with a finite measure `μ`,
`eQuantizationEnergy μ r Y` equals `ENNReal.ofReal (quantizationEnergy μ r Y)`. -/
theorem eQuantizationEnergy_eq_ofReal_quantizationEnergy [OpensMeasurableSpace M]
    {r : ℝ} (hr : 0 ≤ r) {Y : Finset M} (hY : Y.Nonempty) :
    eQuantizationEnergy μ r Y = ENNReal.ofReal (quantizationEnergy μ r Y) := by
  rw [eQuantizationEnergy_of_nonempty μ r hY, quantizationEnergy_of_nonempty μ r hY]
  have hint := integrable_inf_dist_rpow μ hr hY
  have hnn : 0 ≤ᵐ[μ] fun x : M ↦ (Y.inf' hY fun y ↦ dist x y) ^ r :=
    Filter.Eventually.of_forall fun x ↦
      Real.rpow_nonneg (Finset.le_inf' hY _ fun _ _ ↦ dist_nonneg) r
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine lintegral_congr fun x ↦ ?_
  rw [inf'_edist_eq_ofReal_inf'_dist,
    ENNReal.ofReal_rpow_of_nonneg (Finset.le_inf' hY _ fun _ _ ↦ dist_nonneg) hr]

/-- For `r ≥ 0` and nonempty `Y` on a compact open-measurable finite-measure space,
`eQuantizationEnergy μ r Y < ⊤`. -/
theorem eQuantizationEnergy_lt_top [OpensMeasurableSpace M]
    {r : ℝ} (hr : 0 ≤ r) {Y : Finset M} (hY : Y.Nonempty) :
    eQuantizationEnergy μ r Y < ⊤ := by
  rw [eQuantizationEnergy_eq_ofReal_quantizationEnergy μ hr hY]
  exact ENNReal.ofReal_lt_top

/-- On a compact open-measurable finite-measure space, `quantizationEnergy μ r Y` equals
`(eQuantizationEnergy μ r Y).toReal` for every `r ≥ 0` and every finite `Y`. -/
theorem quantizationEnergy_eq_toReal_eQuantizationEnergy [OpensMeasurableSpace M]
    {r : ℝ} (hr : 0 ≤ r) (Y : Finset M) :
    quantizationEnergy μ r Y = (eQuantizationEnergy μ r Y).toReal := by
  by_cases hY : Y.Nonempty
  · rw [eQuantizationEnergy_eq_ofReal_quantizationEnergy μ hr hY,
      ENNReal.toReal_ofReal (quantizationEnergy_nonneg μ r Y)]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hY, quantizationEnergy_empty,
      eQuantizationEnergy_empty, ENNReal.toReal_top]

/-- Characterization of `IsQuantizationMinimizer` in terms of real-valued `quantizationEnergy`
when `r ≥ 0` and `n ≥ 1` on a compact open-measurable finite-measure space. -/
theorem isQuantizationMinimizer_iff_quantizationEnergy [OpensMeasurableSpace M]
    {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n) {Y : Finset M} :
    IsQuantizationMinimizer μ r n Y ↔
      Y.card = n ∧
        ∀ Z : Finset M, Z.Nonempty → Z.card ≤ n →
          quantizationEnergy μ r Y ≤ quantizationEnergy μ r Z := by
  rw [isQuantizationMinimizer_iff]
  refine and_congr_right fun hcard ↦ ?_
  have hY : Y.Nonempty := Finset.card_pos.1 (by omega)
  refine forall_congr' fun Z ↦ forall_congr' fun hZ ↦ forall_congr' fun _ ↦ ?_
  rw [eQuantizationEnergy_eq_ofReal_quantizationEnergy μ hr hY,
    eQuantizationEnergy_eq_ofReal_quantizationEnergy μ hr hZ,
    ENNReal.ofReal_le_ofReal_iff (quantizationEnergy_nonneg μ r Z)]

/-- **Monotonicity of minimal quantization energy in the number of points.** If `1 ≤ m ≤ n` and
`r ≥ 0`, any `n`-point minimizer has quantization energy at most that of any `m`-point minimizer. -/
theorem quantizationEnergy_minimizer_le [OpensMeasurableSpace M] {r : ℝ} (hr : 0 ≤ r)
    {m n : ℕ} {Ym Yn : Finset M} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hYm : IsQuantizationMinimizer μ r m Ym) (hYn : IsQuantizationMinimizer μ r n Yn) :
    quantizationEnergy μ r Yn ≤ quantizationEnergy μ r Ym := by
  have hYm' := (isQuantizationMinimizer_iff_quantizationEnergy μ hr hm).1 hYm
  have hYn' := (isQuantizationMinimizer_iff_quantizationEnergy μ hr (hm.trans hmn)).1 hYn
  exact hYn'.2 Ym (Finset.card_pos.1 (by omega)) (hYm'.1.le.trans hmn)

/-- Any two `n`-point quantization minimizers (`1 ≤ n`, `r ≥ 0`) achieve the same real-valued
quantization energy. -/
theorem quantizationEnergy_eq_of_isQuantizationMinimizer [OpensMeasurableSpace M] {r : ℝ}
    (hr : 0 ≤ r) {n : ℕ} {Y₁ Y₂ : Finset M} (hn : 1 ≤ n)
    (h₁ : IsQuantizationMinimizer μ r n Y₁) (h₂ : IsQuantizationMinimizer μ r n Y₂) :
    quantizationEnergy μ r Y₁ = quantizationEnergy μ r Y₂ :=
  le_antisymm (quantizationEnergy_minimizer_le μ hr hn le_rfl h₂ h₁)
    (quantizationEnergy_minimizer_le μ hr hn le_rfl h₁ h₂)

/-- **Subset monotonicity of quantization energy.** On a compact open-measurable space with a
finite measure `μ`, adding sites to a nonempty configuration can only decrease
`quantizationEnergy μ r` for every `r ≥ 0`. -/
theorem quantizationEnergy_mono_subset [OpensMeasurableSpace M] {r : ℝ} (hr : 0 ≤ r)
    {Y₁ Y₂ : Finset M} (hY₁ : Y₁.Nonempty) (hsub : Y₁ ⊆ Y₂) :
    quantizationEnergy μ r Y₂ ≤ quantizationEnergy μ r Y₁ := by
  have hY₂ : Y₂.Nonempty := hY₁.mono hsub
  rw [quantizationEnergy_of_nonempty μ r hY₂, quantizationEnergy_of_nonempty μ r hY₁]
  refine integral_mono (integrable_inf_dist_rpow μ hr hY₂)
    (integrable_inf_dist_rpow μ hr hY₁) fun x ↦ ?_
  refine Real.rpow_le_rpow (Finset.le_inf' hY₂ _ fun _ _ ↦ dist_nonneg) ?_ hr
  exact Finset.le_inf' hY₁ _ fun y hy ↦ Finset.inf'_le _ (hsub hy)

/-- **Voronoi-cell decomposition of quantization energy.** When `0 ≤ r` and all pairwise
equidistant bisectors `{x : M | dist x y = dist x y'}` (`y ≠ y'` in `Y`) have zero `μ`-measure,
`quantizationEnergy μ r Y` splits as the sum of single-site moments over the closed Voronoi cells
of `Y`. -/
theorem quantizationEnergy_eq_sum_voronoiCell [OpensMeasurableSpace M] {r : ℝ} (hr : 0 ≤ r)
    (Y : Finset M) (hbis : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → μ {x : M | dist x y = dist x y'} = 0) :
    quantizationEnergy μ r Y =
      ∑ y ∈ Y, ∫ x in voronoiCell (Y : Set M) y, dist x y ^ r ∂μ := by
  by_cases hY : Y.Nonempty
  · rw [quantizationEnergy_of_nonempty μ r hY]
    have hunion : (⋃ y ∈ Y, voronoiCell (Y : Set M) y) = Set.univ := by
      simpa using iUnion_voronoiCell_of_finite Y.finite_toSet (Finset.coe_nonempty.2 hY)
    have hdisj : Set.Pairwise (Y : Set M) (AEDisjoint μ on voronoiCell (Y : Set M)) := by
      intro y hy y' hy' hne
      refine measure_mono_null (fun x hx ↦ ?_) (hbis y hy y' hy' hne)
      exact le_antisymm (mem_voronoiCell_iff.1 hx.1 y' hy') (mem_voronoiCell_iff.1 hx.2 y hy)
    have hmeas : ∀ y ∈ Y, NullMeasurableSet (voronoiCell (Y : Set M) y) μ :=
      fun y _ ↦ (isClosed_voronoiCell (Y : Set M) y).measurableSet.nullMeasurableSet
    have hint : IntegrableOn (fun x : M ↦ (Y.inf' hY fun y ↦ dist x y) ^ r)
        (⋃ y ∈ Y, voronoiCell (Y : Set M) y) μ := by
      rw [hunion]
      exact (integrable_inf_dist_rpow μ hr hY).integrableOn
    rw [← setIntegral_univ, ← hunion,
      TauCeti.MeasureTheory.integral_biUnion_finset₀ Y hdisj hmeas hint]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    refine setIntegral_congr_fun (isClosed_voronoiCell (Y : Set M) y).measurableSet
      fun x hx ↦ ?_
    have hinf : (Y.inf' hY fun z ↦ dist x z) = dist x y :=
      le_antisymm (Finset.inf'_le _ hy)
        (Finset.le_inf' hY _ fun z hz ↦ mem_voronoiCell_iff.1 hx z hz)
    rw [hinf]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hY]
    simp

private lemma exists_superset_card_eq_of_le_enatCard {α : Type*} (s : Finset α) {n : ℕ}
    (hs : s.card ≤ n) (hn : (n : ℕ∞) ≤ ENat.card α) :
    ∃ t : Finset α, s ⊆ t ∧ t.card = n := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n - s.card = k := ⟨n - s.card, rfl⟩
  induction k generalizing s with
  | zero =>
    exact ⟨s, Finset.Subset.refl s, by omega⟩
  | succ m ih =>
    have hlt : s.card < n := by omega
    have hlt_card : (s.card : ℕ∞) < ENat.card α := lt_of_lt_of_le (by exact_mod_cast hlt) hn
    obtain ⟨a, ha⟩ := Finset.exists_notMem_of_card_lt_enatCard hlt_card
    have hcard_ins : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    obtain ⟨t, hsub, ht⟩ := ih (insert a s) (by omega) (by omega)
    exact ⟨t, (Finset.subset_insert a s).trans hsub, ht⟩

/-- **Existence of `n`-point quantization minimizers under `n ≤ ENat.card M`.** On any compact
open-measurable pseudometric space equipped with a finite measure `μ` and containing at least
`n ≥ 1` points, there exists an `n`-point quantization minimizer for every `r ≥ 0`. -/
theorem exists_isQuantizationMinimizer_of_le_enatCard [OpensMeasurableSpace M]
    {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n) (hcard : (n : ℕ∞) ≤ ENat.card M) :
    ∃ Y : Finset M, IsQuantizationMinimizer μ r n Y := by
  classical
  have hFin : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩
  obtain ⟨U₀, -, hU₀_card⟩ := exists_superset_card_eq_of_le_enatCard (∅ : Finset M)
    (Nat.zero_le n) hcard
  obtain ⟨m₀, -⟩ := Finset.card_pos.1 (by omega : 0 < U₀.card)
  let G (p : Fin n → M) (x : M) : ℝ :=
    ((Finset.univ : Finset (Fin n)).inf' hFin fun i ↦ dist x (p i)) ^ r
  let F (p : Fin n → M) : ℝ := ∫ x : M, G p x ∂μ
  have hF_eq : ∀ p : Fin n → M, F p = quantizationEnergy μ r (Finset.univ.image p) := fun p ↦ by
    rw [quantizationEnergy_of_nonempty μ r (hFin.image p)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [G]
    rw [Finset.inf'_image]
    rfl
  have hF_cont : Continuous F := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ : M ↦ diam (Set.univ : Set M) ^ r) ?_ ?_ (integrable_const _) ?_
    · intro p
      exact ((continuous_inf_dist hFin fun i _ ↦
        continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hr).aestronglyMeasurable
    · intro p
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hnn : 0 ≤ (Finset.univ : Finset (Fin n)).inf' hFin fun i ↦ dist x (p i) :=
        Finset.le_inf' hFin _ fun _ _ ↦ dist_nonneg
      have hle : ((Finset.univ : Finset (Fin n)).inf' hFin fun i ↦ dist x (p i)) ≤
          diam (Set.univ : Set M) :=
        (Finset.inf'_le _ (Finset.mem_univ ⟨0, hn⟩)).trans
          (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ _))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn r)]
      exact Real.rpow_le_rpow hnn hle hr
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      exact (continuous_inf_dist hFin fun i _ ↦
        continuous_const.dist (continuous_apply i)).rpow_const fun _ ↦ Or.inr hr
  have hne_pi : (Set.univ : Set (Fin n → M)).Nonempty := ⟨fun _ ↦ m₀, mem_univ _⟩
  obtain ⟨p₀, -, hp₀_min⟩ := isCompact_univ.exists_isMinOn hne_pi hF_cont.continuousOn
  let S₀ : Finset M := Finset.univ.image p₀
  have hS₀_ne : S₀.Nonempty := hFin.image p₀
  have hS₀_card : S₀.card ≤ n := Finset.card_image_le.trans (by simp)
  obtain ⟨Y, hsub, hY_card⟩ := exists_superset_card_eq_of_le_enatCard S₀ hS₀_card hcard
  refine ⟨Y, (isQuantizationMinimizer_iff_quantizationEnergy μ hr hn).2
    ⟨hY_card, fun Z hZ hZ_card ↦ ?_⟩⟩
  let z₀ : M := hZ.choose
  have hz₀ : z₀ ∈ Z := hZ.choose_spec
  let e : Fin Z.card ≃ Z := Z.equivFin.symm
  let p (i : Fin n) : M := if hi : (i : ℕ) < Z.card then (e ⟨i, hi⟩).1 else z₀
  have himg_Z : Finset.univ.image p = Z := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp [p]
      split_ifs with hi
      · exact (e ⟨i, hi⟩).2
      · exact hz₀
    · intro hz
      let j : Fin Z.card := e.symm ⟨z, hz⟩
      refine ⟨⟨j.1, j.2.trans_le hZ_card⟩, ?_⟩
      simp [p, j.2, j]
  calc quantizationEnergy μ r Y
      ≤ quantizationEnergy μ r S₀ := quantizationEnergy_mono_subset μ hr hS₀_ne hsub
    _ = F p₀ := (hF_eq p₀).symm
    _ ≤ F p := hp₀_min (mem_univ p)
    _ = quantizationEnergy μ r Z := by rw [hF_eq p, himg_Z]

/-- **Existence of `n`-point quantization minimizers on compact infinite pseudometric spaces.** -/
theorem exists_isQuantizationMinimizer [OpensMeasurableSpace M] [Infinite M]
    {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Y : Finset M, IsQuantizationMinimizer μ r n Y :=
  exists_isQuantizationMinimizer_of_le_enatCard μ hr hn (by simp)

/-- **Existence of `n`-point quantization minimizers on compact connected nontrivial `T₁`
pseudometric spaces.** -/
theorem exists_isQuantizationMinimizer_of_nontrivial [OpensMeasurableSpace M]
    [T1Space M] [ConnectedSpace M] [Nontrivial M] {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Y : Finset M, IsQuantizationMinimizer μ r n Y := by
  have : Infinite M := by
    refine Infinite.of_not_fintype fun hfin ↦ ?_
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    let _ := hfin
    have hopen : IsOpen ({x} : Set M) := by
      rw [← compl_compl ({x} : Set M)]
      exact (Set.toFinite ({x} : Set M)ᶜ).isClosed.isOpen_compl
    have hclopen : IsClopen ({x} : Set M) := ⟨isClosed_singleton, hopen⟩
    rcases isClopen_iff.1 hclopen with h0 | huniv
    · exact Set.singleton_nonempty x |>.ne_empty h0
    · exact hxy ((Set.mem_singleton_iff.1 (huniv.symm ▸ mem_univ y)).symm)
  exact exists_isQuantizationMinimizer μ hr hn

end CompactFiniteMeasure

section VoronoiVariance

variable {M : Type u} [PseudoMetricSpace M] [MeasurableSpace M] (μ : Measure M)

/-- Empirical variance of the `μ`-measures of the closed Voronoi cells of `Y` around the
equal-share mean `μ.real Set.univ / Y.card`. -/
def voronoiMeasureVariance (Y : Finset M) : ℝ :=
  if Y.Nonempty then
    (1 / (Y.card : ℝ)) *
      ∑ y ∈ Y, (μ.real (voronoiCell (Y : Set M) y) - μ.real Set.univ / (Y.card : ℝ)) ^ 2
  else 0

/-- Unapplied definition lemma for `PaperLib.Metric.voronoiMeasureVariance`. -/
theorem voronoiMeasureVariance_def (Y : Finset M) :
    voronoiMeasureVariance μ Y =
      if Y.Nonempty then
        (1 / (Y.card : ℝ)) *
          ∑ y ∈ Y, (μ.real (voronoiCell (Y : Set M) y) - μ.real Set.univ / (Y.card : ℝ)) ^ 2
      else 0 :=
  (rfl)

@[simp]
theorem voronoiMeasureVariance_empty : voronoiMeasureVariance μ (∅ : Finset M) = 0 := by
  simp [voronoiMeasureVariance]

/-- Formula for `PaperLib.Metric.voronoiMeasureVariance` on a nonempty configuration `Y`. -/
theorem voronoiMeasureVariance_of_nonempty {Y : Finset M} (h : Y.Nonempty) :
    voronoiMeasureVariance μ Y =
      (1 / (Y.card : ℝ)) *
        ∑ y ∈ Y, (μ.real (voronoiCell (Y : Set M) y) - μ.real Set.univ / (Y.card : ℝ)) ^ 2 := by
  simp [voronoiMeasureVariance, h]

/-- `PaperLib.Metric.voronoiMeasureVariance` is nonnegative for every configuration `Y`. -/
theorem voronoiMeasureVariance_nonneg (Y : Finset M) : 0 ≤ voronoiMeasureVariance μ Y := by
  by_cases h : Y.Nonempty
  · rw [voronoiMeasureVariance_of_nonempty μ h]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · simp [voronoiMeasureVariance, h]

@[simp]
theorem voronoiMeasureVariance_singleton (y₀ : M) :
    voronoiMeasureVariance μ ({y₀} : Finset M) = 0 := by
  rw [voronoiMeasureVariance_of_nonempty μ (Finset.singleton_nonempty y₀)]
  simp [voronoiCell_singleton_self]

end VoronoiVariance

section MetricMeasurePositivity

/-- On any compact infinite Borel metric space equipped with a finite open-positive measure `μ`,
every nonempty finite configuration `Y` has strictly positive quantization energy for every
exponent `r ≥ 0`. -/
theorem quantizationEnergy_pos_of_infinite {M : Type u} [MetricSpace M] [CompactSpace M]
    [Infinite M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {r : ℝ} (hr : 0 ≤ r) {Y : Finset M} (hY : Y.Nonempty) :
    0 < quantizationEnergy μ r Y := by
  rw [quantizationEnergy_of_nonempty μ r hY]
  have hcont : Continuous fun x : M ↦ (Y.inf' hY fun y ↦ dist x y) ^ r :=
    (continuous_inf_dist hY fun _ _ ↦ continuous_id.dist continuous_const).rpow_const
      fun _ ↦ Or.inr hr
  have hint : Integrable (fun x : M ↦ (Y.inf' hY fun y ↦ dist x y) ^ r) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : 0 ≤ fun x : M ↦ (Y.inf' hY fun y ↦ dist x y) ^ r := fun x ↦
    Real.rpow_nonneg (Finset.le_inf' hY _ fun _ _ ↦ dist_nonneg) r
  obtain ⟨x₀, hx₀⟩ := (Set.infinite_univ.sdiff Y.finite_toSet).nonempty
  have hx₀_notMem : x₀ ∉ Y := fun hmem ↦ hx₀.2 hmem
  have hinf_pos : 0 < Y.inf' hY fun y ↦ dist x₀ y := by
    rw [Finset.lt_inf'_iff]
    intro y hy
    exact dist_pos.mpr fun heq ↦ hx₀_notMem (heq ▸ hy)
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint hnn
    (Real.rpow_pos_of_pos hinf_pos r).ne'

end MetricMeasurePositivity

end Metric

/-! ### Riemannian quantization specializations -/

namespace Manifold

section IntrinsicRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- When `M` is equipped with its intrinsic Riemannian metric (`IsRiemannianManifold I M`),
`PaperLib.Metric.eQuantizationEnergy (TauCeti.riemannianVolume I M) r Y` equals the Lebesgue
integral of `(min_{y ∈ Y} riemannianEDist I x y) ^ r`. -/
theorem eQuantizationEnergy_riemannianVolume_eq_lintegral_riemannianEDist [LindelofSpace M]
    [_root_.IsRiemannianManifold I M] (r : ℝ) {Y : Finset M} (hY : Y.Nonempty) :
    PaperLib.Metric.eQuantizationEnergy (TauCeti.riemannianVolume I M) r Y =
      ∫⁻ x : M, (Y.inf' hY fun y ↦ _root_.Manifold.riemannianEDist I x y) ^ r
        ∂TauCeti.riemannianVolume I M := by
  rw [PaperLib.Metric.eQuantizationEnergy_of_nonempty _ r hY]
  refine lintegral_congr fun x ↦ ?_
  simp only [_root_.IsRiemannianManifold.out (I := I)]

/-- On a compact `C¹` Riemannian manifold equipped with its intrinsic Riemannian metric
(`IsRiemannianManifold I M`), `PaperLib.Metric.quantizationEnergy (TauCeti.riemannianVolume I M)
r Y` equals the Bochner integral of `(min_{y ∈ Y} (riemannianEDist I x y).toReal) ^ r`. -/
theorem quantizationEnergy_riemannianVolume_eq_integral_riemannianEDist [CompactSpace M]
    [_root_.IsRiemannianManifold I M] (r : ℝ) {Y : Finset M} (hY : Y.Nonempty) :
    PaperLib.Metric.quantizationEnergy (TauCeti.riemannianVolume I M) r Y =
      ∫ x : M, (Y.inf' hY fun y ↦ (_root_.Manifold.riemannianEDist I x y).toReal) ^ r
        ∂TauCeti.riemannianVolume I M := by
  rw [PaperLib.Metric.quantizationEnergy_of_nonempty _ r hY]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [dist_edist, _root_.IsRiemannianManifold.out (I := I)]

end IntrinsicRiemannian

section CompactRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Existence of `n`-point quantization minimizers on compact `C¹` Riemannian manifolds with
respect to `TauCeti.riemannianVolume I M` whenever `(n : ℕ∞) ≤ ENat.card M`. -/
theorem exists_isQuantizationMinimizer_riemannianVolume {r : ℝ} (hr : 0 ≤ r) {n : ℕ}
    (hn : 1 ≤ n) (hcard : (n : ℕ∞) ≤ ENat.card M) :
    ∃ Y : Finset M, PaperLib.Metric.IsQuantizationMinimizer (TauCeti.riemannianVolume I M) r n Y :=
  PaperLib.Metric.exists_isQuantizationMinimizer_of_le_enatCard
    (TauCeti.riemannianVolume I M) hr hn hcard

/-- Empirical variance of the Riemannian volumes of the Voronoi cells of `Y` around the equal-share
mean `riemannianTotalVolume I M / Y.card`. -/
def voronoiAreaVariance (Y : Finset M) : ℝ :=
  if Y.Nonempty then
    (1 / (Y.card : ℝ)) *
      ∑ y ∈ Y,
        ((TauCeti.riemannianVolume I M).real (voronoiCell (Y : Set M) y) -
          TauCeti.riemannianTotalVolume I M / (Y.card : ℝ)) ^ 2
  else 0

/-- Unapplied definition lemma for `PaperLib.Manifold.voronoiAreaVariance`. -/
theorem voronoiAreaVariance_def (Y : Finset M) :
    voronoiAreaVariance I Y =
      if Y.Nonempty then
        (1 / (Y.card : ℝ)) *
          ∑ y ∈ Y,
            ((TauCeti.riemannianVolume I M).real (voronoiCell (Y : Set M) y) -
              TauCeti.riemannianTotalVolume I M / (Y.card : ℝ)) ^ 2
      else 0 :=
  (rfl)

/-- Identification of `PaperLib.Manifold.voronoiAreaVariance` with
`PaperLib.Metric.voronoiMeasureVariance (TauCeti.riemannianVolume I M)`. -/
theorem voronoiAreaVariance_eq_sum (Y : Finset M) :
    voronoiAreaVariance I Y =
      PaperLib.Metric.voronoiMeasureVariance (TauCeti.riemannianVolume I M) Y := by
  simp [voronoiAreaVariance, PaperLib.Metric.voronoiMeasureVariance,
    TauCeti.riemannianTotalVolume_def]

@[simp]
theorem voronoiAreaVariance_empty : voronoiAreaVariance I (∅ : Finset M) = 0 := by
  simp [voronoiAreaVariance]

/-- Formula for `PaperLib.Manifold.voronoiAreaVariance` on a nonempty configuration `Y`. -/
theorem voronoiAreaVariance_of_nonempty {Y : Finset M} (h : Y.Nonempty) :
    voronoiAreaVariance I Y =
      (1 / (Y.card : ℝ)) *
        ∑ y ∈ Y,
          ((TauCeti.riemannianVolume I M).real (voronoiCell (Y : Set M) y) -
            TauCeti.riemannianTotalVolume I M / (Y.card : ℝ)) ^ 2 := by
  simp [voronoiAreaVariance, h]

/-- `PaperLib.Manifold.voronoiAreaVariance` is nonnegative for every configuration `Y`. -/
theorem voronoiAreaVariance_nonneg (Y : Finset M) : 0 ≤ voronoiAreaVariance I Y := by
  rw [voronoiAreaVariance_eq_sum]
  exact PaperLib.Metric.voronoiMeasureVariance_nonneg _ Y

@[simp]
theorem voronoiAreaVariance_singleton (y₀ : M) :
    voronoiAreaVariance I ({y₀} : Finset M) = 0 := by
  rw [voronoiAreaVariance_eq_sum]
  simp

end CompactRiemannian

end Manifold

section Examples

example : PaperLib.Metric.IsVoronoiNeighbor ({(-1 : ℝ), 1} : Finset ℝ) (-1) 1 := by
  refine ⟨by simp, by simp, by norm_num, 0, by simp, fun z hz hzm hzp ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> contradiction

example : PaperLib.Metric.voronoiDefectCount 1 ({(-1 : ℝ), 1} : Finset ℝ) = 0 := by
  have h1 : PaperLib.Metric.voronoiEdgeCount ({(-1 : ℝ), 1} : Finset ℝ) (-1) = 1 := by
    have hset : PaperLib.Metric.voronoiNeighborSet ({(-1 : ℝ), 1} : Finset ℝ) (-1) = {1} := by
      ext z
      rw [PaperLib.Metric.mem_voronoiNeighborSet, Finset.mem_singleton]
      constructor
      · intro hz
        have hmem := hz.right_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact False.elim (hz.ne rfl)
        · rfl
      · rintro rfl
        refine ⟨by simp, by simp, by norm_num, 0, by simp, fun w hw hwm hwp ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> contradiction
    rw [PaperLib.Metric.voronoiEdgeCount, hset, Finset.card_singleton]
  have h2 : PaperLib.Metric.voronoiEdgeCount ({(-1 : ℝ), 1} : Finset ℝ) 1 = 1 := by
    have hset : PaperLib.Metric.voronoiNeighborSet ({(-1 : ℝ), 1} : Finset ℝ) 1 = {-1} := by
      ext z
      rw [PaperLib.Metric.mem_voronoiNeighborSet, Finset.mem_singleton]
      constructor
      · intro hz
        have hmem := hz.right_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · rfl
        · exact False.elim (hz.ne rfl)
      · rintro rfl
        refine ⟨by simp, by simp, by norm_num, 0, by simp, fun w hw hwm hwp ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> contradiction
    rw [PaperLib.Metric.voronoiEdgeCount, hset, Finset.card_singleton]
  rw [PaperLib.Metric.voronoiDefectCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl <;> simp [h1, h2]

example (r : ℝ) :
    PaperLib.Metric.eQuantizationEnergy (0 : Measure ℝ) r ({0} : Finset ℝ) = 0 := by
  simp

example :
    PaperLib.Metric.eQuantizationEnergy (volume : Measure ℝ) 2 ({0} : Finset ℝ) = ⊤ := by
  simp only [PaperLib.Metric.eQuantizationEnergy_singleton]
  have hle : ∀ x : ℝ, (if 1 ≤ x then (1 : ℝ≥0∞) else 0) ≤ edist x 0 ^ (2 : ℝ) := by
    intro x
    split_ifs with hx
    · rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
      have hx1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal x := by
        simpa using ENNReal.ofReal_le_ofReal hx
      simpa using ENNReal.rpow_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 2)
    · exact bot_le
  have hint : ∫⁻ x : ℝ, (if 1 ≤ x then (1 : ℝ≥0∞) else 0) = ⊤ := by
    have hset : (fun x : ℝ ↦ if 1 ≤ x then (1 : ℝ≥0∞) else 0) =
        (Set.Ici (1 : ℝ)).indicator (fun _ ↦ 1) := by
      ext x; simp [Set.indicator]
    rw [hset, lintegral_indicator measurableSet_Ici, setLIntegral_one, Real.volume_Ici]
  exact top_unique (hint ▸ lintegral_mono hle)

end Examples

end PaperLib
