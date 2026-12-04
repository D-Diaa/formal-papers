module

public import PaperLib.Combinatorics.SimpleGraph.RectangleVisibility.Basic
public import PaperLib.Combinatorics.SimpleGraph.FractionalPacking
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Axis-Parallel Rectangle Packing, Piercing, and Point Relaxation

Foundational combinatorics and linear-programming relaxation theory for finite families of
non-degenerate planar axis-parallel rectangles `R : Finset AxisAlignedRect` in `ℝ × ℝ`:

1. **Intersection graphs and the 2D Helly theorem (`intersectionGraph`,
   `biInter_closedSet_nonempty_of_pairwise`)**: adjacency by overlapping closed sets, coordinate and
   disjointness criteria, decidable equality and intersection-graph adjacency, and the
   two-dimensional closed-rectangle Helly theorem proved from the one-dimensional interval Helly
   theorem along `xIcc` and `yIcc`, identifying nonempty cliques of `intersectionGraph R` with
   common-point rectangle subfamilies (`isClique_intersectionGraph_iff_exists_point`).
2. **Packing number `ν(R)` and piercing number `τ(R)` (`packingNumber`, `IsPiercingSet`,
   `piercingNumber`)**: equivalence between geometric piercing sets and clique coverings of
   `intersectionGraph R` (`exists_isPiercingSet_card_le_iff_isCliqueCoverable`), attainment,
   monotonicity, boundary values, the sandwich bound `packingNumber R ≤ piercingNumber R`, and the
   triangle-free bound `R.card ≤ 2 * piercingNumber R`.
3. **Point relaxation `α*(R)` (`IsPointFeasible`, `pointRelaxationNumber`)**: point-wise
   weight constraints `∑ r : R with p ∈ r.1.closedSet, w r ≤ 1`, equivalence with clique
   feasibility on `intersectionGraph R` (`isPointFeasible_iff_isCliqueFeasible`),
   identification `pointRelaxationNumber R = (intersectionGraph R).fractionalPackingNumber`,
   attainment, rationality, sandwich chain
   `packingNumber R ≤ pointRelaxationNumber R ≤ piercingNumber R`, and triangle-free lower bound
   `(R.card : ℝ) / 2 ≤ pointRelaxationNumber R`.
4. **Symmetries and separated-union additivity**: invariance of `intersectionGraph`,
   `packingNumber`, `piercingNumber`, and `pointRelaxationNumber` under planar translations,
   diagonal coordinate swap, and axis reflections, together with binary (`∪`) and indexed
   (`biUnion`) additivity across closed-disjoint subfamilies.
5. **Domain-authentic 5-cycle witness**: explicit five-rectangle family `cycleFiveFinset` whose
   intersection graph is isomorphic to `cycleGraph 5`, strictly separating
   `packingNumber = 2 < pointRelaxationNumber = 5 / 2 < piercingNumber = 3`, with explicit
   positive and negative witnesses for `IsPiercingSet` and `IsPointFeasible`.

## Main declarations

* `PaperLib.EuclideanGeometry.AxisAlignedRect.intersectionGraph`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.biInter_closedSet_nonempty_of_pairwise`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.biInter_closedSet_nonempty_of_isClique`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.isClique_intersectionGraph_iff_exists_point`
* `PaperLib.EuclideanGeometry.AxisAlignedRect.packingNumber`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.exists_pairwiseDisjoint_subset_card_eq_packingNumber`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.card_le_packingNumber_of_pairwiseDisjoint`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.IsPiercingSet`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.piercingNumber`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.exists_isPiercingSet_card_le_iff_isCliqueCoverable`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.exists_isPiercingSet_card_eq_piercingNumber`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.packingNumber_le_piercingNumber`
* `PaperLib.EuclideanGeometry.AxisAlignedRect.IsPointFeasible`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.isPointFeasible_iff_isCliqueFeasible`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.pointRelaxationNumber`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.pointRelaxationNumber_eq_fractionalPackingNumber`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.exists_isPointFeasible_eq_pointRelaxationNumber`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.pointRelaxationNumber_mem_range_ratCast`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.packingNumber_le_pointRelaxationNumber`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.pointRelaxationNumber_le_piercingNumber`,
  `AxisAlignedRect.half_card_le_pointRelaxationNumber_of_cliqueFree_three`
* `PaperLib.EuclideanGeometry.AxisAlignedRect.intersectionGraphImageTranslateIso`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.intersectionGraphImageSwapAxesIso`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.intersectionGraphUnionIso`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.intersectionGraphBiUnionIso`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.packingNumber_biUnion_of_pairwiseDisjoint`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.piercingNumber_biUnion_of_pairwiseDisjoint`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.pointRelaxationNumber_biUnion_of_pairwiseDisjoint`
* `PaperLib.EuclideanGeometry.AxisAlignedRect.cycleFiveFinset`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.intersectionGraphCycleFiveIso`,
  `AxisAlignedRect.packingNumber_pointRelaxationNumber_piercingNumber_cycleFive`
-/

public section

namespace PaperLib.EuclideanGeometry.AxisAlignedRect

open PaperLib.EuclideanGeometry (AxisAlignedRect)
open PaperLib.EuclideanGeometry.AxisAlignedRect

/-! ### 0. Decidability and Coordinate Intersection Helpers -/

section Helpers

/-- Decidable equality on `AxisAlignedRect` induced by decidable real coordinate equality. -/
noncomputable instance instDecidableEqAxisAlignedRect : DecidableEq AxisAlignedRect :=
  fun r₁ r₂ ↦ decidable_of_iff
    (r₁.x₁ = r₂.x₁ ∧ r₁.x₂ = r₂.x₂ ∧ r₁.y₁ = r₂.y₁ ∧ r₁.y₂ = r₂.y₂)
    AxisAlignedRect.ext_iff.symm

/-- Decidable membership of a planar point in the closed set of an `AxisAlignedRect`. -/
noncomputable instance instDecidableMemClosedSet (p : ℝ × ℝ) (r : AxisAlignedRect) :
    Decidable (p ∈ r.closedSet) :=
  decidable_of_iff ((r.x₁ ≤ p.1 ∧ p.1 ≤ r.x₂) ∧ (r.y₁ ≤ p.2 ∧ p.2 ≤ r.y₂)) mem_closedSet.symm

/-- Two closed rectangles intersect if and only if they are not disjoint. -/
theorem nonempty_inter_closedSet_iff_not_disjoint {r₁ r₂ : AxisAlignedRect} :
    (r₁.closedSet ∩ r₂.closedSet).Nonempty ↔ ¬ Disjoint r₁.closedSet r₂.closedSet :=
  Set.not_disjoint_iff_nonempty_inter.symm

/-- Coordinate characterization of closed-rectangle intersection:
`r₁.x₁ ≤ r₂.x₂ ∧ r₂.x₁ ≤ r₁.x₂ ∧ r₁.y₁ ≤ r₂.y₂ ∧ r₂.y₁ ≤ r₁.y₂`. -/
theorem nonempty_inter_closedSet_iff_coords {r₁ r₂ : AxisAlignedRect} :
    (r₁.closedSet ∩ r₂.closedSet).Nonempty ↔
      r₁.x₁ ≤ r₂.x₂ ∧ r₂.x₁ ≤ r₁.x₂ ∧ r₁.y₁ ≤ r₂.y₂ ∧ r₂.y₁ ≤ r₁.y₂ := by
  rw [nonempty_inter_closedSet_iff_not_disjoint, disjoint_closedSet_iff]
  push Not
  tauto

/-- Coordinate characterization of closed-rectangle intersection via `max` and `min`. -/
theorem nonempty_inter_closedSet_iff_max_le_min {r₁ r₂ : AxisAlignedRect} :
    (r₁.closedSet ∩ r₂.closedSet).Nonempty ↔
      max r₁.x₁ r₂.x₁ ≤ min r₁.x₂ r₂.x₂ ∧ max r₁.y₁ r₂.y₁ ≤ min r₁.y₂ r₂.y₂ := by
  rw [nonempty_inter_closedSet_iff_coords, max_le_iff, le_min_iff, le_min_iff,
    max_le_iff, le_min_iff, le_min_iff]
  have hx₁ := r₁.x₁_le_x₂; have hx₂ := r₂.x₁_le_x₂
  have hy₁ := r₁.y₁_le_y₂; have hy₂ := r₂.y₁_le_y₂
  tauto

/-- Point membership characterization for a translated closed rectangle. -/
theorem mem_closedSet_translate {dx dy : ℝ} {r : AxisAlignedRect} {p : ℝ × ℝ} :
    p ∈ (r.translate dx dy).closedSet ↔ (p.1 - dx, p.2 - dy) ∈ r.closedSet := by
  simp only [mem_closedSet, translate_x₁, translate_x₂, translate_y₁, translate_y₂]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> refine ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Point membership characterization for a coordinate-swapped closed rectangle. -/
theorem mem_closedSet_swapAxes {r : AxisAlignedRect} {p : ℝ × ℝ} :
    p ∈ r.swapAxes.closedSet ↔ (p.2, p.1) ∈ r.closedSet := by
  simp only [mem_closedSet, swapAxes_x₁, swapAxes_x₂, swapAxes_y₁, swapAxes_y₂]
  exact and_comm

/-- Point membership characterization for a horizontally reflected closed rectangle. -/
theorem mem_closedSet_reflectX {r : AxisAlignedRect} {p : ℝ × ℝ} :
    p ∈ r.reflectX.closedSet ↔ (-p.1, p.2) ∈ r.closedSet := by
  simp only [mem_closedSet, reflectX_x₁, reflectX_x₂, reflectX_y₁, reflectX_y₂]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩

/-- Point membership characterization for a vertically reflected closed rectangle. -/
theorem mem_closedSet_reflectY {r : AxisAlignedRect} {p : ℝ × ℝ} :
    p ∈ r.reflectY.closedSet ↔ (p.1, -p.2) ∈ r.closedSet := by
  simp only [mem_closedSet, reflectY_x₁, reflectY_x₂, reflectY_y₁, reflectY_y₂]
  constructor <;> rintro ⟨h1, ⟨h2, h3⟩⟩ <;> exact ⟨h1, ⟨by linarith, by linarith⟩⟩

/-- Translation by `(-dx, -dy)` cancels translation by `(dx, dy)`. -/
@[simp]
theorem translate_neg_translate (dx dy : ℝ) (r : AxisAlignedRect) :
    (r.translate dx dy).translate (-dx) (-dy) = r := by
  ext <;> simp

/-- Translation by `(dx, dy)` cancels translation by `(-dx, -dy)`. -/
@[simp]
theorem translate_translate_neg (dx dy : ℝ) (r : AxisAlignedRect) :
    (r.translate (-dx) (-dy)).translate dx dy = r := by
  ext <;> simp

end Helpers

/-! ### 1. Rectangle Intersection Graphs and the 2D Helly Theorem -/

section IntersectionGraphAndHelly

/-- The closed-set intersection graph of a finite family `R : Finset AxisAlignedRect`: distinct
rectangles in `R` are adjacent iff their closed planar sets intersect. -/
@[expose] def intersectionGraph (R : Finset AxisAlignedRect) : SimpleGraph R :=
  SimpleGraph.setIntersectionGraph fun r : R ↦ r.1.closedSet

/-- Definitional expansion of `intersectionGraph`. -/
theorem intersectionGraph_def (R : Finset AxisAlignedRect) :
    intersectionGraph R = SimpleGraph.setIntersectionGraph fun r : R ↦ r.1.closedSet :=
  rfl

/-- Adjacency characterization for `intersectionGraph R`. -/
@[simp, grind =]
theorem intersectionGraph_adj {R : Finset AxisAlignedRect} {u v : R} :
    (intersectionGraph R).Adj u v ↔ u ≠ v ∧ (u.1.closedSet ∩ v.1.closedSet).Nonempty :=
  Iff.rfl

/-- Adjacency in `intersectionGraph R` expressed via non-disjointness of closed sets. -/
theorem intersectionGraph_adj_iff_not_disjoint {R : Finset AxisAlignedRect} {u v : R} :
    (intersectionGraph R).Adj u v ↔ u ≠ v ∧ ¬ Disjoint u.1.closedSet v.1.closedSet := by
  rw [intersectionGraph_adj, nonempty_inter_closedSet_iff_not_disjoint]

/-- Coordinate adjacency characterization for `intersectionGraph R`. -/
theorem intersectionGraph_adj_iff_coords {R : Finset AxisAlignedRect} {u v : R} :
    (intersectionGraph R).Adj u v ↔
      u ≠ v ∧ u.1.x₁ ≤ v.1.x₂ ∧ v.1.x₁ ≤ u.1.x₂ ∧ u.1.y₁ ≤ v.1.y₂ ∧ v.1.y₁ ≤ u.1.y₂ := by
  rw [intersectionGraph_adj, nonempty_inter_closedSet_iff_coords]

/-- Decidable adjacency instance for `intersectionGraph R`. -/
noncomputable instance instDecidableRelIntersectionGraphAdj (R : Finset AxisAlignedRect) :
    DecidableRel (intersectionGraph R).Adj := fun u v ↦
  decidable_of_iff
    (u ≠ v ∧ u.1.x₁ ≤ v.1.x₂ ∧ v.1.x₁ ≤ u.1.x₂ ∧ u.1.y₁ ≤ v.1.y₂ ∧ v.1.y₁ ≤ u.1.y₂)
    intersectionGraph_adj_iff_coords.symm

/-- **Two-dimensional closed-rectangle Helly theorem**: every nonempty finite family of
axis-parallel rectangles whose closed sets pairwise intersect has a common point in `ℝ × ℝ`. -/
theorem biInter_closedSet_nonempty_of_pairwise {ι : Type*} {F : ι → AxisAlignedRect}
    {s : Finset ι} (hs : s.Nonempty)
    (hpair : (s : Set ι).Pairwise fun i j ↦ ((F i).closedSet ∩ (F j).closedSet).Nonempty) :
    (⋂ i ∈ s, (F i).closedSet).Nonempty := by
  let lx : ι → ℝ := fun i ↦ (F i).x₁
  let rx : ι → ℝ := fun i ↦ (F i).x₂
  let ly : ι → ℝ := fun i ↦ (F i).y₁
  let ry : ι → ℝ := fun i ↦ (F i).y₂
  have hxRepr := (PaperLib.Combinatorics.IntervalGraph.isClosedIntervalRepr_closedIntervalGraph
    (l := lx) (r := rx) fun i ↦ (F i).x₁_le_x₂).isIntervalRepr
  have hyRepr := (PaperLib.Combinatorics.IntervalGraph.isClosedIntervalRepr_closedIntervalGraph
    (l := ly) (r := ry) fun i ↦ (F i).y₁_le_y₂).isIntervalRepr
  have hxCl : (PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph lx rx).IsClique
      (s : Set ι) := by
    intro i hi j hj hij
    obtain ⟨⟨x, _⟩, hx₁, hx₂⟩ := hpair hi hj hij
    exact ⟨hij, x, (mem_closedSet.mp hx₁).1, (mem_closedSet.mp hx₂).1⟩
  have hyCl : (PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph ly ry).IsClique
      (s : Set ι) := by
    intro i hi j hj hij
    obtain ⟨⟨_, y⟩, hy₁, hy₂⟩ := hpair hi hj hij
    exact ⟨hij, y, (mem_closedSet.mp hy₁).2, (mem_closedSet.mp hy₂).2⟩
  obtain ⟨x₀, hx₀⟩ := hxRepr.biInter_nonempty_of_isClique hs hxCl
  obtain ⟨y₀, hy₀⟩ := hyRepr.biInter_nonempty_of_isClique hs hyCl
  refine ⟨(x₀, y₀), Set.mem_iInter₂.mpr fun i hi ↦ mem_closedSet.mpr ⟨?_, ?_⟩⟩
  · exact Set.mem_iInter₂.mp hx₀ i hi
  · exact Set.mem_iInter₂.mp hy₀ i hi

/-- Every nonempty clique `K` in `intersectionGraph R` has a nonempty common intersection. -/
theorem biInter_closedSet_nonempty_of_isClique {R : Finset AxisAlignedRect} {K : Finset R}
    (hKne : K.Nonempty) (hK : (intersectionGraph R).IsClique (K : Set R)) :
    (⋂ r ∈ K, r.1.closedSet).Nonempty := by
  rw [intersectionGraph_def, SimpleGraph.isClique_setIntersectionGraph_iff_pairwise] at hK
  exact biInter_closedSet_nonempty_of_pairwise hKne hK

/-- Any subfamily of `R` whose rectangles share a common point forms a clique in
`intersectionGraph R`. -/
theorem isClique_intersectionGraph_of_exists_point {R : Finset AxisAlignedRect} {K : Finset R}
    (hp : ∃ p : ℝ × ℝ, ∀ r ∈ K, p ∈ r.1.closedSet) :
    (intersectionGraph R).IsClique (K : Set R) := by
  obtain ⟨p, hp⟩ := hp
  exact SimpleGraph.isClique_setIntersectionGraph_of_biInter_nonempty
    ⟨p, Set.mem_iInter₂.mpr hp⟩

/-- **Clique–Helly characterization**: a nonempty finite subfamily `K ⊆ R` is a clique in
`intersectionGraph R` iff its rectangles share a common planar point. -/
theorem isClique_intersectionGraph_iff_exists_point {R : Finset AxisAlignedRect} {K : Finset R}
    (hKne : K.Nonempty) :
    (intersectionGraph R).IsClique (K : Set R) ↔ ∃ p : ℝ × ℝ, ∀ r ∈ K, p ∈ r.1.closedSet :=
  ⟨fun hK ↦ by
      obtain ⟨p, hp⟩ := biInter_closedSet_nonempty_of_isClique hKne hK
      exact ⟨p, Set.mem_iInter₂.mp hp⟩,
    isClique_intersectionGraph_of_exists_point⟩

/-- Independent sets in `intersectionGraph R` are precisely subfamilies with pairwise disjoint
closed sets. -/
theorem isIndepSet_intersectionGraph_iff_pairwiseDisjoint {R : Finset AxisAlignedRect}
    {S : Set R} :
    (intersectionGraph R).IsIndepSet S ↔ S.PairwiseDisjoint fun r : R ↦ r.1.closedSet :=
  SimpleGraph.isIndepSet_setIntersectionGraph_iff_pairwiseDisjoint

end IntersectionGraphAndHelly

/-! ### 2. Packing Number `ν(R)` and Piercing Sets / Number `τ(R)` -/

section PackingAndPiercing

/-- The **packing number** `ν(R)` of a finite rectangle family `R`: the maximum cardinality of a
pairwise closed-disjoint subfamily of `R`, equal to `(intersectionGraph R).indepNum`. -/
@[expose] noncomputable def packingNumber (R : Finset AxisAlignedRect) : ℕ :=
  (intersectionGraph R).indepNum

/-- Definitional expansion of `packingNumber`. -/
theorem packingNumber_def (R : Finset AxisAlignedRect) :
    packingNumber R = (intersectionGraph R).indepNum :=
  rfl

/-- Transport of `packingNumber` across any graph isomorphism from `intersectionGraph R`. -/
theorem packingNumber_eq_indepNum_of_iso {R : Finset AxisAlignedRect} {V : Type*}
    {G : SimpleGraph V} (e : intersectionGraph R ≃g G) : packingNumber R = G.indepNum :=
  SimpleGraph.indepNum_eq_of_iso e

/-- Every finite rectangle family `R` contains a pairwise closed-disjoint subfamily of cardinality
`packingNumber R`. -/
theorem exists_pairwiseDisjoint_subset_card_eq_packingNumber (R : Finset AxisAlignedRect) :
    ∃ S : Finset AxisAlignedRect,
      S ⊆ R ∧ (S : Set AxisAlignedRect).PairwiseDisjoint closedSet ∧ S.card = packingNumber R := by
  obtain ⟨S₀, hS₀⟩ := (intersectionGraph R).exists_isNIndepSet_indepNum
  refine ⟨S₀.map (Function.Embedding.subtype _), fun r hr ↦ ?_, fun a ha b hb hab ↦ ?_, by
    simpa [packingNumber_def] using hS₀.card_eq⟩
  · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hr
    exact x.2
  · simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe]
      at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    have hne : u ≠ v := fun h ↦ hab (congrArg Subtype.val h)
    exact isIndepSet_intersectionGraph_iff_pairwiseDisjoint.mp hS₀.isIndepSet hu hv hne

/-- Any pairwise closed-disjoint subfamily `S ⊆ R` has cardinality at most `packingNumber R`. -/
theorem card_le_packingNumber_of_pairwiseDisjoint {R S : Finset AxisAlignedRect}
    (hSR : S ⊆ R) (hdisj : (S : Set AxisAlignedRect).PairwiseDisjoint closedSet) :
    S.card ≤ packingNumber R := by
  let f : S ↪ R :=
    ⟨fun r ↦ ⟨r.1, hSR r.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun x : R ↦ x.1) h)⟩
  let S₀ : Finset R := S.attach.map f
  have hind : (intersectionGraph R).IsIndepSet (S₀ : Set R) := by
    rw [isIndepSet_intersectionGraph_iff_pairwiseDisjoint]
    intro u hu v hv huv
    simp only [S₀, f, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and, Subtype.exists] at hu hv
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    exact hdisj ha hb fun h ↦ huv (Subtype.ext h)
  have hcard : S₀.card = S.card := by simp [S₀]
  simpa [packingNumber_def, hcard] using hind.card_le_indepNum

/-- Monotonicity of `packingNumber`: if `A ⊆ B`, then `packingNumber A ≤ packingNumber B`. -/
theorem packingNumber_mono {A B : Finset AxisAlignedRect} (h : A ⊆ B) :
    packingNumber A ≤ packingNumber B := by
  obtain ⟨S, hSA, hdisj, hcard⟩ := exists_pairwiseDisjoint_subset_card_eq_packingNumber A
  exact hcard ▸ card_le_packingNumber_of_pairwiseDisjoint (hSA.trans h) hdisj

/-- The empty rectangle family has packing number `0`. -/
@[simp]
theorem packingNumber_empty : packingNumber ∅ = 0 := by
  rw [packingNumber_def, SimpleGraph.indepNum_of_isEmpty]

/-- Every singleton rectangle family `{r}` has packing number `1`. -/
@[simp]
theorem packingNumber_singleton (r : AxisAlignedRect) : packingNumber {r} = 1 := by
  rw [packingNumber_def, Subsingleton.elim (intersectionGraph {r}) ⊤,
    SimpleGraph.indepNum_top_of_nonempty]

/-- Every nonempty finite rectangle family has packing number at least `1`. -/
theorem one_le_packingNumber {R : Finset AxisAlignedRect} (hR : R.Nonempty) :
    1 ≤ packingNumber R := by
  obtain ⟨r, hr⟩ := hR
  simpa using packingNumber_mono (Finset.singleton_subset_iff.mpr hr)

/-- A finite point set `P ⊆ ℝ × ℝ` is a **piercing set** (transversal) for `R` if every rectangle
in `R` contains at least one point of `P` in its closed set. -/
@[expose] def IsPiercingSet (R : Finset AxisAlignedRect) (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ r ∈ R, ∃ p ∈ P, p ∈ r.closedSet

/-- Definitional characterization of `IsPiercingSet`. -/
theorem isPiercingSet_def (R : Finset AxisAlignedRect) (P : Finset (ℝ × ℝ)) :
    IsPiercingSet R P ↔ ∀ r ∈ R, ∃ p ∈ P, p ∈ r.closedSet :=
  Iff.rfl

/-- Mixed monotonicity of `IsPiercingSet`: passing to a subfamily `R' ⊆ R` and a larger point
set `P ⊆ Q` preserves the piercing property. -/
theorem IsPiercingSet.mono {R' R : Finset AxisAlignedRect} {P Q : Finset (ℝ × ℝ)}
    (h : IsPiercingSet R P) (hR : R' ⊆ R) (hP : P ⊆ Q) : IsPiercingSet R' Q :=
  fun r hr ↦ let ⟨p, hp, hpr⟩ := h r (hR hr); ⟨p, hP hp, hpr⟩

/-- Restricting a piercing set to a subfamily preserves the piercing property. -/
theorem IsPiercingSet.anti {R' R : Finset AxisAlignedRect} {P : Finset (ℝ × ℝ)}
    (h : IsPiercingSet R P) (hR : R' ⊆ R) : IsPiercingSet R' P :=
  h.mono hR Finset.Subset.rfl

/-- Enlarging a piercing set preserves the piercing property. -/
theorem IsPiercingSet.mono_right {R : Finset AxisAlignedRect} {P Q : Finset (ℝ × ℝ)}
    (h : IsPiercingSet R P) (hP : P ⊆ Q) : IsPiercingSet R Q :=
  h.mono Finset.Subset.rfl hP

/-- Every finite point set vacuously pierces the empty rectangle family. -/
@[simp]
theorem isPiercingSet_empty (P : Finset (ℝ × ℝ)) : IsPiercingSet ∅ P :=
  fun _ h ↦ (Finset.notMem_empty _ h).elim

/-- A point set `P` pierces a singleton `{r}` iff `P` intersects `r.closedSet`. -/
@[simp]
theorem isPiercingSet_singleton (r : AxisAlignedRect) (P : Finset (ℝ × ℝ)) :
    IsPiercingSet {r} P ↔ ∃ p ∈ P, p ∈ r.closedSet := by
  simp [isPiercingSet_def]

/-- Piercing a union `A ∪ B` is equivalent to piercing both `A` and `B`. -/
@[simp]
theorem isPiercingSet_union_iff (A B : Finset AxisAlignedRect) (P : Finset (ℝ × ℝ)) :
    IsPiercingSet (A ∪ B) P ↔ IsPiercingSet A P ∧ IsPiercingSet B P := by
  simp only [isPiercingSet_def, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun r hr ↦ h r (.inl hr), fun r hr ↦ h r (.inr hr)⟩,
    fun ⟨hA, hB⟩ r hr ↦ hr.elim (hA r) (hB r)⟩

/-- The **piercing number** (transversal number) `τ(R)` of a finite rectangle family `R`: the
clique cover number `(intersectionGraph R).cliqueCoverNumber.toNat` of its intersection graph,
which equals the minimum cardinality of a piercing set by the 2D Helly theorem. -/
@[expose] noncomputable def piercingNumber (R : Finset AxisAlignedRect) : ℕ :=
  (PaperLib.SimpleGraph.cliqueCoverNumber (intersectionGraph R)).toNat

/-- Definitional expansion of `piercingNumber`. -/
theorem piercingNumber_def (R : Finset AxisAlignedRect) :
    piercingNumber R = (PaperLib.SimpleGraph.cliqueCoverNumber (intersectionGraph R)).toNat :=
  rfl

/-- Transport of `piercingNumber` across any graph isomorphism from `intersectionGraph R`. -/
theorem piercingNumber_eq_toNat_cliqueCoverNumber_of_iso {R : Finset AxisAlignedRect}
    {V : Type*} {G : SimpleGraph V} (e : intersectionGraph R ≃g G) :
    piercingNumber R = (PaperLib.SimpleGraph.cliqueCoverNumber G).toNat := by
  rw [piercingNumber_def, PaperLib.SimpleGraph.Iso.cliqueCoverNumber_eq e]

/-- **Geometric piercing vs. clique-cover bridge**: a finite rectangle family `R` admits a
piercing set of cardinality at most `k` iff `intersectionGraph R` is `k`-clique-coverable. -/
theorem exists_isPiercingSet_card_le_iff_isCliqueCoverable (R : Finset AxisAlignedRect) (k : ℕ) :
    (∃ P : Finset (ℝ × ℝ), IsPiercingSet R P ∧ P.card ≤ k) ↔
      PaperLib.SimpleGraph.IsCliqueCoverable (intersectionGraph R) k := by
  classical
  constructor
  · rintro ⟨P, hP, hcard⟩
    rw [PaperLib.SimpleGraph.isCliqueCoverable_iff]
    let e : ↥P ≃ Fin P.card := Fintype.equivFinOfCardEq (Fintype.card_coe P)
    let c : R → Fin k := fun r ↦
      Fin.castLE hcard (e ⟨(hP r.1 r.2).choose, (hP r.1 r.2).choose_spec.1⟩)
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} hadj heq ↦ ?_⟩
    rw [SimpleGraph.compl_adj] at hadj
    have hpt : (hP u.1 u.2).choose = (hP v.1 v.2).choose :=
      congrArg Subtype.val (e.injective (Fin.castLE_injective hcard heq))
    have hu : (hP u.1 u.2).choose ∈ u.1.closedSet := (hP u.1 u.2).choose_spec.2
    have hv : (hP u.1 u.2).choose ∈ v.1.closedSet := hpt ▸ (hP v.1 v.2).choose_spec.2
    exact hadj.2 ⟨hadj.1, (hP u.1 u.2).choose, hu, hv⟩
  · intro hcov
    obtain ⟨Q, hcl, _, huniv⟩ :=
      (PaperLib.SimpleGraph.isCliqueCoverable_iff_exists_isCliquePartition _ k).mp hcov
    let K : Fin k → Finset R := fun i ↦ Finset.univ.filter fun r : R ↦ r ∈ Q i
    have hK_mem : ∀ (i : Fin k) (r : R), r ∈ K i ↔ r ∈ Q i := fun i r ↦ by
      simp [K]
    have hKcl : ∀ i : Fin k, (intersectionGraph R).IsClique (K i : Set R) := fun i u hu v hv ↦
      hcl i ((hK_mem i u).mp hu) ((hK_mem i v).mp hv)
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ (K i).Nonempty
    choose p hp using fun i : {i : Fin k // (K i).Nonempty} ↦
      (isClique_intersectionGraph_iff_exists_point i.2).mp (hKcl i.1)
    let q : S → ℝ × ℝ := fun i ↦
      p ⟨i.1, (Finset.mem_filter.mp (show i.1 ∈ Finset.univ.filter fun j ↦ (K j).Nonempty
        from i.2)).2⟩
    let P : Finset (ℝ × ℝ) := S.attach.image q
    refine ⟨P, fun r hr ↦ ?_, ?_⟩
    · have hmem : (⟨r, hr⟩ : R) ∈ ⋃ i : Fin k, Q i := huniv ▸ Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      have hiK : (⟨r, hr⟩ : R) ∈ K i := (hK_mem i ⟨r, hr⟩).mpr hi
      have hne : (K i).Nonempty := ⟨⟨r, hr⟩, hiK⟩
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      refine ⟨q ⟨i, hiS⟩, Finset.mem_image_of_mem q (Finset.mem_attach S ⟨i, hiS⟩), ?_⟩
      exact hp ⟨i, _⟩ ⟨r, hr⟩ hiK
    · calc P.card ≤ S.attach.card := Finset.card_image_le
        _ = S.card := Finset.card_attach
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = k := Fintype.card_fin k

/-- Every finite rectangle family `R` admits an optimal piercing set of cardinality
`piercingNumber R`. -/
theorem exists_isPiercingSet_card_eq_piercingNumber (R : Finset AxisAlignedRect) :
    ∃ P : Finset (ℝ × ℝ), IsPiercingSet R P ∧ P.card = piercingNumber R := by
  obtain ⟨P, hP, hle⟩ := (exists_isPiercingSet_card_le_iff_isCliqueCoverable R
    (piercingNumber R)).mpr
    (PaperLib.SimpleGraph.isCliqueCoverable_toNat_cliqueCoverNumber (intersectionGraph R))
  refine ⟨P, hP, le_antisymm hle ?_⟩
  have hcov : PaperLib.SimpleGraph.IsCliqueCoverable (intersectionGraph R) P.card :=
    (exists_isPiercingSet_card_le_iff_isCliqueCoverable R P.card).mp ⟨P, hP, le_rfl⟩
  rw [← PaperLib.SimpleGraph.cliqueCoverNumber_le_iff_isCliqueCoverable,
    ← ENat.natCast_toNat
      (PaperLib.SimpleGraph.cliqueCoverNumber_ne_top_of_finite (intersectionGraph R))] at hcov
  exact Nat.cast_le.mp hcov

/-- Any piercing set `P` of `R` satisfies `piercingNumber R ≤ P.card`. -/
theorem piercingNumber_le_of_isPiercingSet {R : Finset AxisAlignedRect} {P : Finset (ℝ × ℝ)}
    (hP : IsPiercingSet R P) : piercingNumber R ≤ P.card := by
  have hcov : PaperLib.SimpleGraph.IsCliqueCoverable (intersectionGraph R) P.card :=
    (exists_isPiercingSet_card_le_iff_isCliqueCoverable R P.card).mp ⟨P, hP, le_rfl⟩
  rw [← PaperLib.SimpleGraph.cliqueCoverNumber_le_iff_isCliqueCoverable,
    ← ENat.natCast_toNat
      (PaperLib.SimpleGraph.cliqueCoverNumber_ne_top_of_finite (intersectionGraph R))] at hcov
  exact Nat.cast_le.mp hcov

/-- General lower-bound principle for `piercingNumber`: if every piercing set of `R` has at least
`k` points, then `k ≤ piercingNumber R`. -/
theorem le_piercingNumber_of_forall {R : Finset AxisAlignedRect} {k : ℕ}
    (h : ∀ P : Finset (ℝ × ℝ), IsPiercingSet R P → k ≤ P.card) : k ≤ piercingNumber R := by
  obtain ⟨P, hP, hcard⟩ := exists_isPiercingSet_card_eq_piercingNumber R
  exact hcard ▸ h P hP

/-- Monotonicity of `piercingNumber`: if `A ⊆ B`, then `piercingNumber A ≤ piercingNumber B`. -/
theorem piercingNumber_mono {A B : Finset AxisAlignedRect} (h : A ⊆ B) :
    piercingNumber A ≤ piercingNumber B := by
  obtain ⟨P, hP, hcard⟩ := exists_isPiercingSet_card_eq_piercingNumber B
  exact hcard ▸ piercingNumber_le_of_isPiercingSet (hP.anti h)

/-- The empty rectangle family has piercing number `0`. -/
@[simp]
theorem piercingNumber_empty : piercingNumber ∅ = 0 :=
  Nat.eq_zero_of_le_zero (piercingNumber_le_of_isPiercingSet (isPiercingSet_empty ∅))

/-- Every singleton rectangle family `{r}` has piercing number `1`. -/
@[simp]
theorem piercingNumber_singleton (r : AxisAlignedRect) : piercingNumber {r} = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := r.nonempty_closedSet
    simpa using piercingNumber_le_of_isPiercingSet
      ((isPiercingSet_singleton r {p}).mpr ⟨p, Finset.mem_singleton_self p, hp⟩)
  · refine le_piercingNumber_of_forall fun P hP ↦ ?_
    obtain ⟨p, hp, _⟩ := (isPiercingSet_singleton r P).mp hP
    exact Finset.card_pos.mpr ⟨p, hp⟩

/-- Weak duality between packing and piercing: `packingNumber R ≤ piercingNumber R`. -/
theorem packingNumber_le_piercingNumber (R : Finset AxisAlignedRect) :
    packingNumber R ≤ piercingNumber R := by
  rw [packingNumber_def, piercingNumber_def]
  have hle := PaperLib.SimpleGraph.indepNum_le_cliqueCoverNumber (intersectionGraph R)
  rw [← ENat.natCast_toNat
    (PaperLib.SimpleGraph.cliqueCoverNumber_ne_top_of_finite (intersectionGraph R))] at hle
  exact_mod_cast hle

/-- Every nonempty finite rectangle family has piercing number at least `1`. -/
theorem one_le_piercingNumber {R : Finset AxisAlignedRect} (hR : R.Nonempty) :
    1 ≤ piercingNumber R :=
  (one_le_packingNumber hR).trans (packingNumber_le_piercingNumber R)

/-- Every finite rectangle family whose intersection graph is triangle-free satisfies
`R.card ≤ 2 * piercingNumber R`. -/
theorem card_le_two_mul_piercingNumber_of_cliqueFree_three {R : Finset AxisAlignedRect}
    (h : (intersectionGraph R).CliqueFree 3) : R.card ≤ 2 * piercingNumber R := by
  simpa [piercingNumber_def, Fintype.card_coe] using
    SimpleGraph.card_le_two_mul_cliqueCoverNumber_of_cliqueFree_three h

end PackingAndPiercing

/-! ### 3. Point Relaxation `IsPointFeasible` and `pointRelaxationNumber α*(R)` -/

section PointRelaxation

/-- A weighting `w : R → ℝ` is **point-feasible** on `R` if every weight is nonnegative and the
weights of rectangles containing any point `p : ℝ × ℝ` sum to at most `1`. -/
@[expose] def IsPointFeasible (R : Finset AxisAlignedRect) (w : R → ℝ) : Prop :=
  (∀ r : R, 0 ≤ w r) ∧ ∀ p : ℝ × ℝ, ∑ r : R with p ∈ r.1.closedSet, w r ≤ 1

/-- Definitional characterization of `IsPointFeasible`. -/
theorem isPointFeasible_def (R : Finset AxisAlignedRect) (w : R → ℝ) :
    IsPointFeasible R w ↔
      (∀ r : R, 0 ≤ w r) ∧ ∀ p : ℝ × ℝ, ∑ r : R with p ∈ r.1.closedSet, w r ≤ 1 :=
  Iff.rfl

/-- Every vertex weight in a point-feasible weighting is nonnegative. -/
theorem IsPointFeasible.nonneg {R : Finset AxisAlignedRect} {w : R → ℝ}
    (hw : IsPointFeasible R w) (r : R) : 0 ≤ w r :=
  hw.1 r

/-- In a point-feasible weighting, the weights of rectangles containing any point `p` sum to at
most `1`. -/
theorem IsPointFeasible.sum_point_le_one {R : Finset AxisAlignedRect} {w : R → ℝ}
    (hw : IsPointFeasible R w) (p : ℝ × ℝ) :
    ∑ r : R with p ∈ r.1.closedSet, w r ≤ 1 :=
  hw.2 p

/-- **Geometric–combinatorial LP constraint equivalence**: a weighting `w : R → ℝ` is
point-feasible on `R` iff it is clique-feasible on `intersectionGraph R`. -/
theorem isPointFeasible_iff_isCliqueFeasible (R : Finset AxisAlignedRect) (w : R → ℝ) :
    IsPointFeasible R w ↔ (intersectionGraph R).IsCliqueFeasible w := by
  constructor
  · intro hw
    refine ⟨hw.nonneg, fun K hK ↦ ?_⟩
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨p, hp⟩ := (isClique_intersectionGraph_iff_exists_point hKne).mp hK
      have hsub : K ⊆ Finset.univ.filter (fun r : R ↦ p ∈ r.1.closedSet) := fun r hr ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hp r hr⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hw.nonneg r).trans
        (hw.sum_point_le_one p)
  · intro hw
    refine ⟨hw.nonneg, fun p ↦ ?_⟩
    let K : Finset R := Finset.univ.filter fun r : R ↦ p ∈ r.1.closedSet
    have hK : (intersectionGraph R).IsClique (K : Set R) :=
      isClique_intersectionGraph_of_exists_point ⟨p, fun r hr ↦ (Finset.mem_filter.mp hr).2⟩
    exact hw.sum_le_one hK

/-- Every rectangle weight in a point-feasible weighting is at most `1`. -/
theorem IsPointFeasible.apply_le_one {R : Finset AxisAlignedRect} {w : R → ℝ}
    (hw : IsPointFeasible R w) (r : R) : w r ≤ 1 :=
  ((isPointFeasible_iff_isCliqueFeasible R w).mp hw).apply_le_one r

/-- The identically zero weighting is point-feasible on every finite rectangle family. -/
theorem zero_isPointFeasible (R : Finset AxisAlignedRect) : IsPointFeasible R 0 :=
  (isPointFeasible_iff_isCliqueFeasible R 0).mpr (SimpleGraph.zero_isCliqueFeasible _)

/-- Scaling a point-feasible weighting by `c ∈ [0, 1]` preserves point feasibility. -/
theorem IsPointFeasible.smul {R : Finset AxisAlignedRect} {w : R → ℝ}
    (hw : IsPointFeasible R w) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsPointFeasible R (c • w) :=
  (isPointFeasible_iff_isCliqueFeasible R _).mpr
    (((isPointFeasible_iff_isCliqueFeasible R w).mp hw).smul hc0 hc1)

/-- The indicator function of any pairwise closed-disjoint subfamily is point-feasible. -/
theorem isPointFeasible_indicator_of_pairwiseDisjoint {R S : Finset AxisAlignedRect}
    (hdisj : (S : Set AxisAlignedRect).PairwiseDisjoint closedSet) :
    IsPointFeasible R fun r : R ↦ if r.1 ∈ S then 1 else 0 := by
  classical
  let S₀ : Finset R := Finset.univ.filter fun r : R ↦ r.1 ∈ S
  have hind : (intersectionGraph R).IsIndepSet (S₀ : Set R) := by
    rw [isIndepSet_intersectionGraph_iff_pairwiseDisjoint]
    intro u hu v hv huv
    exact hdisj (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
      fun h ↦ huv (Subtype.ext h)
  have hcf := SimpleGraph.isCliqueFeasible_indicator_of_isIndepSet hind
  refine (isPointFeasible_iff_isCliqueFeasible R _).mpr ?_
  convert hcf using 2 with r
  simp [S₀]

/-- The **point relaxation number** `α*(R)` of a finite rectangle family `R`: the supremum of total
weights `∑ r : R, w r` over all point-feasible weightings `w : R → ℝ`. -/
@[expose] noncomputable def pointRelaxationNumber (R : Finset AxisAlignedRect) : ℝ :=
  sSup {t : ℝ | ∃ w : R → ℝ, IsPointFeasible R w ∧ ∑ r : R, w r = t}

/-- Definitional expansion of `pointRelaxationNumber`. -/
theorem pointRelaxationNumber_def (R : Finset AxisAlignedRect) :
    pointRelaxationNumber R =
      sSup {t : ℝ | ∃ w : R → ℝ, IsPointFeasible R w ∧ ∑ r : R, w r = t} :=
  rfl

/-- Exact identification of `pointRelaxationNumber R` with the fractional packing number of
`intersectionGraph R`. -/
theorem pointRelaxationNumber_eq_fractionalPackingNumber (R : Finset AxisAlignedRect) :
    pointRelaxationNumber R = (intersectionGraph R).fractionalPackingNumber := by
  simp only [pointRelaxationNumber_def, SimpleGraph.fractionalPackingNumber_def,
    isPointFeasible_iff_isCliqueFeasible]

/-- Transport of `pointRelaxationNumber` across any graph isomorphism from `intersectionGraph R`. -/
theorem pointRelaxationNumber_eq_of_iso {R : Finset AxisAlignedRect} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (e : intersectionGraph R ≃g G) :
    pointRelaxationNumber R = G.fractionalPackingNumber := by
  rw [pointRelaxationNumber_eq_fractionalPackingNumber]
  exact e.fractionalPackingNumber_eq

/-- Every point-feasible weighting gives a lower bound on `pointRelaxationNumber R`. -/
theorem le_pointRelaxationNumber_of_isPointFeasible {R : Finset AxisAlignedRect} {w : R → ℝ}
    (hw : IsPointFeasible R w) : ∑ r : R, w r ≤ pointRelaxationNumber R := by
  rw [pointRelaxationNumber_eq_fractionalPackingNumber]
  exact SimpleGraph.le_fractionalPackingNumber_of_isCliqueFeasible
    ((isPointFeasible_iff_isCliqueFeasible R w).mp hw)

/-- Every clique-feasible weighting on `intersectionGraph R` gives a lower bound on
`pointRelaxationNumber R`. -/
theorem le_pointRelaxationNumber_of_isCliqueFeasible {R : Finset AxisAlignedRect} {w : R → ℝ}
    (hw : (intersectionGraph R).IsCliqueFeasible w) : ∑ r : R, w r ≤ pointRelaxationNumber R := by
  rw [pointRelaxationNumber_eq_fractionalPackingNumber]
  exact SimpleGraph.le_fractionalPackingNumber_of_isCliqueFeasible hw

/-- General upper-bound principle: if every point-feasible weighting on `R` has total weight at
most `c`, then `pointRelaxationNumber R ≤ c`. -/
theorem pointRelaxationNumber_le_of_forall {R : Finset AxisAlignedRect} {c : ℝ}
    (h : ∀ w : R → ℝ, IsPointFeasible R w → ∑ r : R, w r ≤ c) :
    pointRelaxationNumber R ≤ c := by
  rw [pointRelaxationNumber_eq_fractionalPackingNumber]
  exact SimpleGraph.fractionalPackingNumber_le_of_forall fun w hw ↦
    h w ((isPointFeasible_iff_isCliqueFeasible R w).mpr hw)

/-- Every finite rectangle family `R` admits an optimal point-feasible weighting attaining
`pointRelaxationNumber R`. -/
theorem exists_isPointFeasible_eq_pointRelaxationNumber (R : Finset AxisAlignedRect) :
    ∃ w : R → ℝ, IsPointFeasible R w ∧ ∑ r : R, w r = pointRelaxationNumber R := by
  obtain ⟨w, hw, hsum⟩ := (intersectionGraph R).exists_isCliqueFeasible_eq_fractionalPackingNumber
  exact ⟨w, (isPointFeasible_iff_isCliqueFeasible R w).mpr hw,
    hsum.trans (pointRelaxationNumber_eq_fractionalPackingNumber R).symm⟩

/-- The point relaxation number of any finite rectangle family is rational. -/
theorem pointRelaxationNumber_mem_range_ratCast (R : Finset AxisAlignedRect) :
    ∃ q : ℚ, (q : ℝ) = pointRelaxationNumber R := by
  rw [pointRelaxationNumber_eq_fractionalPackingNumber]
  exact (intersectionGraph R).fractionalPackingNumber_mem_range_ratCast

/-- Lower sandwich bound: `packingNumber R ≤ pointRelaxationNumber R`. -/
theorem packingNumber_le_pointRelaxationNumber (R : Finset AxisAlignedRect) :
    (packingNumber R : ℝ) ≤ pointRelaxationNumber R := by
  rw [packingNumber_def, pointRelaxationNumber_eq_fractionalPackingNumber]
  exact (intersectionGraph R).indepNum_le_fractionalPackingNumber

/-- Upper sandwich bound: `pointRelaxationNumber R ≤ piercingNumber R`. -/
theorem pointRelaxationNumber_le_piercingNumber (R : Finset AxisAlignedRect) :
    pointRelaxationNumber R ≤ (piercingNumber R : ℝ) := by
  rw [pointRelaxationNumber_eq_fractionalPackingNumber, piercingNumber_def]
  exact (intersectionGraph R).fractionalPackingNumber_le_cliqueCoverNumber

/-- Every finite rectangle family whose intersection graph is triangle-free satisfies
`R.card / 2 ≤ pointRelaxationNumber R`. -/
theorem half_card_le_pointRelaxationNumber_of_cliqueFree_three {R : Finset AxisAlignedRect}
    (h : (intersectionGraph R).CliqueFree 3) :
    (R.card : ℝ) / 2 ≤ pointRelaxationNumber R := by
  rw [pointRelaxationNumber_eq_fractionalPackingNumber, ← Fintype.card_coe R]
  exact SimpleGraph.half_card_le_fractionalPackingNumber_of_cliqueFree_three h

/-- The point relaxation number is always nonnegative. -/
theorem pointRelaxationNumber_nonneg (R : Finset AxisAlignedRect) :
    0 ≤ pointRelaxationNumber R := by
  rw [pointRelaxationNumber_eq_fractionalPackingNumber]
  exact (intersectionGraph R).fractionalPackingNumber_nonneg

/-- The point relaxation number is bounded above by the cardinality `R.card`. -/
theorem pointRelaxationNumber_le_card (R : Finset AxisAlignedRect) :
    pointRelaxationNumber R ≤ (R.card : ℝ) := by
  rw [pointRelaxationNumber_eq_fractionalPackingNumber, ← Fintype.card_coe R]
  exact (intersectionGraph R).fractionalPackingNumber_le_card

/-- Monotonicity of `pointRelaxationNumber`: if `A ⊆ B`, then
`pointRelaxationNumber A ≤ pointRelaxationNumber B`. -/
theorem pointRelaxationNumber_mono {A B : Finset AxisAlignedRect} (h : A ⊆ B) :
    pointRelaxationNumber A ≤ pointRelaxationNumber B := by
  let S : Set B := {r : B | r.1 ∈ A}
  let f : A ≃ S :=
    { toFun := fun r ↦ ⟨⟨r.1, h r.2⟩, r.2⟩
      invFun := fun r ↦ ⟨r.1.1, r.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : intersectionGraph A ≃g (intersectionGraph B).induce S :=
    { toEquiv := f
      map_rel_iff' := fun {u v} ↦ by
        simp only [SimpleGraph.induce_adj, intersectionGraph_adj, f, Equiv.coe_fn_mk, ne_eq,
          Subtype.ext_iff] }
  rw [pointRelaxationNumber_eq_fractionalPackingNumber,
    pointRelaxationNumber_eq_fractionalPackingNumber, e.fractionalPackingNumber_eq]
  exact (intersectionGraph B).fractionalPackingNumber_induce_le S

/-- The empty rectangle family has point relaxation number `0`. -/
@[simp]
theorem pointRelaxationNumber_empty : pointRelaxationNumber ∅ = 0 := by
  rw [pointRelaxationNumber_eq_fractionalPackingNumber,
    SimpleGraph.fractionalPackingNumber_of_isEmpty]

/-- Every singleton rectangle family `{r}` has point relaxation number `1`. -/
@[simp]
theorem pointRelaxationNumber_singleton (r : AxisAlignedRect) :
    pointRelaxationNumber {r} = 1 := by
  rw [pointRelaxationNumber_eq_fractionalPackingNumber,
    Subsingleton.elim (intersectionGraph {r}) ⊤,
    SimpleGraph.fractionalPackingNumber_top_of_nonempty]

end PointRelaxation

/-! ### 4. Symmetries and Separated-Union Additivity -/

section SymmetryAndAdditivity

/-- Any equivalence `e : AxisAlignedRect ≃ AxisAlignedRect` preserving closed-set disjointness
induces an intersection-graph isomorphism `intersectionGraph (R.image e) ≃g intersectionGraph R`. -/
noncomputable def intersectionGraphImageIso (e : AxisAlignedRect ≃ AxisAlignedRect)
    (he : ∀ r₁ r₂ : AxisAlignedRect,
      Disjoint (e r₁).closedSet (e r₂).closedSet ↔ Disjoint r₁.closedSet r₂.closedSet)
    (R : Finset AxisAlignedRect) :
    intersectionGraph (R.image e) ≃g intersectionGraph R :=
  SimpleGraph.setIntersectionGraphIso
    (fun r : ↥(R.image e) ↦ r.1.closedSet)
    (fun r : R ↦ r.1.closedSet)
    { toFun := fun s ↦ ⟨e.symm s.1, by
        obtain ⟨r, hr, h⟩ := Finset.mem_image.mp s.2
        rw [← h, Equiv.symm_apply_apply]
        exact hr⟩
      invFun := fun r ↦ ⟨e r.1, Finset.mem_image_of_mem _ r.2⟩
      left_inv := fun s ↦ Subtype.ext (e.apply_symm_apply s.1)
      right_inv := fun r ↦ Subtype.ext (e.symm_apply_apply r.1) }
    fun u v _ ↦ by
      simp only [Equiv.coe_fn_mk, nonempty_inter_closedSet_iff_not_disjoint]
      have hcongr : Disjoint (e (e.symm u.1)).closedSet (e (e.symm v.1)).closedSet ↔
          Disjoint (e.symm u.1).closedSet (e.symm v.1).closedSet := he _ _
      rw [e.apply_symm_apply, e.apply_symm_apply] at hcongr
      exact not_congr hcongr

/-- Planar translation induces an isomorphism of rectangle intersection graphs. -/
noncomputable def intersectionGraphImageTranslateIso (dx dy : ℝ) (R : Finset AxisAlignedRect) :
    intersectionGraph (R.image (translate dx dy)) ≃g intersectionGraph R :=
  intersectionGraphImageIso
    ⟨translate dx dy, translate (-dx) (-dy), translate_neg_translate dx dy,
      translate_translate_neg dx dy⟩
    (fun _ _ ↦ disjoint_closedSet_translate) R

/-- Translation preserves `packingNumber`. -/
@[simp]
theorem packingNumber_image_translate (dx dy : ℝ) (R : Finset AxisAlignedRect) :
    packingNumber (R.image (translate dx dy)) = packingNumber R :=
  packingNumber_eq_indepNum_of_iso (intersectionGraphImageTranslateIso dx dy R)

/-- Translation preserves `piercingNumber`. -/
@[simp]
theorem piercingNumber_image_translate (dx dy : ℝ) (R : Finset AxisAlignedRect) :
    piercingNumber (R.image (translate dx dy)) = piercingNumber R :=
  piercingNumber_eq_toNat_cliqueCoverNumber_of_iso (intersectionGraphImageTranslateIso dx dy R)

/-- Translation preserves `pointRelaxationNumber`. -/
@[simp]
theorem pointRelaxationNumber_image_translate (dx dy : ℝ) (R : Finset AxisAlignedRect) :
    pointRelaxationNumber (R.image (translate dx dy)) = pointRelaxationNumber R := by
  rw [pointRelaxationNumber_eq_of_iso (intersectionGraphImageTranslateIso dx dy R),
    pointRelaxationNumber_eq_fractionalPackingNumber]

/-- Coordinate swap across `y = x` induces an isomorphism of rectangle intersection graphs. -/
noncomputable def intersectionGraphImageSwapAxesIso (R : Finset AxisAlignedRect) :
    intersectionGraph (R.image swapAxes) ≃g intersectionGraph R :=
  intersectionGraphImageIso
    ⟨swapAxes, swapAxes, swapAxes_swapAxes, swapAxes_swapAxes⟩
    (fun _ _ ↦ disjoint_closedSet_swapAxes) R

/-- Coordinate swap across `y = x` preserves `packingNumber`. -/
@[simp]
theorem packingNumber_image_swapAxes (R : Finset AxisAlignedRect) :
    packingNumber (R.image swapAxes) = packingNumber R :=
  packingNumber_eq_indepNum_of_iso (intersectionGraphImageSwapAxesIso R)

/-- Coordinate swap across `y = x` preserves `piercingNumber`. -/
@[simp]
theorem piercingNumber_image_swapAxes (R : Finset AxisAlignedRect) :
    piercingNumber (R.image swapAxes) = piercingNumber R :=
  piercingNumber_eq_toNat_cliqueCoverNumber_of_iso (intersectionGraphImageSwapAxesIso R)

/-- Coordinate swap across `y = x` preserves `pointRelaxationNumber`. -/
@[simp]
theorem pointRelaxationNumber_image_swapAxes (R : Finset AxisAlignedRect) :
    pointRelaxationNumber (R.image swapAxes) = pointRelaxationNumber R := by
  rw [pointRelaxationNumber_eq_of_iso (intersectionGraphImageSwapAxesIso R),
    pointRelaxationNumber_eq_fractionalPackingNumber]

/-- Horizontal reflection across the `y`-axis induces an intersection-graph isomorphism. -/
noncomputable def intersectionGraphImageReflectXIso (R : Finset AxisAlignedRect) :
    intersectionGraph (R.image reflectX) ≃g intersectionGraph R :=
  intersectionGraphImageIso
    ⟨reflectX, reflectX, reflectX_reflectX, reflectX_reflectX⟩
    (fun _ _ ↦ disjoint_closedSet_reflectX) R

/-- Horizontal reflection preserves `packingNumber`. -/
@[simp]
theorem packingNumber_image_reflectX (R : Finset AxisAlignedRect) :
    packingNumber (R.image reflectX) = packingNumber R :=
  packingNumber_eq_indepNum_of_iso (intersectionGraphImageReflectXIso R)

/-- Horizontal reflection preserves `piercingNumber`. -/
@[simp]
theorem piercingNumber_image_reflectX (R : Finset AxisAlignedRect) :
    piercingNumber (R.image reflectX) = piercingNumber R :=
  piercingNumber_eq_toNat_cliqueCoverNumber_of_iso (intersectionGraphImageReflectXIso R)

/-- Horizontal reflection preserves `pointRelaxationNumber`. -/
@[simp]
theorem pointRelaxationNumber_image_reflectX (R : Finset AxisAlignedRect) :
    pointRelaxationNumber (R.image reflectX) = pointRelaxationNumber R := by
  rw [pointRelaxationNumber_eq_of_iso (intersectionGraphImageReflectXIso R),
    pointRelaxationNumber_eq_fractionalPackingNumber]

/-- Vertical reflection across the `x`-axis induces an intersection-graph isomorphism. -/
noncomputable def intersectionGraphImageReflectYIso (R : Finset AxisAlignedRect) :
    intersectionGraph (R.image reflectY) ≃g intersectionGraph R :=
  intersectionGraphImageIso
    ⟨reflectY, reflectY, reflectY_reflectY, reflectY_reflectY⟩
    (fun _ _ ↦ disjoint_closedSet_reflectY) R

/-- Vertical reflection preserves `packingNumber`. -/
@[simp]
theorem packingNumber_image_reflectY (R : Finset AxisAlignedRect) :
    packingNumber (R.image reflectY) = packingNumber R :=
  packingNumber_eq_indepNum_of_iso (intersectionGraphImageReflectYIso R)

/-- Vertical reflection preserves `piercingNumber`. -/
@[simp]
theorem piercingNumber_image_reflectY (R : Finset AxisAlignedRect) :
    piercingNumber (R.image reflectY) = piercingNumber R :=
  piercingNumber_eq_toNat_cliqueCoverNumber_of_iso (intersectionGraphImageReflectYIso R)

/-- Vertical reflection preserves `pointRelaxationNumber`. -/
@[simp]
theorem pointRelaxationNumber_image_reflectY (R : Finset AxisAlignedRect) :
    pointRelaxationNumber (R.image reflectY) = pointRelaxationNumber R := by
  rw [pointRelaxationNumber_eq_of_iso (intersectionGraphImageReflectYIso R),
    pointRelaxationNumber_eq_fractionalPackingNumber]

private lemma disjoint_finset_of_disjoint_closedSet {A B : Finset AxisAlignedRect}
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, Disjoint a.closedSet b.closedSet) : Disjoint A B :=
  Finset.disjoint_left.mpr fun r hrA hrB ↦ by
    have hd := hdisj r hrA r hrB
    rw [disjoint_self, Set.bot_eq_empty] at hd
    exact r.nonempty_closedSet.ne_empty hd

/-- Binary separated-union isomorphism: if every rectangle in `A` is closed-disjoint from every
rectangle in `B`, then `intersectionGraph (A ∪ B)` is isomorphic to the disjoint sum
`intersectionGraph A ⊕g intersectionGraph B`. -/
noncomputable def intersectionGraphUnionIso {A B : Finset AxisAlignedRect}
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, Disjoint a.closedSet b.closedSet) :
    intersectionGraph (A ∪ B) ≃g intersectionGraph A ⊕g intersectionGraph B :=
  let e : ↥(A ∪ B) ≃ ↥A ⊕ ↥B :=
    { toFun := fun r ↦
        if hr : r.1 ∈ A then Sum.inl ⟨r.1, hr⟩
        else Sum.inr ⟨r.1, (Finset.mem_union.mp r.2).resolve_left hr⟩
      invFun := Sum.elim (fun a ↦ ⟨a.1, Finset.mem_union_left B a.2⟩)
        (fun b ↦ ⟨b.1, Finset.mem_union_right A b.2⟩)
      left_inv := fun r ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with a | b
        · simp [a.2]
        · have hb : b.1 ∉ A := Finset.disjoint_right.mp
            (disjoint_finset_of_disjoint_closedSet hdisj) b.2
          simp [hb] }
  { toEquiv := e
    map_rel_iff' := fun {u v} ↦ by
      dsimp only [e, Equiv.coe_fn_mk]
      split_ifs with hu hv hv
      · simp only [SimpleGraph.sum_adj_inl, intersectionGraph_adj, ne_eq, Subtype.ext_iff]
      · have hvB : v.1 ∈ B := (Finset.mem_union.mp v.2).resolve_left hv
        have hne : ¬ (u.1.closedSet ∩ v.1.closedSet).Nonempty :=
          nonempty_inter_closedSet_iff_not_disjoint.not.mpr (not_not.mpr (hdisj u.1 hu v.1 hvB))
        simp only [SimpleGraph.not_adj_sum_inl_inr, intersectionGraph_adj, hne, and_false]
      · have huB : u.1 ∈ B := (Finset.mem_union.mp u.2).resolve_left hu
        have hne : ¬ (u.1.closedSet ∩ v.1.closedSet).Nonempty :=
          nonempty_inter_closedSet_iff_not_disjoint.not.mpr
            (not_not.mpr (hdisj v.1 hv u.1 huB).symm)
        simp only [intersectionGraph_adj, hne, and_false, iff_false]
        exact fun h ↦ SimpleGraph.not_adj_sum_inl_inr _ _ h.symm
      · simp only [SimpleGraph.sum_adj_inr, intersectionGraph_adj, ne_eq, Subtype.ext_iff] }

/-- Binary separated-union additivity of `packingNumber`. -/
theorem packingNumber_union_of_disjoint {A B : Finset AxisAlignedRect}
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, Disjoint a.closedSet b.closedSet) :
    packingNumber (A ∪ B) = packingNumber A + packingNumber B := by
  rw [packingNumber_eq_indepNum_of_iso (intersectionGraphUnionIso hdisj),
    SimpleGraph.indepNum_sum_eq_add, packingNumber_def, packingNumber_def]

/-- Binary separated-union additivity of `piercingNumber`. -/
theorem piercingNumber_union_of_disjoint {A B : Finset AxisAlignedRect}
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, Disjoint a.closedSet b.closedSet) :
    piercingNumber (A ∪ B) = piercingNumber A + piercingNumber B := by
  rw [piercingNumber_eq_toNat_cliqueCoverNumber_of_iso (intersectionGraphUnionIso hdisj),
    SimpleGraph.toNat_cliqueCoverNumber_sum_eq_add, piercingNumber_def, piercingNumber_def]

/-- Binary separated-union additivity of `pointRelaxationNumber`. -/
theorem pointRelaxationNumber_union_of_disjoint {A B : Finset AxisAlignedRect}
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, Disjoint a.closedSet b.closedSet) :
    pointRelaxationNumber (A ∪ B) = pointRelaxationNumber A + pointRelaxationNumber B := by
  rw [pointRelaxationNumber_eq_of_iso (intersectionGraphUnionIso hdisj),
    SimpleGraph.fractionalPackingNumber_sum_eq_add,
    pointRelaxationNumber_eq_fractionalPackingNumber,
    pointRelaxationNumber_eq_fractionalPackingNumber]

private lemma eq_of_mem_of_disjoint_closedSet {ι : Type*} {F : ι → Finset AxisAlignedRect}
    (hdisj : ∀ i j : ι, i ≠ j → ∀ a ∈ F i, ∀ b ∈ F j, Disjoint a.closedSet b.closedSet)
    {i j : ι} {r : AxisAlignedRect} (hi : r ∈ F i) (hj : r ∈ F j) : i = j := by
  by_contra hij
  have hd := hdisj i j hij r hi r hj
  rw [disjoint_self, Set.bot_eq_empty] at hd
  exact r.nonempty_closedSet.ne_empty hd

/-- Indexed separated-union isomorphism: if `F : ι → Finset AxisAlignedRect` is pairwise
closed-disjoint across distinct indices `i ≠ j`, then `intersectionGraph (Finset.univ.biUnion F)`
is isomorphic to `SimpleGraph.disjointUnion (fun i : ι ↦ intersectionGraph (F i))`. -/
noncomputable def intersectionGraphBiUnionIso {ι : Type*} [Fintype ι]
    {F : ι → Finset AxisAlignedRect}
    (hdisj : ∀ i j : ι, i ≠ j → ∀ a ∈ F i, ∀ b ∈ F j, Disjoint a.closedSet b.closedSet) :
    intersectionGraph (Finset.univ.biUnion F) ≃g
      SimpleGraph.disjointUnion (fun i : ι ↦ intersectionGraph (F i)) :=
  let e : ↥(Finset.univ.biUnion F) ≃ Σ i : ι, ↥(F i) :=
    { toFun := fun r ↦
        ⟨(Finset.mem_biUnion.mp r.2).choose, ⟨r.1, (Finset.mem_biUnion.mp r.2).choose_spec.2⟩⟩
      invFun := fun x ↦ ⟨x.2.1, Finset.mem_biUnion.mpr ⟨x.1, Finset.mem_univ _, x.2.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun x ↦ by
        rcases x with ⟨i, r⟩
        dsimp only
        let j : ι := (Finset.mem_biUnion.mp
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, r.2⟩)).choose
        have hj : r.1 ∈ F j := (Finset.mem_biUnion.mp
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, r.2⟩)).choose_spec.2
        have hij : j = i := eq_of_mem_of_disjoint_closedSet hdisj hj r.2
        have key : ∀ (j' : ι) (hj' : r.1 ∈ F j'), j' = i →
            (⟨j', ⟨r.1, hj'⟩⟩ : Σ k : ι, ↥(F k)) = ⟨i, r⟩ := fun j' hj' h ↦ by cases h; rfl
        exact key j hj hij }
  { toEquiv := e
    map_rel_iff' := fun {u v} ↦ by
      let iu : ι := (Finset.mem_biUnion.mp u.2).choose
      let iv : ι := (Finset.mem_biUnion.mp v.2).choose
      have hui : u.1 ∈ F iu := (Finset.mem_biUnion.mp u.2).choose_spec.2
      have hvj : v.1 ∈ F iv := (Finset.mem_biUnion.mp v.2).choose_spec.2
      change (SimpleGraph.disjointUnion fun k : ι ↦ intersectionGraph (F k)).Adj
        ⟨iu, ⟨u.1, hui⟩⟩ ⟨iv, ⟨v.1, hvj⟩⟩ ↔ (intersectionGraph (Finset.univ.biUnion F)).Adj u v
      by_cases hij : iu = iv
      · have key : ∀ {k₁ k₂ : ι} (h₁ : u.1 ∈ F k₁) (h₂ : v.1 ∈ F k₂), k₁ = k₂ →
            ((SimpleGraph.disjointUnion fun i : ι ↦ intersectionGraph (F i)).Adj
              ⟨k₁, ⟨u.1, h₁⟩⟩ ⟨k₂, ⟨v.1, h₂⟩⟩ ↔
              (intersectionGraph (Finset.univ.biUnion F)).Adj u v) := by
          intro k₁ k₂ h₁ h₂ hk
          cases hk
          rw [SimpleGraph.disjointUnion_adj_mk_mk]
          simp only [intersectionGraph_adj, ne_eq, Subtype.ext_iff]
        exact key hui hvj hij
      · simp only [SimpleGraph.disjointUnion_adj, intersectionGraph_adj, ne_eq]
        constructor
        · rintro ⟨h, _⟩
          exact (hij h).elim
        · rintro ⟨_, hne⟩
          exact (nonempty_inter_closedSet_iff_not_disjoint.mp hne
            (hdisj iu iv hij u.1 hui v.1 hvj)).elim }

/-- Indexed separated-union additivity of `packingNumber`. -/
theorem packingNumber_biUnion_of_pairwiseDisjoint {ι : Type*} [Fintype ι]
    {F : ι → Finset AxisAlignedRect}
    (hdisj : ∀ i j : ι, i ≠ j → ∀ a ∈ F i, ∀ b ∈ F j, Disjoint a.closedSet b.closedSet) :
    packingNumber (Finset.univ.biUnion F) = ∑ i : ι, packingNumber (F i) := by
  rw [packingNumber_eq_indepNum_of_iso (intersectionGraphBiUnionIso hdisj),
    SimpleGraph.indepNum_disjointUnion]
  rfl

/-- Indexed separated-union additivity of `piercingNumber`. -/
theorem piercingNumber_biUnion_of_pairwiseDisjoint {ι : Type*} [Fintype ι]
    {F : ι → Finset AxisAlignedRect}
    (hdisj : ∀ i j : ι, i ≠ j → ∀ a ∈ F i, ∀ b ∈ F j, Disjoint a.closedSet b.closedSet) :
    piercingNumber (Finset.univ.biUnion F) = ∑ i : ι, piercingNumber (F i) := by
  rw [piercingNumber_eq_toNat_cliqueCoverNumber_of_iso (intersectionGraphBiUnionIso hdisj),
    SimpleGraph.toNat_cliqueCoverNumber_disjointUnion]
  rfl

/-- Indexed separated-union additivity of `pointRelaxationNumber`. -/
theorem pointRelaxationNumber_biUnion_of_pairwiseDisjoint {ι : Type*} [Fintype ι]
    {F : ι → Finset AxisAlignedRect}
    (hdisj : ∀ i j : ι, i ≠ j → ∀ a ∈ F i, ∀ b ∈ F j, Disjoint a.closedSet b.closedSet) :
    pointRelaxationNumber (Finset.univ.biUnion F) = ∑ i : ι, pointRelaxationNumber (F i) := by
  rw [pointRelaxationNumber_eq_of_iso (intersectionGraphBiUnionIso hdisj),
    SimpleGraph.fractionalPackingNumber_disjointUnion]
  simp only [pointRelaxationNumber_eq_fractionalPackingNumber]

end SymmetryAndAdditivity

/-! ### 5. Domain-Authentic Five-Cycle Witness -/

section FiveCycleWitness

/-- Explicit five-rectangle family realizing `SimpleGraph.cycleGraph 5` as its closed-set
intersection graph: `C₀ = [0, 8] × [2, 10]`, `C₁ = [6, 16] × [8, 14]`,
`C₂ = [14, 24] × [8, 14]`, `C₃ = [22, 30] × [2, 12]`, and `Q = [6, 24] × [0, 4]`. -/
@[expose] def cycleFiveRect : Fin 5 → AxisAlignedRect
  | 0 => ⟨0, 8, 2, 10, by norm_num, by norm_num⟩
  | 1 => ⟨6, 16, 8, 14, by norm_num, by norm_num⟩
  | 2 => ⟨14, 24, 8, 14, by norm_num, by norm_num⟩
  | 3 => ⟨22, 30, 2, 12, by norm_num, by norm_num⟩
  | 4 => ⟨6, 24, 0, 4, by norm_num, by norm_num⟩

/-- The five concrete rectangles `cycleFiveRect 0, ..., cycleFiveRect 4` are pairwise distinct. -/
theorem cycleFiveRect_injective : Function.Injective cycleFiveRect := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [cycleFiveRect, AxisAlignedRect.ext_iff] at hij <;>
    first | rfl | (exfalso; norm_num at hij)

/-- The finite set of five concrete axis-parallel rectangles `cycleFiveRect 0, ..., 4`. -/
@[expose] noncomputable def cycleFiveFinset : Finset AxisAlignedRect :=
  Finset.univ.image cycleFiveRect

/-- Membership characterization for `cycleFiveFinset`. -/
theorem mem_cycleFiveFinset_iff {r : AxisAlignedRect} :
    r ∈ cycleFiveFinset ↔ ∃ i : Fin 5, cycleFiveRect i = r := by
  simp [cycleFiveFinset]

/-- Every `cycleFiveRect i` belongs to `cycleFiveFinset`. -/
theorem cycleFiveRect_mem_cycleFiveFinset (i : Fin 5) :
    cycleFiveRect i ∈ cycleFiveFinset :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

private lemma cycleFiveRect_inter_iff_adj {i j : Fin 5} (hij : i ≠ j) :
    ((cycleFiveRect i).closedSet ∩ (cycleFiveRect j).closedSet).Nonempty ↔
      (SimpleGraph.cycleGraph 5).Adj i j := by
  rw [nonempty_inter_closedSet_iff_coords]
  fin_cases i <;> fin_cases j <;> simp only [cycleFiveRect] <;>
    first
    | exact absurd rfl hij
    | exact ⟨fun _ ↦ by decide, fun _ ↦ by norm_num⟩
    | exact ⟨fun h ↦ False.elim (by norm_num at h), fun h ↦ False.elim (by revert h; decide)⟩

/-- The closed-set intersection graph of `cycleFiveFinset` is isomorphic to `cycleGraph 5`. -/
noncomputable def intersectionGraphCycleFiveIso :
    intersectionGraph cycleFiveFinset ≃g SimpleGraph.cycleGraph 5 where
  toFun r := (mem_cycleFiveFinset_iff.mp r.2).choose
  invFun i := ⟨cycleFiveRect i, cycleFiveRect_mem_cycleFiveFinset i⟩
  left_inv r := Subtype.ext (mem_cycleFiveFinset_iff.mp r.2).choose_spec
  right_inv i := by
    exact cycleFiveRect_injective
      (mem_cycleFiveFinset_iff.mp (cycleFiveRect_mem_cycleFiveFinset i)).choose_spec
  map_rel_iff' {u v} := by
    let i := (mem_cycleFiveFinset_iff.mp u.2).choose
    let j := (mem_cycleFiveFinset_iff.mp v.2).choose
    have hui : cycleFiveRect i = u.1 := (mem_cycleFiveFinset_iff.mp u.2).choose_spec
    have hvj : cycleFiveRect j = v.1 := (mem_cycleFiveFinset_iff.mp v.2).choose_spec
    change (SimpleGraph.cycleGraph 5).Adj i j ↔ (intersectionGraph cycleFiveFinset).Adj u v
    rw [intersectionGraph_adj]
    by_cases hij : i = j
    · have huv : u = v := Subtype.ext (hui.symm.trans (by rw [hij, hvj]))
      subst huv
      rw [hij]
      simp
    · have huv : u ≠ v := fun h ↦ hij (cycleFiveRect_injective
        ((hui.trans (congrArg Subtype.val h)).trans hvj.symm))
      rw [← hui, ← hvj]
      simpa [huv] using (cycleFiveRect_inter_iff_adj hij).symm

/-- Exact strict sandwich separation on `cycleFiveFinset`:
`packingNumber cycleFiveFinset = 2`, `pointRelaxationNumber cycleFiveFinset = 5 / 2`, and
`piercingNumber cycleFiveFinset = 3`. -/
theorem packingNumber_pointRelaxationNumber_piercingNumber_cycleFive :
    packingNumber cycleFiveFinset = 2 ∧
    pointRelaxationNumber cycleFiveFinset = 5 / 2 ∧
    piercingNumber cycleFiveFinset = 3 := by
  have h5 := SimpleGraph.indepNum_lt_fractionalPackingNumber_lt_cliqueCoverNumber_cycleGraph_five
  refine ⟨?_, ?_, ?_⟩
  · rw [packingNumber_eq_indepNum_of_iso intersectionGraphCycleFiveIso, h5.1]
  · rw [pointRelaxationNumber_eq_of_iso intersectionGraphCycleFiveIso, h5.2.1]
  · rw [piercingNumber_eq_toNat_cliqueCoverNumber_of_iso intersectionGraphCycleFiveIso, h5.2.2]
    rfl

/-- Explicit `3`-point piercing set `{(7, 9), (23, 10), (7, 3)}` for `cycleFiveFinset` and
explicit failure of any `≤ 2`-point set (including the concrete `2`-point set
`{(7, 9), (23, 10)}`). -/
theorem exists_isPiercingSet_and_not_cycleFive :
    (∃ P : Finset (ℝ × ℝ), IsPiercingSet cycleFiveFinset P ∧ P.card = 3) ∧
    (∃ P : Finset (ℝ × ℝ), P.card = 2 ∧ ¬ IsPiercingSet cycleFiveFinset P) ∧
    (∀ P : Finset (ℝ × ℝ), P.card ≤ 2 → ¬ IsPiercingSet cycleFiveFinset P) := by
  classical
  let P₃ : Finset (ℝ × ℝ) := {(7, 9), (23, 10), (7, 3)}
  let P₂ : Finset (ℝ × ℝ) := {(7, 9), (23, 10)}
  have hP₃_pierce : IsPiercingSet cycleFiveFinset P₃ := by
    intro r hr
    obtain ⟨i, rfl⟩ := mem_cycleFiveFinset_iff.mp hr
    fin_cases i
    · refine ⟨(7, 9), by simp [P₃], ?_⟩; simp [cycleFiveRect]; norm_num
    · refine ⟨(7, 9), by simp [P₃], ?_⟩; simp [cycleFiveRect]; norm_num
    · refine ⟨(23, 10), by simp [P₃], ?_⟩; simp [cycleFiveRect]; norm_num
    · refine ⟨(23, 10), by simp [P₃], ?_⟩; simp [cycleFiveRect]; norm_num
    · refine ⟨(7, 3), by simp [P₃], ?_⟩; simp [cycleFiveRect]; norm_num
  have hP₃_card : P₃.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> norm_num
  have hP₂_card : P₂.card = 2 := by
    rw [Finset.card_pair]; norm_num
  have hP₂_not : ¬ IsPiercingSet cycleFiveFinset P₂ := by
    intro h
    obtain ⟨p, hp, hp4⟩ := h (cycleFiveRect 4) (cycleFiveRect_mem_cycleFiveFinset 4)
    simp only [P₂, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [cycleFiveRect] at hp4 <;> norm_num at hp4
  refine ⟨⟨P₃, hP₃_pierce, hP₃_card⟩, ⟨P₂, hP₂_card, hP₂_not⟩, fun P hle hP ↦ ?_⟩
  have h3 := packingNumber_pointRelaxationNumber_piercingNumber_cycleFive.2.2
  have hle3 := piercingNumber_le_of_isPiercingSet hP
  omega

/-- Explicit positive and negative point-feasibility witnesses on `cycleFiveFinset`: the uniform
`1 / 2` weighting is point-feasible with total weight `5 / 2`, whereas the constant `1` weighting
violates the point constraint at `(7, 9) ∈ C₀ ∩ C₁`. -/
theorem exists_isPointFeasible_and_not_cycleFive :
    (∃ w : cycleFiveFinset → ℝ, IsPointFeasible cycleFiveFinset w ∧ ∑ r, w r = 5 / 2) ∧
    (∃ w : cycleFiveFinset → ℝ, ¬ IsPointFeasible cycleFiveFinset w) := by
  refine ⟨⟨fun _ ↦ (1 / 2 : ℝ), ?_, ?_⟩, ⟨fun _ ↦ (1 : ℝ), ?_⟩⟩
  · rw [isPointFeasible_iff_isCliqueFeasible,
      intersectionGraphCycleFiveIso.symm.isCliqueFeasible_iff]
    change (SimpleGraph.cycleGraph 5).IsCliqueFeasible (fun _ ↦ (1 / 2 : ℝ))
    have htri : (SimpleGraph.cycleGraph 5).CliqueFree 3 := by
      intro K ⟨hKcl, hKcard⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hKcard
      have hab' : (SimpleGraph.cycleGraph 5).Adj a b := hKcl (by simp) (by simp) hab
      have hac' : (SimpleGraph.cycleGraph 5).Adj a c := hKcl (by simp) (by simp) hac
      have hbc' : (SimpleGraph.cycleGraph 5).Adj b c := hKcl (by simp) (by simp) hbc
      revert a b c hab hac hbc hab' hac' hbc'
      decide
    refine ⟨fun _ ↦ by norm_num, fun K hK ↦ ?_⟩
    have hle2 : K.card ≤ 2 := by
      by_contra! hgt
      obtain ⟨K', hsub, hcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ K.card)
      exact htri K' ⟨fun _ hx _ hy hxy ↦ hK (hsub hx) (hsub hy) hxy, hcard⟩
    have hle2R : (K.card : ℝ) ≤ 2 := by exact_mod_cast hle2
    have hsum : ∑ _v ∈ K, (1 / 2 : ℝ) = (K.card : ℝ) * (1 / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  · have hcard : Fintype.card cycleFiveFinset = 5 := by
      simpa using Fintype.card_congr intersectionGraphCycleFiveIso.toEquiv
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    norm_num
  · intro hfeas
    have hpt := hfeas.sum_point_le_one (7, 9)
    let r₀ : cycleFiveFinset := ⟨cycleFiveRect 0, cycleFiveRect_mem_cycleFiveFinset 0⟩
    let r₁ : cycleFiveFinset := ⟨cycleFiveRect 1, cycleFiveRect_mem_cycleFiveFinset 1⟩
    have hne : r₀ ≠ r₁ := fun h ↦ by
      have : (0 : Fin 5) = 1 := cycleFiveRect_injective (congrArg Subtype.val h)
      omega
    have hr₀ : r₀ ∈ Finset.univ.filter fun r : cycleFiveFinset ↦ (7, 9) ∈ r.1.closedSet := by
      simp [r₀, cycleFiveRect]; norm_num
    have hr₁ : r₁ ∈ Finset.univ.filter fun r : cycleFiveFinset ↦ (7, 9) ∈ r.1.closedSet := by
      simp [r₁, cycleFiveRect]; norm_num
    have hsub : {r₀, r₁} ⊆ Finset.univ.filter
        fun r : cycleFiveFinset ↦ (7, 9) ∈ r.1.closedSet := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum : (2 : ℝ) ≤ ∑ r : cycleFiveFinset with (7, 9) ∈ r.1.closedSet, (1 : ℝ) := by
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)
      rw [Finset.sum_pair hne] at hpair
      linarith
    linarith

end FiveCycleWitness

end PaperLib.EuclideanGeometry.AxisAlignedRect
