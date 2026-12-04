module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import PaperLib.Geometry.Euclidean.SimplexFacetNormal.Basic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex

/-!
# Unordered Simplex Facet Normals, Simplicial Complex Cofaces, and Coface Cancellation

Unordered `d`-simplex Lebesgue volumes `PaperLib.EuclideanGeometry.simplexVolume` and outward
facet normals `PaperLib.EuclideanGeometry.finsetFacetNormal` on finite point sets in
`EuclideanSpace ℝ (Fin d)`, their order independence, `(d - 1)`-dimensional Euclidean Hausdorff
measure norm formula, edge inner-product identities, facet-tangent orthogonality, and Minkowski
closure; top-dimensional simplices, codimension-one faces, `d`-simplex cofaces, opposite vertices,
boundary facets, and boundary outward normals on `Geometry.SimplicialComplex`; and strict
opposite half-space separation, outward facet-normal cancellation across interior codimension-one
faces, and the at-most-two coface multiplicity bound implying `IsWeakPseudomanifold` for pure
geometric `d`-complexes in `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `PaperLib.EuclideanGeometry.simplexVolume`,
  `PaperLib.EuclideanGeometry.simplexVolume_image_points`,
  `PaperLib.EuclideanGeometry.exists_simplex_of_affineIndependent_of_card_eq`,
  `PaperLib.EuclideanGeometry.simplexVolume_pos`,
  `PaperLib.EuclideanGeometry.finsetFacetNormal`,
  `PaperLib.EuclideanGeometry.finsetFacetNormal_image_points`,
  `PaperLib.EuclideanGeometry.norm_finsetFacetNormal`,
  `PaperLib.EuclideanGeometry.inner_finsetFacetNormal_sub`,
  `PaperLib.EuclideanGeometry.finsetFacetNormal_mem_direction_erase_orthogonal`,
  `PaperLib.EuclideanGeometry.direction_erase_orthogonal_eq_span`,
  `PaperLib.EuclideanGeometry.sum_finsetFacetNormal`.
- `PaperLib.Geometry.SimplicialComplex.topSimplices`,
  `PaperLib.Geometry.SimplicialComplex.codimOneFaces`,
  `PaperLib.Geometry.SimplicialComplex.cofaces`,
  `PaperLib.Geometry.SimplicialComplex.cofaces_eq_incidentFacets`,
  `PaperLib.Geometry.SimplicialComplex.oppositeVertex`,
  `PaperLib.Geometry.SimplicialComplex.boundaryFacets`,
  `PaperLib.Geometry.SimplicialComplex.boundaryOutwardNormal`.
- `PaperLib.Geometry.SimplicialComplex.oppositeVertex_ne_of_cofaces`,
  `PaperLib.Geometry.SimplicialComplex.inter_eq_of_cofaces`,
  `PaperLib.Geometry.SimplicialComplex.convexHull_inter_convexHull_of_cofaces`,
  `PaperLib.Geometry.SimplicialComplex.inner_finsetFacetNormal_oppositeVertex_sub`,
  `PaperLib.Geometry.SimplicialComplex.inner_finsetFacetNormal_oppositeVertex_other_pos`,
  `PaperLib.Geometry.SimplicialComplex.finsetFacetNormal_add_eq_zero_of_cofaces`,
  `PaperLib.Geometry.SimplicialComplex.finite_cofaces`,
  `PaperLib.Geometry.SimplicialComplex.ncard_cofaces_le_two`,
  `PaperLib.Geometry.SimplicialComplex.isWeakPseudomanifold_of_isPure`.

## References

- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press (2013),
  DOI `10.1017/cbo9781139003858`.
- B. Grünbaum, *Convex Polytopes*, Springer (2003), DOI `10.1007/978-1-4613-0019-9`.
- D. Hug, E. Lutwak, D. Yang, and G. Zhang, "On the Lp Minkowski Problem for Polytopes",
  *Discrete & Computational Geometry* (2005), DOI `10.1007/s00454-004-1149-8`.
- D. A. Klain, "A short proof of Hadwiger's characterization theorem", *Mathematika* (1995),
  DOI `10.1112/s0025579300014625`.
- H. Groemer, "On the extension of additive functionals on classes of convex sets",
  *Pacific Journal of Mathematics* (1978), DOI `10.2140/pjm.1978.75.397`.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory Measure
open scoped RealInnerProductSpace

/-! ### 1. Unordered `d`-simplex volume and outward facet normals -/

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry

section SimplexVolume
variable {d : ℕ}

/-- The `d`-dimensional Lebesgue volume of `convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))`. -/
noncomputable def simplexVolume (T : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  MeasureTheory.volume.real (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d))))

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.simplexVolume`. -/
theorem simplexVolume_def (T : Finset (EuclideanSpace ℝ (Fin d))) :
    simplexVolume T =
      MeasureTheory.volume.real (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) := by rfl

/-- On an ordered `d`-simplex `s`, `simplexVolume (Finset.univ.image s.points) = s.volume`. -/
@[simp, grind =]
theorem simplexVolume_image_points (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexVolume (Finset.univ.image s.points) = s.volume := by
  rw [simplexVolume_def, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    s.convexHull_eq_closedInterior,
    ← s.volume_eq_volume_real_closedInterior (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))]

/-- Every affinely independent `(d + 1)`-point set `T` in `EuclideanSpace ℝ (Fin d)` is the vertex
finset `Finset.univ.image s.points` of an ordered `d`-simplex `s`. -/
theorem exists_simplex_of_affineIndependent_of_card_eq {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d))) (hcard : T.card = d + 1) :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d, Finset.univ.image s.points = T := by
  let e : Fin (d + 1) ≃ T := Fintype.equivOfCardEq
    ((Fintype.card_fin (d + 1)).trans (hcard.symm.trans (Fintype.card_coe T).symm))
  refine ⟨⟨fun i ↦ (e i : EuclideanSpace ℝ (Fin d)), hind.comp_embedding e.toEmbedding⟩, ?_⟩
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-- For an affinely independent `(d + 1)`-point set `T`, `0 < simplexVolume T`. -/
theorem simplexVolume_pos {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d))) (hcard : T.card = d + 1) :
    0 < simplexVolume T := by
  obtain ⟨s, rfl⟩ := exists_simplex_of_affineIndependent_of_card_eq hind hcard
  simpa only [simplexVolume_image_points] using s.volume_pos
end SimplexVolume

section FinsetFacetNormal
variable {d : ℕ} [NeZero d]

/-- The outward facet normal vector of an affinely independent `(d + 1)`-point set `T` in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) opposite `p ∈ T` (and `0` outside that domain). -/
noncomputable def finsetFacetNormal (T : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let _ := Classical.dec
    (AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) ∧ T.card = d + 1 ∧ p ∈ T)
  if h : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) ∧ T.card = d + 1 ∧ p ∈ T then
    let e : Fin (d + 1) ≃ T := Fintype.equivOfCardEq
      ((Fintype.card_fin (d + 1)).trans (h.2.1.symm.trans (Fintype.card_coe T).symm))
    PaperLib.Affine.Simplex.facetNormal
      (Affine.Simplex.mk (fun i ↦ (e i : EuclideanSpace ℝ (Fin d)))
        (h.1.comp_embedding e.toEmbedding))
      (e.symm ⟨p, h.2.2⟩)
  else 0

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.finsetFacetNormal`. -/
theorem finsetFacetNormal_def (T : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    finsetFacetNormal T p =
      let _ := Classical.dec
        (AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) ∧ T.card = d + 1 ∧ p ∈ T)
      if h : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) ∧
          T.card = d + 1 ∧ p ∈ T then
        let e : Fin (d + 1) ≃ T := Fintype.equivOfCardEq
          ((Fintype.card_fin (d + 1)).trans (h.2.1.symm.trans (Fintype.card_coe T).symm))
        PaperLib.Affine.Simplex.facetNormal
          (Affine.Simplex.mk (fun i ↦ (e i : EuclideanSpace ℝ (Fin d)))
            (h.1.comp_embedding e.toEmbedding))
          (e.symm ⟨p, h.2.2⟩)
      else 0 := by rfl

/-- When `p ∉ T`, `finsetFacetNormal T p = 0`. -/
theorem finsetFacetNormal_of_notMem {T : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∉ T) : finsetFacetNormal T p = 0 := by
  rw [finsetFacetNormal_def]; exact dite_eq_right_of_eq_false (eq_false fun h ↦ hp h.2.2)

private lemma coe_erase_image_points_eq_range_faceOpposite
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    (((Finset.univ.image s.points).erase (s.points i) : Finset (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) = Set.range (s.faceOpposite i).points := by
  rw [Finset.coe_erase, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    s.range_faceOpposite_points]
  ext x; simp only [Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff, Set.mem_image,
    Set.mem_compl_iff]
  exact ⟨fun ⟨⟨j, hxj⟩, hne⟩ ↦ ⟨j, fun hji ↦ hne (hxj.symm.trans (congrArg s.points hji)), hxj⟩,
    fun ⟨j, hji, hxj⟩ ↦ ⟨⟨j, hxj⟩, fun heq ↦ hji (s.independent.injective (hxj.trans heq))⟩⟩

/-- **Order independence of `finsetFacetNormal`.** Evaluating `finsetFacetNormal` on
`Finset.univ.image s.points` at `s.points i` recovers
`PaperLib.Affine.Simplex.facetNormal s i`. -/
@[simp, grind =]
theorem finsetFacetNormal_image_points (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) :
    finsetFacetNormal (Finset.univ.image s.points) (s.points i) =
      PaperLib.Affine.Simplex.facetNormal s i := by
  let T : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image s.points
  let τ : Fin (d + 1) ≃ T := Equiv.ofBijective
    (fun j ↦ ⟨s.points j, Finset.mem_image_of_mem s.points (Finset.mem_univ j)⟩)
    ⟨fun j k hjk ↦ s.independent.injective (congrArg Subtype.val hjk),
      fun ⟨x, hx⟩ ↦ by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨j, rfl⟩⟩
  have hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) :=
    (funext fun y ↦ (congrArg Subtype.val (τ.apply_symm_apply y)).symm :
      ((↑) : T → _) = s.points ∘ τ.symm) ▸ s.independent.comp_embedding τ.symm.toEmbedding
  have hcond : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) ∧
      T.card = d + 1 ∧ s.points i ∈ T :=
    ⟨hind, by rw [Finset.card_image_of_injective _ s.independent.injective, Finset.card_fin],
      Finset.mem_image_of_mem s.points (Finset.mem_univ i)⟩
  change finsetFacetNormal T (s.points i) = PaperLib.Affine.Simplex.facetNormal s i
  rw [finsetFacetNormal_def, dite_eq_left_of_eq_true (eq_true hcond)]
  let e : Fin (d + 1) ≃ T := Fintype.equivOfCardEq
    ((Fintype.card_fin (d + 1)).trans (hcond.2.1.symm.trans (Fintype.card_coe T).symm))
  let s_e : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    ⟨fun j ↦ (e j : EuclideanSpace ℝ (Fin d)), hcond.1.comp_embedding e.toEmbedding⟩
  have hs_eq : s_e.reindex (e.trans τ.symm) = s := by
    ext j; change ((e (e.symm (τ j)) : T) : EuclideanSpace ℝ (Fin d)).ofLp _ = (s.points j).ofLp _
    rw [e.apply_symm_apply]; rfl
  exact (PaperLib.Affine.Simplex.facetNormal_reindex s_e (e.trans τ.symm) i).symm.trans
    (congrArg (fun x : Affine.Simplex ℝ _ d ↦ PaperLib.Affine.Simplex.facetNormal x i) hs_eq)

section Properties
variable {T : Finset (EuclideanSpace ℝ (Fin d))}

/-- Any bijection `σ : Fin (d + 1) ≃ T` on an affinely independent `(d + 1)`-point set `T` yields
the same outward facet normal `finsetFacetNormal T (σ i)`. -/
theorem facetNormal_mk_equiv_eq (hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)))
    (σ : Fin (d + 1) ≃ T) (i : Fin (d + 1)) :
    PaperLib.Affine.Simplex.facetNormal
      (Affine.Simplex.mk (fun j ↦ (σ j : EuclideanSpace ℝ (Fin d)))
        (hind.comp_embedding σ.toEmbedding)) i = finsetFacetNormal T (σ i) := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    ⟨fun j ↦ (σ j : EuclideanSpace ℝ (Fin d)), hind.comp_embedding σ.toEmbedding⟩
  have himg : Finset.univ.image s.points = T := by
    ext x; simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (σ j).2, fun hx ↦ ⟨σ.symm ⟨x, hx⟩, by simp⟩⟩
  have hpt : (σ i : EuclideanSpace ℝ (Fin d)) = s.points i := rfl
  rw [hpt, ← finsetFacetNormal_image_points s i, himg]

/-- **Hausdorff `(d - 1)`-measure norm formula.** For an affinely independent `(d + 1)`-point set
`T` (`d ≥ 1`) and `p ∈ T`, `‖finsetFacetNormal T p‖` equals `μHE[d - 1].real` of `T.erase p`. -/
theorem norm_finsetFacetNormal (hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)))
    (hcard : T.card = d + 1) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ T) :
    ‖finsetFacetNormal T p‖ =
      μHE[d - 1].real (convexHull ℝ (T.erase p : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨s, rfl⟩ := exists_simplex_of_affineIndependent_of_card_eq hind hcard
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  rw [finsetFacetNormal_image_points, PaperLib.Affine.Simplex.norm_facetNormal,
    Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
    coe_erase_image_points_eq_range_faceOpposite, (s.faceOpposite i).convexHull_eq_closedInterior]

/-- For an affinely independent `(d + 1)`-point set `T` (`d ≥ 1`) and `p ∈ T`,
`0 < ‖finsetFacetNormal T p‖`. -/
theorem norm_finsetFacetNormal_pos (hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)))
    (hcard : T.card = d + 1) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ T) :
    0 < ‖finsetFacetNormal T p‖ := by
  obtain ⟨s, rfl⟩ := exists_simplex_of_affineIndependent_of_card_eq hind hcard
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  simpa only [finsetFacetNormal_image_points, PaperLib.Affine.Simplex.norm_facetNormal] using
    (s.faceOpposite i).volume_pos

/-- For an affinely independent `(d + 1)`-point set `T` (`d ≥ 1`) and `p ∈ T`,
`finsetFacetNormal T p ≠ 0`. -/
theorem finsetFacetNormal_ne_zero (hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)))
    (hcard : T.card = d + 1) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ T) :
    finsetFacetNormal T p ≠ 0 :=
  norm_pos_iff.mp (norm_finsetFacetNormal_pos hind hcard hp)

/-- **Edge inner-product formula.** For `p, q, r ∈ T`, pairing `finsetFacetNormal T p` with `r - q`
equals `(d * simplexVolume T) * (δ_{qp} - δ_{rp})`. -/
theorem inner_finsetFacetNormal_sub
    (hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d))) (hcard : T.card = d + 1)
    {p q r : EuclideanSpace ℝ (Fin d)} (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T) :
    ⟪finsetFacetNormal T p, r - q⟫ =
      (d : ℝ) * simplexVolume T * ((if q = p then 1 else 0) - (if r = p then 1 else 0)) := by
  obtain ⟨s, rfl⟩ := exists_simplex_of_affineIndependent_of_card_eq hind hcard
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
  rw [finsetFacetNormal_image_points, simplexVolume_image_points, ← vsub_eq_sub,
    PaperLib.Affine.Simplex.inner_facetNormal_vsub_points]
  simp only [s.independent.injective.eq_iff]

/-- Pairing `finsetFacetNormal T p` with `q - p` (`p, q ∈ T`, `q ≠ p`) equals
`d * simplexVolume T`. -/
theorem inner_finsetFacetNormal_edge_of_ne
    (hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d))) (hcard : T.card = d + 1)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ T) (hq : q ∈ T) (hqp : q ≠ p) :
    ⟪finsetFacetNormal T p, q - p⟫ = (d : ℝ) * simplexVolume T := by
  rw [inner_finsetFacetNormal_sub hind hcard hp hp hq]; simp [hqp]

/-- Pairing `finsetFacetNormal T p` with `q - p` (`p, q ∈ T`, `q ≠ p`) is strictly positive. -/
theorem inner_finsetFacetNormal_edge_pos
    (hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d))) (hcard : T.card = d + 1)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ T) (hq : q ∈ T) (hqp : q ≠ p) :
    0 < ⟪finsetFacetNormal T p, q - p⟫ := by
  rw [inner_finsetFacetNormal_edge_of_ne hind hcard hp hq hqp]
  exact mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (simplexVolume_pos hind hcard)

/-- `finsetFacetNormal T p` lies in `(affineSpan ℝ (T.erase p : Set _)).directionᗮ`. -/
theorem finsetFacetNormal_mem_direction_erase_orthogonal
    (hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d))) (hcard : T.card = d + 1)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ T) :
    finsetFacetNormal T p ∈
      (affineSpan ℝ (T.erase p : Set (EuclideanSpace ℝ (Fin d)))).directionᗮ := by
  obtain ⟨s, rfl⟩ := exists_simplex_of_affineIndependent_of_card_eq hind hcard
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  rw [finsetFacetNormal_image_points, coe_erase_image_points_eq_range_faceOpposite]
  exact PaperLib.Affine.Simplex.facetNormal_mem_faceOpposite_orthogonal s i

/-- `finsetFacetNormal T p` is orthogonal to `y - x` for all `x, y ∈ affineSpan ℝ (T.erase p)`. -/
theorem inner_finsetFacetNormal_sub_of_mem_affineSpan_erase
    (hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d))) (hcard : T.card = d + 1)
    {p x y : EuclideanSpace ℝ (Fin d)} (hp : p ∈ T)
    (hx : x ∈ affineSpan ℝ (T.erase p : Set (EuclideanSpace ℝ (Fin d))))
    (hy : y ∈ affineSpan ℝ (T.erase p : Set (EuclideanSpace ℝ (Fin d)))) :
    ⟪finsetFacetNormal T p, y - x⟫ = 0 := by
  have hmem : y - x ∈ (affineSpan ℝ (T.erase p : Set (EuclideanSpace ℝ (Fin d)))).direction := by
    rw [← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction hy hx
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp
    (finsetFacetNormal_mem_direction_erase_orthogonal hind hcard hp) (y - x) hmem

/-- `(affineSpan ℝ (T.erase p : Set _)).directionᗮ` is spanned by `finsetFacetNormal T p`. -/
theorem direction_erase_orthogonal_eq_span
    (hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d))) (hcard : T.card = d + 1)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ T) :
    (affineSpan ℝ (T.erase p : Set (EuclideanSpace ℝ (Fin d)))).directionᗮ =
      ℝ ∙ finsetFacetNormal T p := by
  have hle : ℝ ∙ finsetFacetNormal T p ≤
      (affineSpan ℝ (T.erase p : Set (EuclideanSpace ℝ (Fin d)))).directionᗮ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (finsetFacetNormal_mem_direction_erase_orthogonal hind hcard hp))
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_span_singleton (finsetFacetNormal_ne_zero hind hcard hp)]
  obtain ⟨s, rfl⟩ := exists_simplex_of_affineIndependent_of_card_eq hind hcard
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  rw [coe_erase_image_points_eq_range_faceOpposite, direction_affineSpan]
  have hadd := (vectorSpan ℝ (Set.range (s.faceOpposite i).points)).finrank_add_finrank_orthogonal
  have hW : Module.finrank ℝ (vectorSpan ℝ (Set.range (s.faceOpposite i).points)) = d - 1 :=
    (s.faceOpposite i).independent.finrank_vectorSpan (Fintype.card_fin (d - 1 + 1))
  rw [finrank_euclideanSpace_fin, hW] at hadd; have hd : 1 ≤ d := NeZero.one_le; omega

end Properties

/-- **Minkowski facet-normal closure for vertex finsets.** `∑ p ∈ T, finsetFacetNormal T p = 0`. -/
@[simp]
theorem sum_finsetFacetNormal (T : Finset (EuclideanSpace ℝ (Fin d))) :
    ∑ p ∈ T, finsetFacetNormal T p = 0 := by
  by_cases h : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) ∧ T.card = d + 1
  · obtain ⟨s, rfl⟩ := exists_simplex_of_affineIndependent_of_card_eq h.1 h.2
    rw [Finset.sum_image (fun _ _ _ _ heq ↦ s.independent.injective heq)]
    simp_rw [finsetFacetNormal_image_points]
    exact PaperLib.Affine.Simplex.sum_facetNormal s
  · refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [finsetFacetNormal_def]
    exact dite_eq_right_of_eq_false (eq_false fun hp ↦ h ⟨hp.1, hp.2.1⟩)

end FinsetFacetNormal

end PaperLib.EuclideanGeometry

/-! ### 2. Simplicial complex cofaces, opposite vertices, and boundary outward normals -/

namespace PaperLib.Geometry.SimplicialComplex

open _root_.Geometry (SimplicialComplex)
open _root_.Geometry.SimplicialComplex

section GeneralSimplicialComplex
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The set of `d`-simplices (faces of cardinality `d + 1`) of `K`. -/
def topSimplices (K : SimplicialComplex 𝕜 E) (d : ℕ) : Set (Finset E) :=
  {T ∈ K.faces | T.card = d + 1}

/-- Definitional unfolding of `PaperLib.Geometry.SimplicialComplex.topSimplices`. -/
theorem topSimplices_def (K : SimplicialComplex 𝕜 E) (d : ℕ) :
    topSimplices K d = {T ∈ K.faces | T.card = d + 1} := by rfl

/-- Membership in `topSimplices K d`: `T` is a face of `K` with `d + 1` vertices. -/
@[simp, grind =]
theorem mem_topSimplices_iff {K : SimplicialComplex 𝕜 E} {d : ℕ} {T : Finset E} :
    T ∈ topSimplices K d ↔ T ∈ K.faces ∧ T.card = d + 1 := by rfl

/-- The set of codimension-one faces (faces of cardinality `d`) of `K` relative to dimension `d`. -/
def codimOneFaces (K : SimplicialComplex 𝕜 E) (d : ℕ) : Set (Finset E) :=
  {F ∈ K.faces | F.card = d}

/-- Definitional unfolding of `PaperLib.Geometry.SimplicialComplex.codimOneFaces`. -/
theorem codimOneFaces_def (K : SimplicialComplex 𝕜 E) (d : ℕ) :
    codimOneFaces K d = {F ∈ K.faces | F.card = d} := by rfl

/-- Membership in `codimOneFaces K d`: `F` is a face of `K` with `d` vertices. -/
@[simp, grind =]
theorem mem_codimOneFaces_iff {K : SimplicialComplex 𝕜 E} {d : ℕ} {F : Finset E} :
    F ∈ codimOneFaces K d ↔ F ∈ K.faces ∧ F.card = d := by rfl

/-- The set of `d`-simplex cofaces `{T ∈ topSimplices K d | F ⊆ T}` of a face `F` in `K`. -/
def cofaces (K : SimplicialComplex 𝕜 E) (d : ℕ) (F : Finset E) : Set (Finset E) :=
  {T ∈ topSimplices K d | F ⊆ T}

/-- Definitional unfolding of `PaperLib.Geometry.SimplicialComplex.cofaces`. -/
theorem cofaces_def (K : SimplicialComplex 𝕜 E) (d : ℕ) (F : Finset E) :
    cofaces K d F = {T ∈ topSimplices K d | F ⊆ T} := by rfl

/-- Membership in `cofaces K d F`: `T` is a `d`-simplex of `K` containing `F`. -/
@[simp, grind =]
theorem mem_cofaces_iff {K : SimplicialComplex 𝕜 E} {d : ℕ} {F T : Finset E} :
    T ∈ cofaces K d F ↔ T ∈ topSimplices K d ∧ F ⊆ T := by rfl

/-- `cofaces K d F` coincides with `K.incidentFacets d F` on `K.toPreAbstractSimplicialComplex`. -/
theorem cofaces_eq_incidentFacets (K : SimplicialComplex 𝕜 E) (d : ℕ) (F : Finset E) :
    cofaces K d F = K.incidentFacets d F := by
  ext T
  rw [mem_cofaces_iff, mem_topSimplices_iff, PreAbstractSimplicialComplex.mem_incidentFacets_iff]
  change (T ∈ K.faces ∧ T.card = d + 1) ∧ F ⊆ T ↔ T ∈ K.faces ∧ F ⊆ T ∧ T.card = d + 1; tauto

/-- The set of boundary `(d - 1)`-facets of `K`: faces `F ∈ codimOneFaces K d` with
`(cofaces K d F).ncard = 1`. -/
def boundaryFacets (K : SimplicialComplex 𝕜 E) (d : ℕ) : Set (Finset E) :=
  {F ∈ codimOneFaces K d | (cofaces K d F).ncard = 1}

/-- Definitional unfolding of `PaperLib.Geometry.SimplicialComplex.boundaryFacets`. -/
theorem boundaryFacets_def (K : SimplicialComplex 𝕜 E) (d : ℕ) :
    boundaryFacets K d = {F ∈ codimOneFaces K d | (cofaces K d F).ncard = 1} := by rfl

/-- Membership in `boundaryFacets K d`: `F ∈ codimOneFaces K d` and `(cofaces K d F).ncard = 1`. -/
@[simp, grind =]
theorem mem_boundaryFacets_iff {K : SimplicialComplex 𝕜 E} {d : ℕ} {F : Finset E} :
    F ∈ boundaryFacets K d ↔ F ∈ codimOneFaces K d ∧ (cofaces K d F).ncard = 1 := by rfl

/-- `F ∈ boundaryFacets K d` iff `F ∈ codimOneFaces K d` and `cofaces K d F` is a singleton. -/
theorem mem_boundaryFacets_iff_exists_singleton {K : SimplicialComplex 𝕜 E} {d : ℕ} {F : Finset E} :
    F ∈ boundaryFacets K d ↔ F ∈ codimOneFaces K d ∧ ∃ T, cofaces K d F = {T} := by
  rw [mem_boundaryFacets_iff, Set.ncard_eq_one]

/-- `F ∈ boundaryFacets K d` iff `F` is a combinatorial boundary `d`-ridge (`K.IsBoundaryRidge`). -/
theorem mem_boundaryFacets_iff_isBoundaryRidge {K : SimplicialComplex 𝕜 E} {d : ℕ} {F : Finset E} :
    F ∈ boundaryFacets K d ↔ K.IsBoundaryRidge d F := by
  rw [mem_boundaryFacets_iff_exists_singleton, PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    PreAbstractSimplicialComplex.isRidge_iff, Set.encard_eq_one, ← cofaces_eq_incidentFacets]; rfl

end GeneralSimplicialComplex

section OppositeVertex
variable {d : ℕ}

/-- Unique vertex of `T \ F` when `(T \ F).card = 1` in `EuclideanSpace ℝ (Fin d)` (else `0`). -/
noncomputable def oppositeVertex (T F : Finset (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  if h : (T \ F).card = 1 then (Finset.card_eq_one.mp h).choose else 0

/-- Definitional unfolding of `PaperLib.Geometry.SimplicialComplex.oppositeVertex`. -/
theorem oppositeVertex_def (T F : Finset (EuclideanSpace ℝ (Fin d))) :
    oppositeVertex T F =
      if h : (T \ F).card = 1 then (Finset.card_eq_one.mp h).choose else 0 := by rfl

/-- When `F ⊆ T`, `T.card = d + 1`, and `F.card = d`, `T \ F = {oppositeVertex T F}`. -/
theorem sdiff_eq_singleton_oppositeVertex {T F : Finset (EuclideanSpace ℝ (Fin d))}
    (hFT : F ⊆ T) (hT : T.card = d + 1) (hF : F.card = d) : T \ F = {oppositeVertex T F} := by
  have hcard : (T \ F).card = 1 := by rw [Finset.card_sdiff_of_subset hFT, hT, hF]; omega
  rw [oppositeVertex_def, dite_eq_left_of_eq_true (eq_true hcard)]
  exact (Finset.card_eq_one.mp hcard).choose_spec

/-- When `F ⊆ T`, `T.card = d + 1`, and `F.card = d`, `oppositeVertex T F ∈ T \ F`. -/
theorem oppositeVertex_mem_sdiff {T F : Finset (EuclideanSpace ℝ (Fin d))}
    (hFT : F ⊆ T) (hT : T.card = d + 1) (hF : F.card = d) : oppositeVertex T F ∈ T \ F := by
  rw [sdiff_eq_singleton_oppositeVertex hFT hT hF]; exact Finset.mem_singleton_self _

/-- When `F ⊆ T`, `T.card = d + 1`, and `F.card = d`, `oppositeVertex T F ∈ T`. -/
theorem oppositeVertex_mem {T F : Finset (EuclideanSpace ℝ (Fin d))}
    (hFT : F ⊆ T) (hT : T.card = d + 1) (hF : F.card = d) : oppositeVertex T F ∈ T :=
  (Finset.mem_sdiff.mp (oppositeVertex_mem_sdiff hFT hT hF)).1

/-- When `F ⊆ T`, `T.card = d + 1`, and `F.card = d`, `oppositeVertex T F ∉ F`. -/
theorem oppositeVertex_notMem {T F : Finset (EuclideanSpace ℝ (Fin d))}
    (hFT : F ⊆ T) (hT : T.card = d + 1) (hF : F.card = d) : oppositeVertex T F ∉ F :=
  (Finset.mem_sdiff.mp (oppositeVertex_mem_sdiff hFT hT hF)).2

/-- When `F ⊆ T`, `T.card = d + 1`, and `F.card = d`, `insert (oppositeVertex T F) F = T`. -/
theorem insert_oppositeVertex_eq {T F : Finset (EuclideanSpace ℝ (Fin d))}
    (hFT : F ⊆ T) (hT : T.card = d + 1) (hF : F.card = d) : insert (oppositeVertex T F) F = T := by
  calc insert (oppositeVertex T F) F = {oppositeVertex T F} ∪ F := by ext; simp
    _ = T \ F ∪ F := by rw [← sdiff_eq_singleton_oppositeVertex hFT hT hF]
    _ = T := Finset.sdiff_union_of_subset hFT

/-- When `F ⊆ T`, `T.card = d + 1`, and `F.card = d`, `T.erase (oppositeVertex T F) = F`. -/
theorem erase_oppositeVertex_eq {T F : Finset (EuclideanSpace ℝ (Fin d))}
    (hFT : F ⊆ T) (hT : T.card = d + 1) (hF : F.card = d) : T.erase (oppositeVertex T F) = F :=
  (congrArg (fun S : Finset _ ↦ S.erase (oppositeVertex T F))
    (insert_oppositeVertex_eq hFT hT hF).symm).trans
      (Finset.erase_insert (oppositeVertex_notMem hFT hT hF))

private lemma vectorSpan_simplex_eq_top (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    vectorSpan ℝ (Set.range s.points) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq; rw [finrank_euclideanSpace_fin]
  exact s.independent.finrank_vectorSpan (Fintype.card_fin (d + 1))

private noncomputable def affineBasisOfSimplex
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
  ⟨s.points, s.independent, by
    ext y; simp only [AffineSubspace.mem_top, iff_true]
    have hy : y -ᵥ s.points 0 ∈ (affineSpan ℝ (Set.range s.points)).direction := by
      rw [direction_affineSpan, vectorSpan_simplex_eq_top]; exact Submodule.mem_top
    simpa using AffineSubspace.vadd_mem_of_mem_direction hy (subset_affineSpan ℝ _ ⟨0, rfl⟩)⟩

private lemma point_mem_erase_of_ne (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {T F : Finset (EuclideanSpace ℝ (Fin d))} (hs : Finset.univ.image s.points = T)
    {v : EuclideanSpace ℝ (Fin d)} (herase : T.erase v = F) {i j : Fin (d + 1)}
    (hi : s.points i = v) (hj : j ≠ i) : s.points j ∈ F := by
  rw [← herase, ← hs, ← hi]
  exact Finset.mem_erase.mpr ⟨fun heq ↦ hj (s.independent.injective heq),
    Finset.mem_image_of_mem s.points (Finset.mem_univ j)⟩

end OppositeVertex

/-! ### 3. Boundary outward normals, opposite half-spaces, and coface multiplicity -/

section BoundaryNormal
variable {d : ℕ} [NeZero d]

/-- The boundary outward normal vector of `K` at `F` (`d ≥ 1`): when `cofaces K d F = {T}`,
`PaperLib.EuclideanGeometry.finsetFacetNormal T (oppositeVertex T F)` (and `0` otherwise). -/
noncomputable def boundaryOutwardNormal (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)))
    (F : Finset (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  let _ := Classical.dec (∃ T, cofaces K d F = {T})
  if h : ∃ T, cofaces K d F = {T} then
    PaperLib.EuclideanGeometry.finsetFacetNormal h.choose (oppositeVertex h.choose F)
  else 0

/-- Definitional unfolding of `PaperLib.Geometry.SimplicialComplex.boundaryOutwardNormal`. -/
theorem boundaryOutwardNormal_def (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)))
    (F : Finset (EuclideanSpace ℝ (Fin d))) :
    boundaryOutwardNormal K F =
      let _ := Classical.dec (∃ T, cofaces K d F = {T})
      if h : ∃ T, cofaces K d F = {T} then
        PaperLib.EuclideanGeometry.finsetFacetNormal h.choose (oppositeVertex h.choose F)
      else 0 := by rfl

/-- When `cofaces K d F = {T}`, `boundaryOutwardNormal K F` equals
`PaperLib.EuclideanGeometry.finsetFacetNormal T (oppositeVertex T F)`. -/
theorem boundaryOutwardNormal_eq_of_cofaces_eq_singleton
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)))
    {F T : Finset (EuclideanSpace ℝ (Fin d))} (hT : cofaces K d F = {T}) :
    boundaryOutwardNormal K F =
      PaperLib.EuclideanGeometry.finsetFacetNormal T (oppositeVertex T F) := by
  have hex : ∃ T', cofaces K d F = {T'} := ⟨T, hT⟩
  rw [boundaryOutwardNormal_def, dite_eq_left_of_eq_true (eq_true hex),
    Set.singleton_injective (hex.choose_spec.symm.trans hT)]

end BoundaryNormal

section CofaceIntersections
variable {d : ℕ} {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
variable {F T₁ T₂ : Finset (EuclideanSpace ℝ (Fin d))}

/-- Distinct cofaces `T₁ ≠ T₂` of `F ∈ codimOneFaces K d` have distinct opposite vertices. -/
theorem oppositeVertex_ne_of_cofaces (hF : F ∈ codimOneFaces K d) (hT₁ : T₁ ∈ cofaces K d F)
    (hT₂ : T₂ ∈ cofaces K d F) (hne : T₁ ≠ T₂) : oppositeVertex T₁ F ≠ oppositeVertex T₂ F :=
  fun heq ↦ hne (by rw [← insert_oppositeVertex_eq hT₁.2 hT₁.1.2 hF.2,
    ← insert_oppositeVertex_eq hT₂.2 hT₂.1.2 hF.2, heq])

/-- Two distinct `d`-simplex cofaces `T₁ ≠ T₂` of `F ∈ codimOneFaces K d` intersect in `F`. -/
theorem inter_eq_of_cofaces (hF : F ∈ codimOneFaces K d) (hT₁ : T₁ ∈ cofaces K d F)
    (hT₂ : T₂ ∈ cofaces K d F) (hne : T₁ ≠ T₂) : T₁ ∩ T₂ = F := by
  have hvne := oppositeVertex_ne_of_cofaces hF hT₁ hT₂ hne
  conv_lhs => rw [← insert_oppositeVertex_eq hT₁.2 hT₁.1.2 hF.2,
    ← insert_oppositeVertex_eq hT₂.2 hT₂.1.2 hF.2]
  ext x; simp only [Finset.mem_inter, Finset.mem_insert]
  exact ⟨fun ⟨hx₁, hx₂⟩ ↦ hx₁.elim (fun h ↦ hx₂.resolve_left (h ▸ hvne)) id,
    fun hx ↦ ⟨Or.inr hx, Or.inr hx⟩⟩

/-- Convex hulls of distinct cofaces `T₁ ≠ T₂` of `F ∈ codimOneFaces K d` meet in
`convexHull ℝ (F : Set _)`. -/
theorem convexHull_inter_convexHull_of_cofaces (hF : F ∈ codimOneFaces K d)
    (hT₁ : T₁ ∈ cofaces K d F) (hT₂ : T₂ ∈ cofaces K d F) (hne : T₁ ≠ T₂) :
    convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
        convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin d))) =
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [K.convexHull_inter_convexHull hT₁.1.1 hT₂.1.1, ← Finset.coe_inter,
    inter_eq_of_cofaces hF hT₁ hT₂ hne]

end CofaceIntersections

section PerturbationHelper
variable {d : ℕ} [NeZero d]

private lemma exists_perturbation_mem_convexHull_of_pos_coord
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i₁ : Fin (d + 1))
    {v₂ : EuclideanSpace ℝ (Fin d)} (hw_pos : 0 < (affineBasisOfSimplex s).coord i₁ v₂) :
    let c := (d : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i₁, s.points j
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧
      (1 - t) • c + t • v₂ ∈ convexHull ℝ (Set.range s.points) := by
  let b := affineBasisOfSimplex s; let w : Fin (d + 1) → ℝ := fun j ↦ b.coord j v₂
  have hw_sum : ∑ j : Fin (d + 1), w j = 1 := b.sum_coord_apply_eq_one v₂
  have hw_comb : ∑ j : Fin (d + 1), w j • s.points j = v₂ := b.linear_combination_coord_eq_self v₂
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let c : EuclideanSpace ℝ (Fin d) := (d : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i₁, s.points j
  let M : ℝ := ∑ j : Fin (d + 1), |w j|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ abs_nonneg (w j)
  have hdenom_pos : 0 < 2 + 2 * (d : ℝ) * M := by positivity
  let t : ℝ := (2 + 2 * (d : ℝ) * M)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hdenom_pos
  have ht_le_half : t ≤ 1 / 2 := by
    dsimp only [t]; rw [one_div, inv_le_inv₀ hdenom_pos two_pos]; nlinarith [hd_pos, hM_nonneg]
  let μ : Fin (d + 1) → ℝ := fun j ↦
    if j = i₁ then t * w i₁ else (1 - t) * (d : ℝ)⁻¹ + t * w j
  have hμ_nonneg (j : Fin (d + 1)) : 0 ≤ μ j := by
    dsimp only [μ]; split_ifs with hji
    · exact mul_nonneg ht_pos.le hw_pos.le
    · have hwj_le : |w j| ≤ M :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (w k)) (Finset.mem_univ j)
      have htwj : -(t * M) ≤ t * w j := by nlinarith [ht_pos, neg_abs_le (w j)]
      have hhalf_le : (1 / 2 : ℝ) * (d : ℝ)⁻¹ ≤ (1 - t) * (d : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hd_pos.le)
      have htm_le : t * M ≤ (1 / 2 : ℝ) * (d : ℝ)⁻¹ := by
        dsimp only [t]; rw [inv_mul_eq_div, div_le_iff₀ hdenom_pos]
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hrhs : (1 / 2 : ℝ) * (d : ℝ)⁻¹ * (2 + 2 * (d : ℝ) * M) = (d : ℝ)⁻¹ + M := by
          field_simp
        linarith [inv_pos.mpr hd_pos]
      linarith
  have hμ_sum : ∑ j : Fin (d + 1), μ j = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    have hrest : ∑ j ∈ Finset.univ.erase i₁, μ j =
        (1 - t) + t * ∑ j ∈ Finset.univ.erase i₁, w j := by
      have heq : ∑ j ∈ Finset.univ.erase i₁, μ j =
          ∑ j ∈ Finset.univ.erase i₁, ((1 - t) * (d : ℝ)⁻¹ + t * w j) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [μ, Finset.ne_of_mem_erase hj]
      rw [heq, Finset.sum_add_distrib]; congr 1
      · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp
      · exact (Finset.mul_sum (Finset.univ.erase i₁) w t).symm
    have hw_split : w i₁ + ∑ j ∈ Finset.univ.erase i₁, w j = 1 := by
      rwa [Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    have hμ_i₁ : μ i₁ = t * w i₁ := by simp [μ]
    rw [hμ_i₁, hrest]; nlinarith [hw_split]
  have hμ_comb : ∑ j : Fin (d + 1), μ j • s.points j = (1 - t) • c + t • v₂ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    have hμ_i₁ : μ i₁ = t * w i₁ := by simp [μ]
    have hrest : ∑ j ∈ Finset.univ.erase i₁, μ j • s.points j =
        (1 - t) • c + t • ∑ j ∈ Finset.univ.erase i₁, w j • s.points j := by
      have heq : ∑ j ∈ Finset.univ.erase i₁, μ j • s.points j =
          ∑ j ∈ Finset.univ.erase i₁,
            (((1 - t) * (d : ℝ)⁻¹) • s.points j + (t * w j) • s.points j) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [μ, Finset.ne_of_mem_erase hj, add_smul]
      rw [heq, Finset.sum_add_distrib]; congr 1
      · simp_rw [← smul_smul, ← Finset.smul_sum]; rfl
      · simp_rw [← smul_smul, ← Finset.smul_sum]
    have hw_split :
        (t * w i₁) • s.points i₁ + t • ∑ j ∈ Finset.univ.erase i₁, w j • s.points j = t • v₂ := by
      rw [← smul_smul, ← smul_add,
        Finset.add_sum_erase Finset.univ (fun j ↦ w j • s.points j) (Finset.mem_univ i₁), hw_comb]
    rw [hμ_i₁, hrest, add_left_comm, hw_split, add_comm]
  exact ⟨t, ht_pos, ht_le_half, hμ_comb ▸ (convex_convexHull ℝ (Set.range s.points)).sum_mem
    (fun j _ ↦ hμ_nonneg j) hμ_sum fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩⟩

end PerturbationHelper

section SeparationAndCancellation
variable {d : ℕ} [NeZero d] {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
variable {F T T₁ T₂ : Finset (EuclideanSpace ℝ (Fin d))}

/-- For `T₁ ∈ cofaces K d F`, `F ∈ codimOneFaces K d` (`d ≥ 1`), and `x₀ ∈ affineSpan ℝ F`,
`⟪finsetFacetNormal T₁ (oppositeVertex T₁ F), oppositeVertex T₁ F - x₀⟫ = -d * simplexVolume T₁`. -/
theorem inner_finsetFacetNormal_oppositeVertex_sub (hF : F ∈ codimOneFaces K d)
    (hT₁ : T₁ ∈ cofaces K d F) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) :
    ⟪PaperLib.EuclideanGeometry.finsetFacetNormal T₁ (oppositeVertex T₁ F),
      oppositeVertex T₁ F - x₀⟫ = -(d : ℝ) * PaperLib.EuclideanGeometry.simplexVolume T₁ := by
  let v₁ := oppositeVertex T₁ F; have hind₁ := K.indep hT₁.1.1
  have hv₁T : v₁ ∈ T₁ := oppositeVertex_mem hT₁.2 hT₁.1.2 hF.2
  have hv₁F : v₁ ∉ F := oppositeVertex_notMem hT₁.2 hT₁.1.2 hF.2
  have herase₁ : T₁.erase v₁ = F := erase_oppositeVertex_eq hT₁.2 hT₁.1.2 hF.2
  obtain ⟨q₀, hq₀⟩ : F.Nonempty := K.nonempty_of_mem_faces hF.1
  have hdecomp : v₁ - x₀ = -(q₀ - v₁) + (q₀ - x₀) := by abel
  have htan : ⟪PaperLib.EuclideanGeometry.finsetFacetNormal T₁ v₁, q₀ - x₀⟫ = 0 :=
    PaperLib.EuclideanGeometry.inner_finsetFacetNormal_sub_of_mem_affineSpan_erase
      hind₁ hT₁.1.2 hv₁T (herase₁.symm ▸ hx₀) (herase₁.symm ▸ subset_affineSpan ℝ _ hq₀)
  rw [hdecomp, inner_add_right, inner_neg_right,
    PaperLib.EuclideanGeometry.inner_finsetFacetNormal_edge_of_ne hind₁ hT₁.1.2 hv₁T (hT₁.2 hq₀)
      (fun h ↦ hv₁F (h ▸ hq₀)), htan, add_zero, neg_mul]

/-- For `T₁ ∈ cofaces K d F`, `F ∈ codimOneFaces K d` (`d ≥ 1`), and `x₀ ∈ affineSpan ℝ F`,
`⟪finsetFacetNormal T₁ (oppositeVertex T₁ F), oppositeVertex T₁ F - x₀⟫ < 0`. -/
theorem inner_finsetFacetNormal_oppositeVertex_sub_lt_zero (hF : F ∈ codimOneFaces K d)
    (hT₁ : T₁ ∈ cofaces K d F) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) :
    ⟪PaperLib.EuclideanGeometry.finsetFacetNormal T₁ (oppositeVertex T₁ F),
      oppositeVertex T₁ F - x₀⟫ < 0 := by
  rw [inner_finsetFacetNormal_oppositeVertex_sub hF hT₁ hx₀, neg_mul, neg_lt_zero]
  exact mul_pos (Nat.cast_pos.mpr (NeZero.pos d))
    (PaperLib.EuclideanGeometry.simplexVolume_pos (K.indep hT₁.1.1) hT₁.1.2)

/-- Hyperplane equation for `affineSpan ℝ (F : Set _)`: for `x₀ ∈ affineSpan ℝ (F : Set _)`,
`x ∈ affineSpan ℝ (F : Set _) ↔ ⟪finsetFacetNormal T₁ (oppositeVertex T₁ F), x - x₀⟫ = 0`. -/
theorem mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero (hF : F ∈ codimOneFaces K d)
    (hT₁ : T₁ ∈ cofaces K d F) {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) :
    x ∈ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d))) ↔
      ⟪PaperLib.EuclideanGeometry.finsetFacetNormal T₁ (oppositeVertex T₁ F), x - x₀⟫ = 0 := by
  let v₁ := oppositeVertex T₁ F; have hind₁ := K.indep hT₁.1.1
  have hv₁T : v₁ ∈ T₁ := oppositeVertex_mem hT₁.2 hT₁.1.2 hF.2
  have herase₁ : T₁.erase v₁ = F := erase_oppositeVertex_eq hT₁.2 hT₁.1.2 hF.2
  refine ⟨fun hx ↦ PaperLib.EuclideanGeometry.inner_finsetFacetNormal_sub_of_mem_affineSpan_erase
    hind₁ hT₁.1.2 hv₁T (herase₁.symm ▸ hx₀) (herase₁.symm ▸ hx), fun horth ↦ ?_⟩
  let W := (affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d)))).direction
  have hWorth : Wᗮ = ℝ ∙ PaperLib.EuclideanGeometry.finsetFacetNormal T₁ v₁ := by
    dsimp only [W]; rw [← herase₁]
    exact PaperLib.EuclideanGeometry.direction_erase_orthogonal_eq_span hind₁ hT₁.1.2 hv₁T
  have hmem_W : x -ᵥ x₀ ∈ W := by
    rw [vsub_eq_sub, ← W.orthogonal_orthogonal, hWorth, Submodule.mem_orthogonal]
    intro u hu; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [real_inner_smul_left, horth, mul_zero]
  simpa using AffineSubspace.vadd_mem_of_mem_direction hmem_W hx₀

private lemma oppositeVertex_notMem_affineSpan (hF : F ∈ codimOneFaces K d)
    (hT : T ∈ cofaces K d F) :
    oppositeVertex T F ∉ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨s, rfl⟩ :=
    PaperLib.EuclideanGeometry.exists_simplex_of_affineIndependent_of_card_eq
      (K.indep hT.1.1) hT.1.2
  obtain ⟨i, -, hpi⟩ := Finset.mem_image.mp (oppositeVertex_mem hT.2 hT.1.2 hF.2)
  have hF_eq : (F : Set (EuclideanSpace ℝ (Fin d))) = Set.range (s.faceOpposite i).points := by
    rw [← erase_oppositeVertex_eq hT.2 hT.1.2 hF.2, ← hpi,
      PaperLib.EuclideanGeometry.coe_erase_image_points_eq_range_faceOpposite]
  rw [← hpi, hF_eq]; exact s.points_notMem_affineSpan_faceOpposite i

/-- **Strict opposite half-space separation.** For `T₁ ≠ T₂` in `cofaces K d F` (`d ≥ 1`) and
`x₀ ∈ affineSpan ℝ F`, `0 < ⟪finsetFacetNormal T₁ (oppositeVertex T₁ F), oppositeVertex T₂ F - x₀⟫`.
-/
theorem inner_finsetFacetNormal_oppositeVertex_other_pos (hF : F ∈ codimOneFaces K d)
    (hT₁ : T₁ ∈ cofaces K d F) (hT₂ : T₂ ∈ cofaces K d F) (hne : T₁ ≠ T₂)
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) :
    0 < ⟪PaperLib.EuclideanGeometry.finsetFacetNormal T₁ (oppositeVertex T₁ F),
      oppositeVertex T₂ F - x₀⟫ := by
  let v₁ := oppositeVertex T₁ F; let v₂ := oppositeVertex T₂ F
  let n₁ := PaperLib.EuclideanGeometry.finsetFacetNormal T₁ v₁; have hind₁ := K.indep hT₁.1.1
  have hv₁T : v₁ ∈ T₁ := oppositeVertex_mem hT₁.2 hT₁.1.2 hF.2
  have hv₂T : v₂ ∈ T₂ := oppositeVertex_mem hT₂.2 hT₂.1.2 hF.2
  have herase₁ : T₁.erase v₁ = F := erase_oppositeVertex_eq hT₁.2 hT₁.1.2 hF.2
  have hv₂_not_aff : v₂ ∉ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d))) :=
    oppositeVertex_notMem_affineSpan hF hT₂
  by_contra hnot_pos
  have hneg : ⟪n₁, v₂ - x₀⟫ < 0 := lt_of_le_of_ne (not_lt.mp hnot_pos) fun h0 ↦
    hv₂_not_aff ((mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hF hT₁ hx₀).mpr h0)
  obtain ⟨s₁, hs₁⟩ :=
    PaperLib.EuclideanGeometry.exists_simplex_of_affineIndependent_of_card_eq hind₁ hT₁.1.2
  obtain ⟨i₁, -, hi₁⟩ := Finset.mem_image.mp (hs₁.symm ▸ hv₁T)
  let b₁ := affineBasisOfSimplex s₁; let w : Fin (d + 1) → ℝ := fun j ↦ b₁.coord j v₂
  have hv₂_sub : v₂ - x₀ = ∑ j : Fin (d + 1), w j • (s₁.points j - x₀) := by
    have hw_sum : ∑ j : Fin (d + 1), w j = 1 := b₁.sum_coord_apply_eq_one v₂
    have hw_comb : ∑ j : Fin (d + 1), w j • s₁.points j = v₂ :=
      b₁.linear_combination_coord_eq_self v₂
    simp_rw [smul_sub, Finset.sum_sub_distrib, hw_comb, ← Finset.sum_smul, hw_sum, one_smul]
  have hinner_eq :
      ⟪n₁, v₂ - x₀⟫ = w i₁ * (-(d : ℝ) * PaperLib.EuclideanGeometry.simplexVolume T₁) := by
    rw [hv₂_sub, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    have hrest : ∑ j ∈ Finset.univ.erase i₁, ⟪n₁, w j • (s₁.points j - x₀)⟫ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [real_inner_smul_right, (mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hF hT₁
          hx₀).mp (subset_affineSpan ℝ _ (point_mem_erase_of_ne s₁ hs₁ herase₁ hi₁
            (Finset.ne_of_mem_erase hj))), mul_zero]
    rw [hrest, add_zero, real_inner_smul_right, hi₁,
      inner_finsetFacetNormal_oppositeVertex_sub hF hT₁ hx₀]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hw_i₁_pos : 0 < w i₁ := by
    have := mul_pos hd_pos (PaperLib.EuclideanGeometry.simplexVolume_pos hind₁ hT₁.1.2)
    nlinarith [hneg, hinner_eq]
  obtain ⟨t, ht_pos, ht_le_half, hz_range⟩ :=
    exists_perturbation_mem_convexHull_of_pos_coord s₁ i₁ hw_i₁_pos
  let c : EuclideanSpace ℝ (Fin d) := (d : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i₁, s₁.points j
  have hc_mem_F : c ∈ convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
    dsimp only [c]; rw [Finset.smul_sum]
    refine (convex_convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))).sum_mem
      (fun _ _ ↦ inv_nonneg.mpr hd_pos.le) ?_ (fun j hj ↦ subset_convexHull ℝ _
        (point_mem_erase_of_ne s₁ hs₁ herase₁ hi₁ (Finset.ne_of_mem_erase hj)))
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne']
  have hc_aff : c ∈ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d))) :=
    convexHull_subset_affineSpan _ hc_mem_F
  let z : EuclideanSpace ℝ (Fin d) := (1 - t) • c + t • v₂
  have hz_mem_T₁ : z ∈ convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin d))) := by
    rwa [← hs₁, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hz_mem_T₂ : z ∈ convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin d))) :=
    convex_convexHull ℝ _ (convexHull_mono (Finset.coe_subset.mpr hT₂.2) hc_mem_F)
      (subset_convexHull ℝ _ hv₂T) (by linarith) ht_pos.le (by ring)
  have hz_aff : z ∈ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d))) :=
    convexHull_subset_affineSpan _
      ((convexHull_inter_convexHull_of_cofaces hF hT₁ hT₂ hne) ▸ ⟨hz_mem_T₁, hz_mem_T₂⟩)
  have hz_sub : z - c = t • (v₂ - c) := by dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
  have hzc_eq := (mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hF hT₁ hc_aff).mp hz_aff
  rw [hz_sub, real_inner_smul_right] at hzc_eq
  exact mul_ne_zero ht_pos.ne' (fun h0 ↦
    hv₂_not_aff ((mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hF hT₁ hc_aff).mpr h0)) hzc_eq

private lemma exists_pos_inner_mem_convexHull_sdiff (hF : F ∈ codimOneFaces K d)
    (hT₁ : T₁ ∈ cofaces K d F) (hT : T ∈ cofaces K d F) {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d))))
    (hx : x ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d))) \
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ α > 0, ⟪PaperLib.EuclideanGeometry.finsetFacetNormal T₁ (oppositeVertex T₁ F), x - x₀⟫ =
      α * ⟪PaperLib.EuclideanGeometry.finsetFacetNormal T₁ (oppositeVertex T₁ F),
        oppositeVertex T F - x₀⟫ := by
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hx.1
  let v := oppositeVertex T F; have hvF : v ∉ F := oppositeVertex_notMem hT.2 hT.1.2 hF.2
  have hT_eq : insert v F = T := insert_oppositeVertex_eq hT.2 hT.1.2 hF.2
  have hw_v_pos : 0 < w v := by
    refine lt_of_le_of_ne (hw0 v (oppositeVertex_mem hT.2 hT.1.2 hF.2)) fun h0 ↦ hx.2 ?_
    have hsplit : w v + ∑ q ∈ F, w q = 1 := by rw [← Finset.sum_insert hvF, hT_eq, hw1]
    have hx_eq : ∑ q ∈ T, w q • q = ∑ q ∈ F, w q • q := by
      rw [← hT_eq, Finset.sum_insert hvF, ← h0, zero_smul, zero_add]
    rw [hx_eq, Finset.mem_convexHull']
    exact ⟨w, fun q hq ↦ hw0 q (hT.2 hq), by linarith, rfl⟩
  refine ⟨w v, hw_v_pos, ?_⟩
  have hsub : (∑ q ∈ T, w q • q) - x₀ = w v • (v - x₀) + ∑ q ∈ F, w q • (q - x₀) := by
    have h1 : (∑ q ∈ T, w q • q) - x₀ = ∑ q ∈ T, w q • (q - x₀) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
    rw [h1, ← hT_eq, Finset.sum_insert hvF]
  have hrest : ⟪PaperLib.EuclideanGeometry.finsetFacetNormal T₁ (oppositeVertex T₁ F),
      ∑ q ∈ F, w q • (q - x₀)⟫ = 0 := by
    rw [inner_sum]; refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [real_inner_smul_right, (mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hF hT₁ hx₀).mp
      (subset_affineSpan ℝ _ hq), mul_zero]
  rw [hsub, inner_add_right, real_inner_smul_right, hrest, add_zero]

/-- Every `x ∈ convexHull ℝ T₁ \ convexHull ℝ F` satisfies
`⟪finsetFacetNormal T₁ (oppositeVertex T₁ F), x - x₀⟫ < 0` for `x₀ ∈ affineSpan ℝ F`. -/
theorem inner_finsetFacetNormal_lt_zero_of_mem_convexHull_sdiff (hF : F ∈ codimOneFaces K d)
    (hT₁ : T₁ ∈ cofaces K d F) {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d))))
    (hx : x ∈ convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin d))) \
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) :
    ⟪PaperLib.EuclideanGeometry.finsetFacetNormal T₁ (oppositeVertex T₁ F), x - x₀⟫ < 0 := by
  obtain ⟨α, hα, heq⟩ := exists_pos_inner_mem_convexHull_sdiff hF hT₁ hT₁ hx₀ hx
  exact heq ▸ mul_neg_of_pos_of_neg hα
    (inner_finsetFacetNormal_oppositeVertex_sub_lt_zero hF hT₁ hx₀)

/-- Every `x ∈ convexHull ℝ T₂ \ convexHull ℝ F` (`T₁ ≠ T₂` in `cofaces K d F`) satisfies
`0 < ⟪finsetFacetNormal T₁ (oppositeVertex T₁ F), x - x₀⟫` for `x₀ ∈ affineSpan ℝ F`. -/
theorem inner_finsetFacetNormal_pos_of_mem_convexHull_other_sdiff (hF : F ∈ codimOneFaces K d)
    (hT₁ : T₁ ∈ cofaces K d F) (hT₂ : T₂ ∈ cofaces K d F) (hne : T₁ ≠ T₂)
    {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d))))
    (hx : x ∈ convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin d))) \
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) :
    0 < ⟪PaperLib.EuclideanGeometry.finsetFacetNormal T₁ (oppositeVertex T₁ F), x - x₀⟫ := by
  obtain ⟨α, hα, heq⟩ := exists_pos_inner_mem_convexHull_sdiff hF hT₁ hT₂ hx₀ hx
  exact heq ▸ mul_pos hα (inner_finsetFacetNormal_oppositeVertex_other_pos hF hT₁ hT₂ hne hx₀)

/-- **Outward facet-normal cancellation.** For distinct cofaces `T₁ ≠ T₂` of `F ∈ codimOneFaces K d`
(`d ≥ 1`), their outward facet normals across `F` sum to zero. -/
theorem finsetFacetNormal_add_eq_zero_of_cofaces (hF : F ∈ codimOneFaces K d)
    (hT₁ : T₁ ∈ cofaces K d F) (hT₂ : T₂ ∈ cofaces K d F) (hne : T₁ ≠ T₂) :
    PaperLib.EuclideanGeometry.finsetFacetNormal T₁ (oppositeVertex T₁ F) +
      PaperLib.EuclideanGeometry.finsetFacetNormal T₂ (oppositeVertex T₂ F) = 0 := by
  let v₁ := oppositeVertex T₁ F; let v₂ := oppositeVertex T₂ F
  let u := -PaperLib.EuclideanGeometry.finsetFacetNormal T₁ v₁
  have hind₁ := K.indep hT₁.1.1; have hind₂ := K.indep hT₂.1.1
  have hv₁T : v₁ ∈ T₁ := oppositeVertex_mem hT₁.2 hT₁.1.2 hF.2
  have hv₂T : v₂ ∈ T₂ := oppositeVertex_mem hT₂.2 hT₂.1.2 hF.2
  have herase₁ : T₁.erase v₁ = F := erase_oppositeVertex_eq hT₁.2 hT₁.1.2 hF.2
  have herase₂ : T₂.erase v₂ = F := erase_oppositeVertex_eq hT₂.2 hT₂.1.2 hF.2
  obtain ⟨s₂, hs₂⟩ :=
    PaperLib.EuclideanGeometry.exists_simplex_of_affineIndependent_of_card_eq hind₂ hT₂.1.2
  obtain ⟨i₂, -, hi₂⟩ := Finset.mem_image.mp (hs₂.symm ▸ hv₂T)
  have hnt : Nontrivial (Fin (d + 1)) :=
    Fin.nontrivial_iff_two_le.mpr (by have := NeZero.one_le (n := d); omega)
  obtain ⟨k₀, hk₀⟩ := exists_ne i₂
  have hu_eq : u = PaperLib.Affine.Simplex.facetNormal s₂ i₂ := by
    refine PaperLib.Affine.Simplex.facetNormal_eq_of_ortho_of_norm_of_inner_pos s₂ i₂
      (by rw [vectorSpan_simplex_eq_top]; exact Submodule.mem_top) ?_ ?_ hk₀ ?_
    · intro j k hj hk
      rw [vsub_eq_sub, inner_neg_left,
        PaperLib.EuclideanGeometry.inner_finsetFacetNormal_sub_of_mem_affineSpan_erase
          hind₁ hT₁.1.2 hv₁T
          (herase₁.symm ▸ subset_affineSpan ℝ _ (point_mem_erase_of_ne s₂ hs₂ herase₂ hi₂ hj))
          (herase₁.symm ▸ subset_affineSpan ℝ _ (point_mem_erase_of_ne s₂ hs₂ herase₂ hi₂ hk)),
        neg_zero]
    · rw [norm_neg, PaperLib.EuclideanGeometry.norm_finsetFacetNormal hind₁ hT₁.1.2 hv₁T, herase₁,
        ← herase₂, ← PaperLib.EuclideanGeometry.norm_finsetFacetNormal hind₂ hT₂.1.2 hv₂T,
        ← hs₂, ← hi₂, PaperLib.EuclideanGeometry.finsetFacetNormal_image_points,
        PaperLib.Affine.Simplex.norm_facetNormal]
    · have hsub_eq : s₂.points k₀ -ᵥ s₂.points i₂ = -(v₂ - s₂.points k₀) := by
        rw [vsub_eq_sub, hi₂]; abel
      rw [hsub_eq, inner_neg_left, inner_neg_right, neg_neg]
      exact inner_finsetFacetNormal_oppositeVertex_other_pos hF hT₁ hT₂ hne
        (subset_affineSpan ℝ _ (point_mem_erase_of_ne s₂ hs₂ herase₂ hi₂ hk₀))
  have hn₂_eq :
      PaperLib.EuclideanGeometry.finsetFacetNormal T₂ v₂ =
        PaperLib.Affine.Simplex.facetNormal s₂ i₂ := by
    rw [← hs₂, ← hi₂, PaperLib.EuclideanGeometry.finsetFacetNormal_image_points]
  rw [hn₂_eq, ← hu_eq, add_neg_cancel]

end SeparationAndCancellation

section Multiplicity
variable {d : ℕ} {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
variable {F : Finset (EuclideanSpace ℝ (Fin d))}

private lemma exists_pair_cofaces_subset (hF : F ∈ codimOneFaces K d) :
    ∃ T₁ T₂ : Finset (EuclideanSpace ℝ (Fin d)), cofaces K d F ⊆ {T₁, T₂} := by
  have hd : NeZero d :=
    ⟨by have := Finset.card_pos.mpr (K.nonempty_of_mem_faces hF.1); have := hF.2; omega⟩
  by_cases hsub : (cofaces K d F).Subsingleton
  · rcases (cofaces K d F).eq_empty_or_nonempty with hemp | ⟨T₁, hT₁⟩
    · exact ⟨∅, ∅, by simp [hemp]⟩
    · exact ⟨T₁, T₁, fun T hT ↦ Set.mem_insert_iff.mpr (Or.inl (hsub hT hT₁))⟩
  · obtain ⟨T₁, hT₁, T₂, hT₂, hne12⟩ := Set.not_subsingleton_iff.mp hsub
    refine ⟨T₁, T₂, fun T₃ hT₃ ↦ ?_⟩
    by_contra hnot; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    let n₁ := PaperLib.EuclideanGeometry.finsetFacetNormal T₁ (oppositeVertex T₁ F)
    let n₂ := PaperLib.EuclideanGeometry.finsetFacetNormal T₂ (oppositeVertex T₂ F)
    let n₃ := PaperLib.EuclideanGeometry.finsetFacetNormal T₃ (oppositeVertex T₃ F)
    have h12 : n₁ + n₂ = 0 := finsetFacetNormal_add_eq_zero_of_cofaces hF hT₁ hT₂ hne12
    have h13 : n₁ + n₃ = 0 := finsetFacetNormal_add_eq_zero_of_cofaces hF hT₁ hT₃ (Ne.symm hnot.1)
    have h23 : n₂ + n₃ = 0 := finsetFacetNormal_add_eq_zero_of_cofaces hF hT₂ hT₃ (Ne.symm hnot.2)
    have htwo : (2 : ℝ) • n₁ = 0 := by
      calc (2 : ℝ) • n₁ = (n₁ + n₂) + (n₁ + n₃) - (n₂ + n₃) := by rw [two_smul]; abel
        _ = 0 := by rw [h12, h13, h23, add_zero, sub_zero]
    exact PaperLib.EuclideanGeometry.finsetFacetNormal_ne_zero (K.indep hT₁.1.1) hT₁.1.2
      (oppositeVertex_mem hT₁.2 hT₁.1.2 hF.2) ((smul_eq_zero.mp htwo).resolve_left two_ne_zero)

/-- For every `F ∈ codimOneFaces K d` in `EuclideanSpace ℝ (Fin d)` (even if `K` is infinite),
`cofaces K d F` is finite. -/
theorem finite_cofaces (hF : F ∈ codimOneFaces K d) : (cofaces K d F).Finite := by
  obtain ⟨T₁, T₂, hsub⟩ := exists_pair_cofaces_subset hF
  exact ((Set.finite_singleton T₂).insert T₁).subset hsub

/-- **Coface multiplicity bound.** At most two `d`-simplices of `K` contain `F ∈ codimOneFaces K d`.
-/
theorem ncard_cofaces_le_two (hF : F ∈ codimOneFaces K d) : (cofaces K d F).ncard ≤ 2 := by
  obtain ⟨T₁, T₂, hsub⟩ := exists_pair_cofaces_subset hF
  exact (Set.ncard_le_ncard hsub ((Set.finite_singleton T₂).insert T₁)).trans
    ((Set.ncard_insert_le T₁ {T₂}).trans (by simp))

/-- Extended-cardinal version of `ncard_cofaces_le_two`: `(cofaces K d F).encard ≤ 2`. -/
theorem encard_cofaces_le_two (hF : F ∈ codimOneFaces K d) : (cofaces K d F).encard ≤ 2 := by
  rw [← (finite_cofaces hF).cast_ncard_eq]; exact_mod_cast ncard_cofaces_le_two hF

/-- Every pure `d`-dimensional geometric simplicial complex `K` in `EuclideanSpace ℝ (Fin d)` is a
combinatorial weak `d`-pseudomanifold (`K.IsWeakPseudomanifold d`). -/
theorem isWeakPseudomanifold_of_isPure (hpure : K.IsPure d) : K.IsWeakPseudomanifold d := by
  rw [PreAbstractSimplicialComplex.isWeakPseudomanifold_iff]; refine ⟨hpure, fun F hF ↦ ?_⟩
  rw [← cofaces_eq_incidentFacets]; rw [PreAbstractSimplicialComplex.isRidge_iff] at hF
  exact encard_cofaces_le_two hF
end Multiplicity
end PaperLib.Geometry.SimplicialComplex
