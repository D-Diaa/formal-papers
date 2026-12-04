module

public import PaperLib.Geometry.Convex.Polytope.AffineIsometryEmbed
public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral
public import PaperLib.Geometry.Metric.ReshetnyakGluing.DoubleChordCurves
public import PaperLib.Geometry.Euclidean.UnitCirclePolygon
public import PaperLib.Geometry.EuclideanConeSurface.CosphericalSubgonQuasigeodesic

import PaperLib.Geometry.Euclidean.ConeSurface.ShortestQuasigeodesic
import PaperLib.Geometry.EuclideanConeSurface.DoubleChordQuasigeodesic
import PaperLib.Geometry.EuclideanConeSurface.PlanarDoubleSphere

/-!
# Extrinsic Polyhedral Realizations and Planar-Double Quasigeodesics

This module develops constructive theorems connecting intrinsic convex polyhedral spheres
(`PolyhedralSurface.ConvexPolyhedralSphere`), doubly-covered planar convex polytopes
(`PolyhedralSurface.PlanarBodyDouble`), and the Pompeiu--Hausdorff moduli space
`PolyhedralSurface.PolyhedronModuliSpace n` under standard Lean axioms.

## Main definitions

* `PaperLib.Polygon.antipodalCircleAngles`: unit-circle angle family for $n \ge 4$ placing
  vertices $0$ and $2$ at an antipodal diameter.
* `PaperLib.PolyhedralSurface.planarPolytopeToModuli`: canonical coordinate embedding of an
  $n$-vertex planar convex polytope with nonempty interior into `PolyhedronModuliSpace n`.

## Main results

* `PaperLib.Polygon.IsStrictlyPosConvex.openSegment_subset_interior_hull_of_nonadjacent`,
  `PaperLib.Polygon.antipodalCircleAngles_interior_diameter`,
  `PaperLib.ConvexBody.openSegment_subset_interior_of_supportFace_openSegment`: constructive
  interior-chord criteria and antipodal unit-circle $n$-gons.
* `PaperLib.PolyhedralSurface.RealizesPolyhedralSphere.ncard_extremePoints_eq`,
  `PaperLib.PolyhedralSurface.isEmpty_polyhedronModuliSpace_of_lt_three`,
  `PaperLib.PolyhedralSurface.nonempty_polyhedronModuliSpace_of_three_le`,
  `PaperLib.PolyhedralSurface.realizesPolyhedralSphere_planarPolytopeToModuli`: extreme-point
  cardinality preservation and exact non-emptiness range $n \ge 3$ of `PolyhedronModuliSpace n`.
* `PaperLib.PolyhedralSurface.SimpleClosedQuasigeodesic.perimeter_pos`,
  `PaperLib.PolyhedralSurface.SimpleClosedQuasigeodesic.posHalf_curvature_sum_eq_two_pi`,
  `PaperLib.PolyhedralSurface.SimpleClosedQuasigeodesic.negHalf_curvature_sum_eq_two_pi`,
  `PaperLib.PolyhedralSurface.SimpleClosedQuasigeodesic.not_card_verticesOn_eq_two_of_card_three`:
  positive perimeter, unconditional half-surface Gauss--Bonnet identities, and the $3$-vertex
  two-quasigeodesic-vertex obstruction.
* `PaperLib.PolyhedralSurface.alexandrov_planar_double_intrinsic_sphere`,
  `PaperLib.PolyhedralSurface.planar_double_chord_quasigeodesic`,
  `PaperLib.PolyhedralSurface.cospherical_subgon_quasigeodesic`,
  `PaperLib.PolyhedralSurface.exists_cospherical_subgon_quasigeodesic`,
  `PaperLib.PolyhedralSurface.surfaceArea_pos_of_isometryEquiv_planarBodyDouble`: intrinsic
  cone-sphere structures, planar-double quasigeodesics, and positive intrinsic surface area.
* `PaperLib.PolyhedralSurface.doubly_covered_polygon_shortest_quasigeodesic`: minimum-width
  perimeter lower bound for simple closed quasigeodesics on doubly-covered planar convex polytopes.

## References

* A. D. Alexandrov, *Convex Polyhedra*, Springer-Verlag, Berlin, 2005 [1950], Chapter 1
  (Section 1.3, Theorem 2, pp. 18--25) and Chapter 4 (Section 4.1).
* A. D. Alexandrov and V. A. Zalgaller, *Intrinsic Geometry of Surfaces*, American Mathematical
  Society, 1967.
* E. D. Demaine and J. O'Rourke, *Geometric Folding Algorithms*, Cambridge University Press, 2007,
  Chapter 24.
* A. V. Pogorelov, *Extrinsic Geometry of Convex Surfaces*, Transl. Math. Monogr., vol. 35,
  American Mathematical Society, 1973, Chapter II.
-/

public section

universe u

open Set Metric Topology BigOperators EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace PaperLib

/-! ### 1. Constructive Interior-Chord Criteria and Antipodal Unit-Circle $n$-Gons -/

namespace Polygon

open _root_.Polygon (IsStrictlyPosConvex hull_def mem_closedEdgeHalfPlane_iff
  mem_openEdgeHalfPlane_iff)
open PaperLib.Polygon (ofUnitCircleAngles ofUnitCircleAngles_apply
  isStrictlyPosConvex_ofUnitCircleAngles)

/-- **Non-adjacent vertex chords lie strictly inside `interior (poly.hull ℝ)`**: for any strictly
positively convex planar $n$-gon `poly` and indices `i, j : Fin n` with `i ≠ j`,
`finRotate n i ≠ j`, and `finRotate n j ≠ i`, `openSegment ℝ (poly i) (poly j)` is contained in
`interior (poly.hull ℝ)`. -/
theorem IsStrictlyPosConvex.openSegment_subset_interior_hull_of_nonadjacent {n : ℕ}
    {poly : _root_.Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {i j : Fin n} (hij : i ≠ j) (hri : finRotate n i ≠ j) (hrj : finRotate n j ≠ i) :
    openSegment ℝ (poly i) (poly j) ⊆ interior (poly.hull ℝ) := by
  rw [hconv.interior_hull_eq_iInter_openEdgeHalfPlane]
  intro x hx
  rw [Set.mem_iInter]
  intro e
  rw [mem_openEdgeHalfPlane_iff]
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  have hlin : (a • poly i + b • poly j) -ᵥ poly e =
      a • (poly i -ᵥ poly e) + b • (poly j -ᵥ poly e) := by
    rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
    calc a • poly i + b • poly j - poly e
      _ = a • poly i + b • poly j - (a + b) • poly e := by rw [hab, one_smul]
      _ = a • (poly i - poly e) + b • (poly j - poly e) := by
          rw [add_smul, smul_sub, smul_sub]; abel
  rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hi_cl : 0 ≤ stdPlaneOrientation.areaForm (poly.edgeVec e) (poly i -ᵥ poly e) :=
    mem_closedEdgeHalfPlane_iff.mp (hconv.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane e i)
  have hj_cl : 0 ≤ stdPlaneOrientation.areaForm (poly.edgeVec e) (poly j -ᵥ poly e) :=
    mem_closedEdgeHalfPlane_iff.mp (hconv.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane e j)
  by_cases hi_inc : i = e ∨ i = finRotate n e
  · have hj_ne_e : j ≠ e := by
      rcases hi_inc with rfl | rfl
      · exact hij.symm
      · exact fun hje ↦ hrj (hje ▸ rfl)
    have hj_ne_re : j ≠ finRotate n e := by
      rcases hi_inc with rfl | rfl
      · exact hri.symm
      · exact hij.symm
    have hj_open : 0 < stdPlaneOrientation.areaForm (poly.edgeVec e) (poly j -ᵥ poly e) :=
      mem_openEdgeHalfPlane_iff.mp (hconv.vertex_mem_openEdgeHalfPlane e j hj_ne_e hj_ne_re)
    linarith [mul_nonneg ha.le hi_cl, mul_pos hb hj_open]
  · push Not at hi_inc
    have hi_open : 0 < stdPlaneOrientation.areaForm (poly.edgeVec e) (poly i -ᵥ poly e) :=
      mem_openEdgeHalfPlane_iff.mp (hconv.vertex_mem_openEdgeHalfPlane e i hi_inc.1 hi_inc.2)
    linarith [mul_pos ha hi_open, mul_nonneg hb.le hj_cl]

/-- Antipodal unit-circle angle family for $n \ge 4$: $\theta_0 = 0$, $\theta_1 = \pi / 2$, and
$\theta_j = \pi + \frac{j - 2}{n - 2} \pi$ for $2 \le j < n$, placing vertices $0$ and $2$ at the
antipodal diameter endpoints $(1, 0)$ and $(-1, 0)$ with non-adjacent indices in `Fin n`. -/
noncomputable def antipodalCircleAngles (n : ℕ) (j : Fin n) : ℝ :=
  if j.1 = 0 then 0
  else if j.1 = 1 then Real.pi / 2
  else Real.pi + (((j.1 - 2 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) * Real.pi

theorem antipodalCircleAngles_zero {n : ℕ} (hn : 0 < n) :
    antipodalCircleAngles n ⟨0, hn⟩ = 0 := by
  simp [antipodalCircleAngles]

theorem antipodalCircleAngles_one {n : ℕ} (hn : 1 < n) :
    antipodalCircleAngles n ⟨1, hn⟩ = Real.pi / 2 := by
  simp [antipodalCircleAngles]

theorem antipodalCircleAngles_of_two_le {n : ℕ} {j : Fin n} (hj : 2 ≤ j.1) :
    antipodalCircleAngles n j =
      Real.pi + (((j.1 - 2 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) * Real.pi := by
  have h0 : j.1 ≠ 0 := by omega
  have h1 : j.1 ≠ 1 := by omega
  simp [antipodalCircleAngles, h0, h1]

theorem strictMono_antipodalCircleAngles {n : ℕ} (hn : 4 ≤ n) :
    StrictMono (antipodalCircleAngles n) := by
  have hden : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
    have : 2 ≤ n - 2 := by omega
    positivity
  intro a b hab
  dsimp [antipodalCircleAngles]
  split_ifs with ha0 ha1 hb0 hb1 hb0' hb1' hb0'' hb1''
  · omega
  · linarith [Real.pi_pos]
  · have hnonneg : (0 : ℝ) ≤ (((b.1 - 2 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) * Real.pi := by positivity
    linarith [Real.pi_pos]
  · omega
  · omega
  · have hnonneg : (0 : ℝ) ≤ (((b.1 - 2 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) * Real.pi := by positivity
    linarith [Real.pi_pos]
  · omega
  · omega
  · have hsub : a.1 - 2 < b.1 - 2 := by omega
    have hfrac : ((a.1 - 2 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) <
        ((b.1 - 2 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) :=
      (div_lt_div_iff_of_pos_right hden).mpr (by exact_mod_cast hsub)
    nlinarith [Real.pi_pos]

theorem antipodalCircleAngles_mem_Ico_two_pi {n : ℕ} (hn : 4 ≤ n) (j : Fin n) :
    0 ≤ antipodalCircleAngles n j ∧ antipodalCircleAngles n j < 2 * Real.pi := by
  have hden : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
    have : 2 ≤ n - 2 := by omega
    positivity
  dsimp [antipodalCircleAngles]
  split_ifs with hj0 hj1
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  · refine ⟨by positivity, ?_⟩
    have hsub_lt : j.1 - 2 < n - 2 := by omega
    have hfrac_lt : ((j.1 - 2 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) < 1 :=
      (div_lt_one hden).mpr (by exact_mod_cast hsub_lt)
    nlinarith [Real.pi_pos]

/-- For $n \ge 4$, `ofUnitCircleAngles (antipodalCircleAngles n)` is strictly positively convex and
its non-adjacent vertices `0` and `2` realize the exact metric diameter `2` along an interior
chord `openSegment ℝ (poly 0) (poly 2) ⊆ interior (poly.hull ℝ)`. -/
theorem antipodalCircleAngles_interior_diameter {n : ℕ} (hn : 4 ≤ n) :
    let poly := ofUnitCircleAngles (antipodalCircleAngles n)
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    poly.IsStrictlyPosConvex stdPlaneOrientation ∧
      dist (poly i₀) (poly i₂) = Metric.diam (poly.hull ℝ) ∧
      Metric.diam (poly.hull ℝ) = 2 ∧
      openSegment ℝ (poly i₀) (poly i₂) ⊆ interior (poly.hull ℝ) := by
  intro poly i₀ i₂
  have hconv : poly.IsStrictlyPosConvex stdPlaneOrientation :=
    isStrictlyPosConvex_ofUnitCircleAngles (by omega) (strictMono_antipodalCircleAngles hn)
      fun i j ↦ by
        have hi := antipodalCircleAngles_mem_Ico_two_pi hn i
        have hj := antipodalCircleAngles_mem_Ico_two_pi hn j
        linarith
  refine ⟨hconv, ?_⟩
  have hθ₀ : antipodalCircleAngles n i₀ = 0 := antipodalCircleAngles_zero (by omega)
  have hθ₂ : antipodalCircleAngles n i₂ = Real.pi := by
    simpa [i₂] using antipodalCircleAngles_of_two_le (j := i₂) (by norm_num [i₂])
  have hd_eq_two : dist (poly i₀) (poly i₂) = 2 := by
    rw [dist_eq_norm]
    have hsq : ‖poly i₀ - poly i₂‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [poly, ofUnitCircleAngles_apply, hθ₀, hθ₂]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hsub_ball : poly.hull ℝ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [hull_def]
    refine convexHull_min ?_ (convex_closedBall 0 1)
    rintro _ ⟨j, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖poly j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [poly, ofUnitCircleAngles_apply, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination Real.sin_sq_add_cos_sq (antipodalCircleAngles n j)
    have hnorm1 : ‖poly j‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h1)
    exact hnorm1.le
  have hdiam_le : Metric.diam (poly.hull ℝ) ≤ 2 :=
    (Metric.diam_mono hsub_ball Metric.isBounded_closedBall).trans
      (by simpa using Metric.diam_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) zero_le_one)
  have hbdd : Bornology.IsBounded (poly.hull ℝ) := by
    rw [← hconv.coe_hullConvexBody]
    exact hconv.hullConvexBody.isCompact.isBounded
  have hi₀_hull : poly i₀ ∈ poly.hull ℝ := by
    rw [hull_def]; exact subset_convexHull ℝ _ ⟨i₀, rfl⟩
  have hi₂_hull : poly i₂ ∈ poly.hull ℝ := by
    rw [hull_def]; exact subset_convexHull ℝ _ ⟨i₂, rfl⟩
  have hdiam_ge : dist (poly i₀) (poly i₂) ≤ Metric.diam (poly.hull ℝ) :=
    Metric.dist_le_diam_of_mem hbdd hi₀_hull hi₂_hull
  have hdiam_eq : dist (poly i₀) (poly i₂) = Metric.diam (poly.hull ℝ) :=
    le_antisymm hdiam_ge (hd_eq_two ▸ hdiam_le)
  have hnonadj1 : i₀ ≠ i₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i₀, i₂] at hv
    omega
  have hnonadj2 : finRotate n i₀ ≠ i₂ := by
    intro heq
    have hc := Fin.coe_finRotate_eq_ite i₀
    have hnot : i₀.1 + 1 ≠ n := by change 1 ≠ n; omega
    simp only [hnot, ↓reduceIte, heq, i₀, i₂] at hc
    omega
  have hnonadj3 : finRotate n i₂ ≠ i₀ := by
    intro heq
    have hc := Fin.coe_finRotate_eq_ite i₂
    have hnot : i₂.1 + 1 ≠ n := by change 3 ≠ n; omega
    simp only [hnot, ↓reduceIte, heq, i₀, i₂] at hc
    omega
  exact ⟨hdiam_eq, hdiam_eq.symm.trans hd_eq_two,
    IsStrictlyPosConvex.openSegment_subset_interior_hull_of_nonadjacent hconv
      hnonadj1 hnonadj2 hnonadj3⟩

end Polygon

namespace ConvexBody

private lemma eq_of_inner_unit_and_perpVec2 {u x y : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (h1 : ⟪x, u⟫ = ⟪y, u⟫) (h2 : ⟪x, rot90 u⟫ = ⟪y, rot90 u⟫) : x = y := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    rwa [Real.sq_sqrt (by positivity), one_pow] at h
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h1 h2
  simp only [RCLike.inner_apply, RCLike.conj_to_real, rot90_apply_zero,
    rot90_apply_one] at h1 h2
  ext i
  fin_cases i
  · change x 0 = y 0
    linear_combination (y 0 - x 0) * hu_sq + u 0 * h1 - u 1 * h2
  · change x 1 = y 1
    linear_combination (y 1 - x 1) * hu_sq + u 1 * h1 + u 0 * h2

/-- **Interiority of orthogonal chords starting inside a flush edge**: if `(interior (K : Set _))`
is nonempty, `‖n‖ = 1`, `K.supportFace (-toDual n) = segment ℝ a b` with `a ≠ b`,
`p ∈ openSegment ℝ a b`, and `q ∈ K.supportFace (toDual n)`, then
`openSegment ℝ p q ⊆ interior (K : Set _)`. -/
theorem openSegment_subset_interior_of_supportFace_openSegment
    (K : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hint : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {n a b p q : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hab : a ≠ b)
    (hFn : K.supportFace (-InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) n) =
      segment ℝ a b)
    (hp : p ∈ openSegment ℝ a b)
    (hq : q ∈ K.supportFace (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) n)) :
    openSegment ℝ p q ⊆ interior (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro z hz
  by_contra hz_not_int
  have hpK : p ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    (K.mem_supportFace.mp (hFn ▸ openSegment_subset_segment ℝ a b hp)).1
  have hqK : q ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    (K.mem_supportFace.mp hq).1
  have haK : a ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    (K.mem_supportFace.mp (hFn ▸ left_mem_segment ℝ a b)).1
  have hbK : b ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    (K.mem_supportFace.mp (hFn ▸ right_mem_segment ℝ a b)).1
  have hzK : z ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    K.convex.openSegment_subset hpK hqK hz
  -- Separate `{z}` from the open convex set `interior K` by Hahn--Banach!
  obtain ⟨f, u, hfu_int, hzf_set⟩ :=
    geometric_hahn_banach_open K.convex.interior isOpen_interior (convex_singleton z)
      (Set.disjoint_singleton_right.mpr hz_not_int)
  have hzf : u ≤ f z := hzf_set z (Set.mem_singleton z)
  have hf_ne : f ≠ 0 := by
    obtain ⟨w₀, hw₀⟩ := hint
    intro hf0
    have := hfu_int w₀ hw₀
    rw [hf0] at this hzf
    simp at this hzf
    linarith
  -- By open-ball dilation toward `w₀ ∈ interior K`, `f x ≤ u ≤ f z` on all of `K`!
  have hle_u : ∀ x ∈ (K : Set (EuclideanSpace ℝ (Fin 2))), f x ≤ u := by
    intro x hx
    by_contra hgt
    replace hgt : u < f x := not_le.mp hgt
    obtain ⟨w₀, hw₀⟩ := hint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w₀ hw₀
    let D : ℝ := |f x - f w₀| + 1
    have hD_pos : 0 < D := by positivity
    let t : ℝ := min (1 / 2) ((f x - u) / (2 * D))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let pt : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • w₀
    have hpt_int : pt ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine mem_interior.mpr ⟨Metric.ball pt (t * r), fun y hy ↦ ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (mul_pos ht_pos hr)⟩
      let y₀ : EuclideanSpace ℝ (Fin 2) := w₀ + t⁻¹ • (y - pt)
      have hy₀_ball : y₀ ∈ Metric.ball w₀ r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : y₀ - w₀ = t⁻¹ • (y - pt) := by dsimp [y₀]; abel
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), ← dist_eq_norm]
        have hlt := mul_lt_mul_of_pos_left (Metric.mem_ball.mp hy) (inv_pos.mpr ht_pos)
        rwa [inv_mul_cancel_left₀ ht_pos.ne'] at hlt
      have hy₀K : y₀ ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) := interior_subset (hball hy₀_ball)
      have hy_eq : (1 - t) • x + t • y₀ = y := by
        dsimp [y₀, pt]
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
        abel
      exact hy_eq ▸ K.convex hx hy₀K (by linarith) ht_pos.le (by ring)
    have hft := hfu_int pt hpt_int
    have hft_val : f pt = (1 - t) * f x + t * f w₀ := by
      simp [pt, map_add, map_smul, smul_eq_mul]
    have ht_le : t ≤ (f x - u) / (2 * D) := min_le_right _ _
    have htD : t * D ≤ (f x - u) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right ht_le hD_pos.le
      have hrhs : (f x - u) / (2 * D) * D = (f x - u) / 2 := by
        field_simp [hD_pos.ne']
      rwa [hrhs] at hmul
    have hdiff_le : f x - f w₀ ≤ D := by
      dsimp [D]
      linarith [le_abs_self (f x - f w₀)]
    nlinarith
  have hz_face : z ∈ K.supportFace f := by
    refine K.mem_supportFace.mpr ⟨hzK, le_antisymm (K.apply_le_supportFun f hzK) ?_⟩
    exact K.supportFun_le_iff.mpr fun x hx ↦ (hle_u x hx).trans hzf
  have hextr : IsExtreme ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) (K.supportFace f) :=
    (K.isExposed_supportFace f).isExtreme
  have hp_face : p ∈ K.supportFace f := hextr.2 hpK hqK hz_face hz
  have hq_face : q ∈ K.supportFace f := by
    rw [openSegment_symm] at hz
    exact hextr.2 hqK hpK hz_face hz
  have ha_face : a ∈ K.supportFace f := hextr.2 haK hbK hp_face hp
  have hb_face : b ∈ K.supportFace f := by
    rw [openSegment_symm] at hp
    exact hextr.2 hbK haK hp_face hp
  -- `a, b, q` all have the same `f`-value, so `f (b - a) = 0` and `f (q - a) = 0`, yet `b - a`
  -- and `q - a` span `ℝ²` because `⟪b - a, n⟫ = 0` (`a ≠ b`) while `⟪q - a, n⟫ = width > 0`!
  let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
  have hv_ne : v ≠ 0 := fun hv0 ↦ hf_ne (by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.injective
    simpa [v] using hv0)
  have hfv : ∀ x, f x = ⟪v, x⟫ := fun x ↦ by
    simp [v, InnerProductSpace.toDual_symm_apply]
  have hba_v : ⟪v, b - a⟫ = 0 := by
    rw [inner_sub_right, ← hfv b, ← hfv a,
      (K.mem_supportFace.mp hb_face).2, (K.mem_supportFace.mp ha_face).2, sub_self]
  have hqa_v : ⟪v, q - a⟫ = 0 := by
    rw [inner_sub_right, ← hfv q, ← hfv a,
      (K.mem_supportFace.mp hq_face).2, (K.mem_supportFace.mp ha_face).2, sub_self]
  let fn := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) n
  have ha_fn : (-fn) a = K.supportFun (-fn) :=
    (K.mem_supportFace.mp (hFn ▸ left_mem_segment ℝ a b)).2
  have hb_fn : (-fn) b = K.supportFun (-fn) :=
    (K.mem_supportFace.mp (hFn ▸ right_mem_segment ℝ a b)).2
  have hq_fn : fn q = K.supportFun fn := (K.mem_supportFace.mp hq).2
  have hba_n : ⟪n, b - a⟫ = 0 := by
    simp only [fn, neg_apply, InnerProductSpace.toDual_apply_apply] at ha_fn hb_fn
    rw [inner_sub_right]
    linarith
  have hqa_n : ⟪n, q - a⟫ = K.width fn := by
    simp only [fn, neg_apply, InnerProductSpace.toDual_apply_apply] at ha_fn hq_fn
    rw [K.width_def, inner_sub_right]
    linarith
  have hw_pos : 0 < K.width fn :=
    lt_of_lt_of_le (PaperLib.ConvexBody.minimumWidth_pos_of_interior_nonempty hint)
      (PaperLib.ConvexBody.minimumWidth_le_width_of_norm_eq_one K
        (by rw [LinearIsometryEquiv.norm_map, hn]))
  -- Expand `v = ⟪v, n⟫ • n + ⟪v, rot90 n⟫ • rot90 n`:
  have hv_decomp : v = ⟪v, n⟫ • n + ⟪v, rot90 n⟫ • rot90 n := by
    have hperp_comm : ⟪rot90 n, n⟫ = 0 := by
      rw [real_inner_comm, inner_self_rot90]
    apply eq_of_inner_unit_and_perpVec2 hn
    · rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hn, hperp_comm]
      ring
    · rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, inner_self_rot90, real_inner_self_eq_norm_sq, norm_rot90, hn]
      ring
  have hba_perp_ne : ⟪b - a, rot90 n⟫ ≠ 0 := by
    intro h0
    apply hab
    apply eq_of_inner_unit_and_perpVec2 hn
    · have : ⟪b - a, n⟫ = 0 := by rwa [real_inner_comm]
      rw [inner_sub_left] at this; linarith
    · rw [inner_sub_left] at h0; linarith
  have hv_perp_zero : ⟪v, rot90 n⟫ = 0 := by
    have h1 := hba_v
    rw [hv_decomp, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, hba_n, mul_zero, zero_add, real_inner_comm (b - a)] at h1
    exact (mul_eq_zero.mp h1).resolve_right hba_perp_ne
  have hv_n_zero : ⟪v, n⟫ = 0 := by
    have h1 := hqa_v
    rw [hv_decomp, hv_perp_zero, zero_smul, add_zero, inner_smul_left, RCLike.conj_to_real,
      hqa_n] at h1
    exact (mul_eq_zero.mp h1).resolve_right hw_pos.ne'
  rw [hv_decomp, hv_n_zero, hv_perp_zero, zero_smul, zero_smul, add_zero] at hv_ne
  exact hv_ne rfl

end ConvexBody

/-! ### 2. Constructive Moduli-Space, Gauss--Bonnet, and Three-Vertex Obstruction Theorems -/

namespace PolyhedralSurface

open _root_.PolyhedralSurface

/-- Every extrinsic polyhedral realization `RealizesPolyhedralSphere K P` identifies the extreme
point cardinality `Set.ncard ((K : Set _).extremePoints ℝ)` with `P.vertices.card`. -/
theorem RealizesPolyhedralSphere.ncard_extremePoints_eq
    {K : _root_.ConvexBody (EuclideanSpace ℝ (Fin 3))} {P : ConvexPolyhedralSphere.{u}}
    (hR : _root_.PolyhedralSurface.RealizesPolyhedralSphere K P) :
    Set.ncard ((K : Set (EuclideanSpace ℝ (Fin 3))).extremePoints ℝ) = P.vertices.card := by
  rw [realizesPolyhedralSphere_def] at hR
  rcases hR with ⟨_, e, himg, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hcard, _⟩
  · rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset]
  · exact hcard

/-- For $n < 3$, `PolyhedronModuliSpace n` is empty (fewer than $3$ extreme points span a collinear
set). -/
theorem isEmpty_polyhedronModuliSpace_of_lt_three {n : ℕ} (hn : n < 3) :
    IsEmpty (PolyhedronModuliSpace n) :=
  ⟨fun ⟨K, hK, hcard⟩ ↦ by
    rcases isExtrinsicConvexPolyhedron_iff.mp hK with ⟨hpoly, hnotcol⟩
    exact hnotcol (K.collinear_of_isPolytope_of_ncard_extremePoints_lt_three hpoly (hcard ▸ hn))⟩

/-- Canonical embedding of an $n$-vertex planar convex polytope `K₂` with nonempty interior into
`PolyhedronModuliSpace n` via `EuclideanGeometry.planeToSpaceAffineIsometry`. -/
noncomputable def planarPolytopeToModuli {n : ℕ}
    (K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hpoly : Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hcard : Set.ncard ((K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ) = n) :
    PolyhedronModuliSpace n :=
  ⟨K₂.mapAffineIsometry planeToSpaceAffineIsometry,
    ⟨isExtrinsicConvexPolyhedron_iff.mpr
      ⟨_root_.ConvexBody.isPolytope_mapAffineIsometry planeToSpaceAffineIsometry hpoly,
       _root_.ConvexBody.not_collinear_mapAffineIsometry planeToSpaceAffineIsometry
         (by simp [finrank_euclideanSpace]) hint⟩,
     (_root_.ConvexBody.ncard_extremePoints_mapAffineIsometry
       planeToSpaceAffineIsometry K₂).trans hcard⟩⟩

@[simp]
theorem coe_planarPolytopeToModuli {n : ℕ}
    (K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hpoly : Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hcard : Set.ncard ((K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ) = n) :
    (planarPolytopeToModuli K₂ hpoly hint hcard).1 =
      K₂.mapAffineIsometry planeToSpaceAffineIsometry := by
  rfl

/-- For every $n \ge 3$, `PolyhedronModuliSpace n` is nonempty. -/
theorem nonempty_polyhedronModuliSpace_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (PolyhedronModuliSpace n) := by
  let θ : Fin n → ℝ := fun j ↦ (j.1 : ℝ) * (Real.pi / (n : ℝ))
  have hmono : StrictMono θ := by
    intro i j hij
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by omega) hn
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) (div_pos Real.pi_pos hn_pos)
  have hspan : ∀ i j : Fin n, θ j - θ i < 2 * Real.pi := by
    intro i j
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by omega) hn
    have hi : 0 ≤ θ i := mul_nonneg (Nat.cast_nonneg _) (div_pos Real.pi_pos hn_pos).le
    have hj : θ j < Real.pi := by
      have hjn : (j.1 : ℝ) < (n : ℝ) := by exact_mod_cast j.2
      calc θ j = ((j.1 : ℝ) / (n : ℝ)) * Real.pi := by dsimp [θ]; ring
        _ < 1 * Real.pi := mul_lt_mul_of_pos_right ((div_lt_one hn_pos).mpr hjn) Real.pi_pos
        _ = Real.pi := one_mul _
    linarith [Real.pi_pos]
  have hconv := PaperLib.Polygon.isStrictlyPosConvex_ofUnitCircleAngles hn hmono hspan
  exact ⟨planarPolytopeToModuli hconv.hullConvexBody hconv.isPolytope_hullConvexBody
    ⟨_, by rw [hconv.coe_hullConvexBody]; exact hconv.centroid_mem_interior_hull⟩
    hconv.ncard_extremePoints_hullConvexBody⟩

namespace SimpleClosedQuasigeodesic

/-- **Strict positivity of quasigeodesic perimeter**: every simple closed quasigeodesic `Q` on an
intrinsic convex polyhedral sphere `P` has `0 < Q.polygon.perimeter`. -/
theorem perimeter_pos {P : ConvexPolyhedralSphere.{u}}
    (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P) :
    0 < Q.polygon.perimeter := by
  refine lt_of_le_of_ne Q.polygon.perimeter_nonneg fun hzero ↦ ?_
  have hzero' : ∑ i : Fin Q.numSides, Q.polygon.edgeLen i = 0 := by
    rw [← Q.polygon.perimeter_def, hzero]
  have hlen_zero : ∀ i : Fin Q.numSides, Q.polygon.edgeLen i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      (Metric.isLocalGeodesicArc_iff.mp (Q.polygon.isLocalGeodesicArc j)).1).mp hzero' i
      (Finset.mem_univ i)
  -- Each edge arc of speed `0` is constant on `[0, 1]`!
  have arc_const : ∀ (i : Fin Q.numSides) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      Q.polygon.edgeArc i t = Q.polygon.corner i := by
    intro i t ht
    rcases Metric.isLocalGeodesicArc_iff.mp (Q.polygon.isLocalGeodesicArc i) with
      ⟨_, h0, _, hloc⟩
    rw [hlen_zero i] at hloc
    let S : Set (Icc (0 : ℝ) 1) := {s | Q.polygon.edgeArc i s.1 = Q.polygon.corner i}
    have hopen : IsOpen S := by
      rw [Metric.isOpen_iff]
      intro s hs
      obtain ⟨ε, hε, hdist⟩ := hloc s.1 s.2
      refine ⟨ε, hε, fun s' hs' ↦ ?_⟩
      have hd : |s'.1 - s.1| < ε := by
        rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs'
      have hsub := abs_sub_lt_iff.mp hd
      have h1 := hdist s'.1 ⟨s'.2, by linarith, by linarith⟩ s.1 ⟨s.2, by linarith, by linarith⟩
      rw [zero_mul, dist_eq_zero] at h1
      exact h1.trans hs
    have hclosed : IsClosed S := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro s hs
      obtain ⟨ε, hε, hdist⟩ := hloc s.1 s.2
      refine ⟨ε, hε, fun s' hs' hs'S ↦ hs ?_⟩
      have hd : |s'.1 - s.1| < ε := by
        rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs'
      have hsub := abs_sub_lt_iff.mp hd
      have h1 := hdist s.1 ⟨s.2, by linarith, by linarith⟩ s'.1 ⟨s'.2, by linarith, by linarith⟩
      rw [zero_mul, dist_eq_zero] at h1
      exact h1.trans hs'S
    have hconn : ConnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc zero_le_one)
    have huniv : S = Set.univ :=
      IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, h0⟩
    have hmem : (⟨t, ht⟩ : Icc (0 : ℝ) 1) ∈ S := huniv ▸ Set.mem_univ _
    exact hmem
  -- Obtain two distinct points on `Q.polygon.trace` via the Jordan homeomorphism to `Circle`!
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp Q.isJordan
  let z₁ : Circle := 1
  let z₂ : Circle := -1
  have hz_ne : z₁ ≠ z₂ := by
    intro heq
    have hc : (z₁ : ℂ) = (z₂ : ℂ) := congrArg Subtype.val heq
    norm_num [z₁, z₂] at hc
  have hx_ne : (e.symm z₁).1 ≠ (e.symm z₂).1 :=
    fun heq ↦ hz_ne (e.symm.injective (Subtype.ext heq))
  have hm_pos : 0 < Q.numSides := by
    by_contra hm0
    have hm_eq : Q.numSides = 0 := by omega
    obtain ⟨p₁, htr⟩ : ∃ p₁ : P, p₁ ∈ Q.polygon.trace := ⟨(e.symm z₁).1, (e.symm z₁).2⟩
    rw [GeodesicPolygon.trace_def] at htr
    rcases Set.mem_iUnion.mp htr with ⟨i, _⟩
    exact Fin.elim0 (hm_eq ▸ i)
  let i0 : Fin Q.numSides := ⟨0, hm_pos⟩
  have corner_eq_zero : ∀ k : ℕ, (hk : k < Q.numSides) →
      Q.polygon.corner ⟨k, hk⟩ = Q.polygon.corner i0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm1
      have hm : m < Q.numSides := by omega
      let jm : Fin Q.numSides := ⟨m, hm⟩
      have hrot : finRotate Q.numSides jm = ⟨m + 1, hm1⟩ := by
        apply Fin.ext
        have hc := Fin.coe_finRotate_eq_ite jm
        have hnot : jm.1 + 1 ≠ Q.numSides := by change m + 1 ≠ Q.numSides; omega
        simpa [hnot, jm] using hc
      rcases Metric.isLocalGeodesicArc_iff.mp (Q.polygon.isLocalGeodesicArc jm) with
        ⟨_, _, h1, _⟩
      have hstep : Q.polygon.corner ⟨m + 1, hm1⟩ = Q.polygon.corner jm := by
        rw [← hrot, ← h1]
        exact arc_const jm (right_mem_Icc.mpr zero_le_one)
      exact hstep.trans (ih hm)
  have trace_eq_c0 : ∀ p ∈ Q.polygon.trace, p = Q.polygon.corner i0 := by
    intro p hp
    rw [GeodesicPolygon.trace_def] at hp
    rcases Set.mem_iUnion.mp hp with ⟨i, t, ht, rfl⟩
    exact (arc_const i ht).trans (corner_eq_zero i.1 i.2)
  exact hx_ne ((trace_eq_c0 _ (e.symm z₁).2).trans (trace_eq_c0 _ (e.symm z₂).2).symm)

/-- **Unconditional positive-half Gauss--Bonnet identity**: on `Q.posHalf`, the interior vertex
curvature sum plus the partial-curvature sum along `Q.verticesOn` equals $2\pi$. -/
theorem posHalf_curvature_sum_eq_two_pi {P : ConvexPolyhedralSphere.{u}}
    (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P) :
    by
      classical
      exact (∑ v ∈ P.vertices.filter (fun v ↦ v ∈ Q.posHalf ∧ v ∉ Q.carrier), P.curvature v) +
        (∑ q ∈ Q.verticesOn, Q.posPartialCurvature q) = 2 * Real.pi := by
  classical
  set Vpos := P.vertices.filter fun v ↦ v ∈ Q.posHalf ∧ v ∉ Q.carrier
  have hdisj : Disjoint Vpos Q.verticesOn := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_filter.mp hv1).2.2 (Q.mem_verticesOn_iff.mp hv2).2
  have hgb := Q.posHalf_gauss_bonnet
  have hsum_eq :
      (∑ v ∈ Vpos, P.curvature v) + (∑ q ∈ Q.verticesOn, Q.posPartialCurvature q) =
        ∑ v ∈ P.vertices,
          (if v ∈ Q.polygon.trace then Real.pi - Q.leftAngle v
           else if v ∈ Q.posHalf then P.curvature v else 0) := by
    let f : P → ℝ := fun v ↦
      if v ∈ Q.polygon.trace then Real.pi - Q.leftAngle v
      else if v ∈ Q.posHalf then P.curvature v else 0
    have h1 : ∑ v ∈ Vpos, P.curvature v = ∑ v ∈ Vpos, f v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rcases Finset.mem_filter.mp hv with ⟨_, hpos, hnot⟩
      rw [Q.carrier_def] at hnot
      simp [f, hnot, hpos]
    have h2 : ∑ q ∈ Q.verticesOn, Q.posPartialCurvature q = ∑ q ∈ Q.verticesOn, f q := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have htr : q ∈ Q.polygon.trace := by
        rw [← Q.carrier_def]
        exact (Q.mem_verticesOn_iff.mp hq).2
      simp [f, htr, Q.posPartialCurvature_def]
    rw [h1, h2, ← Finset.sum_union hdisj]
    refine Finset.sum_subset ?_ fun v hv hnot_mem ↦ ?_
    · intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact (Finset.mem_filter.mp hv1).1
      · exact (Q.mem_verticesOn_iff.mp hv2).1
    · simp only [Finset.mem_union, Vpos, Finset.mem_filter, Q.mem_verticesOn_iff,
        Q.carrier_def] at hnot_mem
      push Not at hnot_mem
      have hnot_tr : v ∉ Q.polygon.trace := hnot_mem.2 hv
      have hnot_pos : v ∉ Q.posHalf := fun hp ↦ hnot_tr (hnot_mem.1 hv hp)
      simp [f, hnot_tr, hnot_pos]
  exact hsum_eq.trans hgb

/-- **Unconditional negative-half Gauss--Bonnet identity**: on `Q.negHalf`, the interior vertex
curvature sum plus the partial-curvature sum along `Q.verticesOn` equals $2\pi$. -/
theorem negHalf_curvature_sum_eq_two_pi {P : ConvexPolyhedralSphere.{u}}
    (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P) :
    by
      classical
      exact (∑ v ∈ P.vertices.filter (fun v ↦ v ∈ Q.negHalf ∧ v ∉ Q.carrier), P.curvature v) +
        (∑ q ∈ Q.verticesOn, Q.negPartialCurvature q) = 2 * Real.pi := by
  classical
  set Vpos := P.vertices.filter fun v ↦ v ∈ Q.posHalf ∧ v ∉ Q.carrier
  set Vneg := P.vertices.filter fun v ↦ v ∈ Q.negHalf ∧ v ∉ Q.carrier
  have hpos := posHalf_curvature_sum_eq_two_pi Q
  have hdisj1 : Disjoint Vpos Vneg := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Vpos, Vneg, Finset.mem_filter] at hv1 hv2
    have hmem : v ∈ Q.posHalf ∩ Q.negHalf := ⟨hv1.2.1, hv2.2.1⟩
    rw [Q.inter_eq_trace, ← Q.carrier_def] at hmem
    exact hv1.2.2 hmem
  have hdisj2 : Disjoint (Vpos ∪ Vneg) Q.verticesOn := by
    rw [Finset.disjoint_left]
    intro v hv hq
    have hq' := (Q.mem_verticesOn_iff.mp hq).2
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact (Finset.mem_filter.mp hv1).2.2 hq'
    · exact (Finset.mem_filter.mp hv2).2.2 hq'
  have hunion : (Vpos ∪ Vneg) ∪ Q.verticesOn = P.vertices := by
    ext v
    simp only [Finset.mem_union, Vpos, Vneg, Finset.mem_filter, Q.mem_verticesOn_iff]
    constructor
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    · intro hv
      by_cases hq : v ∈ Q.carrier
      · exact Or.inr ⟨hv, hq⟩
      · have huniv : v ∈ Q.posHalf ∪ Q.negHalf := by rw [Q.union_eq_univ]; trivial
        rcases huniv with hp | hn
        · exact Or.inl (Or.inl ⟨hv, hp, hq⟩)
        · exact Or.inl (Or.inr ⟨hv, hn, hq⟩)
  have hsum_on : ∑ q ∈ Q.verticesOn, (Q.posPartialCurvature q + Q.negPartialCurvature q) =
      ∑ q ∈ Q.verticesOn, P.curvature q :=
    Finset.sum_congr rfl fun q hq ↦
      Q.posPartialCurvature_add_negPartialCurvature (Q.mem_verticesOn_iff.mp hq).2
  have htot : ((∑ v ∈ Vpos, P.curvature v) + ∑ q ∈ Q.verticesOn, Q.posPartialCurvature q) +
      ((∑ v ∈ Vneg, P.curvature v) + ∑ q ∈ Q.verticesOn, Q.negPartialCurvature q) =
      4 * Real.pi := by
    calc ((∑ v ∈ Vpos, P.curvature v) + ∑ q ∈ Q.verticesOn, Q.posPartialCurvature q) +
          ((∑ v ∈ Vneg, P.curvature v) + ∑ q ∈ Q.verticesOn, Q.negPartialCurvature q)
      _ = ((∑ v ∈ Vpos, P.curvature v) + (∑ v ∈ Vneg, P.curvature v)) +
            ∑ q ∈ Q.verticesOn, (Q.posPartialCurvature q + Q.negPartialCurvature q) := by
          rw [Finset.sum_add_distrib]; ring
      _ = (∑ v ∈ Vpos ∪ Vneg, P.curvature v) + ∑ q ∈ Q.verticesOn, P.curvature q := by
          rw [Finset.sum_union hdisj1, hsum_on]
      _ = ∑ v ∈ (Vpos ∪ Vneg) ∪ Q.verticesOn, P.curvature v := (Finset.sum_union hdisj2).symm
      _ = 4 * Real.pi := by rw [hunion, P.sum_curvature_vertices]
  linarith

/-- **Three-vertex two-quasigeodesic-vertex impossibility**: on any `ConvexPolyhedralSphere` `P`
with `P.vertices.card = 3`, no `Q : SimpleClosedQuasigeodesic P` satisfies
`Q.verticesOn.card = 2`. -/
theorem not_card_verticesOn_eq_two_of_card_three {P : ConvexPolyhedralSphere.{u}}
    (h3 : P.vertices.card = 3) (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P) :
    Q.verticesOn.card ≠ 2 := by
  classical
  intro h2
  have hsub : Q.verticesOn ⊆ P.vertices := fun q hq ↦ (Q.mem_verticesOn_iff.mp hq).1
  have hsdiff_card : (P.vertices \ Q.verticesOn).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, h3, h2]
  obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hv₀_mem : v₀ ∈ P.vertices \ Q.verticesOn := hv₀_eq ▸ Finset.mem_singleton_self v₀
  rcases Finset.mem_sdiff.mp hv₀_mem with ⟨_, hv₀_not_on⟩
  obtain ⟨q₁, q₂, hq₁₂, hQ_eq⟩ := Finset.card_eq_two.mp h2
  have hq₁_tr : q₁ ∈ Q.polygon.trace := by
    rw [← Q.carrier_def]
    exact (Q.mem_verticesOn_iff.mp (hQ_eq ▸ by simp)).2
  have hq₂_tr : q₂ ∈ Q.polygon.trace := by
    rw [← Q.carrier_def]
    exact (Q.mem_verticesOn_iff.mp (hQ_eq ▸ by simp)).2
  by_cases hv₀_pos : v₀ ∈ Q.posHalf
  · -- `v₀ ∉ Q.negHalf`, so `Vneg = ∅`, contradicting `negHalf_curvature_sum_eq_two_pi`!
    have hv₀_not_neg : v₀ ∉ Q.negHalf := by
      intro hv₀_neg
      have htr : v₀ ∈ Q.carrier := by
        rw [Q.carrier_def, ← Q.inter_eq_trace]
        exact ⟨hv₀_pos, hv₀_neg⟩
      exact hv₀_not_on (Q.mem_verticesOn_iff.mpr ⟨(Finset.mem_sdiff.mp hv₀_mem).1, htr⟩)
    have hVneg_empty : (P.vertices.filter fun v ↦ v ∈ Q.negHalf ∧ v ∉ Q.carrier) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hvP, hv_neg, hv_not_c⟩
      have hv_sdiff : v ∈ P.vertices \ Q.verticesOn :=
        Finset.mem_sdiff.mpr ⟨hvP, fun hon ↦ hv_not_c (Q.mem_verticesOn_iff.mp hon).2⟩
      rw [hv₀_eq, Finset.mem_singleton] at hv_sdiff
      exact hv₀_not_neg (hv_sdiff ▸ hv_neg)
    have hneg := negHalf_curvature_sum_eq_two_pi Q
    rw [hVneg_empty, Finset.sum_empty, zero_add, hQ_eq, Finset.sum_pair hq₁₂,
      Q.negPartialCurvature_def, Q.negPartialCurvature_def] at hneg
    linarith [Q.rightAngle_pos q₁ hq₁_tr, Q.rightAngle_pos q₂ hq₂_tr]
  · -- `v₀ ∉ Q.posHalf`, so `Vpos = ∅`, contradicting `posHalf_curvature_sum_eq_two_pi`!
    have hVpos_empty : (P.vertices.filter fun v ↦ v ∈ Q.posHalf ∧ v ∉ Q.carrier) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hvP, hv_pos, hv_not_c⟩
      have hv_sdiff : v ∈ P.vertices \ Q.verticesOn :=
        Finset.mem_sdiff.mpr ⟨hvP, fun hon ↦ hv_not_c (Q.mem_verticesOn_iff.mp hon).2⟩
      rw [hv₀_eq, Finset.mem_singleton] at hv_sdiff
      exact hv₀_pos (hv_sdiff ▸ hv_pos)
    have hpos := posHalf_curvature_sum_eq_two_pi Q
    rw [hVpos_empty, Finset.sum_empty, zero_add, hQ_eq, Finset.sum_pair hq₁₂,
      Q.posPartialCurvature_def, Q.posPartialCurvature_def] at hpos
    linarith [Q.leftAngle_pos q₁ hq₁_tr, Q.leftAngle_pos q₂ hq₂_tr]

end SimpleClosedQuasigeodesic

/-! ### 3. Constructive Intrinsic-Sphere and Quasigeodesic Theorems on Planar Doubles -/

/-- **Intrinsic Cone-Sphere Structure of Doubly-Covered Planar Convex Polytopes** (A. D. Alexandrov,
*Convex Polyhedra*, Springer-Verlag, Berlin, 2005 [Russian original 1950], Chapter 1, Section 1.3 &
Chapter 4, Section 4.1):

For every planar convex polytope `K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))` with nonempty
interior, the metric double `PlanarBodyDouble K₂` is globally isometric via some
`f : PlanarBodyDouble K₂ ≃ᵢ P` to an intrinsic `ConvexPolyhedralSphere` `P` whose vertex set
`(P.vertices : Set P)` equals the boundary extreme-point image
`{z : P | ∃ x : (K₂ : Set _), x.1 ∈ (K₂ : Set _).extremePoints ℝ ∧ f (.inl _ _ x) = z}`, with
`P.vertices.card = Set.ncard ((K₂ : Set _).extremePoints ℝ)`. -/
theorem alexandrov_planar_double_intrinsic_sphere
    (K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (hpoly : Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ (P : ConvexPolyhedralSphere.{0}) (f : PlanarBodyDouble K₂ ≃ᵢ P),
      (P.vertices : Set P) =
        {z : P | ∃ x : (K₂ : Set (EuclideanSpace ℝ (Fin 2))),
          x.1 ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧
          f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
              (isometry_frontierToBody K₂) x) = z} ∧
      P.vertices.card = Set.ncard ((K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ) :=
  PlanarBodyDouble.exists_convexPolyhedralSphere K₂ hpoly hint

private lemma hasConeSectorAngles_map_equiv {P₀ : ConvexPolyhedralSphere.{0}}
    {P : ConvexPolyhedralSphere.{u}} (e : P₀ ≃ᵢ P) {Hpos Hneg : Set P₀} {x : P₀} {α β : ℝ}
    (h : P₀.HasConeSectorAngles Hpos Hneg x α β) :
    P.HasConeSectorAngles (e '' Hpos) (e '' Hneg) (e x) α β := by
  have hθ : P₀.coneAngle x = P.coneAngle (e x) :=
    (ConvexPolyhedralSphere.isometryEquiv_coneAngle_eq e x).symm
  let g (θ : ℝ) (hθ : θ = P.coneAngle (e x)) [Fact (0 < θ)]
      (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = θ) (r : ℝ) (hr : 0 < r)
      (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r → P₀) (u₀ : ℝ)
      (hφ : Isometry φ) (hv : φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = x)
      (hrng : Set.range φ = Metric.closedBall x r)
      (hpre_pos : φ ⁻¹' Hpos = {w | w.1 ∈ coneSector θ u₀ (u₀ + α)})
      (hpre_neg : φ ⁻¹' Hneg = {w | w.1 ∈ coneSector θ (u₀ + α) (u₀ + θ)}) :
      P.HasConeSectorAngles (e '' Hpos) (e '' Hneg) (e x) α β := by
    subst hθ
    rw [ConvexPolyhedralSphere.hasConeSectorAngles_iff]
    refine ⟨hα, hβ, hsum, r, hr, e ∘ φ, u₀, e.isometry.comp hφ, by simp [hv], ?_, ?_, ?_⟩
    · rw [Set.range_comp, hrng]
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [Metric.mem_closedBall] at hw ⊢
        rwa [e.isometry.dist_eq]
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        rw [Metric.mem_closedBall] at hy ⊢
        have h1 : dist (e (e.symm y)) (e x) ≤ r := by rwa [e.apply_symm_apply]
        rwa [e.isometry.dist_eq] at h1
    · rw [Set.preimage_comp, Set.preimage_image_eq _ e.injective, hpre_pos]
    · rw [Set.preimage_comp, Set.preimage_image_eq _ e.injective, hpre_neg]
  have : Fact (0 < P₀.coneAngle x) := ⟨P₀.coneAngle_pos x⟩
  rcases ConvexPolyhedralSphere.hasConeSectorAngles_iff.mp h with
    ⟨hα, hβ, hsum, r, hr, φ, u₀, hφ, hv, hrng, hpre_pos, hpre_neg⟩
  exact g (P₀.coneAngle x) hθ hα hβ hsum r hr φ u₀ hφ hv hrng hpre_pos hpre_neg

private noncomputable def transportQuasigeodesic {P₀ : ConvexPolyhedralSphere.{0}}
    {P : ConvexPolyhedralSphere.{u}} (e : P₀ ≃ᵢ P)
    (Q₀ : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P₀) :
    _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P :=
  let poly : GeodesicPolygon P Q₀.numSides := {
    corner := fun i ↦ e (Q₀.polygon.corner i)
    edgeArc := fun i t ↦ e (Q₀.polygon.edgeArc i t)
    edgeLen := Q₀.polygon.edgeLen
    isLocalGeodesicArc := fun i ↦ by
      rcases Metric.isLocalGeodesicArc_iff.mp (Q₀.polygon.isLocalGeodesicArc i) with
        ⟨h0, hs, ht, hloc⟩
      refine Metric.isLocalGeodesicArc_iff.mpr ⟨h0, by simp [hs], by simp [ht], fun t htI ↦ ?_⟩
      obtain ⟨ε, hε, hdist⟩ := hloc t htI
      refine ⟨ε, hε, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
      rw [e.isometry.dist_eq]
      exact hdist s₁ hs₁ s₂ hs₂
  }
  have htrace : poly.trace = e '' Q₀.polygon.trace := by
    ext y
    simp only [poly, GeodesicPolygon.trace_def, Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      exact ⟨Q₀.polygon.edgeArc i t, ⟨i, t, ht, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨i, t, ht, rfl⟩, rfl⟩
      exact ⟨i, t, ht, rfl⟩
  have he_angle : ∀ x : P₀, P.coneAngle (e x) = P₀.coneAngle x :=
    fun x ↦ ConvexPolyhedralSphere.isometryEquiv_coneAngle_eq e x
  have he_mem : ∀ x : P₀, e x ∈ P.vertices ↔ x ∈ P₀.vertices := fun x ↦ by
    rw [P.mem_vertices_iff, P₀.mem_vertices_iff, he_angle x]
  have he_curv : ∀ x : P₀, P.curvature (e x) = P₀.curvature x := fun x ↦ by
    rw [ConvexPolyhedralSphere.curvature_def, ConvexPolyhedralSphere.curvature_def, he_angle x]
  {
    numSides := Q₀.numSides
    polygon := poly
    isJordan := by rw [htrace]; exact Q₀.isJordan.image_homeomorph e.toHomeomorph
    posHalf := e '' Q₀.posHalf
    negHalf := e '' Q₀.negHalf
    isClosed_posHalf := e.toHomeomorph.isClosed_image.mpr Q₀.isClosed_posHalf
    isClosed_negHalf := e.toHomeomorph.isClosed_image.mpr Q₀.isClosed_negHalf
    union_eq_univ := by
      rw [← Set.image_union, Q₀.union_eq_univ, Set.image_univ, e.surjective.range_eq]
    inter_eq_trace := by rw [← Set.image_inter e.injective, Q₀.inter_eq_trace, htrace]
    leftAngle := fun y ↦ Q₀.leftAngle (e.symm y)
    rightAngle := fun y ↦ Q₀.rightAngle (e.symm y)
    leftAngle_pos := fun y hy ↦ by
      rw [htrace] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simpa using Q₀.leftAngle_pos x hx
    rightAngle_pos := fun y hy ↦ by
      rw [htrace] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simpa using Q₀.rightAngle_pos x hx
    leftAngle_le_pi := fun y hy ↦ by
      rw [htrace] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simpa using Q₀.leftAngle_le_pi x hx
    rightAngle_le_pi := fun y hy ↦ by
      rw [htrace] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simpa using Q₀.rightAngle_le_pi x hx
    angle_sum := fun y hy ↦ by
      rw [htrace] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simp [he_angle x, Q₀.angle_sum x hx]
    hasConeSectorAngles := fun y hy ↦ by
      rw [htrace] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simpa using hasConeSectorAngles_map_equiv e (Q₀.hasConeSectorAngles x hx)
    posHalf_gauss_bonnet := by
      classical
      have hbij :
          (∑ v ∈ P₀.vertices,
            if v ∈ Q₀.polygon.trace then Real.pi - Q₀.leftAngle v
            else if v ∈ Q₀.posHalf then P₀.curvature v else 0) =
          ∑ w ∈ P.vertices,
            if w ∈ poly.trace then Real.pi - Q₀.leftAngle (e.symm w)
            else if w ∈ e '' Q₀.posHalf then P.curvature w else 0 := by
        refine Finset.sum_bij (fun v _ ↦ e v)
          (fun v hv ↦ (he_mem v).mpr hv)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun w hw ↦ ⟨e.symm w, (he_mem (e.symm w)).mp (by simpa using hw),
            e.apply_symm_apply w⟩)
          (fun v _ ↦ ?_)
        have htr_iff : e v ∈ poly.trace ↔ v ∈ Q₀.polygon.trace := by
          rw [htrace, e.injective.mem_set_image]
        have hpos_iff : e v ∈ e '' Q₀.posHalf ↔ v ∈ Q₀.posHalf :=
          e.injective.mem_set_image
        simp [htr_iff, hpos_iff, he_curv v]
      exact hbij.symm.trans Q₀.posHalf_gauss_bonnet
  }

private lemma transportQuasigeodesic_carrier {P₀ : ConvexPolyhedralSphere.{0}}
    {P : ConvexPolyhedralSphere.{u}} (e : P₀ ≃ᵢ P)
    (Q₀ : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P₀) :
    (transportQuasigeodesic e Q₀).carrier = e '' Q₀.carrier := by
  rw [_root_.PolyhedralSurface.SimpleClosedQuasigeodesic.carrier_def,
    _root_.PolyhedralSurface.SimpleClosedQuasigeodesic.carrier_def]
  ext y
  simp only [transportQuasigeodesic, GeodesicPolygon.trace_def, Set.mem_iUnion, Set.mem_image,
    Set.mem_Icc]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    exact ⟨Q₀.polygon.edgeArc i t, ⟨i, t, ht, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨i, t, ht, rfl⟩, rfl⟩
    exact ⟨i, t, ht, rfl⟩

private lemma transportQuasigeodesic_perimeter {P₀ : ConvexPolyhedralSphere.{0}}
    {P : ConvexPolyhedralSphere.{u}} (e : P₀ ≃ᵢ P)
    (Q₀ : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P₀) :
    (transportQuasigeodesic e Q₀).polygon.perimeter = Q₀.polygon.perimeter := by
  simp [transportQuasigeodesic, GeodesicPolygon.perimeter_def]

private lemma transportQuasigeodesic_leftAngle {P₀ : ConvexPolyhedralSphere.{0}}
    {P : ConvexPolyhedralSphere.{u}} (e : P₀ ≃ᵢ P)
    (Q₀ : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P₀) (y : P) :
    (transportQuasigeodesic e Q₀).leftAngle y = Q₀.leftAngle (e.symm y) := by
  rfl

private lemma transportQuasigeodesic_rightAngle {P₀ : ConvexPolyhedralSphere.{0}}
    {P : ConvexPolyhedralSphere.{u}} (e : P₀ ≃ᵢ P)
    (Q₀ : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P₀) (y : P) :
    (transportQuasigeodesic e Q₀).rightAngle y = Q₀.rightAngle (e.symm y) := by
  rfl

/-- **Double-Chord Simple Closed Quasigeodesics on Doubly-Covered Planar Polytopes** (A. D.
Alexandrov, *Convex Polyhedra*, Springer-Verlag, Berlin, 2005 [1950], Chapter 1; A. V. Pogorelov,
*Extrinsic Geometry of Convex Surfaces*, American Mathematical Society, 1973, Chapter II; E. D.
Demaine and J. O'Rourke, *Geometric Folding Algorithms*, Cambridge University Press, 2007,
Chapter 24):

Let `K₂` be a planar convex polytope with nonempty interior, realized by `f : PlanarBodyDouble K₂
≃ᵢ P`, and let `p ≠ q` be boundary points of `K₂` with `openSegment ℝ p.1 q.1 ⊆ interior K₂` whose
orthogonal lines support `K₂` (`∀ x ∈ K₂, ⟪x - p.1, p.1 - q.1⟫ ≤ 0` and
`∀ x ∈ K₂, ⟪x - q.1, q.1 - p.1⟫ ≤ 0`). Then the double chord across the two sheets transports
under `f` to a `SimpleClosedQuasigeodesic P` of perimeter `2 * dist p.1 q.1` with vertex set
`P.vertices ∩ {f (inl p), f (inl q)}`, and whenever `p` (resp. `q`) is the unique point of
`K₂` on its orthogonal supporting line, the left and right angles of `Q` at `f (inl p)` (resp.
`f (inl q)`) are strictly less than $\pi$. -/
theorem planar_double_chord_quasigeodesic
    (K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (hpoly : Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {P : ConvexPolyhedralSphere.{u}} (f : PlanarBodyDouble K₂ ≃ᵢ P)
    (hverts : (P.vertices : Set P) =
      {z : P | ∃ x : (K₂ : Set (EuclideanSpace ℝ (Fin 2))),
        x.1 ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧
        f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
            (isometry_frontierToBody K₂) x) = z})
    (p q : (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hp_fr : p.1 ∈ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hq_fr : q.1 ∈ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hpq : p ≠ q)
    (hopen : openSegment ℝ p.1 q.1 ⊆ interior (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hsupp_p : ∀ x ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))), ⟪x - p.1, p.1 - q.1⟫ ≤ 0)
    (hsupp_q : ∀ x ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))), ⟪x - q.1, q.1 - p.1⟫ ≤ 0) :
    ∃ Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P,
      Q.carrier = f ''
        (PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂)
          (segment ℝ p.1 q.1) ∪
          PaperLib.Metric.MetricGlue.liftBodySetRight (isometry_frontierToBody K₂)
            (segment ℝ p.1 q.1)) ∧
      Q.polygon.perimeter = 2 * dist p.1 q.1 ∧
      (Q.verticesOn : Set P) = (P.vertices : Set P) ∩
        {f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) p),
         f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
           (isometry_frontierToBody K₂) q)} ∧
      ((∀ x ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))), x ≠ p.1 → ⟪x - p.1, p.1 - q.1⟫ < 0) →
        Q.leftAngle
          (f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
            (isometry_frontierToBody K₂) p)) <
            Real.pi ∧
        Q.rightAngle
          (f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
            (isometry_frontierToBody K₂) p)) <
            Real.pi) ∧
      ((∀ x ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))), x ≠ q.1 → ⟪x - q.1, q.1 - p.1⟫ < 0) →
        Q.leftAngle
          (f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
            (isometry_frontierToBody K₂) q)) <
            Real.pi ∧
        Q.rightAngle
          (f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
            (isometry_frontierToBody K₂) q)) <
            Real.pi) := by
  obtain ⟨P₀, f₀, hverts₀, _⟩ :=
    PlanarBodyDouble.exists_convexPolyhedralSphere K₂ hpoly hint
  obtain ⟨Q₀, hcar₀, hper₀, hvertsQ₀, hsp₀, hsq₀⟩ :=
    PlanarBodyDouble.exists_doubleChord_quasigeodesic K₂ hpoly hint f₀ hverts₀ p q
      hp_fr hq_fr hpq hopen hsupp_p hsupp_q
  let e : P₀ ≃ᵢ P := f₀.symm.trans f
  have he_comp : ∀ z : PlanarBodyDouble K₂, e (f₀ z) = f z := fun z ↦ by
    simp [e]
  refine ⟨transportQuasigeodesic e Q₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [transportQuasigeodesic_carrier, hcar₀, ← Set.image_comp]
    ext y
    simp [he_comp]
  · rw [transportQuasigeodesic_perimeter, hper₀]
  · ext y
    simp only [Finset.mem_coe,
      _root_.PolyhedralSurface.SimpleClosedQuasigeodesic.mem_verticesOn_iff,
      Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyP, hy_tr⟩
      have hyP_set : y ∈ (P.vertices : Set P) := hyP
      have hyP₀ : e.symm y ∈ (P₀.vertices : Set P₀) := by
        rw [hverts] at hyP_set
        rcases hyP_set with ⟨x, hx, hfx⟩
        rw [hverts₀]
        refine ⟨x, hx, ?_⟩
        rw [← hfx, ← he_comp, e.symm_apply_apply]
      have hy_tr₀ : e.symm y ∈ Q₀.carrier := by
        rw [transportQuasigeodesic_carrier] at hy_tr
        rcases hy_tr with ⟨z, hz, rfl⟩
        simpa using hz
      have hmem₀ : e.symm y ∈ (Q₀.verticesOn : Set P₀) :=
        Q₀.mem_verticesOn_iff.mpr ⟨hyP₀, hy_tr₀⟩
      rw [hvertsQ₀] at hmem₀
      refine ⟨hyP, ?_⟩
      rcases hmem₀.2 with hEq | hEq
      · left
        have := congrArg e hEq
        simpa [he_comp] using this
      · right
        have := congrArg e hEq
        simpa [he_comp] using this
    · rintro ⟨hyP, hEq | hEq⟩
      · refine ⟨hyP, ?_⟩
        have hz_tr : f₀ (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
            (isometry_frontierToBody K₂) p) ∈ Q₀.carrier := by
          rw [hcar₀]
          exact ⟨_, Or.inl ((PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff
            (isometry_frontierToBody K₂)).mpr ⟨p, left_mem_segment ℝ p.1 q.1, rfl⟩), rfl⟩
        rw [transportQuasigeodesic_carrier, hEq, ← he_comp]
        exact ⟨_, hz_tr, rfl⟩
      · refine ⟨hyP, ?_⟩
        have hz_tr : f₀ (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
            (isometry_frontierToBody K₂) q) ∈ Q₀.carrier := by
          rw [hcar₀]
          exact ⟨_, Or.inl ((PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff
            (isometry_frontierToBody K₂)).mpr ⟨q, right_mem_segment ℝ p.1 q.1, rfl⟩), rfl⟩
        rw [transportQuasigeodesic_carrier, hEq, ← he_comp]
        exact ⟨_, hz_tr, rfl⟩
  · intro hp_strict
    rw [transportQuasigeodesic_leftAngle, transportQuasigeodesic_rightAngle, ← he_comp,
      e.symm_apply_apply]
    exact hsp₀ hp_strict
  · intro hq_strict
    rw [transportQuasigeodesic_leftAngle, transportQuasigeodesic_rightAngle, ← he_comp,
      e.symm_apply_apply]
    exact hsq₀ hq_strict

/-- **Inscribed Cospherical Sub-Polygon Quasigeodesics on Doubly-Covered $n$-Gons**:

For every $3 \le k \le n$, on the doubly-covered cospherical $n$-gon determined by
`PlanarBodyDouble.cosphericalSubgonAngles n k`, the front-sheet boundary of the inscribed regular
$k$-gon transports to a `SimpleClosedQuasigeodesic P` passing through `k` vertices with both left
and right angles strictly less than $\pi$ at all `k` vertices. Proved under standard Lean axioms as
a specialization of `PlanarBodyDouble.exists_regularSubgon_quasigeodesic`. -/
theorem cospherical_subgon_quasigeodesic
    {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (hconv : (PaperLib.Polygon.ofUnitCircleAngles
        (PlanarBodyDouble.cosphericalSubgonAngles n k)).IsStrictlyPosConvex
      stdPlaneOrientation)
    [Nonempty (frontier
      ((hconv.hullConvexBody : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))))]
    {P : ConvexPolyhedralSphere.{u}}
    (f : PlanarBodyDouble hconv.hullConvexBody ≃ᵢ P)
    (hverts : (P.vertices : Set P) =
      {z : P | ∃ x : (hconv.hullConvexBody : Set (EuclideanSpace ℝ (Fin 2))),
        x.1 ∈ ((hconv.hullConvexBody : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧
        f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody hconv.hullConvexBody)
            (isometry_frontierToBody hconv.hullConvexBody) x) = z}) :
    ∃ Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P,
      Q.carrier = f '' PaperLib.Metric.MetricGlue.liftBodySetLeft
        (isometry_frontierToBody hconv.hullConvexBody)
        ((PaperLib.Polygon.ofUnitCircleAngles fun j : Fin k ↦
          PlanarBodyDouble.cosphericalSubgonAngles n k ⟨j.1, lt_of_lt_of_le j.2 hkn⟩).boundary ℝ) ∧
      Q.verticesOn.card = k ∧
      ∀ q ∈ Q.verticesOn, Q.leftAngle q < Real.pi ∧ Q.rightAngle q < Real.pi :=
  PlanarBodyDouble.exists_cosphericalSubgon_quasigeodesic hk hkn hconv f hverts

/-- **Constructive existence of $k$-vertex strictly bi-convex quasigeodesics on $n$-vertex
convex polyhedral spheres**: for every $3 \le k \le n$, instantiating
`alexandrov_planar_double_intrinsic_sphere` and `cospherical_subgon_quasigeodesic` on the
cospherical $n$-gon yields a non-degenerate intrinsic convex polyhedral sphere `P` with
`P.vertices.card = n` carrying a `SimpleClosedQuasigeodesic P` through `k` vertices with both left
and right angles strictly less than $\pi$ at every vertex. -/
theorem exists_cospherical_subgon_quasigeodesic {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    ∃ (P : ConvexPolyhedralSphere.{0})
      (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P),
      P.vertices.card = n ∧
      Q.verticesOn.card = k ∧
      ∀ q ∈ Q.verticesOn, Q.leftAngle q < Real.pi ∧ Q.rightAngle q < Real.pi := by
  have hconv :
      (PaperLib.Polygon.ofUnitCircleAngles
        (PlanarBodyDouble.cosphericalSubgonAngles n k)).IsStrictlyPosConvex
        stdPlaneOrientation :=
    PaperLib.Polygon.isStrictlyPosConvex_ofUnitCircleAngles (le_trans hk hkn)
      (PlanarBodyDouble.strictMono_cosphericalSubgonAngles hk hkn) fun i j ↦ by
        have hi := PlanarBodyDouble.cosphericalSubgonAngles_mem_Ico_two_pi hk hkn i
        have hj := PlanarBodyDouble.cosphericalSubgonAngles_mem_Ico_two_pi hk hkn j
        linarith
  have : Nonempty (frontier
      ((hconv.hullConvexBody : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2)))) :=
    hconv.hullConvexBody.frontier_nonempty.to_subtype
  obtain ⟨P, f, hverts, hpcard⟩ := alexandrov_planar_double_intrinsic_sphere hconv.hullConvexBody
    hconv.isPolytope_hullConvexBody
    ⟨_, by rw [hconv.coe_hullConvexBody]; exact hconv.centroid_mem_interior_hull⟩
  obtain ⟨Q, _, hQcard, hQstrict⟩ := cospherical_subgon_quasigeodesic hk hkn hconv f hverts
  exact ⟨P, Q, hpcard.trans hconv.ncard_extremePoints_hullConvexBody, hQcard, hQstrict⟩

-- Non-degenerate concrete witness `(n, k) = (4, 3)` (strictly interior closing diagonal `k < n`).
example :
    ∃ (P : ConvexPolyhedralSphere.{0})
      (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P),
      P.vertices.card = 4 ∧
      Q.verticesOn.card = 3 ∧
      ∀ q ∈ Q.verticesOn, Q.leftAngle q < Real.pi ∧ Q.rightAngle q < Real.pi :=
  exists_cospherical_subgon_quasigeodesic (by norm_num) (by norm_num)

/-- Every planar convex polytope `K₂` with nonempty interior embeds via
`EuclideanGeometry.planeToSpaceAffineIsometry` as an extrinsic convex polyhedron realizing an
intrinsic `ConvexPolyhedralSphere` `P` globally isometric to `PlanarBodyDouble K₂`. -/
theorem realizesPolyhedralSphere_planarPolytopeToModuli {n : ℕ}
    (K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hpoly : Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hcard : Set.ncard ((K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ) = n) :
    have : Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :=
      K₂.frontier_nonempty.to_subtype
    ∃ (P : ConvexPolyhedralSphere.{0}) (f : PlanarBodyDouble K₂ ≃ᵢ P),
      _root_.PolyhedralSurface.RealizesPolyhedralSphere
        (planarPolytopeToModuli K₂ hpoly hint hcard).1 P ∧
      (P.vertices : Set P) =
        {z : P | ∃ x : (K₂ : Set (EuclideanSpace ℝ (Fin 2))),
          x.1 ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧
          f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
              (isometry_frontierToBody K₂) x) = z} ∧
      P.vertices.card = n := by
  have hfr : Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    K₂.frontier_nonempty.to_subtype
  obtain ⟨P, f, hverts, hpcard⟩ := alexandrov_planar_double_intrinsic_sphere K₂ hpoly hint
  refine ⟨P, f, ?_, hverts, hpcard.trans hcard⟩
  rw [realizesPolyhedralSphere_def]
  right
  refine ⟨?_, planeToSpaceAffineIsometry, K₂, hfr, hpoly, hint, ?_, ?_, ⟨f.symm⟩⟩
  · rw [coe_planarPolytopeToModuli,
      _root_.ConvexBody.finrank_direction_affineSpan_mapAffineIsometry
        planeToSpaceAffineIsometry hint,
      finrank_euclideanSpace, Fintype.card_fin]
  · rw [coe_planarPolytopeToModuli, _root_.ConvexBody.coe_mapAffineIsometry]
  · rw [coe_planarPolytopeToModuli,
      _root_.ConvexBody.ncard_extremePoints_mapAffineIsometry planeToSpaceAffineIsometry K₂,
      hpcard]

/-- **Positive Intrinsic Surface Area of Planar Doubles**: if `K₂` has nonempty interior and
`f : PlanarBodyDouble K₂ ≃ᵢ P` is a global isometry onto an intrinsic convex polyhedral sphere
`P`, then `0 < P.surfaceArea`. -/
theorem surfaceArea_pos_of_isometryEquiv_planarBodyDouble
    (K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {P : ConvexPolyhedralSphere.{u}}
    (f : PlanarBodyDouble K₂ ≃ᵢ P) :
    0 < P.surfaceArea := by
  have hvol_pos :
      0 < (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)))
        (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    lt_of_lt_of_le (isOpen_interior.measure_pos _ hint)
      (MeasureTheory.measure_mono interior_subset)
  have hvol_ne_top :
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)))
        (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ :=
    K₂.isCompact.measure_lt_top.ne
  rw [ConvexPolyhedralSphere.surfaceArea_eq_two_mul_volume_of_planarDouble K₂ f.symm]
  exact mul_pos two_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_ne_top)

private theorem exists_strictlyBiconvex_quasigeodesic_realization_witness {n k : ℕ} (hk : 3 ≤ k)
    (hkn : k ≤ n) :
    ∃ (K : PolyhedronModuliSpace n) (P : ConvexPolyhedralSphere.{0})
      (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P),
      _root_.PolyhedralSurface.RealizesPolyhedralSphere K.1 P ∧
      Q.verticesOn.card = k ∧
      0 < P.surfaceArea ∧
      ∀ q ∈ Q.verticesOn, Q.leftAngle q < Real.pi ∧ Q.rightAngle q < Real.pi := by
  have hconv : (PaperLib.Polygon.ofUnitCircleAngles
      (PlanarBodyDouble.cosphericalSubgonAngles n k)).IsStrictlyPosConvex
      stdPlaneOrientation :=
    PaperLib.Polygon.isStrictlyPosConvex_ofUnitCircleAngles (le_trans hk hkn)
      (PlanarBodyDouble.strictMono_cosphericalSubgonAngles hk hkn) fun i j ↦ by
        have hi := PlanarBodyDouble.cosphericalSubgonAngles_mem_Ico_two_pi hk hkn i
        have hj := PlanarBodyDouble.cosphericalSubgonAngles_mem_Ico_two_pi hk hkn j
        linarith
  let K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)) := hconv.hullConvexBody
  have hpoly : Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    hconv.isPolytope_hullConvexBody
  have hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    ⟨_, by dsimp only [K₂]; rw [hconv.coe_hullConvexBody]; exact hconv.centroid_mem_interior_hull⟩
  have hcard : Set.ncard ((K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ) = n :=
    hconv.ncard_extremePoints_hullConvexBody
  have : Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    K₂.frontier_nonempty.to_subtype
  obtain ⟨P, f, hR, hverts, _⟩ :=
    realizesPolyhedralSphere_planarPolytopeToModuli K₂ hpoly hint hcard
  obtain ⟨Q, _, hcardQ, hstrict⟩ :=
    cospherical_subgon_quasigeodesic hk hkn hconv f hverts
  exact ⟨planarPolytopeToModuli K₂ hpoly hint hcard, P, Q, hR, hcardQ,
    surfaceArea_pos_of_isometryEquiv_planarBodyDouble K₂ hint f, hstrict⟩

-- Compiled non-degenerate planar-double realization witness (`n = k = 4`, unit-circle square)
-- witnessing the joint hypotheses of `doubly_covered_polygon_shortest_quasigeodesic` under
-- standard Lean axioms.
example :
    ∃ (K : PolyhedronModuliSpace 4) (P : ConvexPolyhedralSphere.{0})
      (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P),
      _root_.PolyhedralSurface.RealizesPolyhedralSphere K.1 P ∧
      P.vertices.card = 4 ∧
      0 < P.surfaceArea ∧
      Q.verticesOn.card = 4 ∧
      ∀ q ∈ Q.verticesOn, Q.leftAngle q < Real.pi ∧ Q.rightAngle q < Real.pi := by
  have hconv :
      (PaperLib.Polygon.ofUnitCircleAngles
        (PlanarBodyDouble.cosphericalSubgonAngles 4 4)).IsStrictlyPosConvex
        stdPlaneOrientation :=
    PaperLib.Polygon.isStrictlyPosConvex_ofUnitCircleAngles (by omega)
      (PlanarBodyDouble.strictMono_cosphericalSubgonAngles (by omega) le_rfl)
      fun i j ↦ by
        have hi := PlanarBodyDouble.cosphericalSubgonAngles_mem_Ico_two_pi (n := 4) (k := 4)
          (by omega) le_rfl i
        have hj := PlanarBodyDouble.cosphericalSubgonAngles_mem_Ico_two_pi (n := 4) (k := 4)
          (by omega) le_rfl j
        linarith
  let K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)) := hconv.hullConvexBody
  have hpoly : Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    hconv.isPolytope_hullConvexBody
  have hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    ⟨_, by dsimp only [K₂]; rw [hconv.coe_hullConvexBody]; exact hconv.centroid_mem_interior_hull⟩
  have hcard : Set.ncard ((K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ) = 4 :=
    hconv.ncard_extremePoints_hullConvexBody
  have : Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    K₂.frontier_nonempty.to_subtype
  obtain ⟨P, f, hR, hverts, hpcard⟩ :=
    realizesPolyhedralSphere_planarPolytopeToModuli K₂ hpoly hint hcard
  obtain ⟨Q, _, hQcard, hQstrict⟩ :=
    cospherical_subgon_quasigeodesic (n := 4) (k := 4) (by omega) le_rfl hconv f hverts
  have harea_pos : 0 < P.surfaceArea :=
    surfaceArea_pos_of_isometryEquiv_planarBodyDouble K₂ hint f
  exact ⟨planarPolytopeToModuli K₂ hpoly hint hcard, P, Q, hR, hpcard, harea_pos, hQcard, hQstrict⟩

/-! ### 4. Minimum-Width Perimeter Lower Bound for Planar-Double Quasigeodesics -/

/-- **Minimum-Width Perimeter Lower Bound for Quasigeodesics on Doubly-Covered Planar Polytopes**
(A. V. Pogorelov, *Extrinsic Geometry of Convex Surfaces*, Transl. Math. Monogr., vol. 35,
American Mathematical Society, 1973, Chapter II; A. D. Alexandrov and V. A. Zalgaller,
*Intrinsic Geometry of Surfaces*, American Mathematical Society, 1967):

On the metric double `PlanarBodyDouble K₂` of any planar convex polytope `K₂` with nonempty
interior, every simple closed quasigeodesic `Q` has perimeter at least
`2 * PaperLib.ConvexBody.minimumWidth K₂`. -/
theorem doubly_covered_polygon_shortest_quasigeodesic
    (K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (hpoly : Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {P : ConvexPolyhedralSphere.{u}}
    (hiso : Nonempty (PlanarBodyDouble K₂ ≃ᵢ P))
    (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P) :
    2 * PaperLib.ConvexBody.minimumWidth K₂ ≤ Q.polygon.perimeter := by
  rcases hiso with ⟨f⟩
  exact two_mul_minimumWidth_le_perimeter_of_isometryEquiv_planarBodyDouble K₂ hpoly hint f Q

end PolyhedralSurface

end PaperLib
