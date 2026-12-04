module

public import PaperLib.Combinatorics.SimpleGraph.IntervalDistance.Basic
public import PaperLib.Geometry.SpherePacking.PlanarHexCovering

/-!
# Isbell's Hexagonal 7-Coloring of the Euclidean Plane

This module formalizes John Isbell's classic 7-coloring of the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` using a regular hexagonal lattice of minimal spacing `√3 / 2`
(hexagonal tile diameter `1` and same-color inter-tile separation strictly exceeding `√7 / 2`).
Every Voronoi cell is broken cleanly on its boundary via the lexicographic order on integer
lattice coordinates, yielding an explicit proper 7-coloring of `intervalDistGraph ℝ² 1 (√7 / 2)`
and hence of `unitDistGraph ℝ²` as well as symmetric interval-distance graphs.

## Main declarations

- **Scaled hexagonal lattice & lexicographic Voronoi cell**:
  `PaperLib.EuclideanGeometry.isbellLatticePoint`,
  `PaperLib.EuclideanGeometry.isbellLatticePoint_def`,
  `PaperLib.EuclideanGeometry.isbellLatticePoint_apply_zero`,
  `PaperLib.EuclideanGeometry.isbellLatticePoint_apply_one`,
  `PaperLib.EuclideanGeometry.isbellLatticePoint_zero`,
  `PaperLib.EuclideanGeometry.isbellLatticePoint_add`,
  `PaperLib.EuclideanGeometry.isbellLatticePoint_neg`,
  `PaperLib.EuclideanGeometry.isbellLatticePoint_sub`,
  `PaperLib.EuclideanGeometry.norm_sq_isbellLatticePoint`,
  `PaperLib.EuclideanGeometry.isbellLatticePoint_injective`,
  `PaperLib.EuclideanGeometry.exists_isbellLatticePoint_dist_le_half`,
  `PaperLib.EuclideanGeometry.isbellSearchBound`,
  `PaperLib.EuclideanGeometry.isbellSearchBound_def`,
  `PaperLib.EuclideanGeometry.isbellSearchRect`,
  `PaperLib.EuclideanGeometry.isbellSearchRect_def`,
  `PaperLib.EuclideanGeometry.isbellSearchRect_nonempty`,
  `PaperLib.EuclideanGeometry.mem_isbellSearchRect_of_dist_le_one`,
  `PaperLib.EuclideanGeometry.isbellMinimizers`,
  `PaperLib.EuclideanGeometry.isbellMinimizers_def`,
  `PaperLib.EuclideanGeometry.mem_isbellMinimizers_iff`,
  `PaperLib.EuclideanGeometry.isbellMinimizers_nonempty`,
  `PaperLib.EuclideanGeometry.isbellCell`,
  `PaperLib.EuclideanGeometry.isbellCell_def`,
  `PaperLib.EuclideanGeometry.isbellCell_dist_le_half`,
  `PaperLib.EuclideanGeometry.isbellCell_spec`,
  `PaperLib.EuclideanGeometry.isbellCell_eq_of_spec`,
  `PaperLib.EuclideanGeometry.isbellCell_add`,
  `PaperLib.EuclideanGeometry.isbellCell_sub`,
  `PaperLib.EuclideanGeometry.isbellCell_isbellLatticePoint`.
- **Isbell's 7-coloring and metric separation**:
  `PaperLib.EuclideanGeometry.isbellColoring`,
  `PaperLib.EuclideanGeometry.isbellColoring_def`,
  `PaperLib.EuclideanGeometry.isbellColoring_eq_iff`,
  `PaperLib.EuclideanGeometry.dist_lt_one_of_isbellCell_eq`,
  `PaperLib.EuclideanGeometry.sqrt_seven_div_two_lt_dist_of_isbellColoring_eq`,
  `PaperLib.EuclideanGeometry.isbellColoring_proper`,
  `PaperLib.EuclideanGeometry.isbellColoring_notMem_Icc`.
- **Planar interval-distance and unit-distance colorability**:
  `PaperLib.SimpleGraph.isbellPlanarColoring`,
  `PaperLib.SimpleGraph.isbellPlanarColoring_def`,
  `PaperLib.SimpleGraph.isbellPlanarColoring_apply`,
  `PaperLib.SimpleGraph.colorable_seven_intervalDistGraph_plane_isbell`,
  `PaperLib.SimpleGraph.colorable_seven_intervalDistGraph_plane`,
  `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_plane_le_seven`,
  `PaperLib.SimpleGraph.colorable_seven_intervalDistGraph_plane_sym`,
  `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_plane_sym_le_seven`,
  `PaperLib.SimpleGraph.colorable_seven_unitDistGraph_plane`,
  `PaperLib.SimpleGraph.chromaticNumber_unitDistGraph_plane_le_seven`.

## References

- G. Exoo and D. Ismailescu, *The Chromatic Number of the Plane is At Least 5: A New Proof*,
  Discrete & Computational Geometry (2020), doi:10.1007/s00454-019-00058-1.
- S. Shelah and A. Soifer, *Axiom of choice and chromatic number of the plane*,
  Journal of Combinatorial Theory, Series A (2003), doi:10.1016/s0097-3165(03)00102-x.
- P. Erdős, R. L. Graham, P. Montgomery, B. L. Rothschild, J. Spencer, and E. G. Straus,
  *Euclidean Ramsey theorems. I*, Journal of Combinatorial Theory, Series A (1973),
  doi:10.1016/0097-3165(73)90011-3.
- A. Soifer, *The Mathematical Coloring Book*, Springer (2009),
  doi:10.1007/978-0-387-74642-5.
- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC (2008),
  doi:10.1201/9780429438868.
-/

public section

namespace PaperLib

namespace EuclideanGeometry

open _root_.EuclideanGeometry (scaledPlanarHexMatrix euclideanLatticePoint
  euclideanLatticePoint_scaledPlanarHexMatrix_apply_zero
  euclideanLatticePoint_scaledPlanarHexMatrix_apply_one
  det_scaledPlanarHexMatrix_ne_zero euclideanLatticePoint_injective
  exists_mem_scaledPlanarHexLattice_dist_le mem_scaledPlanarHexLattice_iff)

/-! ### Scaled hexagonal lattice and lexicographic Voronoi cell -/

section IsbellLattice

/-- Lattice point of the planar hexagonal lattice scaled to minimal vector length `√3 / 2`,
indexed by integer lattice coordinates `p : ℤ × ℤ`. -/
noncomputable def isbellLatticePoint (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  euclideanLatticePoint (scaledPlanarHexMatrix (Real.sqrt 3 / 2)) ![p.1, p.2]

/-- Definitional expansion of `PaperLib.EuclideanGeometry.isbellLatticePoint`. -/
theorem isbellLatticePoint_def (p : ℤ × ℤ) :
    isbellLatticePoint p =
      euclideanLatticePoint (scaledPlanarHexMatrix (Real.sqrt 3 / 2)) ![p.1, p.2] := by
  rfl

/-- First Euclidean coordinate of `PaperLib.EuclideanGeometry.isbellLatticePoint`. -/
@[simp, grind =]
theorem isbellLatticePoint_apply_zero (p : ℤ × ℤ) :
    isbellLatticePoint p 0 =
      Real.sqrt 3 / 2 * (p.1 : ℝ) + Real.sqrt 3 / 4 * (p.2 : ℝ) := by
  rw [isbellLatticePoint_def, euclideanLatticePoint_scaledPlanarHexMatrix_apply_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Second Euclidean coordinate of `PaperLib.EuclideanGeometry.isbellLatticePoint`. -/
@[simp, grind =]
theorem isbellLatticePoint_apply_one (p : ℤ × ℤ) :
    isbellLatticePoint p 1 = (3 / 4 : ℝ) * (p.2 : ℝ) := by
  rw [isbellLatticePoint_def, euclideanLatticePoint_scaledPlanarHexMatrix_apply_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- The lattice origin `isbellLatticePoint (0, 0)` equals `0`. -/
@[simp, grind =]
theorem isbellLatticePoint_zero : isbellLatticePoint (0, 0) = 0 := by
  ext i
  fin_cases i <;> simp

/-- Additivity of `PaperLib.EuclideanGeometry.isbellLatticePoint` in integer coordinates. -/
theorem isbellLatticePoint_add (p q : ℤ × ℤ) :
    isbellLatticePoint (p.1 + q.1, p.2 + q.2) =
      isbellLatticePoint p + isbellLatticePoint q := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Negation compatibility of `PaperLib.EuclideanGeometry.isbellLatticePoint`. -/
theorem isbellLatticePoint_neg (p : ℤ × ℤ) :
    isbellLatticePoint (-p.1, -p.2) = -isbellLatticePoint p := by
  ext i
  fin_cases i <;> simp
  ring

/-- Subtraction compatibility of `PaperLib.EuclideanGeometry.isbellLatticePoint`. -/
theorem isbellLatticePoint_sub (p q : ℤ × ℤ) :
    isbellLatticePoint (p.1 - q.1, p.2 - q.2) =
      isbellLatticePoint p - isbellLatticePoint q := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Exact squared norm formula
`‖isbellLatticePoint (m, n)‖ ^ 2 = (3 / 4) * (m ^ 2 + m * n + n ^ 2)`. -/
theorem norm_sq_isbellLatticePoint (p : ℤ × ℤ) :
    ‖isbellLatticePoint p‖ ^ 2 =
      (3 / 4 : ℝ) * ((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) := by
  rw [_root_.EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [isbellLatticePoint_apply_zero, isbellLatticePoint_apply_one,
    Real.norm_eq_abs, sq_abs]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- `PaperLib.EuclideanGeometry.isbellLatticePoint` is injective. -/
theorem isbellLatticePoint_injective : Function.Injective isbellLatticePoint := by
  intro p q hpq
  have hdet : (scaledPlanarHexMatrix (Real.sqrt 3 / 2)).det ≠ 0 := by
    refine det_scaledPlanarHexMatrix_ne_zero ?_
    positivity
  have hz := euclideanLatticePoint_injective hdet hpq
  exact Prod.ext (congrFun hz 0) (congrFun hz 1)

/-- Covering-radius bound: every point `x : ℝ²` lies within distance `1 / 2` of some
`isbellLatticePoint p`. -/
theorem exists_isbellLatticePoint_dist_le_half (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ p : ℤ × ℤ, dist x (isbellLatticePoint p) ≤ 1 / 2 := by
  have hd : 0 < Real.sqrt 3 / 2 := by positivity
  obtain ⟨v, hv, hdist⟩ := exists_mem_scaledPlanarHexLattice_dist_le hd x
  obtain ⟨z, rfl⟩ := mem_scaledPlanarHexLattice_iff.mp hv
  refine ⟨(z 0, z 1), ?_⟩
  have hz : ![z 0, z 1] = z := by
    ext i
    fin_cases i <;> rfl
  rw [isbellLatticePoint_def, hz]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hhalf : Real.sqrt 3 / 2 / Real.sqrt 3 = 1 / 2 := by field_simp [h3]
  rwa [hhalf] at hdist

/-- Integer search radius `⌈2 * (‖x‖ + 1)⌉` enclosing all lattice coordinates within distance
`1` of `x`. -/
noncomputable def isbellSearchBound (x : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  ⌈2 * (‖x‖ + 1)⌉

/-- Definitional expansion of `PaperLib.EuclideanGeometry.isbellSearchBound`. -/
theorem isbellSearchBound_def (x : EuclideanSpace ℝ (Fin 2)) :
    isbellSearchBound x = ⌈2 * (‖x‖ + 1)⌉ := by
  rfl

/-- Finite square lattice search rectangle `Icc (-M) M ×ˢ Icc (-M) M` for
`M = isbellSearchBound x`. -/
noncomputable def isbellSearchRect (x : EuclideanSpace ℝ (Fin 2)) : Finset (ℤ × ℤ) :=
  Finset.Icc (-isbellSearchBound x) (isbellSearchBound x) ×ˢ
    Finset.Icc (-isbellSearchBound x) (isbellSearchBound x)

/-- Definitional expansion of `PaperLib.EuclideanGeometry.isbellSearchRect`. -/
theorem isbellSearchRect_def (x : EuclideanSpace ℝ (Fin 2)) :
    isbellSearchRect x =
      Finset.Icc (-isbellSearchBound x) (isbellSearchBound x) ×ˢ
        Finset.Icc (-isbellSearchBound x) (isbellSearchBound x) := by
  rfl

private lemma zero_le_isbellSearchBound (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ isbellSearchBound x := by
  rw [isbellSearchBound_def]
  have h0 : (0 : ℝ) ≤ 2 * (‖x‖ + 1) := by positivity
  have hceil : (0 : ℝ) ≤ (⌈2 * (‖x‖ + 1)⌉ : ℝ) := h0.trans (Int.le_ceil _)
  exact_mod_cast hceil

/-- The finite search rectangle `PaperLib.EuclideanGeometry.isbellSearchRect x` is nonempty
(it contains `(0, 0)`). -/
theorem isbellSearchRect_nonempty (x : EuclideanSpace ℝ (Fin 2)) :
    (isbellSearchRect x).Nonempty := by
  have hM : 0 ≤ isbellSearchBound x := zero_le_isbellSearchBound x
  refine ⟨(0, 0), ?_⟩
  rw [isbellSearchRect_def, Finset.mem_product]
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, hM⟩, Finset.mem_Icc.mpr ⟨by omega, hM⟩⟩

/-- Every lattice coordinate `p : ℤ × ℤ` within distance `1` of `x` lies inside the finite
rectangle `PaperLib.EuclideanGeometry.isbellSearchRect x`. -/
theorem mem_isbellSearchRect_of_dist_le_one {x : EuclideanSpace ℝ (Fin 2)} {p : ℤ × ℤ}
    (hp : dist x (isbellLatticePoint p) ≤ 1) : p ∈ isbellSearchRect x := by
  have hnorm : ‖isbellLatticePoint p‖ ≤ ‖x‖ + 1 := by
    calc
      ‖isbellLatticePoint p‖ = ‖(isbellLatticePoint p - x) + x‖ := by abel_nf
      _ ≤ ‖isbellLatticePoint p - x‖ + ‖x‖ := norm_add_le _ _
      _ = dist x (isbellLatticePoint p) + ‖x‖ := by rw [dist_comm, dist_eq_norm]
      _ ≤ 1 + ‖x‖ := by linarith
      _ = ‖x‖ + 1 := by ring
  have hsq : ‖isbellLatticePoint p‖ ^ 2 ≤ (‖x‖ + 1) ^ 2 := by
    nlinarith [norm_nonneg (isbellLatticePoint p), norm_nonneg x]
  have hform := norm_sq_isbellLatticePoint p
  have hp1_sq : (p.1 : ℝ) ^ 2 ≤ (2 * (‖x‖ + 1)) ^ 2 := by
    have hlow : (1 / 4 : ℝ) * (p.1 : ℝ) ^ 2 ≤ ‖isbellLatticePoint p‖ ^ 2 := by
      rw [hform]
      nlinarith [sq_nonneg ((p.1 : ℝ) / 2 + (p.2 : ℝ)), sq_nonneg (p.1 : ℝ)]
    nlinarith
  have hp2_sq : (p.2 : ℝ) ^ 2 ≤ (2 * (‖x‖ + 1)) ^ 2 := by
    have hlow : (1 / 4 : ℝ) * (p.2 : ℝ) ^ 2 ≤ ‖isbellLatticePoint p‖ ^ 2 := by
      rw [hform]
      nlinarith [sq_nonneg ((p.1 : ℝ) + (p.2 : ℝ) / 2), sq_nonneg (p.2 : ℝ)]
    nlinarith
  have hM : 2 * (‖x‖ + 1) ≤ (isbellSearchBound x : ℝ) := by
    rw [isbellSearchBound_def]
    exact Int.le_ceil _
  have h0 : 0 ≤ 2 * (‖x‖ + 1) := by positivity
  have hp1_le : (p.1 : ℝ) ≤ (isbellSearchBound x : ℝ) := by
    nlinarith
  have hp1_ge : -(isbellSearchBound x : ℝ) ≤ (p.1 : ℝ) := by
    nlinarith
  have hp2_le : (p.2 : ℝ) ≤ (isbellSearchBound x : ℝ) := by
    nlinarith
  have hp2_ge : -(isbellSearchBound x : ℝ) ≤ (p.2 : ℝ) := by
    nlinarith
  rw [isbellSearchRect_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨⟨by exact_mod_cast hp1_ge, by exact_mod_cast hp1_le⟩,
    ⟨by exact_mod_cast hp2_ge, by exact_mod_cast hp2_le⟩⟩

/-- Finite set of lattice coordinates in `isbellSearchRect x` minimizing
`dist x (isbellLatticePoint p) ^ 2`. -/
noncomputable def isbellMinimizers (x : EuclideanSpace ℝ (Fin 2)) : Finset (ℤ × ℤ) :=
  @Finset.filter (ℤ × ℤ)
    (fun p ↦ ∀ q ∈ isbellSearchRect x,
      dist x (isbellLatticePoint p) ^ 2 ≤ dist x (isbellLatticePoint q) ^ 2)
    (Classical.decPred _) (isbellSearchRect x)

/-- Definitional expansion of `PaperLib.EuclideanGeometry.isbellMinimizers`. -/
theorem isbellMinimizers_def (x : EuclideanSpace ℝ (Fin 2)) :
    isbellMinimizers x =
      @Finset.filter (ℤ × ℤ)
        (fun p ↦ ∀ q ∈ isbellSearchRect x,
          dist x (isbellLatticePoint p) ^ 2 ≤ dist x (isbellLatticePoint q) ^ 2)
        (Classical.decPred _) (isbellSearchRect x) := by
  rfl

/-- Membership characterization for `PaperLib.EuclideanGeometry.isbellMinimizers`. -/
@[grind =]
theorem mem_isbellMinimizers_iff {x : EuclideanSpace ℝ (Fin 2)} {p : ℤ × ℤ} :
    p ∈ isbellMinimizers x ↔
      p ∈ isbellSearchRect x ∧ ∀ q ∈ isbellSearchRect x,
        dist x (isbellLatticePoint p) ^ 2 ≤ dist x (isbellLatticePoint q) ^ 2 := by
  rw [isbellMinimizers_def]
  exact @Finset.mem_filter (ℤ × ℤ)
    (fun p ↦ ∀ q ∈ isbellSearchRect x,
      dist x (isbellLatticePoint p) ^ 2 ≤ dist x (isbellLatticePoint q) ^ 2)
    (Classical.decPred _) (isbellSearchRect x) p

/-- `PaperLib.EuclideanGeometry.isbellMinimizers x` is nonempty. -/
theorem isbellMinimizers_nonempty (x : EuclideanSpace ℝ (Fin 2)) :
    (isbellMinimizers x).Nonempty := by
  obtain ⟨p, hp, hmin⟩ := (isbellSearchRect x).exists_min_image
    (fun p ↦ dist x (isbellLatticePoint p) ^ 2) (isbellSearchRect_nonempty x)
  exact ⟨p, mem_isbellMinimizers_iff.mpr ⟨hp, hmin⟩⟩

/-- Canonical Voronoi cell index `isbellCell x : ℤ × ℤ`, defined as the lexicographically minimum
pair `(p.1, p.2)` minimizing `dist x (isbellLatticePoint p) ^ 2` over `isbellSearchRect x`. -/
noncomputable def isbellCell (x : EuclideanSpace ℝ (Fin 2)) : ℤ × ℤ :=
  ofLex (((isbellMinimizers x).image toLex).min'
    ((isbellMinimizers_nonempty x).image toLex))

/-- Definitional expansion of `PaperLib.EuclideanGeometry.isbellCell`. -/
theorem isbellCell_def (x : EuclideanSpace ℝ (Fin 2)) :
    isbellCell x = ofLex (((isbellMinimizers x).image toLex).min'
      ((isbellMinimizers_nonempty x).image toLex)) := by
  rfl

private lemma isbellCell_mem_isbellMinimizers (x : EuclideanSpace ℝ (Fin 2)) :
    isbellCell x ∈ isbellMinimizers x := by
  have hmem : toLex (isbellCell x) ∈ (isbellMinimizers x).image toLex := by
    rw [isbellCell_def, toLex_ofLex]
    exact Finset.min'_mem ((isbellMinimizers x).image toLex)
      ((isbellMinimizers_nonempty x).image toLex)
  obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
  exact (toLex.injective hp_eq) ▸ hp

private lemma isbellCell_lex_le_of_mem {x : EuclideanSpace ℝ (Fin 2)} {q : ℤ × ℤ}
    (hq : q ∈ isbellMinimizers x) : toLex (isbellCell x) ≤ toLex q := by
  rw [isbellCell_def, toLex_ofLex]
  exact Finset.min'_le ((isbellMinimizers x).image toLex) (toLex q) (Finset.mem_image_of_mem _ hq)

/-- Every point `x : ℝ²` lies within distance `1 / 2` of its assigned cell center
`isbellLatticePoint (isbellCell x)`. -/
theorem isbellCell_dist_le_half (x : EuclideanSpace ℝ (Fin 2)) :
    dist x (isbellLatticePoint (isbellCell x)) ≤ 1 / 2 := by
  obtain ⟨p, hp⟩ := exists_isbellLatticePoint_dist_le_half x
  have hp_rect : p ∈ isbellSearchRect x :=
    mem_isbellSearchRect_of_dist_le_one (hp.trans (by norm_num))
  have hmin := (mem_isbellMinimizers_iff.mp (isbellCell_mem_isbellMinimizers x)).2 p hp_rect
  have hsq : dist x (isbellLatticePoint (isbellCell x)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    nlinarith [dist_nonneg (x := x) (y := isbellLatticePoint p)]
  nlinarith [dist_nonneg (x := x) (y := isbellLatticePoint (isbellCell x))]

/-- Universal lexicographic Voronoi optimality of `PaperLib.EuclideanGeometry.isbellCell`:
for every `q : ℤ × ℤ`, `isbellCell x` minimizes distance to `x`, and strictly beats every
lexicographically smaller `q`. -/
theorem isbellCell_spec (x : EuclideanSpace ℝ (Fin 2)) (q : ℤ × ℤ) :
    dist x (isbellLatticePoint (isbellCell x)) ≤ dist x (isbellLatticePoint q) ∧
      ((q.1 < (isbellCell x).1 ∨ (q.1 = (isbellCell x).1 ∧ q.2 < (isbellCell x).2)) →
        dist x (isbellLatticePoint (isbellCell x)) < dist x (isbellLatticePoint q)) := by
  have hhalf := isbellCell_dist_le_half x
  by_cases hq1 : 1 < dist x (isbellLatticePoint q)
  · have hlt : dist x (isbellLatticePoint (isbellCell x)) < dist x (isbellLatticePoint q) := by
      linarith
    exact ⟨hlt.le, fun _ ↦ hlt⟩
  · push Not at hq1
    have hq_rect : q ∈ isbellSearchRect x := mem_isbellSearchRect_of_dist_le_one hq1
    have hcell_mem := mem_isbellMinimizers_iff.mp (isbellCell_mem_isbellMinimizers x)
    have hsq_le : dist x (isbellLatticePoint (isbellCell x)) ^ 2 ≤
        dist x (isbellLatticePoint q) ^ 2 :=
      hcell_mem.2 q hq_rect
    have hle : dist x (isbellLatticePoint (isbellCell x)) ≤ dist x (isbellLatticePoint q) := by
      nlinarith [dist_nonneg (x := x) (y := isbellLatticePoint (isbellCell x)),
        dist_nonneg (x := x) (y := isbellLatticePoint q)]
    refine ⟨hle, fun hlex ↦ ?_⟩
    have hlt_lex : toLex q < toLex (isbellCell x) := Prod.Lex.toLex_lt_toLex.mpr hlex
    by_contra hnotlt
    have heq : dist x (isbellLatticePoint q) = dist x (isbellLatticePoint (isbellCell x)) :=
      le_antisymm (not_lt.mp hnotlt) hle
    have hq_min : q ∈ isbellMinimizers x := by
      refine mem_isbellMinimizers_iff.mpr ⟨hq_rect, fun r hr ↦ ?_⟩
      rw [heq]
      exact hcell_mem.2 r hr
    have hle_lex := isbellCell_lex_le_of_mem hq_min
    exact (not_le_of_gt hlt_lex) hle_lex

/-- Uniqueness characterization of `PaperLib.EuclideanGeometry.isbellCell`: any `p : ℤ × ℤ`
satisfying the lexicographic Voronoi optimality specification equals `isbellCell x`. -/
theorem isbellCell_eq_of_spec {x : EuclideanSpace ℝ (Fin 2)} {p : ℤ × ℤ}
    (hle : ∀ q : ℤ × ℤ, dist x (isbellLatticePoint p) ≤ dist x (isbellLatticePoint q))
    (hlt : ∀ q : ℤ × ℤ, (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) →
      dist x (isbellLatticePoint p) < dist x (isbellLatticePoint q)) :
    isbellCell x = p := by
  rcases lt_trichotomy (toLex (isbellCell x)) (toLex p) with h | h | h
  · have hstrict := hlt (isbellCell x) (Prod.Lex.toLex_lt_toLex.mp h)
    have hweak := (isbellCell_spec x p).1
    linarith
  · exact toLex.injective h
  · have hstrict := (isbellCell_spec x p).2 (Prod.Lex.toLex_lt_toLex.mp h)
    have hweak := hle (isbellCell x)
    linarith

/-- Translation equivariance of `PaperLib.EuclideanGeometry.isbellCell` under lattice shifts. -/
theorem isbellCell_add (x : EuclideanSpace ℝ (Fin 2)) (q : ℤ × ℤ) :
    isbellCell (x + isbellLatticePoint q) = ((isbellCell x).1 + q.1, (isbellCell x).2 + q.2) := by
  have hdist1 : dist (x + isbellLatticePoint q)
      (isbellLatticePoint ((isbellCell x).1 + q.1, (isbellCell x).2 + q.2)) =
      dist x (isbellLatticePoint (isbellCell x)) := by
    rw [isbellLatticePoint_add, dist_add_right]
  have hdist2 : ∀ r : ℤ × ℤ, dist (x + isbellLatticePoint q) (isbellLatticePoint r) =
      dist x (isbellLatticePoint (r.1 - q.1, r.2 - q.2)) := fun r ↦ by
    rw [dist_eq_norm, dist_eq_norm, isbellLatticePoint_sub]
    congr 1
    abel
  refine isbellCell_eq_of_spec (fun r ↦ ?_) (fun r hlex ↦ ?_)
  · rw [hdist1, hdist2 r]
    exact (isbellCell_spec x (r.1 - q.1, r.2 - q.2)).1
  · rw [hdist1, hdist2 r]
    refine (isbellCell_spec x (r.1 - q.1, r.2 - q.2)).2 ?_
    omega

/-- Subtraction equivariance of `PaperLib.EuclideanGeometry.isbellCell` under lattice shifts. -/
theorem isbellCell_sub (x : EuclideanSpace ℝ (Fin 2)) (q : ℤ × ℤ) :
    isbellCell (x - isbellLatticePoint q) = ((isbellCell x).1 - q.1, (isbellCell x).2 - q.2) := by
  have heq : x - isbellLatticePoint q = x + isbellLatticePoint (-q.1, -q.2) := by
    rw [isbellLatticePoint_neg, sub_eq_add_neg]
  rw [heq, isbellCell_add]
  ext <;> simp <;> ring

/-- Every lattice point `isbellLatticePoint p` lies in its own cell `p`. -/
@[simp, grind =]
theorem isbellCell_isbellLatticePoint (p : ℤ × ℤ) :
    isbellCell (isbellLatticePoint p) = p := by
  refine isbellCell_eq_of_spec (fun q ↦ ?_) (fun q hlex ↦ ?_)
  · rw [dist_self]
    exact dist_nonneg
  · rw [dist_self, dist_pos]
    intro hne
    have hqp : q = p := isbellLatticePoint_injective hne.symm
    rw [hqp] at hlex
    omega

end IsbellLattice

/-! ### Isbell's 7-coloring, within-tile diameter, and inter-tile separation -/

section IsbellColoring

/-- Isbell's 7-coloring of the Euclidean plane: assigns `(m - 2 * n) mod 7` in `Fin 7` where
`(m, n) = isbellCell x`. -/
noncomputable def isbellColoring (x : EuclideanSpace ℝ (Fin 2)) : Fin 7 :=
  ⟨(((isbellCell x).1 - 2 * (isbellCell x).2 : ℤ) : ZMod 7).val, ZMod.val_lt _⟩

/-- Definitional expansion of `PaperLib.EuclideanGeometry.isbellColoring`. -/
theorem isbellColoring_def (x : EuclideanSpace ℝ (Fin 2)) :
    isbellColoring x =
      ⟨(((isbellCell x).1 - 2 * (isbellCell x).2 : ℤ) : ZMod 7).val, ZMod.val_lt _⟩ := by
  rfl

/-- Characterization of equal colors under `PaperLib.EuclideanGeometry.isbellColoring`: two
points receive the same color iff `7` divides `(m₂ - m₁) - 2 * (n₂ - n₁)` for their cell
centers `(m₁, n₁)` and `(m₂, n₂)`. -/
theorem isbellColoring_eq_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    isbellColoring x = isbellColoring y ↔
      ((7 : ℤ) ∣ ((isbellCell y).1 - (isbellCell x).1) -
        2 * ((isbellCell y).2 - (isbellCell x).2)) := by
  rw [isbellColoring_def, isbellColoring_def, Fin.ext_iff]
  dsimp only
  rw [(ZMod.val_injective 7).eq_iff, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have heq : ((isbellCell y).1 - 2 * (isbellCell y).2) -
      ((isbellCell x).1 - 2 * (isbellCell x).2) =
      ((isbellCell y).1 - (isbellCell x).1) - 2 * ((isbellCell y).2 - (isbellCell x).2) := by
    ring
  rw [heq]
  norm_num

private lemma inner_isbellLatticePoint_eq {x : EuclideanSpace ℝ (Fin 2)} {q : ℤ × ℤ} :
    inner ℝ x (isbellLatticePoint q) =
      (Real.sqrt 3 / 2 * (q.1 : ℝ) + Real.sqrt 3 / 4 * (q.2 : ℝ)) * x 0 +
        (3 / 4 : ℝ) * (q.2 : ℝ) * x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, isbellLatticePoint_apply_zero,
    isbellLatticePoint_apply_one]

private lemma inner_isbellLatticePoint_le_of_isbellCell_zero
    {x : EuclideanSpace ℝ (Fin 2)} (hx : isbellCell x = (0, 0))
    {q : ℤ × ℤ} (hq : q.1 ^ 2 + q.1 * q.2 + q.2 ^ 2 = 1) :
    inner ℝ x (isbellLatticePoint q) ≤ 3 / 8 := by
  have hnorm_q : ‖isbellLatticePoint q‖ ^ 2 = 3 / 4 := by
    rw [norm_sq_isbellLatticePoint]
    have hq' : (q.1 : ℝ) ^ 2 + (q.1 : ℝ) * (q.2 : ℝ) + (q.2 : ℝ) ^ 2 = 1 := by exact_mod_cast hq
    rw [hq']
    ring
  have hdist := (isbellCell_spec x q).1
  rw [hx, isbellLatticePoint_zero] at hdist
  have hsq : ‖x‖ ^ 2 ≤ ‖x - isbellLatticePoint q‖ ^ 2 := by
    rw [← dist_zero_right x, ← dist_eq_norm]
    nlinarith [dist_nonneg (x := x) (y := 0), dist_nonneg (x := x) (y := isbellLatticePoint q)]
  rw [norm_sub_sq_real, hnorm_q] at hsq
  linarith

private lemma inner_isbellLatticePoint_lt_of_isbellCell_zero
    {x : EuclideanSpace ℝ (Fin 2)} (hx : isbellCell x = (0, 0))
    {q : ℤ × ℤ} (hq : q.1 ^ 2 + q.1 * q.2 + q.2 ^ 2 = 1)
    (hlex : q.1 < 0 ∨ q.1 = 0 ∧ q.2 < 0) :
    inner ℝ x (isbellLatticePoint q) < 3 / 8 := by
  have hnorm_q : ‖isbellLatticePoint q‖ ^ 2 = 3 / 4 := by
    rw [norm_sq_isbellLatticePoint]
    have hq' : (q.1 : ℝ) ^ 2 + (q.1 : ℝ) * (q.2 : ℝ) + (q.2 : ℝ) ^ 2 = 1 := by exact_mod_cast hq
    rw [hq']
    ring
  have hlex' : q.1 < (isbellCell x).1 ∨ (q.1 = (isbellCell x).1 ∧ q.2 < (isbellCell x).2) := by
    simpa [hx] using hlex
  have hdist := (isbellCell_spec x q).2 hlex'
  rw [hx, isbellLatticePoint_zero] at hdist
  have hsq : ‖x‖ ^ 2 < ‖x - isbellLatticePoint q‖ ^ 2 := by
    rw [← dist_zero_right x, ← dist_eq_norm]
    nlinarith [dist_nonneg (x := x) (y := 0), dist_nonneg (x := x) (y := isbellLatticePoint q)]
  rw [norm_sub_sq_real, hnorm_q] at hsq
  linarith

private lemma inner_sub_isbellLatticePoint_lt_of_isbellCell_zero
    {x z : EuclideanSpace ℝ (Fin 2)} (hx : isbellCell x = (0, 0)) (hz : isbellCell z = (0, 0))
    {q : ℤ × ℤ} (hq : q.1 ^ 2 + q.1 * q.2 + q.2 ^ 2 = 1) :
    inner ℝ (x - z) (isbellLatticePoint q) < 3 / 4 := by
  have hqneg : (-q.1) ^ 2 + (-q.1) * (-q.2) + (-q.2) ^ 2 = 1 := by linarith
  have hne : q ≠ (0, 0) := by
    intro h0
    rw [h0] at hq
    norm_num at hq
  have hlin : inner ℝ (x - z) (isbellLatticePoint q) =
      inner ℝ x (isbellLatticePoint q) + inner ℝ z (isbellLatticePoint (-q.1, -q.2)) := by
    rw [inner_sub_left, isbellLatticePoint_neg, inner_neg_right]
    ring
  rw [hlin]
  by_cases hlex : q.1 < 0 ∨ q.1 = 0 ∧ q.2 < 0
  · have h1 := inner_isbellLatticePoint_lt_of_isbellCell_zero hx hq hlex
    have h2 := inner_isbellLatticePoint_le_of_isbellCell_zero (q := (-q.1, -q.2)) hz hqneg
    linarith
  · have hlex_neg : (-q.1) < 0 ∨ (-q.1) = 0 ∧ (-q.2) < 0 := by
      have hq_pair : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hne (Prod.ext h0.1 h0.2)
      omega
    have h1 := inner_isbellLatticePoint_le_of_isbellCell_zero hx hq
    have h2 := inner_isbellLatticePoint_lt_of_isbellCell_zero (q := (-q.1, -q.2)) hz hqneg
      hlex_neg
    linarith

private lemma dist_lt_one_of_isbellCell_zero {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : isbellCell x = (0, 0)) (hy : isbellCell y = (0, 0)) :
    dist x y < 1 := by
  by_contra hge
  push Not at hge
  have hx_norm : ‖x‖ ≤ 1 / 2 := by
    have h := isbellCell_dist_le_half x
    rwa [hx, isbellLatticePoint_zero, dist_zero_right] at h
  have hy_norm : ‖y‖ ≤ 1 / 2 := by
    have h := isbellCell_dist_le_half y
    rwa [hy, isbellLatticePoint_zero, dist_zero_right] at h
  have hpara : ‖x - y‖ ^ 2 + ‖x + y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    simp only [_root_.EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.add_apply,
      Real.norm_eq_abs, sq_abs]
    ring
  have hxy_sq : 1 ≤ ‖x - y‖ ^ 2 := by
    rw [← dist_eq_norm]
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hx_sq_le : ‖x‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg x]
  have hy_sq_le : ‖y‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg y]
  have hsum_zero : ‖x + y‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ‖x + y‖ ^ 2 := sq_nonneg _
    linarith
  have hx_sq_eq : ‖x‖ ^ 2 = 1 / 4 := by linarith
  have hnegx : y = -x := by
    have hsum : x + y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_zero)
    exact eq_neg_of_add_eq_zero_right hsum
  have hnegx_cell : isbellCell (-x) = (0, 0) := hnegx ▸ hy
  have hstrict : ∀ q : ℤ × ℤ, q.1 ^ 2 + q.1 * q.2 + q.2 ^ 2 = 1 →
      inner ℝ x (isbellLatticePoint q) < 3 / 8 := by
    intro q hq
    have hsub := inner_sub_isbellLatticePoint_lt_of_isbellCell_zero hx hnegx_cell hq
    have htwo : x - (-x) = (2 : ℝ) • x := by module
    rw [htwo, inner_smul_left, conj_trivial] at hsub
    linarith
  have hx0_pos : |Real.sqrt 3 / 2 * x 0| < 3 / 8 := by
    have h1 := hstrict (1, 0) (by norm_num)
    have h2 := hstrict (-1, 0) (by norm_num)
    rw [inner_isbellLatticePoint_eq] at h1 h2
    simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, mul_one, mul_zero,
      add_zero, zero_mul, mul_neg] at h1 h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hplus : |Real.sqrt 3 / 4 * x 0 + 3 / 4 * x 1| < 3 / 8 := by
    have h1 := hstrict (0, 1) (by norm_num)
    have h2 := hstrict (0, -1) (by norm_num)
    rw [inner_isbellLatticePoint_eq] at h1 h2
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, zero_add,
      mul_one, mul_neg] at h1 h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hminus : |Real.sqrt 3 / 4 * x 0 - 3 / 4 * x 1| < 3 / 8 := by
    have h1 := hstrict (1, -1) (by norm_num)
    have h2 := hstrict (-1, 1) (by norm_num)
    rw [inner_isbellLatticePoint_eq] at h1 h2
    simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg] at h1 h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let u : ℝ := |x 0| / Real.sqrt 3
  have hu_nonneg : 0 ≤ u := by positivity
  have hu_lt : u < 1 / 4 := by
    have hmul : Real.sqrt 3 / 2 * |x 0| < 3 / 8 := by
      have heq : Real.sqrt 3 / 2 * |x 0| = |Real.sqrt 3 / 2 * x 0| := by
        rw [abs_mul, abs_of_pos (half_pos h3_pos)]
      linarith
    rw [div_lt_iff₀ h3_pos]
    nlinarith
  have hcombo : Real.sqrt 3 / 4 * |x 0| + 3 / 4 * |x 1| < 3 / 8 := by
    rcases le_total 0 (x 0) with h0 | h0 <;> rcases le_total 0 (x 1) with h1 | h1
    · rw [abs_of_nonneg h0, abs_of_nonneg h1]
      have ha : 0 ≤ Real.sqrt 3 / 4 * x 0 + 3 / 4 * x 1 := by positivity
      rwa [abs_of_nonneg ha] at hplus
    · rw [abs_of_nonneg h0, abs_of_nonpos h1]
      have ha : 0 ≤ Real.sqrt 3 / 4 * x 0 - 3 / 4 * x 1 := by nlinarith
      rw [abs_of_nonneg ha] at hminus
      linarith
    · rw [abs_of_nonpos h0, abs_of_nonneg h1]
      have ha : Real.sqrt 3 / 4 * x 0 - 3 / 4 * x 1 ≤ 0 := by nlinarith
      rw [abs_of_nonpos ha] at hminus
      linarith
    · rw [abs_of_nonpos h0, abs_of_nonpos h1]
      have ha : Real.sqrt 3 / 4 * x 0 + 3 / 4 * x 1 ≤ 0 := by nlinarith
      rw [abs_of_nonpos ha] at hplus
      linarith
  have huv : u + |x 1| < 1 / 2 := by
    have hu_eq : Real.sqrt 3 / 4 * |x 0| = 3 / 4 * u := by
      dsimp only [u]
      field_simp [h3_pos.ne']
      rw [h3_sq]
      ring
    linarith
  have hx1_lt : |x 1| < 1 / 2 - u := by linarith
  have hx1_sq : x 1 ^ 2 < (1 / 2 - u) ^ 2 := by
    have hx1_abs : x 1 ^ 2 = |x 1| ^ 2 := (sq_abs (x 1)).symm
    rw [hx1_abs]
    nlinarith [abs_nonneg (x 1)]
  have hx0_sq : x 0 ^ 2 = 3 * u ^ 2 := by
    dsimp only [u]
    rw [div_pow, sq_abs, h3_sq]
    ring
  have hnorm_lt : ‖x‖ ^ 2 < 1 / 4 := by
    rw [_root_.EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hpoly : 3 * u ^ 2 + (1 / 2 - u) ^ 2 = u * (4 * u - 1) + 1 / 4 := by ring
    have hnonpos : u * (4 * u - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu_nonneg (by linarith)
    linarith
  linarith

/-- Within-tile diameter bound: any two points assigned to the same Voronoi cell lie strictly
closer than distance `1`. -/
theorem dist_lt_one_of_isbellCell_eq {x y : EuclideanSpace ℝ (Fin 2)}
    (h : isbellCell x = isbellCell y) : dist x y < 1 := by
  let p := isbellCell x
  let x₀ := x - isbellLatticePoint p
  let y₀ := y - isbellLatticePoint p
  have hx₀ : isbellCell x₀ = (0, 0) := by
    change isbellCell (x - isbellLatticePoint p) = (0, 0)
    rw [isbellCell_sub]
    ext <;> simp [p]
  have hy₀ : isbellCell y₀ = (0, 0) := by
    change isbellCell (y - isbellLatticePoint p) = (0, 0)
    rw [isbellCell_sub, ← h]
    ext <;> simp [p]
  have hdist : dist x y = dist x₀ y₀ := by
    change dist x y = dist (x - isbellLatticePoint p) (y - isbellLatticePoint p)
    rw [dist_sub_right]
  rw [hdist]
  exact dist_lt_one_of_isbellCell_zero hx₀ hy₀

private lemma isbell_div_seven_quad_dichotomy {m n : ℤ}
    (hne : (m, n) ≠ (0, 0)) (hdvd : (7 : ℤ) ∣ m - 2 * n) :
    m ^ 2 + m * n + n ^ 2 = 7 ∨ 21 ≤ m ^ 2 + m * n + n ^ 2 := by
  obtain ⟨k, hk⟩ := hdvd
  have hm : m = 2 * n + 7 * k := by linarith
  let R : ℤ := n ^ 2 + 5 * k * n + 7 * k ^ 2
  have hQ : m ^ 2 + m * n + n ^ 2 = 7 * R := by
    rw [hm]
    dsimp only [R]
    ring
  have h4R : 4 * R = (2 * n + 5 * k) ^ 2 + 3 * k ^ 2 := by
    dsimp only [R]
    ring
  have hR_pos : 1 ≤ R := by
    by_contra hle
    have hR0 : R ≤ 0 := by omega
    have hnk0 : (2 * n + 5 * k) ^ 2 + 3 * k ^ 2 ≤ 0 := by linarith
    have hk0 : k = 0 := by nlinarith [sq_nonneg (2 * n + 5 * k)]
    have hn0 : n = 0 := by
      rw [hk0] at hnk0
      nlinarith
    have hm0 : m = 0 := by linarith
    exact hne (Prod.ext hm0 hn0)
  have hR_ne_two : R ≠ 2 := by
    intro hR2
    have heq8 : (2 * n + 5 * k) ^ 2 + 3 * k ^ 2 = 8 := by linarith
    have hk_sq : k ^ 2 ≤ 2 := by nlinarith [sq_nonneg (2 * n + 5 * k)]
    have hk_range : k = -1 ∨ k = 0 ∨ k = 1 := by
      have : -1 ≤ k ∧ k ≤ 1 := by constructor <;> nlinarith
      omega
    have hno_sq : ∀ t : ℤ, t ^ 2 ≠ 5 ∧ t ^ 2 ≠ 8 := by
      intro t
      rcases le_or_gt t (-3) with ht | ht
      · constructor <;> nlinarith
      · rcases le_or_gt 3 t with ht' | ht'
        · constructor <;> nlinarith
        · interval_cases t <;> decide
    rcases hk_range with rfl | rfl | rfl
    · have h5 : (2 * n + 5 * (-1)) ^ 2 = 5 := by linarith
      exact (hno_sq (2 * n + 5 * (-1))).1 h5
    · have h8 : (2 * n + 5 * 0) ^ 2 = 8 := by linarith
      exact (hno_sq (2 * n + 5 * 0)).2 h8
    · have h5 : (2 * n + 5 * 1) ^ 2 = 5 := by linarith
      exact (hno_sq (2 * n + 5 * 1)).1 h5
  omega

private lemma mem_six_isbell_solutions_of_eq_seven {m n : ℤ}
    (hQ : m ^ 2 + m * n + n ^ 2 = 7) (hdvd : (7 : ℤ) ∣ m - 2 * n) :
    (m, n) ∈ ({(2, 1), (1, -3), (-3, 2), (-2, -1), (-1, 3), (3, -2)} : Finset (ℤ × ℤ)) := by
  have h28 : (2 * m + n) ^ 2 + 3 * n ^ 2 = 28 := by linarith
  have hn_bound : -3 ≤ n ∧ n ≤ 3 := by
    have hn_sq : n ^ 2 ≤ 9 := by nlinarith [sq_nonneg (2 * m + n)]
    constructor <;> nlinarith
  have hm_bound : -3 ≤ m ∧ m ≤ 3 := by
    have h28' : (m + 2 * n) ^ 2 + 3 * m ^ 2 = 28 := by linarith
    have hm_sq : m ^ 2 ≤ 9 := by nlinarith [sq_nonneg (m + 2 * n)]
    constructor <;> nlinarith
  have hmem : (m, n) ∈ Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3 :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hm_bound, Finset.mem_Icc.mpr hn_bound⟩
  have hcheck : ∀ p ∈ Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3,
      p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 7 → (7 : ℤ) ∣ p.1 - 2 * p.2 →
      p ∈ ({(2, 1), (1, -3), (-3, 2), (-2, -1), (-1, 3), (3, -2)} : Finset (ℤ × ℤ)) := by
    decide
  exact hcheck (m, n) hmem hQ hdvd

private lemma inner_isbellLatticePoint_isbellLatticePoint (p q : ℤ × ℤ) :
    inner ℝ (isbellLatticePoint p) (isbellLatticePoint q) =
      (3 / 8 : ℝ) * (2 * (p.1 : ℝ) * (q.1 : ℝ) + (p.1 : ℝ) * (q.2 : ℝ) +
        (p.2 : ℝ) * (q.1 : ℝ) + 2 * (p.2 : ℝ) * (q.2 : ℝ)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, isbellLatticePoint_apply_zero,
    isbellLatticePoint_apply_one]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h3]
  ring

private lemma sqrt_seven_div_two_lt_dist_of_pair {x₀ y₀ : EuclideanSpace ℝ (Fin 2)}
    {m n : ℤ} (hx₀ : isbellCell x₀ = (0, 0)) (hy₀ : isbellCell y₀ = (m, n))
    (p₁ p₂ : ℤ × ℤ)
    (hp₁ : p₁.1 ^ 2 + p₁.1 * p₁.2 + p₁.2 ^ 2 = 1)
    (hp₂ : p₂.1 ^ 2 + p₂.1 * p₂.2 + p₂.2 ^ 2 = 1)
    (hdot : 2 * p₁.1 * p₂.1 + p₁.1 * p₂.2 + p₁.2 * p₂.1 + 2 * p₁.2 * p₂.2 = 1)
    (hmn : m = 2 * p₁.1 + p₂.1 ∧ n = 2 * p₁.2 + p₂.2) :
    Real.sqrt 7 / 2 < dist x₀ y₀ := by
  let z₀ : EuclideanSpace ℝ (Fin 2) := y₀ - isbellLatticePoint (m, n)
  have hz₀ : isbellCell z₀ = (0, 0) := by
    change isbellCell (y₀ - isbellLatticePoint (m, n)) = (0, 0)
    rw [isbellCell_sub, hy₀]
    ext <;> simp
  let u₁ : EuclideanSpace ℝ (Fin 2) := isbellLatticePoint p₁
  let u₂ : EuclideanSpace ℝ (Fin 2) := isbellLatticePoint p₂
  let v : EuclideanSpace ℝ (Fin 2) := (4 / 3 : ℝ) • u₁ + (1 / 3 : ℝ) • u₂
  have hu₁_sq : ‖u₁‖ ^ 2 = 3 / 4 := by
    dsimp only [u₁]
    rw [norm_sq_isbellLatticePoint]
    have h1 : (p₁.1 : ℝ) ^ 2 + (p₁.1 : ℝ) * (p₁.2 : ℝ) + (p₁.2 : ℝ) ^ 2 = 1 := by exact_mod_cast hp₁
    rw [h1]
    ring
  have hu₂_sq : ‖u₂‖ ^ 2 = 3 / 4 := by
    dsimp only [u₂]
    rw [norm_sq_isbellLatticePoint]
    have h2 : (p₂.1 : ℝ) ^ 2 + (p₂.1 : ℝ) * (p₂.2 : ℝ) + (p₂.2 : ℝ) ^ 2 = 1 := by exact_mod_cast hp₂
    rw [h2]
    ring
  have hu₁₂ : inner ℝ u₁ u₂ = 3 / 8 := by
    dsimp only [u₁, u₂]
    rw [inner_isbellLatticePoint_isbellLatticePoint]
    have hd : 2 * (p₁.1 : ℝ) * (p₂.1 : ℝ) + (p₁.1 : ℝ) * (p₂.2 : ℝ) +
        (p₁.2 : ℝ) * (p₂.1 : ℝ) + 2 * (p₁.2 : ℝ) * (p₂.2 : ℝ) = 1 := by exact_mod_cast hdot
    rw [hd]
    ring
  have hv_sq : ‖v‖ ^ 2 = 7 / 4 := by
    dsimp only [v]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by norm_num), inner_smul_left, inner_smul_right, conj_trivial,
      mul_pow, mul_pow, hu₁_sq, hu₂_sq, hu₁₂]
    ring
  have h7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have h7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hv_norm : ‖v‖ = Real.sqrt 7 / 2 := by
    have hsq : ‖v‖ ^ 2 = (Real.sqrt 7 / 2) ^ 2 := by
      rw [hv_sq, div_pow, h7_sq]
      norm_num
    nlinarith [norm_nonneg v]
  have hLmn : isbellLatticePoint (m, n) = (2 : ℝ) • u₁ + u₂ := by
    have hpair : (m, n) = ((p₁.1 + p₁.1) + p₂.1, (p₁.2 + p₁.2) + p₂.2) := by
      ext <;> dsimp <;> omega
    rw [hpair, isbellLatticePoint_add (p₁.1 + p₁.1, p₁.2 + p₁.2) p₂, isbellLatticePoint_add p₁ p₁]
    change u₁ + u₁ + u₂ = (2 : ℝ) • u₁ + u₂
    module
  have hL_inner : inner ℝ (isbellLatticePoint (m, n)) v = 3 := by
    have hu₂₁ : inner ℝ u₂ u₁ = 3 / 8 := by rw [real_inner_comm, hu₁₂]
    rw [hLmn]
    dsimp only [v]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu₁_sq, hu₂_sq, hu₁₂, hu₂₁]
    ring
  have h1 : inner ℝ (x₀ - z₀) u₁ < 3 / 4 :=
    inner_sub_isbellLatticePoint_lt_of_isbellCell_zero hx₀ hz₀ hp₁
  have h2 : inner ℝ (x₀ - z₀) u₂ < 3 / 4 :=
    inner_sub_isbellLatticePoint_lt_of_isbellCell_zero hx₀ hz₀ hp₂
  have herr : inner ℝ (x₀ - z₀) v < 5 / 4 := by
    dsimp only [v]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    linarith
  have hdiff : y₀ - x₀ = isbellLatticePoint (m, n) - (x₀ - z₀) := by
    dsimp only [z₀]
    abel
  have hdot_gt : 7 / 4 < inner ℝ (y₀ - x₀) v := by
    rw [hdiff, inner_sub_left, hL_inner]
    linarith
  have hcs : inner ℝ (y₀ - x₀) v ≤ ‖y₀ - x₀‖ * ‖v‖ := real_inner_le_norm (y₀ - x₀) v
  rw [hv_norm, ← dist_eq_norm, dist_comm] at hcs
  have h74 : (Real.sqrt 7 / 2) * (Real.sqrt 7 / 2) = 7 / 4 := by
    nlinarith [h7_sq]
  nlinarith

/-- Inter-tile separation bound: any two points receiving the same Isbell color but belonging to
distinct Voronoi cells lie strictly farther apart than `√7 / 2`. -/
theorem sqrt_seven_div_two_lt_dist_of_isbellColoring_eq
    {x y : EuclideanSpace ℝ (Fin 2)} (hcol : isbellColoring x = isbellColoring y)
    (hne : isbellCell x ≠ isbellCell y) : Real.sqrt 7 / 2 < dist x y := by
  let p := isbellCell x
  let q := isbellCell y
  let m : ℤ := q.1 - p.1
  let n : ℤ := q.2 - p.2
  let x₀ : EuclideanSpace ℝ (Fin 2) := x - isbellLatticePoint p
  let y₀ : EuclideanSpace ℝ (Fin 2) := y - isbellLatticePoint p
  have hx₀ : isbellCell x₀ = (0, 0) := by
    change isbellCell (x - isbellLatticePoint p) = (0, 0)
    rw [isbellCell_sub]
    ext <;> simp [p]
  have hy₀ : isbellCell y₀ = (m, n) := by
    change isbellCell (y - isbellLatticePoint p) = (m, n)
    rw [isbellCell_sub]
  have hdist : dist x y = dist x₀ y₀ := by
    change dist x y = dist (x - isbellLatticePoint p) (y - isbellLatticePoint p)
    rw [dist_sub_right]
  rw [hdist]
  have hmn_ne : (m, n) ≠ (0, 0) := by
    intro h0
    apply hne
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h0)).symm
      (sub_eq_zero.mp (congrArg Prod.snd h0)).symm
  have hdvd : (7 : ℤ) ∣ m - 2 * n := isbellColoring_eq_iff.mp hcol
  rcases isbell_div_seven_quad_dichotomy hmn_ne hdvd with hQ7 | hQ21
  · have hmem := mem_six_isbell_solutions_of_eq_seven hQ7 hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hmem
    rcases hmem with ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩
    · exact sqrt_seven_div_two_lt_dist_of_pair hx₀ hy₀ (1, 0) (0, 1) (by decide) (by decide)
        (by decide) (by dsimp only [m, n] at *; omega)
    · exact sqrt_seven_div_two_lt_dist_of_pair hx₀ hy₀ (0, -1) (1, -1) (by decide) (by decide)
        (by decide) (by dsimp only [m, n] at *; omega)
    · exact sqrt_seven_div_two_lt_dist_of_pair hx₀ hy₀ (-1, 1) (-1, 0) (by decide) (by decide)
        (by decide) (by dsimp only [m, n] at *; omega)
    · exact sqrt_seven_div_two_lt_dist_of_pair hx₀ hy₀ (-1, 0) (0, -1) (by decide) (by decide)
        (by decide) (by dsimp only [m, n] at *; omega)
    · exact sqrt_seven_div_two_lt_dist_of_pair hx₀ hy₀ (0, 1) (-1, 1) (by decide) (by decide)
        (by decide) (by dsimp only [m, n] at *; omega)
    · exact sqrt_seven_div_two_lt_dist_of_pair hx₀ hy₀ (1, -1) (1, 0) (by decide) (by decide)
        (by decide) (by dsimp only [m, n] at *; omega)
  · have hnorm_L_sq : (63 / 4 : ℝ) ≤ ‖isbellLatticePoint (m, n)‖ ^ 2 := by
      rw [norm_sq_isbellLatticePoint]
      have hQ21' : (21 : ℝ) ≤ (m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 := by
        exact_mod_cast hQ21
      linarith
    have h7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    have h7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hnorm_L : 3 * Real.sqrt 7 / 2 ≤ ‖isbellLatticePoint (m, n)‖ := by
      have hsq : (3 * Real.sqrt 7 / 2) ^ 2 ≤ ‖isbellLatticePoint (m, n)‖ ^ 2 := by
        rw [div_pow, mul_pow, h7_sq]
        linarith
      nlinarith [norm_nonneg (isbellLatticePoint (m, n))]
    have hx₀_norm : ‖x₀‖ ≤ 1 / 2 := by
      have h := isbellCell_dist_le_half x₀
      rwa [hx₀, isbellLatticePoint_zero, dist_zero_right] at h
    have hy₀_norm : ‖y₀ - isbellLatticePoint (m, n)‖ ≤ 1 / 2 := by
      have h := isbellCell_dist_le_half y₀
      rwa [hy₀, dist_eq_norm] at h
    have htri : ‖isbellLatticePoint (m, n)‖ ≤ dist x₀ y₀ + 1 := by
      have hdecomp : isbellLatticePoint (m, n) =
          (y₀ - x₀) + x₀ - (y₀ - isbellLatticePoint (m, n)) := by abel
      have h1 := norm_sub_le ((y₀ - x₀) + x₀) (y₀ - isbellLatticePoint (m, n))
      have h2 := norm_add_le (y₀ - x₀) x₀
      rw [← hdecomp] at h1
      rw [← dist_eq_norm, dist_comm] at h2
      linarith
    have hsqrt7_gt_one : 1 < Real.sqrt 7 := by
      have hsq : (1 : ℝ) < Real.sqrt 7 ^ 2 := by linarith
      nlinarith [h7_pos]
    linarith

/-- Main geometric property of Isbell's 7-coloring: any two identically colored points of `ℝ²`
either lie at distance `< 1` or at distance `> √7 / 2`. -/
theorem isbellColoring_proper {x y : EuclideanSpace ℝ (Fin 2)}
    (h : isbellColoring x = isbellColoring y) :
    dist x y < 1 ∨ Real.sqrt 7 / 2 < dist x y := by
  by_cases hcell : isbellCell x = isbellCell y
  · exact Or.inl (dist_lt_one_of_isbellCell_eq hcell)
  · exact Or.inr (sqrt_seven_div_two_lt_dist_of_isbellColoring_eq h hcell)

/-- Any two identically colored points under `PaperLib.EuclideanGeometry.isbellColoring` avoid
the closed forbidden distance interval `[1, √7 / 2]`. -/
theorem isbellColoring_notMem_Icc {x y : EuclideanSpace ℝ (Fin 2)}
    (h : isbellColoring x = isbellColoring y) :
    dist x y ∉ Set.Icc 1 (Real.sqrt 7 / 2) := by
  rintro ⟨h1, h2⟩
  rcases isbellColoring_proper h with hlt | hgt <;> linarith

end IsbellColoring

end EuclideanGeometry

/-! ### Planar interval-distance and unit-distance colorability corollaries -/

namespace SimpleGraph

open _root_.SimpleGraph (unitDistGraph Coloring)

section PlanarColoring

/-- Isbell's proper 7-coloring of the planar interval-distance graph
`intervalDistGraph (EuclideanSpace ℝ (Fin 2)) 1 (Real.sqrt 7 / 2)`. -/
noncomputable def isbellPlanarColoring :
    (intervalDistGraph (EuclideanSpace ℝ (Fin 2)) 1 (Real.sqrt 7 / 2)).Coloring (Fin 7) :=
  Coloring.mk PaperLib.EuclideanGeometry.isbellColoring fun {_ _} hadj hcol ↦
    PaperLib.EuclideanGeometry.isbellColoring_notMem_Icc hcol (intervalDistGraph_adj.mp hadj).2

/-- Definitional expansion of `PaperLib.SimpleGraph.isbellPlanarColoring`. -/
theorem isbellPlanarColoring_def :
    isbellPlanarColoring =
      Coloring.mk PaperLib.EuclideanGeometry.isbellColoring fun {_ _} hadj hcol ↦
        PaperLib.EuclideanGeometry.isbellColoring_notMem_Icc hcol
          (intervalDistGraph_adj.mp hadj).2 := by
  rfl

/-- Evaluation of `PaperLib.SimpleGraph.isbellPlanarColoring` on a point `x : ℝ²`. -/
@[simp, grind =]
theorem isbellPlanarColoring_apply (x : EuclideanSpace ℝ (Fin 2)) :
    isbellPlanarColoring x = PaperLib.EuclideanGeometry.isbellColoring x := by
  rfl

/-- `intervalDistGraph (EuclideanSpace ℝ (Fin 2)) 1 (Real.sqrt 7 / 2)` is `7`-colorable. -/
theorem colorable_seven_intervalDistGraph_plane_isbell :
    (intervalDistGraph (EuclideanSpace ℝ (Fin 2)) 1 (Real.sqrt 7 / 2)).Colorable 7 :=
  ⟨isbellPlanarColoring⟩

/-- For every `d ≤ √7 / 2`, the planar interval-distance graph `intervalDistGraph ℝ² 1 d` is
`7`-colorable. -/
theorem colorable_seven_intervalDistGraph_plane {d : ℝ} (hd : d ≤ Real.sqrt 7 / 2) :
    (intervalDistGraph (EuclideanSpace ℝ (Fin 2)) 1 d).Colorable 7 :=
  colorable_seven_intervalDistGraph_plane_isbell.of_hom
    ⟨id, fun hadj ↦ intervalDistGraph_mono le_rfl hd hadj⟩

/-- For every `d ≤ √7 / 2`, the chromatic number of `intervalDistGraph ℝ² 1 d` is at most `7`. -/
theorem chromaticNumber_intervalDistGraph_plane_le_seven {d : ℝ} (hd : d ≤ Real.sqrt 7 / 2) :
    (intervalDistGraph (EuclideanSpace ℝ (Fin 2)) 1 d).chromaticNumber ≤ 7 :=
  (colorable_seven_intervalDistGraph_plane hd).chromaticNumber_le

/-- Symmetric interval form: for `ε ≤ (√7 - 2) / (√7 + 2)`, the planar interval-distance graph
`intervalDistGraph ℝ² (1 - ε) (1 + ε)` is `7`-colorable. -/
theorem colorable_seven_intervalDistGraph_plane_sym
    {ε : ℝ} (hε : ε ≤ (Real.sqrt 7 - 2) / (Real.sqrt 7 + 2)) :
    (intervalDistGraph (EuclideanSpace ℝ (Fin 2)) (1 - ε) (1 + ε)).Colorable 7 := by
  have hε1 : ε < 1 := by
    have hlt1 : (Real.sqrt 7 - 2) / (Real.sqrt 7 + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact hε.trans_lt hlt1
  rw [colorable_intervalDistGraph_sym_iff (X := EuclideanSpace ℝ (Fin 2)) hε1]
  refine colorable_seven_intervalDistGraph_plane ?_
  rw [div_le_div_iff₀ (sub_pos.mpr hε1) (by norm_num)]
  have hmul : ε * (Real.sqrt 7 + 2) ≤ Real.sqrt 7 - 2 :=
    (le_div_iff₀ (by positivity)).mp hε
  linarith

/-- Symmetric interval chromatic upper bound: for `ε ≤ (√7 - 2) / (√7 + 2)`,
`(intervalDistGraph ℝ² (1 - ε) (1 + ε)).chromaticNumber ≤ 7`. -/
theorem chromaticNumber_intervalDistGraph_plane_sym_le_seven
    {ε : ℝ} (hε : ε ≤ (Real.sqrt 7 - 2) / (Real.sqrt 7 + 2)) :
    (intervalDistGraph (EuclideanSpace ℝ (Fin 2)) (1 - ε) (1 + ε)).chromaticNumber ≤ 7 :=
  (colorable_seven_intervalDistGraph_plane_sym hε).chromaticNumber_le

/-- The planar unit-distance graph `unitDistGraph (EuclideanSpace ℝ (Fin 2))` is `7`-colorable. -/
theorem colorable_seven_unitDistGraph_plane :
    (unitDistGraph (EuclideanSpace ℝ (Fin 2))).Colorable 7 := by
  rw [← intervalDistGraph_one_one_eq_unitDistGraph]
  refine colorable_seven_intervalDistGraph_plane ?_
  have h7 : (2 : ℝ) ≤ Real.sqrt 7 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- Hadwiger–Nelson upper bound: `(unitDistGraph (EuclideanSpace ℝ (Fin 2))).chromaticNumber ≤ 7`.
-/
theorem chromaticNumber_unitDistGraph_plane_le_seven :
    (unitDistGraph (EuclideanSpace ℝ (Fin 2))).chromaticNumber ≤ 7 :=
  colorable_seven_unitDistGraph_plane.chromaticNumber_le

end PlanarColoring

end SimpleGraph

end PaperLib
