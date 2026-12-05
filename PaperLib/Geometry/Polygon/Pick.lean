module

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import Mathlib.Data.Set.Card

import Mathlib.Data.Int.GCD

/-!
# Pick's Theorem for Strictly Positively Convex Lattice Polygons

This module establishes Pick's area formula for strictly positively convex lattice polygons in
`EuclideanSpace ℝ (Fin 2)` on top of `PaperLib.Geometry.Polygon.Convex` and the integral
lattice embedding `AlgebraicGeometry.intToEuclidean`:

1. **Planar lattice-point counting and integer determinants**: `Polygon.latticePoints`,
   `Polygon.IsLatticePolygon`, and `Polygon.intDet2`, with finiteness on bounded subsets and
   compatibility with `EuclideanGeometry.stdPlaneOrientation.areaForm`.
2. **Lattice points on a closed lattice segment**: `Polygon.ncard_latticePoints_segment` proves
   that the segment joining `intToEuclidean 2 a` to `intToEuclidean 2 b` contains exactly
   `Int.gcd (b 0 - a 0) (b 1 - a 1) + 1` lattice points.
3. **Elementary lattice triangles and Pick's theorem for triangles**:
   `Polygon.natAbs_intDet2_eq_one_of_latticePoints_latticeTriangle` shows that a nondegenerate
   lattice triangle containing no lattice points other than its vertices is unimodular
   (`(intDet2 (b - a) (c - a)).natAbs = 1`), and `Polygon.pick_latticeTriangle` proves Pick's
   integer identity for every nondegenerate lattice triangle by strong induction via boundary and
   interior barycentric subdivision.
4. **Pick's theorem for strictly positively convex lattice polygons**: ear-peeling induction on
   `m` (`n = m + 3`) using `Polygon.IsStrictlyPosConvex.fanTriangle`,
   `Polygon.IsStrictlyPosConvex.measureReal_hull_eq_signedArea`, and
   `Polygon.IsStrictlyPosConvex.frontier_hull_eq_boundary` proves
   `Polygon.IsStrictlyPosConvex.pick_theorem_int`, `Polygon.IsStrictlyPosConvex.pick_theorem`, and
   the interior-plus-boundary form `Polygon.IsStrictlyPosConvex.pick_theorem_interior`.
5. **Positive and sharpness witnesses**: `Polygon.unitSquarePolygon` satisfies Pick's theorem with
   area `1` and `4` boundary lattice points, whereas `Polygon.halfUnitSquarePolygon` is strictly
   positively convex, non-lattice, and violates Pick's formula (`4⁻¹ ≠ 1 - 1 / 2 - 1`).

## Main declarations

* `Polygon.latticePoints`, `Polygon.finite_latticePoints_of_isBounded`,
  `Polygon.latticePoints_subset_latticePoints`, `Polygon.IsLatticePolygon`, `Polygon.intDet2`,
  `Polygon.intDet2_cast_eq_stdPlaneOrientation_areaForm`.
* `Polygon.ncard_latticePoints_segment`.
* `Polygon.latticeTriangle`, `Polygon.natAbs_intDet2_eq_one_of_latticePoints_latticeTriangle`,
  `Polygon.pick_latticeTriangle`.
* `Polygon.IsStrictlyPosConvex.pick_theorem_int`, `Polygon.IsStrictlyPosConvex.pick_theorem`,
  `Polygon.IsStrictlyPosConvex.pick_theorem_interior`.
* `Polygon.isLatticePolygon_unitSquarePolygon`, `Polygon.measureReal_hull_unitSquarePolygon`,
  `Polygon.ncard_latticePoints_hull_unitSquarePolygon`,
  `Polygon.ncard_latticePoints_frontier_unitSquarePolygon`, `Polygon.halfUnitSquarePolygon`,
  `Polygon.isStrictlyPosConvex_halfUnitSquarePolygon`,
  `Polygon.not_isLatticePolygon_halfUnitSquarePolygon`,
  `Polygon.measureReal_hull_halfUnitSquarePolygon`,
  `Polygon.ncard_latticePoints_hull_halfUnitSquarePolygon`,
  `Polygon.ncard_latticePoints_frontier_halfUnitSquarePolygon`,
  `Polygon.halfUnitSquarePolygon_fails_pick`.
-/

public section

open Set MeasureTheory EuclideanGeometry AlgebraicGeometry
open scoped EuclideanGeometry

namespace Polygon

/-! ### Section 1: Planar Lattice Point Counting Helpers -/

section LatticeHelpers

/-- The set of integer lattice vectors `z : Fin 2 → ℤ` whose Euclidean image
`AlgebraicGeometry.intToEuclidean 2 z` belongs to `S ⊆ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def latticePoints (S : Set (EuclideanSpace ℝ (Fin 2))) : Set (Fin 2 → ℤ) :=
  AlgebraicGeometry.intToEuclidean 2 ⁻¹' S

/-- Definitional unfolding of `Polygon.latticePoints`. -/
theorem latticePoints_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    latticePoints S = AlgebraicGeometry.intToEuclidean 2 ⁻¹' S := by rfl

/-- Membership criterion for `Polygon.latticePoints`. -/
@[simp, grind =] theorem mem_latticePoints {S : Set (EuclideanSpace ℝ (Fin 2))}
    {z : Fin 2 → ℤ} :
    z ∈ latticePoints S ↔ AlgebraicGeometry.intToEuclidean 2 z ∈ S := by rfl

/-- `Polygon.latticePoints` is monotone with respect to subset inclusion. -/
theorem latticePoints_subset_latticePoints {S T : Set (EuclideanSpace ℝ (Fin 2))} (h : S ⊆ T) :
    latticePoints S ⊆ latticePoints T :=
  preimage_mono h

/-- The empty set contains no lattice points. -/
@[simp, grind =] theorem latticePoints_empty : latticePoints (∅ : Set _) = ∅ := by rfl

/-- `Polygon.latticePoints` commutes with binary unions. -/
@[simp, grind =] theorem latticePoints_union (S T : Set (EuclideanSpace ℝ (Fin 2))) :
    latticePoints (S ∪ T) = latticePoints S ∪ latticePoints T := by rfl

/-- `Polygon.latticePoints` commutes with binary intersections. -/
@[simp, grind =] theorem latticePoints_inter (S T : Set (EuclideanSpace ℝ (Fin 2))) :
    latticePoints (S ∩ T) = latticePoints S ∩ latticePoints T := by rfl

/-- Every bounded subset of `EuclideanSpace ℝ (Fin 2)` contains finitely many lattice points. -/
theorem finite_latticePoints_of_isBounded {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : Bornology.IsBounded S) : (latticePoints S).Finite := by
  obtain ⟨R, _, hR⟩ := hS.exists_pos_norm_le
  let N : ℤ := Nat.ceil R
  let box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-N) N
  refine box.finite_toSet.subset fun z hz ↦ ?_
  simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hnorm : |(z i : ℝ)| ≤ (N : ℝ) := by
    calc |(z i : ℝ)| = ‖(intToEuclidean 2 z) i‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖intToEuclidean 2 z‖ := PiLp.norm_apply_le _ i
      _ ≤ R := hR _ hz
      _ ≤ (N : ℝ) := by exact_mod_cast Nat.le_ceil R
  have habs := abs_le.mp hnorm
  exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

/-- A polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) n` is a **lattice polygon** if every
vertex lies in the image of `AlgebraicGeometry.intToEuclidean 2`. -/
def IsLatticePolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : Prop :=
  ∀ i : Fin n, ∃ z : Fin 2 → ℤ, poly i = AlgebraicGeometry.intToEuclidean 2 z

/-- Definitional unfolding of `Polygon.IsLatticePolygon`. -/
theorem isLatticePolygon_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.IsLatticePolygon ↔
      ∀ i : Fin n, ∃ z : Fin 2 → ℤ, poly i = AlgebraicGeometry.intToEuclidean 2 z := by rfl

/-- Characterization of `Polygon.IsLatticePolygon` via vertexwise lattice coordinates. -/
@[grind =] theorem isLatticePolygon_iff {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} :
    poly.IsLatticePolygon ↔
      ∀ i : Fin n, ∃ z : Fin 2 → ℤ, poly i = AlgebraicGeometry.intToEuclidean 2 z := by rfl

/-- The integer $2 \times 2$ determinant `u 0 * v 1 - u 1 * v 0` of two planar integer vectors. -/
def intDet2 (u v : Fin 2 → ℤ) : ℤ := u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `Polygon.intDet2`. -/
theorem intDet2_def (u v : Fin 2 → ℤ) : intDet2 u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- The integer determinant of a planar vector with itself vanishes. -/
@[simp, grind =] theorem intDet2_self (u : Fin 2 → ℤ) : intDet2 u u = 0 := by
  simp [intDet2_def, mul_comm]

/-- Swapping arguments negates `Polygon.intDet2`. -/
theorem intDet2_swap (u v : Fin 2 → ℤ) : intDet2 v u = -intDet2 u v := by
  simp only [intDet2_def]; ring

/-- Real cast compatibility between `Polygon.intDet2` and
`EuclideanGeometry.stdPlaneOrientation.areaForm`. -/
theorem intDet2_cast_eq_stdPlaneOrientation_areaForm (u v : Fin 2 → ℤ) :
    (intDet2 u v : ℝ) =
      EuclideanGeometry.stdPlaneOrientation.areaForm
        (AlgebraicGeometry.intToEuclidean 2 u) (AlgebraicGeometry.intToEuclidean 2 v) := by
  simp [intDet2_def]

private lemma isBounded_segment_int (a b : Fin 2 → ℤ) :
    Bornology.IsBounded (segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b)) := by
  rw [← convexHull_pair]
  exact ((Set.toFinite {intToEuclidean 2 a, intToEuclidean 2 b}).isCompact_convexHull ℝ).isBounded

private lemma ncard_lat_union {S T : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : Bornology.IsBounded S) (hT : Bornology.IsBounded T) :
    ((latticePoints (S ∪ T)).ncard : ℤ) + ((latticePoints (S ∩ T)).ncard : ℤ) =
      ((latticePoints S).ncard : ℤ) + ((latticePoints T).ncard : ℤ) := by
  exact_mod_cast Set.ncard_union_add_ncard_inter (latticePoints S) (latticePoints T)
    (finite_latticePoints_of_isBounded hS) (finite_latticePoints_of_isBounded hT)

private lemma areaForm_edge_rev (p q x : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (q - p) (x - p) =
      -stdPlaneOrientation.areaForm (p - q) (x - q) := by
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring

end LatticeHelpers

/-! ### Section 2: Lattice Points on a Closed Lattice Segment -/

section LatticeSegment

private lemma int_gcd_div_gcd_eq_one {a b : ℤ} (hg : Int.gcd a b ≠ 0) :
    Int.gcd (a / (Int.gcd a b : ℤ)) (b / (Int.gcd a b : ℤ)) = 1 := by
  set g : ℕ := Int.gcd a b; set d : ℕ := Int.gcd (a / (g : ℤ)) (b / (g : ℤ))
  have ha : (g : ℤ) * (a / (g : ℤ)) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hb : (g : ℤ) * (b / (g : ℤ)) = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have hgd : g * d ∣ g := Int.dvd_gcd
    (by rw [Nat.cast_mul, ← ha]; exact mul_dvd_mul_left (g : ℤ) (Int.gcd_dvd_left _ _))
    (by rw [Nat.cast_mul, ← hb]; exact mul_dvd_mul_left (g : ℤ) (Int.gcd_dvd_right _ _))
  obtain ⟨k, hk⟩ := hgd
  exact Nat.dvd_one.mp ⟨k, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg) (by linarith)⟩

/-- **Lattice-point count on a closed lattice segment**: the closed segment between
`intToEuclidean 2 a` and `intToEuclidean 2 b` contains `Int.gcd (b 0 - a 0) (b 1 - a 1) + 1`
lattice points. -/
theorem ncard_latticePoints_segment (a b : Fin 2 → ℤ) :
    (latticePoints (segment ℝ (AlgebraicGeometry.intToEuclidean 2 a)
      (AlgebraicGeometry.intToEuclidean 2 b))).ncard =
        Int.gcd (b 0 - a 0) (b 1 - a 1) + 1 := by
  set g : ℕ := Int.gcd (b 0 - a 0) (b 1 - a 1)
  by_cases hg : g = 0
  · have h0 := Int.gcd_eq_zero_iff.mp hg
    have hab : b = a := funext fun i ↦ by
      fin_cases i; exacts [sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2]
    have hset : latticePoints (segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b)) = {a} := by
      rw [hab]; ext z; simp [segment_same]
    rw [hset, hg, zero_add, ncard_singleton]
  · have hg_real : (0 : ℝ) < (g : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hg
    let u : Fin 2 → ℤ := fun i ↦ (b i - a i) / (g : ℤ)
    have hgu : ∀ i : Fin 2, (g : ℤ) * u i = b i - a i := fun i ↦ by
      fin_cases i
      exacts [Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _),
        Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)]
    have hgu_r : ∀ i : Fin 2, (g : ℝ) * (u i : ℝ) = (b i : ℝ) - (a i : ℝ) := fun i ↦ by
      have := congrArg (Int.cast (R := ℝ)) (hgu i); simpa using this
    have hcop : Int.gcd (u 0) (u 1) = 1 := int_gcd_div_gcd_eq_one hg
    have hbez : (1 : ℤ) = u 0 * Int.gcdA (u 0) (u 1) + u 1 * Int.gcdB (u 0) (u 1) := by
      have := Int.gcd_eq_gcd_ab (u 0) (u 1); rwa [hcop, Nat.cast_one] at this
    let f : Fin (g + 1) → Fin 2 → ℤ := fun k i ↦ a i + (k.val : ℤ) * u i
    have hrange : latticePoints (segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b)) =
        Set.range f := by
      ext z; simp only [mem_latticePoints, mem_range]
      refine ⟨fun ⟨s, t, hs, ht, hst, hcomb⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · have hcoord : ∀ i : Fin 2, (z i : ℝ) - (a i : ℝ) = t * (g : ℝ) * (u i : ℝ) := fun i ↦ by
          have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) hcomb
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclidean_apply] at hi
          linear_combination -hi + (a i : ℝ) * hst - t * hgu_r i
        set kInt : ℤ := (z 0 - a 0) * Int.gcdA (u 0) (u 1) + (z 1 - a 1) * Int.gcdB (u 0) (u 1)
        have hk_real : (kInt : ℝ) = t * (g : ℝ) := by
          have hbez_r : (u 0 : ℝ) * (Int.gcdA (u 0) (u 1) : ℝ) +
              (u 1 : ℝ) * (Int.gcdB (u 0) (u 1) : ℝ) = 1 := by
            have := congrArg (Int.cast (R := ℝ)) hbez.symm; simpa using this
          have hk_cast : (kInt : ℝ) = ((z 0 : ℝ) - (a 0 : ℝ)) * (Int.gcdA (u 0) (u 1) : ℝ) +
              ((z 1 : ℝ) - (a 1 : ℝ)) * (Int.gcdB (u 0) (u 1) : ℝ) := by
            dsimp [kInt]; push_cast; ring
          rw [hk_cast, hcoord 0, hcoord 1]
          linear_combination (t * (g : ℝ)) * hbez_r
        have hk_nn : (0 : ℤ) ≤ kInt := by
          exact_mod_cast (show (0 : ℝ) ≤ (kInt : ℝ) by rw [hk_real]; positivity)
        have hk_le : kInt ≤ (g : ℤ) := by
          exact_mod_cast (show (kInt : ℝ) ≤ (g : ℝ) by rw [hk_real]; nlinarith)
        refine ⟨⟨kInt.toNat, by omega⟩, funext fun i ↦ ?_⟩
        have hknat : (kInt.toNat : ℤ) = kInt := Int.toNat_of_nonneg hk_nn
        have hzi : z i - a i = kInt * u i := by
          apply Int.cast_injective (α := ℝ); push_cast; rw [hcoord i, ← hk_real]
        dsimp [f]; rw [hknat]; linarith
      · rw [← hk]
        let t : ℝ := (k.val : ℝ) / (g : ℝ)
        have ht1 : t ≤ 1 := (div_le_one hg_real).mpr (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt)
        refine ⟨1 - t, t, sub_nonneg.mpr ht1, by positivity, by ring, ?_⟩
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclidean_apply, f,
          Int.cast_add, Int.cast_mul, Int.cast_natCast]
        dsimp [t]; field_simp [hg_real.ne']
        linear_combination -(k.val : ℝ) * hgu_r i
    have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by
      have h0 : (k₁.val : ℤ) * u 0 = (k₂.val : ℤ) * u 0 := by
        have := congrFun heq 0; dsimp [f] at this; linarith
      have h1 : (k₁.val : ℤ) * u 1 = (k₂.val : ℤ) * u 1 := by
        have := congrFun heq 1; dsimp [f] at this; linarith
      have hdiff : (k₁.val : ℤ) - (k₂.val : ℤ) = 0 := by
        linear_combination ((k₁.val : ℤ) - (k₂.val : ℤ)) * hbez +
          Int.gcdA (u 0) (u 1) * h0 + Int.gcdB (u 0) (u 1) * h1
      exact Fin.ext (by omega)
    rw [hrange, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

end LatticeSegment

/-! ### Section 3: Lattice Triangles and the Elementary Lattice Triangle Lemma -/

section LatticeTriangle

/-- The closed lattice triangle `conv {intToEuclidean 2 a, intToEuclidean 2 b, intToEuclidean 2 c}`
in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def latticeTriangle (a b c : Fin 2 → ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {AlgebraicGeometry.intToEuclidean 2 a,
    AlgebraicGeometry.intToEuclidean 2 b, AlgebraicGeometry.intToEuclidean 2 c}

/-- Definitional unfolding of `Polygon.latticeTriangle`. -/
theorem latticeTriangle_def (a b c : Fin 2 → ℤ) :
    latticeTriangle a b c = convexHull ℝ {AlgebraicGeometry.intToEuclidean 2 a,
      AlgebraicGeometry.intToEuclidean 2 b, AlgebraicGeometry.intToEuclidean 2 c} := by rfl

private noncomputable def latticeTriPoly (a b c : Fin 2 → ℤ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![intToEuclidean 2 a, intToEuclidean 2 b, intToEuclidean 2 c]⟩

private lemma latticeTriPoly_hull (a b c : Fin 2 → ℤ) :
    (latticeTriPoly a b c).hull ℝ = latticeTriangle a b c := by
  rw [hull_def, latticeTriangle_def]
  congr 1; ext x; simp only [mem_vertexSet_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
  · fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr hi.symm)
  · rcases hx with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

private lemma latticeTriPoly_isStrictlyPosConvex {a b c : Fin 2 → ℤ}
    (hpos : 0 < intDet2 (b - a) (c - a)) :
    (latticeTriPoly a b c).IsStrictlyPosConvex stdPlaneOrientation := by
  have harea : 0 < stdPlaneOrientation.areaForm
      (intToEuclidean 2 b - intToEuclidean 2 a)
      (intToEuclidean 2 c - intToEuclidean 2 a) := by
    rw [← map_sub, ← map_sub, ← intDet2_cast_eq_stdPlaneOrientation_areaForm]
    exact_mod_cast hpos
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![intToEuclidean 2 a, intToEuclidean 2 b, intToEuclidean 2 c],
      (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp harea.ne'⟩
  have hpoly : t.toPolygon = latticeTriPoly a b c := rfl
  rw [← hpoly, t.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation, signedArea_three]
  exact mul_pos (by positivity) harea

private lemma latticeTriangle_swap_bc (a b c : Fin 2 → ℤ) :
    latticeTriangle a c b = latticeTriangle a b c := by
  simp only [latticeTriangle_def, Set.pair_comm]

private lemma latticeTriangle_cyclic (a b c : Fin 2 → ℤ) :
    latticeTriangle b c a = latticeTriangle a b c := by
  simp only [latticeTriangle_def]
  congr 1; ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma isCompact_latticeTriangle (a b c : Fin 2 → ℤ) :
    IsCompact (latticeTriangle a b c) := by
  rw [← latticeTriPoly_hull]; exact (latticeTriPoly a b c).isCompact_hull

private lemma mem_latticeTriangle_iff_bary {a b c : Fin 2 → ℤ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ latticeTriangle a b c ↔
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
        x = intToEuclidean 2 a + α • (intToEuclidean 2 b - intToEuclidean 2 a) +
          β • (intToEuclidean 2 c - intToEuclidean 2 a) := by
  refine ⟨fun hx ↦ ?_, fun ⟨α, β, hα, hβ, hαβ, hx⟩ ↦ ?_⟩
  · let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
        y = intToEuclidean 2 a + α • (intToEuclidean 2 b - intToEuclidean 2 a) +
          β • (intToEuclidean 2 c - intToEuclidean 2 a)}
    have hconv : Convex ℝ S := by
      rintro y₁ ⟨α₁, β₁, hα₁, hβ₁, h1, rfl⟩ y₂ ⟨α₂, β₂, hα₂, hβ₂, h2, rfl⟩ s t hs ht hst
      refine ⟨s * α₁ + t * α₂, s * β₁ + t * β₂, by positivity, by positivity, by nlinarith, ?_⟩
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination (intToEuclidean 2 a i) * hst
    refine convexHull_min ?_ hconv hx
    rintro _ (rfl | rfl | rfl)
    · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
  · rw [← latticeTriPoly_hull, hull_def]
    let w : Fin 3 → ℝ := ![1 - α - β, α, β]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [Fin.sum_univ_three, w]; ring
    have hcomb : Finset.univ.affineCombination ℝ (latticeTriPoly a b c) w = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three, hx]
      ext i; simp only [latticeTriPoly, w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      change (1 - α - β) * intToEuclidean 2 a i + α * intToEuclidean 2 b i +
          β * intToEuclidean 2 c i = _
      ring
    rw [← hcomb, vertexSet_def]
    exact affineCombination_mem_convexHull (fun i _ ↦ by fin_cases i <;> dsimp [w] <;> linarith)
      hw_sum

private lemma mem_latticeTriangle_iff_areaForm {a b c : Fin 2 → ℤ}
    (hpos : 0 < intDet2 (b - a) (c - a)) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ latticeTriangle a b c ↔
      0 ≤ stdPlaneOrientation.areaForm (intToEuclidean 2 b - intToEuclidean 2 a)
            (x - intToEuclidean 2 a) ∧
      0 ≤ stdPlaneOrientation.areaForm (intToEuclidean 2 c - intToEuclidean 2 b)
            (x - intToEuclidean 2 b) ∧
      0 ≤ stdPlaneOrientation.areaForm (intToEuclidean 2 a - intToEuclidean 2 c)
            (x - intToEuclidean 2 c) := by
  have hconv := latticeTriPoly_isStrictlyPosConvex hpos
  rw [← latticeTriPoly_hull, hconv.hull_eq_iInter_closedEdgeHalfPlane, mem_iInter]
  simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  · simpa [latticeTriPoly, finRotate_apply] using h 0
  · simpa [latticeTriPoly, finRotate_apply] using h 1
  · simpa [latticeTriPoly, finRotate_apply] using h 2
  · fin_cases i
    · simpa [latticeTriPoly, finRotate_apply] using h0
    · simpa [latticeTriPoly, finRotate_apply] using h1
    · simpa [latticeTriPoly, finRotate_apply] using h2

private lemma mem_segment_of_mem_latticeTriangle_areaForm_zero {a b c : Fin 2 → ℤ}
    (hpos : 0 < intDet2 (b - a) (c - a)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ latticeTriangle a b c)
    (h0 : stdPlaneOrientation.areaForm (intToEuclidean 2 b - intToEuclidean 2 a)
      (x - intToEuclidean 2 a) = 0) :
    x ∈ segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b) := by
  obtain ⟨α, β, hα, hβ, hαβ, hx_bary⟩ := mem_latticeTriangle_iff_bary.mp hx
  have hcalc : stdPlaneOrientation.areaForm (intToEuclidean 2 b - intToEuclidean 2 a)
      (x - intToEuclidean 2 a) = β * (intDet2 (b - a) (c - a) : ℝ) := by
    rw [hx_bary, add_assoc, add_sub_cancel_left, map_add, map_smul, map_smul,
      stdPlaneOrientation.areaForm_apply_self, smul_zero, zero_add, ← map_sub, ← map_sub,
      ← intDet2_cast_eq_stdPlaneOrientation_areaForm, smul_eq_mul]
  have hpos_r : (0 : ℝ) < (intDet2 (b - a) (c - a) : ℝ) := by exact_mod_cast hpos
  have hβ0 : β = 0 := by nlinarith
  refine ⟨1 - α, α, by linarith, hα, by ring, ?_⟩
  rw [hx_bary, hβ0, zero_smul, add_zero]; ext i; simp; ring

private lemma frontier_latticeTriangle_eq {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    frontier (latticeTriangle a b c) =
      segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b) ∪
      segment ℝ (intToEuclidean 2 b) (intToEuclidean 2 c) ∪
      segment ℝ (intToEuclidean 2 c) (intToEuclidean 2 a) := by
  have hpos_case : ∀ x y z : Fin 2 → ℤ, 0 < intDet2 (y - x) (z - x) →
      frontier (latticeTriangle x y z) =
        segment ℝ (intToEuclidean 2 x) (intToEuclidean 2 y) ∪
        segment ℝ (intToEuclidean 2 y) (intToEuclidean 2 z) ∪
        segment ℝ (intToEuclidean 2 z) (intToEuclidean 2 x) := fun x y z hpos ↦ by
    have hconv := latticeTriPoly_isStrictlyPosConvex hpos
    rw [← latticeTriPoly_hull, hconv.frontier_hull_eq_boundary]
    ext p; simp only [Polygon.boundary, mem_iUnion, mem_union, edgeSet, affineSegment_eq_segment]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
    · fin_cases i
      · exact Or.inl (Or.inl (by simpa [latticeTriPoly, finRotate_apply] using hi))
      · exact Or.inl (Or.inr (by simpa [latticeTriPoly, finRotate_apply] using hi))
      · exact Or.inr (by simpa [latticeTriPoly, finRotate_apply] using hi)
    · rintro ((h | h) | h)
      · exact ⟨0, by simpa [latticeTriPoly, finRotate_apply] using h⟩
      · exact ⟨1, by simpa [latticeTriPoly, finRotate_apply] using h⟩
      · exact ⟨2, by simpa [latticeTriPoly, finRotate_apply] using h⟩
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hpos' : 0 < intDet2 (c - a) (b - a) := by rw [intDet2_swap]; linarith
    rw [← latticeTriangle_swap_bc, hpos_case a c b hpos']
    conv_lhs =>
      rw [segment_symm ℝ (intToEuclidean 2 a) (intToEuclidean 2 c),
        segment_symm ℝ (intToEuclidean 2 c) (intToEuclidean 2 b),
        segment_symm ℝ (intToEuclidean 2 b) (intToEuclidean 2 a)]
    ext p; simp only [mem_union]; tauto
  · exact hpos_case a b c hpos

private lemma intDet2_eq_one_of_latticePoints_latticeTriangle_pos {a b c : Fin 2 → ℤ}
    (hpos : 0 < intDet2 (b - a) (c - a))
    (hpts : latticePoints (latticeTriangle a b c) = {a, b, c}) :
    intDet2 (b - a) (c - a) = 1 := by
  set u : Fin 2 → ℤ := b - a; set v : Fin 2 → ℤ := c - a; set D : ℤ := intDet2 u v
  by_contra hne1
  have hD2 : 2 ≤ D := by omega
  have hD_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hpos
  have hu_ne : u ≠ 0 := fun h ↦ hpos.ne' (by simp [D, h, intDet2_def])
  have hg1 : Int.gcd (u 0) (u 1) = 1 := by
    set g : ℕ := Int.gcd (u 0) (u 1)
    have hg_ne0 : g ≠ 0 := fun hg0 ↦ hu_ne (funext fun i ↦ by
      have h0 := Int.gcd_eq_zero_iff.mp hg0; fin_cases i <;> simp [h0.1, h0.2])
    by_contra hg_ne1
    have hg2 : 2 ≤ g := by omega
    have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    let w : Fin 2 → ℤ := fun i ↦ a i + u i / (g : ℤ)
    have hgu : ∀ i : Fin 2, (g : ℤ) * (u i / (g : ℤ)) = u i := fun i ↦ by
      fin_cases i
      exacts [Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _),
        Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)]
    have hw_mem : w ∈ latticePoints (latticeTriangle a b c) := by
      rw [mem_latticePoints, mem_latticeTriangle_iff_bary]
      refine ⟨1 / (g : ℝ), 0, by positivity, le_rfl,
        by rw [add_zero, div_le_one hg_r]; exact_mod_cast (show 1 ≤ g by omega), ?_⟩
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        intToEuclidean_apply, w, zero_mul, add_zero, Int.cast_add]
      have hir : (g : ℝ) * ((u i / (g : ℤ) : ℤ) : ℝ) = (b i : ℝ) - (a i : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) (hgu i); simpa [u] using this
      field_simp [hg_r.ne']; linarith
    rw [hpts] at hw_mem
    rcases hw_mem with hwa | hwb | hwc
    · exact hu_ne (funext fun i ↦ by
        have hi : a i + u i / (g : ℤ) = a i := congrFun hwa i
        have hq0 : u i / (g : ℤ) = 0 := by omega
        rw [← hgu i, hq0, mul_zero]; rfl)
    · exact hu_ne (funext fun i ↦ by
        have hi : a i + u i / (g : ℤ) = b i := congrFun hwb i
        have hq : u i / (g : ℤ) = u i := by change u i / (g : ℤ) = b i - a i; omega
        have := hgu i; rw [hq] at this; change u i = 0; nlinarith)
    · have hdet_w : intDet2 u (w - a) = 0 := by
        have hgw : (g : ℤ) * intDet2 u (w - a) = intDet2 u u := by
          simp only [intDet2_def, Pi.sub_apply, w, add_sub_cancel_left]
          linear_combination u 0 * hgu 1 - u 1 * hgu 0
        rw [intDet2_self] at hgw; exact (mul_eq_zero.mp hgw).resolve_left (by positivity)
      rw [hwc] at hdet_w; exact hpos.ne' hdet_w
  have hbez : (1 : ℤ) = u 0 * Int.gcdA (u 0) (u 1) + u 1 * Int.gcdB (u 0) (u 1) := by
    have := Int.gcd_eq_gcd_ab (u 0) (u 1); rwa [hg1, Nat.cast_one] at this
  let p : Fin 2 → ℤ := ![-Int.gcdB (u 0) (u 1), Int.gcdA (u 0) (u 1)]
  have hdet_up : intDet2 u p = 1 := by
    simp only [intDet2_def, p, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  let w₀ : Fin 2 → ℤ := v - D • p
  have hdet_uw0 : intDet2 u w₀ = 0 := by
    simp only [intDet2_def, w₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : u 0 * v 1 - u 1 * v 0 = D := rfl
    have h2 : u 0 * p 1 - u 1 * p 0 = 1 := hdet_up
    linear_combination h1 - D * h2
  set q : ℤ := Int.gcdA (u 0) (u 1) * w₀ 0 + Int.gcdB (u 0) (u 1) * w₀ 1
  have hv_decomp : ∀ i : Fin 2, v i = q * u i + D * p i := by
    have hdet0 : u 0 * w₀ 1 - u 1 * w₀ 0 = 0 := hdet_uw0
    have h0 : w₀ 0 = q * u 0 := by
      dsimp [q]; linear_combination w₀ 0 * hbez - Int.gcdB (u 0) (u 1) * hdet0
    have h1 : w₀ 1 = q * u 1 := by
      dsimp [q]; linear_combination w₀ 1 * hbez + Int.gcdA (u 0) (u 1) * hdet0
    intro i; fin_cases i
    · change v 0 = q * u 0 + D * p 0; rw [show w₀ 0 = v 0 - D * p 0 from rfl] at h0; linarith
    · change v 1 = q * u 1 + D * p 1; rw [show w₀ 1 = v 1 - D * p 1 from rfl] at h1; linarith
  set m : ℤ := q / D; set r : ℤ := q % D
  have hq_eq : r + D * m = q := Int.emod_add_mul_ediv q D
  have hr_nn : 0 ≤ r := Int.emod_nonneg q hpos.ne'
  have hr_lt : r < D := Int.emod_lt_of_pos q hpos
  let k : ℤ := if r = 0 then m else m + 1
  let s : ℤ := if r = 0 then 0 else D - r
  have hs_nn : 0 ≤ s := by dsimp [s]; split_ifs <;> omega
  have hs_le : s + 1 ≤ D := by dsimp [s]; split_ifs <;> omega
  have hks : D * k = q + s := by dsimp [k, s]; split_ifs <;> linarith
  let z : Fin 2 → ℤ := fun i ↦ a i + k * u i + p i
  have hDz : ∀ i : Fin 2, D * (z i - a i) = s * u i + v i := fun i ↦ by
    have hi := hv_decomp i; dsimp [z]; linear_combination -hi + u i * hks
  have hz_mem : z ∈ latticePoints (latticeTriangle a b c) := by
    rw [mem_latticePoints, mem_latticeTriangle_iff_bary]
    refine ⟨(s : ℝ) / (D : ℝ), 1 / (D : ℝ), div_nonneg (by exact_mod_cast hs_nn) hD_r.le,
      by positivity, by rw [← add_div, div_le_one hD_r]; exact_mod_cast hs_le, ?_⟩
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      intToEuclidean_apply]
    have hi_r : (D : ℝ) * ((z i : ℝ) - (a i : ℝ)) =
        (s : ℝ) * ((b i : ℝ) - (a i : ℝ)) + ((c i : ℝ) - (a i : ℝ)) := by
      have := congrArg (Int.cast (R := ℝ)) (hDz i); simpa [u, v] using this
    field_simp [hD_r.ne']; linarith
  have hdz : intDet2 u (z - a) = 1 := by
    simp only [intDet2_def, Pi.sub_apply, z]
    have : u 0 * p 1 - u 1 * p 0 = 1 := hdet_up; linarith
  rw [hpts] at hz_mem; simp only [mem_insert_iff, mem_singleton_iff] at hz_mem
  rcases hz_mem with hza | hzb | hzc
  · rw [hza] at hdz; simp [intDet2_def] at hdz
  · rw [hzb, intDet2_self] at hdz; omega
  · rw [hzc] at hdz; change D = 1 at hdz; omega

/-- **Elementary Lattice Triangle Lemma**: if a nondegenerate lattice triangle
`latticeTriangle a b c` contains no lattice points other than its three vertices `a`, `b`, `c`,
then `(intDet2 (b - a) (c - a)).natAbs = 1`. -/
theorem natAbs_intDet2_eq_one_of_latticePoints_latticeTriangle {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0)
    (hpts : latticePoints (latticeTriangle a b c) = {a, b, c}) :
    (intDet2 (b - a) (c - a)).natAbs = 1 := by
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hpos' : 0 < intDet2 (c - a) (b - a) := by rw [intDet2_swap]; linarith
    have hpts' : latticePoints (latticeTriangle a c b) = {a, c, b} := by
      rw [latticeTriangle_swap_bc, hpts, Set.pair_comm]
    have h1 := intDet2_eq_one_of_latticePoints_latticeTriangle_pos hpos' hpts'
    have hneg1 : intDet2 (b - a) (c - a) = -1 := by rw [intDet2_swap] at h1; linarith
    rw [hneg1]; rfl
  · rw [intDet2_eq_one_of_latticePoints_latticeTriangle_pos hpos hpts]; rfl

end LatticeTriangle

/-! ### Section 4: Pick's Theorem for Nondegenerate Lattice Triangles -/

section PickTriangle

private lemma segment_inter_segment_of_intDet2_ne_zero {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b) ∩
      segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 c) = {intToEuclidean 2 a} := by
  refine Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨left_mem_segment _ _ _, left_mem_segment _ _ _⟩)
  rintro x ⟨⟨s₁, t₁, -, -, hst₁, hx₁⟩, ⟨s₂, t₂, -, -, hst₂, hx₂⟩⟩
  have hsub1 : x - intToEuclidean 2 a = t₁ • (intToEuclidean 2 b - intToEuclidean 2 a) := by
    rw [← hx₁, show s₁ = 1 - t₁ by linarith]; ext i; simp; ring
  have hsub2 : x - intToEuclidean 2 a = t₂ • (intToEuclidean 2 c - intToEuclidean 2 a) := by
    rw [← hx₂, show s₂ = 1 - t₂ by linarith]; ext i; simp; ring
  have harea := congrArg (stdPlaneOrientation.areaForm · (intToEuclidean 2 c - intToEuclidean 2 a))
    (hsub1.symm.trans hsub2)
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    stdPlaneOrientation.areaForm_apply_self, smul_zero, smul_eq_mul,
    ← map_sub, ← map_sub, ← intDet2_cast_eq_stdPlaneOrientation_areaForm] at harea
  have ht₁ : t₁ = 0 := (mul_eq_zero.mp harea).resolve_right (by exact_mod_cast hdet)
  rw [mem_singleton_iff, ← sub_eq_zero, hsub1, ht₁, zero_smul]

private lemma ncard_latticePoints_frontier_latticeTriangle {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    ((latticePoints (frontier (latticeTriangle a b c))).ncard : ℤ) =
      ((latticePoints (segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b))).ncard : ℤ) +
      ((latticePoints (segment ℝ (intToEuclidean 2 b) (intToEuclidean 2 c))).ncard : ℤ) +
      ((latticePoints (segment ℝ (intToEuclidean 2 c) (intToEuclidean 2 a))).ncard : ℤ) - 3 := by
  have hdet_b : intDet2 (a - b) (c - b) ≠ 0 := by
    rw [show intDet2 (a - b) (c - b) = -intDet2 (b - a) (c - a) by
      simp only [intDet2_def, Pi.sub_apply]; ring]
    exact neg_ne_zero.mpr hdet
  have hdet_c : intDet2 (b - c) (a - c) ≠ 0 := by
    rw [show intDet2 (b - c) (a - c) = -intDet2 (b - a) (c - a) by
      simp only [intDet2_def, Pi.sub_apply]; ring]
    exact neg_ne_zero.mpr hdet
  have hab_bc : segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b) ∩
      segment ℝ (intToEuclidean 2 b) (intToEuclidean 2 c) = {intToEuclidean 2 b} := by
    rw [segment_symm ℝ (intToEuclidean 2 a)]; exact segment_inter_segment_of_intDet2_ne_zero hdet_b
  have hbc_ca : segment ℝ (intToEuclidean 2 b) (intToEuclidean 2 c) ∩
      segment ℝ (intToEuclidean 2 c) (intToEuclidean 2 a) = {intToEuclidean 2 c} := by
    rw [segment_symm ℝ (intToEuclidean 2 b)]; exact segment_inter_segment_of_intDet2_ne_zero hdet_c
  have hab_ca : segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b) ∩
      segment ℝ (intToEuclidean 2 c) (intToEuclidean 2 a) = {intToEuclidean 2 a} := by
    rw [segment_symm ℝ (intToEuclidean 2 c)]; exact segment_inter_segment_of_intDet2_ne_zero hdet
  have hac_ne : a ≠ c := fun h ↦ hdet (by subst h; simp [intDet2_def])
  have h1 := ncard_lat_union (isBounded_segment_int a b) (isBounded_segment_int b c)
  have h2 := ncard_lat_union ((isBounded_segment_int a b).union (isBounded_segment_int b c))
    (isBounded_segment_int c a)
  rw [hab_bc, show latticePoints {intToEuclidean 2 b} = {b} by ext z; simp, ncard_singleton] at h1
  rw [union_inter_distrib_right, hab_ca, hbc_ca,
    show latticePoints ({intToEuclidean 2 a} ∪ {intToEuclidean 2 c}) = {a, c} by
      ext z; simp [mem_insert_iff, mem_singleton_iff, or_comm], Set.ncard_pair hac_ne] at h2
  rw [frontier_latticeTriangle_eq hdet]; omega

private lemma segment_split_at_open {a b d : Fin 2 → ℤ} (hba_ne : b ≠ a)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hd : intToEuclidean 2 d = (1 - t) • intToEuclidean 2 a + t • intToEuclidean 2 b) :
    ((latticePoints (segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b))).ncard : ℤ) + 1 =
      ((latticePoints (segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 d))).ncard : ℤ) +
      ((latticePoints (segment ℝ (intToEuclidean 2 d) (intToEuclidean 2 b))).ncard : ℤ) := by
  have hd_mem : intToEuclidean 2 d ∈ segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b) :=
    ⟨1 - t, t, by linarith, ht0.le, by ring, hd.symm⟩
  have hunion : segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b) =
      segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 d) ∪
      segment ℝ (intToEuclidean 2 d) (intToEuclidean 2 b) := by
    refine Subset.antisymm (fun x ⟨s, u, hs, hu, hsu, hx⟩ ↦ ?_)
      (union_subset ((convex_segment _ _).segment_subset (left_mem_segment _ _ _) hd_mem)
        ((convex_segment _ _).segment_subset hd_mem (right_mem_segment _ _ _)))
    by_cases hut : u ≤ t
    · refine Or.inl ⟨1 - u / t, u / t, sub_nonneg.mpr ((div_le_one ht0).mpr hut), by positivity,
        by ring, ?_⟩
      rw [← hx, hd]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [ht0.ne']; linear_combination -t * (intToEuclidean 2 a i) * hsu
    · have h1t : 0 < 1 - t := sub_pos.mpr ht1
      refine Or.inr ⟨(1 - u) / (1 - t), (u - t) / (1 - t), div_nonneg (by linarith) h1t.le,
        div_nonneg (by linarith) h1t.le, by field_simp [h1t.ne']; ring, ?_⟩
      rw [← hx, hd]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [h1t.ne']; linear_combination -(1 - t) * (intToEuclidean 2 a i) * hsu
  have hinter : segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 d) ∩
      segment ℝ (intToEuclidean 2 d) (intToEuclidean 2 b) = {intToEuclidean 2 d} := by
    refine Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
    rintro x ⟨⟨s₁, u₁, hs₁, hu₁, hsu₁, hx₁⟩, ⟨s₂, u₂, hs₂, hu₂, hsu₂, hx₂⟩⟩
    have hdiff : (s₁ * t + u₂ * (1 - t)) • (intToEuclidean 2 b - intToEuclidean 2 a) = 0 := by
      ext i
      have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) (hx₁.trans hx₂.symm)
      rw [hd] at hi
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] at hi ⊢
      linear_combination -hi + ((1 - t) * (intToEuclidean 2 a i) + t * (intToEuclidean 2 b i)) *
        (hsu₁ - hsu₂)
    have hscal : s₁ * t + u₂ * (1 - t) = 0 := (smul_eq_zero.mp hdiff).resolve_right
      (sub_ne_zero.mpr ((intToEuclidean_injective 2).ne hba_ne))
    have hs₁0 : s₁ = 0 := by nlinarith
    rw [mem_singleton_iff, ← hx₁, hs₁0, show u₁ = 1 by linarith]; simp
  have hcard := ncard_lat_union (isBounded_segment_int a d) (isBounded_segment_int d b)
  rw [← hunion, hinter, show latticePoints {intToEuclidean 2 d} = {d} by ext z; simp,
    ncard_singleton] at hcard
  omega

private lemma pick_edge_split {a b c d : Fin 2 → ℤ}
    (hpos : 0 < intDet2 (b - a) (c - a)) (hD1 : intDet2 (b - a) (d - a) = 0)
    (hD2 : 0 < intDet2 (c - b) (d - b)) (hD3 : 0 < intDet2 (a - c) (d - c))
    (ih1 : intDet2 (d - a) (c - a) =
      2 * ((latticePoints (latticeTriangle a d c)).ncard : ℤ) -
        ((latticePoints (frontier (latticeTriangle a d c))).ncard : ℤ) - 2)
    (ih2 : intDet2 (b - d) (c - d) =
      2 * ((latticePoints (latticeTriangle d b c)).ncard : ℤ) -
        ((latticePoints (frontier (latticeTriangle d b c))).ncard : ℤ) - 2) :
    intDet2 (b - a) (c - a) =
      2 * ((latticePoints (latticeTriangle a b c)).ncard : ℤ) -
        ((latticePoints (frontier (latticeTriangle a b c))).ncard : ℤ) - 2 := by
  set D := intDet2 (b - a) (c - a)
  set D₂ := intDet2 (c - b) (d - b); set D₃ := intDet2 (a - c) (d - c)
  have hD_sum : D = D₂ + D₃ := by
    simp only [D, D₂, D₃, intDet2_def, Pi.sub_apply] at hD1 ⊢; linarith
  have hdet1 : intDet2 (d - a) (c - a) = D₃ := by simp only [D₃, intDet2_def, Pi.sub_apply]; ring
  have hdet2 : intDet2 (b - d) (c - d) = D₂ := by simp only [D₂, intDet2_def, Pi.sub_apply]; ring
  have hD_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hpos
  let t : ℝ := (D₃ : ℝ) / (D : ℝ)
  have ht0 : 0 < t := div_pos (by exact_mod_cast hD3) hD_r
  have ht1 : t < 1 := (div_lt_one hD_r).mpr (by exact_mod_cast (show D₃ < D by omega))
  have hd_eq : intToEuclidean 2 d = (1 - t) • intToEuclidean 2 a + t • intToEuclidean 2 b := by
    have hcoord : ∀ i : Fin 2, D * d i = D₂ * a i + D₃ * b i := fun i ↦ by
      fin_cases i
      · change D * d 0 = D₂ * a 0 + D₃ * b 0
        simp only [D, D₂, D₃, intDet2_def, Pi.sub_apply] at hD1 ⊢; linear_combination c 0 * hD1
      · change D * d 1 = D₂ * a 1 + D₃ * b 1
        simp only [D, D₂, D₃, intDet2_def, Pi.sub_apply] at hD1 ⊢; linear_combination c 1 * hD1
    ext i
    have hi_r : (D : ℝ) * (d i : ℝ) = (D₂ : ℝ) * (a i : ℝ) + (D₃ : ℝ) * (b i : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) (hcoord i); simpa using this
    have hD_cast : (D : ℝ) = (D₂ : ℝ) + (D₃ : ℝ) := by exact_mod_cast hD_sum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclidean_apply]
    dsimp [t]; field_simp [hD_r.ne']; linear_combination hi_r - (a i : ℝ) * hD_cast
  have hba_ne : b ≠ a := fun h ↦ hpos.ne' (by simp [D, h, intDet2_def])
  have hd_mem_T : intToEuclidean 2 d ∈ latticeTriangle a b c := by
    rw [hd_eq]; exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by linarith) ht0.le (by ring)
  have hT_eq : latticeTriangle a b c = latticeTriangle a d c ∪ latticeTriangle d b c := by
    refine Subset.antisymm (fun x hx ↦ ?_) (union_subset
      (convexHull_min (by
        rintro _ (rfl | rfl | rfl)
        exacts [subset_convexHull ℝ _ (by simp), hd_mem_T, subset_convexHull ℝ _ (by simp)])
        (convex_convexHull ℝ _))
      (convexHull_min (by
        rintro _ (rfl | rfl | rfl)
        exacts [hd_mem_T, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)])
        (convex_convexHull ℝ _)))
    obtain ⟨h0, h1, h2⟩ := (mem_latticeTriangle_iff_areaForm hpos).mp hx
    have hda : intToEuclidean 2 d - intToEuclidean 2 a =
        t • (intToEuclidean 2 b - intToEuclidean 2 a) := by rw [hd_eq]; ext i; simp; ring
    have hbd : intToEuclidean 2 b - intToEuclidean 2 d =
        (1 - t) • (intToEuclidean 2 b - intToEuclidean 2 a) := by rw [hd_eq]; ext i; simp; ring
    by_cases hψ : 0 ≤ stdPlaneOrientation.areaForm (intToEuclidean 2 c - intToEuclidean 2 d)
        (x - intToEuclidean 2 d)
    · left; rw [mem_latticeTriangle_iff_areaForm (hdet1.symm ▸ hD3)]
      exact ⟨by rw [hda, map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_nonneg ht0.le h0,
        hψ, h2⟩
    · right; rw [mem_latticeTriangle_iff_areaForm (hdet2.symm ▸ hD2)]
      refine ⟨?_, h1, by rw [areaForm_edge_rev]; linarith⟩
      have hxd : x - intToEuclidean 2 d =
          (x - intToEuclidean 2 a) - t • (intToEuclidean 2 b - intToEuclidean 2 a) := by
        rw [hd_eq]; ext i; simp; ring
      rw [hbd, hxd, map_smul, LinearMap.smul_apply, map_sub, map_smul,
        stdPlaneOrientation.areaForm_apply_self, smul_zero, sub_zero, smul_eq_mul]
      exact mul_nonneg (sub_pos.mpr ht1).le h0
  have hT_inter : latticeTriangle a d c ∩ latticeTriangle d b c =
      segment ℝ (intToEuclidean 2 d) (intToEuclidean 2 c) := by
    refine Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_) (subset_inter
      ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)))
      ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))))
    obtain ⟨_, h1b, _⟩ := (mem_latticeTriangle_iff_areaForm (hdet1.symm ▸ hD3)).mp hx1
    obtain ⟨_, _, h2c⟩ := (mem_latticeTriangle_iff_areaForm (hdet2.symm ▸ hD2)).mp hx2
    have hdet_dca : 0 < intDet2 (c - d) (a - d) := by
      rwa [show intDet2 (c - d) (a - d) = D₃ by simp only [D₃, intDet2_def, Pi.sub_apply]; ring]
    exact mem_segment_of_mem_latticeTriangle_areaForm_zero hdet_dca
      (by rwa [latticeTriangle_cyclic]) (by rw [areaForm_edge_rev] at h2c; linarith)
  have hN := ncard_lat_union (isCompact_latticeTriangle a d c).isBounded
    (isCompact_latticeTriangle d b c).isBounded
  rw [← hT_eq, hT_inter] at hN
  have hB_T := ncard_latticePoints_frontier_latticeTriangle hpos.ne'
  have hB_T1 := ncard_latticePoints_frontier_latticeTriangle (hdet1.symm ▸ hD3).ne'
  have hB_T2 := ncard_latticePoints_frontier_latticeTriangle (hdet2.symm ▸ hD2).ne'
  have hseg := segment_split_at_open hba_ne ht0 ht1 hd_eq
  rw [segment_symm ℝ (intToEuclidean 2 c) (intToEuclidean 2 d)] at hB_T2
  linarith

private lemma pick_interior_split {a b c d : Fin 2 → ℤ}
    (hpos : 0 < intDet2 (b - a) (c - a)) (hD1 : 0 < intDet2 (b - a) (d - a))
    (hD2 : 0 < intDet2 (c - b) (d - b)) (hD3 : 0 < intDet2 (a - c) (d - c))
    (ih1 : intDet2 (b - a) (d - a) =
      2 * ((latticePoints (latticeTriangle a b d)).ncard : ℤ) -
        ((latticePoints (frontier (latticeTriangle a b d))).ncard : ℤ) - 2)
    (ih2 : intDet2 (c - b) (d - b) =
      2 * ((latticePoints (latticeTriangle b c d)).ncard : ℤ) -
        ((latticePoints (frontier (latticeTriangle b c d))).ncard : ℤ) - 2)
    (ih3 : intDet2 (a - c) (d - c) =
      2 * ((latticePoints (latticeTriangle c a d)).ncard : ℤ) -
        ((latticePoints (frontier (latticeTriangle c a d))).ncard : ℤ) - 2) :
    intDet2 (b - a) (c - a) =
      2 * ((latticePoints (latticeTriangle a b c)).ncard : ℤ) -
        ((latticePoints (frontier (latticeTriangle a b c))).ncard : ℤ) - 2 := by
  set D := intDet2 (b - a) (c - a); set D₁ := intDet2 (b - a) (d - a)
  set D₂ := intDet2 (c - b) (d - b); set D₃ := intDet2 (a - c) (d - c)
  have hD_sum : D = D₁ + D₂ + D₃ := by simp only [D, D₁, D₂, D₃, intDet2_def, Pi.sub_apply]; ring
  have hd_mem_T : intToEuclidean 2 d ∈ latticeTriangle a b c := by
    rw [mem_latticeTriangle_iff_areaForm hpos]
    refine ⟨?_, ?_, ?_⟩ <;>
      · rw [← map_sub, ← map_sub, ← intDet2_cast_eq_stdPlaneOrientation_areaForm]
        exact_mod_cast le_of_lt ‹_›
  have hsub_tri : ∀ u v : Fin 2 → ℤ, intToEuclidean 2 u ∈ latticeTriangle a b c →
      intToEuclidean 2 v ∈ latticeTriangle a b c →
      latticeTriangle u v d ⊆ latticeTriangle a b c := fun u v hu hv ↦
    convexHull_min (by rintro _ (rfl | rfl | rfl); exacts [hu, hv, hd_mem_T])
      (convex_convexHull ℝ _)
  let φ : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) → ℝ := fun v x ↦
    stdPlaneOrientation.areaForm (intToEuclidean 2 v - intToEuclidean 2 d) (x - intToEuclidean 2 d)
  have hφ_rel : ∀ x : EuclideanSpace ℝ (Fin 2),
      (D₂ : ℝ) * φ a x + (D₃ : ℝ) * φ b x + (D₁ : ℝ) * φ c x = 0 := fun x ↦ by
    have h0r : (D₂ : ℝ) * ((a 0 : ℝ) - (d 0 : ℝ)) + (D₃ : ℝ) * ((b 0 : ℝ) - (d 0 : ℝ)) +
        (D₁ : ℝ) * ((c 0 : ℝ) - (d 0 : ℝ)) = 0 := by
      have := congrArg (Int.cast (R := ℝ)) (show D₂ * (a 0 - d 0) + D₃ * (b 0 - d 0) +
        D₁ * (c 0 - d 0) = 0 by simp only [D₁, D₂, D₃, intDet2_def, Pi.sub_apply]; ring)
      simpa using this
    have h1r : (D₂ : ℝ) * ((a 1 : ℝ) - (d 1 : ℝ)) + (D₃ : ℝ) * ((b 1 : ℝ) - (d 1 : ℝ)) +
        (D₁ : ℝ) * ((c 1 : ℝ) - (d 1 : ℝ)) = 0 := by
      have := congrArg (Int.cast (R := ℝ)) (show D₂ * (a 1 - d 1) + D₃ * (b 1 - d 1) +
        D₁ * (c 1 - d 1) = 0 by simp only [D₁, D₂, D₃, intDet2_def, Pi.sub_apply]; ring)
      simpa using this
    simp only [φ, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, intToEuclidean_apply]
    linear_combination (x 1 - (d 1 : ℝ)) * h0r - (x 0 - (d 0 : ℝ)) * h1r
  have hT_eq : latticeTriangle a b c =
      latticeTriangle a b d ∪ latticeTriangle b c d ∪ latticeTriangle c a d := by
    refine Subset.antisymm (fun x hx ↦ ?_) (union_subset (union_subset
      (hsub_tri a b (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)))
      (hsub_tri b c (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))))
      (hsub_tri c a (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))))
    obtain ⟨h0, h1, h2⟩ := (mem_latticeTriangle_iff_areaForm hpos).mp hx
    have hrel := hφ_rel x
    have hD1_r : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD1
    have hD2_r : (0 : ℝ) < (D₂ : ℝ) := by exact_mod_cast hD2
    have hD3_r : (0 : ℝ) < (D₃ : ℝ) := by exact_mod_cast hD3
    by_cases ha : 0 ≤ φ a x
    · by_cases hb : φ b x ≤ 0
      · exact Or.inl (Or.inl ((mem_latticeTriangle_iff_areaForm hD1).mpr
          ⟨h0, by rw [areaForm_edge_rev]; linarith, ha⟩))
      · exact Or.inl (Or.inr ((mem_latticeTriangle_iff_areaForm hD2).mpr
          ⟨h1, by rw [areaForm_edge_rev]; nlinarith, by linarith⟩))
    · by_cases hc : 0 ≤ φ c x
      · exact Or.inr ((mem_latticeTriangle_iff_areaForm hD3).mpr
          ⟨h2, by rw [areaForm_edge_rev]; linarith, hc⟩)
      · exact Or.inl (Or.inr ((mem_latticeTriangle_iff_areaForm hD2).mpr
          ⟨h1, by rw [areaForm_edge_rev]; linarith, by nlinarith⟩))
  have hinter_pair : ∀ (u v w : Fin 2 → ℤ),
      0 < intDet2 (v - u) (d - u) → 0 < intDet2 (w - v) (d - v) →
      latticeTriangle u v d ∩ latticeTriangle v w d =
        segment ℝ (intToEuclidean 2 d) (intToEuclidean 2 v) := fun u v w huv hvw ↦ by
    refine Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_) (subset_inter
      ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)))
      ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))))
    obtain ⟨_, h1b, _⟩ := (mem_latticeTriangle_iff_areaForm huv).mp hx1
    obtain ⟨_, _, h2c⟩ := (mem_latticeTriangle_iff_areaForm hvw).mp hx2
    have hdet_dvw : 0 < intDet2 (v - d) (w - d) := by
      rwa [show intDet2 (v - d) (w - d) = intDet2 (w - v) (d - v) by
        simp only [intDet2_def, Pi.sub_apply]; ring]
    exact mem_segment_of_mem_latticeTriangle_areaForm_zero hdet_dvw
      (by rwa [latticeTriangle_cyclic, latticeTriangle_cyclic])
      (by rw [areaForm_edge_rev] at h1b; linarith)
  have h12 := hinter_pair a b c hD1 hD2
  have h23 := hinter_pair b c a hD2 hD3
  have h31 := hinter_pair c a b hD3 hD1
  have hdet_dac : intDet2 (a - d) (c - d) ≠ 0 := by
    rw [show intDet2 (a - d) (c - d) = -D₃ by simp only [D₃, intDet2_def, Pi.sub_apply]; ring]
    exact neg_ne_zero.mpr hD3.ne'
  have hN12 := ncard_lat_union (isCompact_latticeTriangle a b d).isBounded
    (isCompact_latticeTriangle b c d).isBounded
  have hN123 := ncard_lat_union
    ((isCompact_latticeTriangle a b d).isBounded.union (isCompact_latticeTriangle b c d).isBounded)
    (isCompact_latticeTriangle c a d).isBounded
  have hNac := ncard_lat_union (isBounded_segment_int d a) (isBounded_segment_int d c)
  rw [h12] at hN12
  rw [← hT_eq, union_inter_distrib_right, inter_comm (latticeTriangle a b d), h31, h23] at hN123
  rw [segment_inter_segment_of_intDet2_ne_zero hdet_dac,
    show latticePoints {intToEuclidean 2 d} = {d} by ext z; simp, ncard_singleton] at hNac
  have hB_T := ncard_latticePoints_frontier_latticeTriangle hpos.ne'
  have hB_T1 := ncard_latticePoints_frontier_latticeTriangle hD1.ne'
  have hB_T2 := ncard_latticePoints_frontier_latticeTriangle hD2.ne'
  have hB_T3 := ncard_latticePoints_frontier_latticeTriangle hD3.ne'
  rw [segment_symm ℝ (intToEuclidean 2 b) (intToEuclidean 2 d)] at hB_T1
  rw [segment_symm ℝ (intToEuclidean 2 c) (intToEuclidean 2 d)] at hB_T2
  rw [segment_symm ℝ (intToEuclidean 2 a) (intToEuclidean 2 d)] at hB_T3
  omega

private lemma pick_latticeTriangle_pos_aux :
    ∀ k : ℕ, ∀ a b c : Fin 2 → ℤ,
      0 < intDet2 (b - a) (c - a) → (intDet2 (b - a) (c - a)).natAbs = k →
      intDet2 (b - a) (c - a) =
        2 * ((latticePoints (latticeTriangle a b c)).ncard : ℤ) -
          ((latticePoints (frontier (latticeTriangle a b c))).ncard : ℤ) - 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b c hpos hk
    set D := intDet2 (b - a) (c - a)
    by_cases hpts : latticePoints (latticeTriangle a b c) = {a, b, c}
    · have h1 : D = 1 := intDet2_eq_one_of_latticePoints_latticeTriangle_pos hpos hpts
      have hab : a ≠ b := fun h ↦ by subst h; simp [D, intDet2_def] at hpos
      have hac : a ≠ c := fun h ↦ by subst h; simp [D, intDet2_def] at hpos
      have hbc : b ≠ c := fun h ↦ by subst h; simp [D] at hpos
      have hcard_T : (latticePoints (latticeTriangle a b c)).ncard = 3 := by
        rw [hpts, Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
      have hfr_eq : latticePoints (frontier (latticeTriangle a b c)) = {a, b, c} := by
        refine Subset.antisymm (hpts ▸ latticePoints_subset_latticePoints
          (isCompact_latticeTriangle a b c).isClosed.frontier_subset) ?_
        rw [frontier_latticeTriangle_eq hpos.ne']
        rintro _ (rfl | rfl | rfl)
        · exact Or.inl (Or.inl (left_mem_segment _ _ _))
        · exact Or.inl (Or.inl (right_mem_segment _ _ _))
        · exact Or.inl (Or.inr (right_mem_segment _ _ _))
      have hcard_fr : (latticePoints (frontier (latticeTriangle a b c))).ncard = 3 := by
        rw [hfr_eq, Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
      rw [h1, hcard_T, hcard_fr]; norm_num
    · have hex : ∃ d ∈ latticePoints (latticeTriangle a b c), d ∉ ({a, b, c} : Set _) := by
        by_contra hnone; push Not at hnone
        exact hpts (Subset.antisymm hnone (by
          rintro _ (rfl | rfl | rfl) <;> exact subset_convexHull ℝ _ (by simp)))
      obtain ⟨d, hd_mem, hd_not⟩ := hex
      have hda : d ≠ a := fun h ↦ hd_not (by simp [h])
      have hdb : d ≠ b := fun h ↦ hd_not (by simp [h])
      have hdc : d ≠ c := fun h ↦ hd_not (by simp [h])
      obtain ⟨h0, h1, h2⟩ := (mem_latticeTriangle_iff_areaForm hpos).mp hd_mem
      have htoZ : ∀ x y : Fin 2 → ℤ,
          0 ≤ stdPlaneOrientation.areaForm (intToEuclidean 2 y - intToEuclidean 2 x)
            (intToEuclidean 2 d - intToEuclidean 2 x) → 0 ≤ intDet2 (y - x) (d - x) := by
        intro x y h
        rw [← map_sub, ← map_sub, ← intDet2_cast_eq_stdPlaneOrientation_areaForm] at h
        exact_mod_cast h
      have hD1_nn := htoZ a b h0; have hD2_nn := htoZ b c h1; have hD3_nn := htoZ c a h2
      set D₁ := intDet2 (b - a) (d - a); set D₂ := intDet2 (c - b) (d - b)
      set D₃ := intDet2 (a - c) (d - c)
      have hD_sum : D = D₁ + D₂ + D₃ := by
        simp only [D, D₁, D₂, D₃, intDet2_def, Pi.sub_apply]; ring
      have hnot_two : ∀ x y z : Fin 2 → ℤ, 0 < intDet2 (y - x) (z - x) →
          intDet2 (y - x) (d - x) = 0 → intDet2 (x - z) (d - z) = 0 → d = x :=
        fun x y z hxyz hxy hxz ↦ funext fun i ↦ by
          have h0' : intDet2 (y - x) (z - x) * (d 0 - x 0) = 0 := by
            simp only [intDet2_def, Pi.sub_apply] at hxy hxz ⊢
            linear_combination (z 0 - x 0) * hxy + (y 0 - x 0) * hxz
          have h1' : intDet2 (y - x) (z - x) * (d 1 - x 1) = 0 := by
            simp only [intDet2_def, Pi.sub_apply] at hxy hxz ⊢
            linear_combination (z 1 - x 1) * hxy + (y 1 - x 1) * hxz
          fin_cases i
          · change d 0 = x 0; have := (mul_eq_zero.mp h0').resolve_left hxyz.ne'; omega
          · change d 1 = x 1; have := (mul_eq_zero.mp h1').resolve_left hxyz.ne'; omega
      have hD_bca : intDet2 (c - b) (a - b) = D := by simp [D, intDet2_def]; ring
      have hD_cab : intDet2 (a - c) (b - c) = D := by simp [D, intDet2_def]; ring
      rcases eq_or_lt_of_le hD1_nn with hD1_0 | hD1_pos
      · have hD3_pos : 0 < D₃ := hD3_nn.lt_of_ne' fun h3 ↦ hda (hnot_two a b c hpos hD1_0.symm h3)
        have hD2_pos : 0 < D₂ := hD2_nn.lt_of_ne' fun h2 ↦
          hdb (hnot_two b c a (hD_bca.symm ▸ hpos) h2 hD1_0.symm)
        have h1' : intDet2 (d - a) (c - a) = D₃ := by simp [D₃, intDet2_def]; ring
        have h2' : intDet2 (b - d) (c - d) = D₂ := by simp [D₂, intDet2_def]; ring
        exact pick_edge_split hpos hD1_0.symm hD2_pos hD3_pos
          (ih (intDet2 (d - a) (c - a)).natAbs (by omega) a d c (h1'.symm ▸ hD3_pos) rfl)
          (ih (intDet2 (b - d) (c - d)).natAbs (by omega) d b c (h2'.symm ▸ hD2_pos) rfl)
      · rcases eq_or_lt_of_le hD2_nn with hD2_0 | hD2_pos
        · have hD3_pos : 0 < D₃ := hD3_nn.lt_of_ne' fun h3 ↦
            hdc (hnot_two c a b (hD_cab.symm ▸ hpos) h3 hD2_0.symm)
          have h1' : intDet2 (d - b) (a - b) = D₁ := by simp [D₁, intDet2_def]; ring
          have h2' : intDet2 (c - d) (a - d) = D₃ := by simp [D₃, intDet2_def]; ring
          have hstep := pick_edge_split (hD_bca.symm ▸ hpos) hD2_0.symm hD3_pos hD1_pos
            (ih (intDet2 (d - b) (a - b)).natAbs (by omega) b d a (h1'.symm ▸ hD1_pos) rfl)
            (ih (intDet2 (c - d) (a - d)).natAbs (by omega) d c a (h2'.symm ▸ hD3_pos) rfl)
          rwa [hD_bca, latticeTriangle_cyclic] at hstep
        · rcases eq_or_lt_of_le hD3_nn with hD3_0 | hD3_pos
          · have h1' : intDet2 (d - c) (b - c) = D₂ := by simp [D₂, intDet2_def]; ring
            have h2' : intDet2 (a - d) (b - d) = D₁ := by simp [D₁, intDet2_def]; ring
            have hstep := pick_edge_split (hD_cab.symm ▸ hpos) hD3_0.symm hD1_pos hD2_pos
              (ih (intDet2 (d - c) (b - c)).natAbs (by omega) c d b (h1'.symm ▸ hD2_pos) rfl)
              (ih (intDet2 (a - d) (b - d)).natAbs (by omega) d a b (h2'.symm ▸ hD1_pos) rfl)
            rwa [hD_cab, latticeTriangle_cyclic, latticeTriangle_cyclic] at hstep
          · exact pick_interior_split hpos hD1_pos hD2_pos hD3_pos
              (ih D₁.natAbs (by omega) a b d hD1_pos rfl)
              (ih D₂.natAbs (by omega) b c d hD2_pos rfl)
              (ih D₃.natAbs (by omega) c a d hD3_pos rfl)

/-- **Pick's Theorem for nondegenerate lattice triangles**: for every nondegenerate lattice triangle
`latticeTriangle a b c`, `|det(b - a, c - a)| = 2 N - B - 2`, where `N` is the total number of
lattice points in the closed triangle and `B` is the number of lattice points on its frontier. -/
theorem pick_latticeTriangle (a b c : Fin 2 → ℤ) (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    ((intDet2 (b - a) (c - a)).natAbs : ℤ) =
      2 * ((latticePoints (latticeTriangle a b c)).ncard : ℤ) -
        ((latticePoints (frontier (latticeTriangle a b c))).ncard : ℤ) - 2 := by
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hpos' : 0 < intDet2 (c - a) (b - a) := by rw [intDet2_swap]; linarith
    have hnat : ((intDet2 (b - a) (c - a)).natAbs : ℤ) = intDet2 (c - a) (b - a) := by
      rw [intDet2_swap (c - a) (b - a), Int.natAbs_neg, Int.natAbs_of_nonneg hpos'.le]
    rw [hnat, ← latticeTriangle_swap_bc]
    exact pick_latticeTriangle_pos_aux _ a c b hpos' rfl
  · rw [Int.natAbs_of_nonneg hpos.le]
    exact pick_latticeTriangle_pos_aux _ a b c hpos rfl

end PickTriangle

/-! ### Section 5: Pick's Theorem for Strictly Positively Convex Lattice Polygons -/

section PickPolygon

private lemma pick_glue_along_segment {A B : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : Fin 2 → ℤ} (hpq : p ≠ q)
    (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B)
    (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (hAB : A ∩ B = segment ℝ (intToEuclidean 2 p) (intToEuclidean 2 q))
    (hE_A : segment ℝ (intToEuclidean 2 p) (intToEuclidean 2 q) ⊆ frontier A)
    (hE_B : segment ℝ (intToEuclidean 2 p) (intToEuclidean 2 q) ⊆ frontier B)
    (hfr_union : frontier (A ∪ B) ∪ segment ℝ (intToEuclidean 2 p) (intToEuclidean 2 q) =
      frontier A ∪ frontier B)
    (hfr_inter : frontier (A ∪ B) ∩ segment ℝ (intToEuclidean 2 p) (intToEuclidean 2 q) =
      {intToEuclidean 2 p, intToEuclidean 2 q}) :
    2 * ((latticePoints (A ∪ B)).ncard : ℤ) -
        ((latticePoints (frontier (A ∪ B))).ncard : ℤ) - 2 =
      (2 * ((latticePoints A).ncard : ℤ) - ((latticePoints (frontier A)).ncard : ℤ) - 2) +
      (2 * ((latticePoints B).ncard : ℤ) - ((latticePoints (frontier B)).ncard : ℤ) - 2) := by
  have hN := ncard_lat_union hA_bdd hB_bdd
  have hB1 := ncard_lat_union (hA_bdd.subset hA_closed.frontier_subset)
    (hB_bdd.subset hB_closed.frontier_subset)
  have hB2 := ncard_lat_union
    ((hA_bdd.union hB_bdd).subset (hA_closed.union hB_closed).frontier_subset)
    (isBounded_segment_int p q)
  have hfr_AB_inter : frontier A ∩ frontier B =
      segment ℝ (intToEuclidean 2 p) (intToEuclidean 2 q) :=
    Subset.antisymm (hAB ▸ inter_subset_inter hA_closed.frontier_subset hB_closed.frontier_subset)
      (subset_inter hE_A hE_B)
  rw [hAB] at hN; rw [hfr_AB_inter] at hB1
  rw [hfr_union, hfr_inter, show latticePoints {intToEuclidean 2 p, intToEuclidean 2 q} = {p, q} by
    ext z; simp, Set.ncard_pair hpq] at hB2
  omega

private lemma eraseVertex_last_isStrictlyPosConvex {k : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (k + 4)}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    (poly.eraseVertex (Fin.last (k + 3))).IsStrictlyPosConvex stdPlaneOrientation := by
  set poly' := poly.eraseVertex (Fin.last (k + 3))
  have hcast : ∀ j : Fin (k + 3), poly' j = poly j.castSucc := fun j ↦ by
    simp [poly', Fin.succAbove_last]
  refine ⟨by omega, fun i j hji hjr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  by_cases hil : i = Fin.last (k + 2)
  · subst hil
    have hrot : finRotate (k + 3) (Fin.last (k + 2)) = 0 := finRotate_last
    rw [hrot, hcast, hcast, hcast]
    have hj0 : 0 < j.val :=
      Nat.pos_of_ne_zero fun hv ↦ (by rwa [hrot] at hjr : j ≠ 0) (Fin.ext hv)
    have hjl : j.castSucc < (Fin.last (k + 2)).castSucc := by
      rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_last]
      have : j.val ≠ k + 2 := fun hv ↦ hji (Fin.ext hv); omega
    have harea := h.areaForm_vsub_zero_pos (a := j.castSucc) (b := (Fin.last (k + 2)).castSucc)
      (by simpa using hj0) hjl
    have heq : stdPlaneOrientation.areaForm
        (poly (0 : Fin (k + 3)).castSucc - poly (Fin.last (k + 2)).castSucc)
        (poly j.castSucc - poly (Fin.last (k + 2)).castSucc) =
        stdPlaneOrientation.areaForm
          (poly j.castSucc - poly 0) (poly (Fin.last (k + 2)).castSucc - poly 0) := by
      change stdPlaneOrientation.areaForm (poly 0 - poly (Fin.last (k + 2)).castSucc) _ = _
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    rw [heq]; simpa [vsub_eq_sub] using harea
  · have hi_lt : i.val + 1 < k + 3 := by
      have : i.val ≠ k + 2 := fun hv ↦ hil (Fin.ext hv); omega
    have hrot' : (finRotate (k + 3) i).castSucc = finRotate (k + 4) i.castSucc := by
      ext; rw [Fin.val_castSucc, Fin.coe_finRotate_of_add_one_lt hi_lt,
        Fin.coe_finRotate_of_add_one_lt (by simp; omega), Fin.val_castSucc]
    rw [hcast, hcast, hcast, hrot']
    simpa [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub] using
      h.vertex_mem_openEdgeHalfPlane i.castSucc j.castSucc
        (fun heq ↦ hji (Fin.castSucc_injective _ heq))
        (fun heq ↦ hjr (Fin.castSucc_injective _ (heq.trans hrot'.symm)))

private lemma shoelace_intDet2_eq_two_mul_signedArea {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {z : Fin n → Fin 2 → ℤ}
    (hz : ∀ i : Fin n, poly i = intToEuclidean 2 (z i)) :
    2 * poly.signedArea stdPlaneOrientation =
      ((∑ i : Fin n, intDet2 (z i) (z (finRotate n i)) : ℤ) : ℝ) := by
  rw [signedArea_stdPlaneOrientation_eq_sum_det]
  have h2 : 2 * (2⁻¹ * ∑ i : Fin n,
      (poly i 0 * poly (finRotate n i) 1 - poly i 1 * poly (finRotate n i) 0)) =
      ∑ i : Fin n, (poly i 0 * poly (finRotate n i) 1 - poly i 1 * poly (finRotate n i) 0) := by
    ring
  rw [h2]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hz, intDet2_def]

private lemma frontier_inter_chord_eq_endpoints {k : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (k + 4)}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    frontier (poly.hull ℝ) ∩ segment ℝ (poly 0) (poly (Fin.last (k + 2)).castSucc) =
      {poly 0, poly (Fin.last (k + 2)).castSucc} := by
  refine Subset.antisymm (fun x ⟨hx_fr, s, t, hs, ht, hst, hx⟩ ↦ ?_) ?_
  · by_cases ht0 : t = 0
    · exact Or.inl (by rw [← hx, ht0, show s = 1 by linarith]; simp)
    · by_cases hs0 : s = 0
      · exact Or.inr (by rw [← hx, hs0, show t = 1 by linarith]; simp)
      · exfalso
        have hs_pos : 0 < s := hs.lt_of_ne' hs0
        have ht_pos : 0 < t := ht.lt_of_ne' ht0
        have hx_int : x ∈ interior (poly.hull ℝ) := by
          rw [h.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]
          intro i; rw [mem_openEdgeHalfPlane_iff, vsub_eq_sub, ← hx]
          have h0_nn : 0 ≤ stdPlaneOrientation.areaForm (poly.edgeVec i) (poly 0 - poly i) :=
            mem_closedEdgeHalfPlane_iff.mp (h.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i 0)
          have hm_nn : 0 ≤ stdPlaneOrientation.areaForm (poly.edgeVec i)
              (poly (Fin.last (k + 2)).castSucc - poly i) :=
            mem_closedEdgeHalfPlane_iff.mp
              (h.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i (Fin.last (k + 2)).castSucc)
          have hv : s • poly 0 + t • poly (Fin.last (k + 2)).castSucc - poly i =
              s • (poly 0 - poly i) + t • (poly (Fin.last (k + 2)).castSucc - poly i) := by
            ext c; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination (poly i c) * hst
          rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          by_cases h0_inc : (0 : Fin (k + 4)) = i ∨ (0 : Fin (k + 4)) = finRotate (k + 4) i
          · have hm_ne_i : (Fin.last (k + 2)).castSucc ≠ i := by
              rintro rfl; rcases h0_inc with h0i | h0r
              · have := congrArg Fin.val h0i; simp at this
              · have hrot : finRotate (k + 4) (Fin.last (k + 2)).castSucc = Fin.last (k + 3) := by
                  ext; rw [Fin.coe_finRotate_of_add_one_lt (by simp)]; simp
                rw [hrot] at h0r; have := congrArg Fin.val h0r; simp at this
            have hm_ne_r : (Fin.last (k + 2)).castSucc ≠ finRotate (k + 4) i := by
              intro hmr; rcases h0_inc with h0i | h0r
              · subst h0i
                have hrot : finRotate (k + 4) (0 : Fin (k + 4)) = ⟨1, by omega⟩ := by
                  ext; rw [Fin.coe_finRotate_of_add_one_lt (by simp)]; rfl
                rw [hrot] at hmr; have := congrArg Fin.val hmr; simp at this
              · exact (by simp [Fin.ext_iff] : (Fin.last (k + 2)).castSucc ≠ (0 : Fin (k + 4)))
                  (hmr.trans h0r.symm)
            have hm_pos : 0 < stdPlaneOrientation.areaForm (poly.edgeVec i)
                (poly (Fin.last (k + 2)).castSucc - poly i) :=
              mem_openEdgeHalfPlane_iff.mp
                (h.vertex_mem_openEdgeHalfPlane i (Fin.last (k + 2)).castSucc hm_ne_i hm_ne_r)
            nlinarith
          · push Not at h0_inc
            have h0_pos : 0 < stdPlaneOrientation.areaForm (poly.edgeVec i) (poly 0 - poly i) :=
              mem_openEdgeHalfPlane_iff.mp (h.vertex_mem_openEdgeHalfPlane i 0 h0_inc.1 h0_inc.2)
            nlinarith
        exact hx_fr.2 hx_int
  · rintro _ (rfl | rfl)
    · exact ⟨h.frontier_hull_eq_boundary ▸ poly.apply_mem_boundary ℝ 0, left_mem_segment _ _ _⟩
    · exact ⟨h.frontier_hull_eq_boundary ▸ poly.apply_mem_boundary ℝ (Fin.last (k + 2)).castSucc,
        right_mem_segment _ _ _⟩

private lemma pick_convex_polygon_step {k : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (k + 4)}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {z : Fin (k + 4) → Fin 2 → ℤ}
    (hz : ∀ i : Fin (k + 4), poly i = intToEuclidean 2 (z i))
    (hih : ∑ i : Fin (k + 3), intDet2 (z i.castSucc) (z (finRotate (k + 3) i).castSucc) =
      2 * ((latticePoints ((poly.eraseVertex (Fin.last (k + 3))).hull ℝ)).ncard : ℤ) -
        ((latticePoints (frontier ((poly.eraseVertex (Fin.last (k + 3))).hull ℝ))).ncard : ℤ) - 2) :
    ∑ i : Fin (k + 4), intDet2 (z i) (z (finRotate (k + 4) i)) =
      2 * ((latticePoints (poly.hull ℝ)).ncard : ℤ) -
        ((latticePoints (frontier (poly.hull ℝ))).ncard : ℤ) - 2 := by
  set poly' := poly.eraseVertex (Fin.last (k + 3))
  have h' : poly'.IsStrictlyPosConvex stdPlaneOrientation := eraseVertex_last_isStrictlyPosConvex h
  let z' : Fin (k + 3) → Fin 2 → ℤ := fun i ↦ z i.castSucc
  have hz' : ∀ i : Fin (k + 3), poly' i = intToEuclidean 2 (z' i) := fun i ↦ by
    simp [poly', z', Fin.succAbove_last, hz]
  set p0 := z 0; set pm := z (Fin.last (k + 2)).castSucc; set pl := z (Fin.last (k + 3))
  have hdet_ear_pos : 0 < intDet2 (pm - p0) (pl - p0) := by
    have harea := h.areaForm_vsub_zero_pos
      (a := (Fin.last (k + 2)).castSucc) (b := Fin.last (k + 3)) (by simp) (by simp [Fin.lt_def])
    have hreal : (0 : ℝ) < (intDet2 (pm - p0) (pl - p0) : ℝ) := by
      rw [intDet2_cast_eq_stdPlaneOrientation_areaForm, map_sub (intToEuclidean 2),
        map_sub (intToEuclidean 2)]
      simpa [p0, pm, pl, hz, vsub_eq_sub] using harea
    exact_mod_cast hreal
  have hear := pick_latticeTriangle p0 pm pl hdet_ear_pos.ne'
  rw [Int.natAbs_of_nonneg hdet_ear_pos.le] at hear
  have hins : poly'.insertVertex (Fin.last (k + 2)) (poly (Fin.last (k + 3))) = poly := by
    simpa [poly'] using poly.insertVertex_eraseVertex_succ (Fin.last (k + 2))
  have hsum_split : ∑ i : Fin (k + 4), intDet2 (z i) (z (finRotate (k + 4) i)) =
      (∑ i : Fin (k + 3), intDet2 (z' i) (z' (finRotate (k + 3) i))) +
        intDet2 (pm - p0) (pl - p0) := by
    have harea_ins := signedArea_insertVertex stdPlaneOrientation poly' (Fin.last (k + 2))
      (poly (Fin.last (k + 3)))
    rw [hins] at harea_ins
    have hR2 : stdPlaneOrientation.areaForm (poly (Fin.last (k + 3)) -ᵥ poly' (Fin.last (k + 2)))
        (poly' (finRotate (k + 3) (Fin.last (k + 2))) -ᵥ poly' (Fin.last (k + 2))) =
        (intDet2 (pm - p0) (pl - p0) : ℝ) := by
      rw [finRotate_last, hz', hz', hz]
      change stdPlaneOrientation.areaForm (intToEuclidean 2 pl - intToEuclidean 2 pm)
        (intToEuclidean 2 p0 - intToEuclidean 2 pm) = _
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, intToEuclidean_apply,
        intDet2_def, Pi.sub_apply, Int.cast_sub, Int.cast_mul]; ring
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add, ← shoelace_intDet2_eq_two_mul_signedArea hz,
      ← shoelace_intDet2_eq_two_mul_signedArea hz', ← hR2, harea_ins]; ring
  have hfan_last : (h.fanTriangle (Fin.last (k + 1))).closedInterior =
      latticeTriangle p0 pm pl := by
    rw [← (h.fanTriangle (Fin.last (k + 1))).toPolygon_hull_eq_closedInterior,
      ← latticeTriPoly_hull]
    congr 1; apply Polygon.ext; intro i; fin_cases i <;> simp [latticeTriPoly, p0, pm, pl, hz]
  have hfan_init : ∀ r : Fin (k + 1),
      (h.fanTriangle r.castSucc).closedInterior = (h'.fanTriangle r).closedInterior := fun r ↦ by
    rw [← (h.fanTriangle r.castSucc).toPolygon_hull_eq_closedInterior,
      ← (h'.fanTriangle r).toPolygon_hull_eq_closedInterior]
    congr 1; apply Polygon.ext; intro i; fin_cases i <;> simp [poly']
  have hhull_eq : poly.hull ℝ = poly'.hull ℝ ∪ latticeTriangle p0 pm pl := by
    rw [h.hull_eq_iUnion_fanTriangle, h'.hull_eq_iUnion_fanTriangle, ← hfan_last]
    ext x; simp only [mem_iUnion, mem_union]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
      · exact Or.inl ⟨j, hfan_init j ▸ hr⟩
      · exact Or.inr hr
    · rcases hx with ⟨j, hj⟩ | hl
      · exact ⟨j.castSucc, (hfan_init j).symm ▸ hj⟩
      · exact ⟨Fin.last (k + 1), hl⟩
  have hlast_edge : poly'.edgeSet ℝ (Fin.last (k + 2)) =
      segment ℝ (intToEuclidean 2 p0) (intToEuclidean 2 pm) := by
    rw [edgeSet, affineSegment_eq_segment, finRotate_last, segment_symm, hz', hz']; rfl
  have hE_A : segment ℝ (intToEuclidean 2 p0) (intToEuclidean 2 pm) ⊆ frontier (poly'.hull ℝ) := by
    rw [h'.frontier_hull_eq_boundary, ← hlast_edge]
    exact subset_iUnion (fun i ↦ poly'.edgeSet ℝ i) (Fin.last (k + 2))
  have hE_B : segment ℝ (intToEuclidean 2 p0) (intToEuclidean 2 pm) ⊆
      frontier (latticeTriangle p0 pm pl) := by
    rw [frontier_latticeTriangle_eq hdet_ear_pos.ne']
    exact subset_union_of_subset_left subset_union_left _
  have hAB : poly'.hull ℝ ∩ latticeTriangle p0 pm pl =
      segment ℝ (intToEuclidean 2 p0) (intToEuclidean 2 pm) := by
    refine Subset.antisymm (fun x ⟨hxA, hxB⟩ ↦ ?_)
      (subset_inter (hE_A.trans poly'.isCompact_hull.isClosed.frontier_subset)
        (hE_B.trans (isCompact_latticeTriangle p0 pm pl).isClosed.frontier_subset))
    have hx_half := mem_iInter.mp (h'.hull_eq_iInter_closedEdgeHalfPlane ▸ hxA) (Fin.last (k + 2))
    rw [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_last, hz', hz', vsub_eq_sub,
      vsub_eq_sub] at hx_half
    change 0 ≤ stdPlaneOrientation.areaForm (intToEuclidean 2 p0 - intToEuclidean 2 pm)
      (x - intToEuclidean 2 pm) at hx_half
    obtain ⟨hB0, _, _⟩ := (mem_latticeTriangle_iff_areaForm hdet_ear_pos).mp hxB
    exact mem_segment_of_mem_latticeTriangle_areaForm_zero hdet_ear_pos hxB
      (by rw [areaForm_edge_rev] at hB0 ⊢; linarith)
  have hfr_union : frontier (poly'.hull ℝ ∪ latticeTriangle p0 pm pl) ∪
      segment ℝ (intToEuclidean 2 p0) (intToEuclidean 2 pm) =
      frontier (poly'.hull ℝ) ∪ frontier (latticeTriangle p0 pm pl) := by
    rw [← hhull_eq, h.frontier_hull_eq_boundary, h'.frontier_hull_eq_boundary,
      frontier_latticeTriangle_eq hdet_ear_pos.ne', ← hins, boundary_insertVertex,
      finRotate_last, affineSegment_eq_segment, affineSegment_eq_segment, hz', hz', hz]
    change _ ∪ _ = poly'.boundary ℝ ∪ _
    have hbd' : poly'.boundary ℝ =
        (⋃ (j : Fin (k + 3)) (_ : j ≠ Fin.last (k + 2)), poly'.edgeSet ℝ j) ∪
          segment ℝ (intToEuclidean 2 p0) (intToEuclidean 2 pm) := by
      ext x; simp only [Polygon.boundary, mem_iUnion, mem_union, exists_prop]
      refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hx ↦ ?_⟩
      · by_cases hjl : j = Fin.last (k + 2)
        · exact Or.inr (hlast_edge ▸ hjl ▸ hj)
        · exact Or.inl ⟨j, hjl, hj⟩
      · rcases hx with ⟨j, _, hj⟩ | hxE
        · exact ⟨j, hj⟩
        · exact ⟨Fin.last (k + 2), hlast_edge.symm ▸ hxE⟩
    rw [hbd']; ext x; simp only [mem_union]; tauto
  have hfr_inter : frontier (poly'.hull ℝ ∪ latticeTriangle p0 pm pl) ∩
      segment ℝ (intToEuclidean 2 p0) (intToEuclidean 2 pm) =
      {intToEuclidean 2 p0, intToEuclidean 2 pm} := by
    rw [← hhull_eq, ← hz 0, ← hz (Fin.last (k + 2)).castSucc]
    exact frontier_inter_chord_eq_endpoints h
  have hp0_ne_pm : p0 ≠ pm := fun heq ↦ hdet_ear_pos.ne' (by simp [heq, intDet2_def])
  have hglue := pick_glue_along_segment hp0_ne_pm poly'.isBounded_hull
    (isCompact_latticeTriangle p0 pm pl).isBounded poly'.isCompact_hull.isClosed
    (isCompact_latticeTriangle p0 pm pl).isClosed hAB hE_A hE_B hfr_union hfr_inter
  rw [hhull_eq, hsum_split, hih, hear, hglue]

private lemma pick_convex_polygon_aux :
    ∀ (m : ℕ) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) (m + 3)),
      poly.IsStrictlyPosConvex stdPlaneOrientation →
      ∀ (z : Fin (m + 3) → Fin 2 → ℤ),
        (∀ i : Fin (m + 3), poly i = intToEuclidean 2 (z i)) →
        ∑ i : Fin (m + 3), intDet2 (z i) (z (finRotate (m + 3) i)) =
          2 * ((latticePoints (poly.hull ℝ)).ncard : ℤ) -
            ((latticePoints (frontier (poly.hull ℝ))).ncard : ℤ) - 2 := by
  intro m; induction m with
  | zero =>
    intro poly h z hz
    have hpoly_eq : poly = latticeTriPoly (z 0) (z 1) (z 2) := by
      ext i; fin_cases i <;> simp [latticeTriPoly, hz]
    have harea_pos : 0 < poly.signedArea stdPlaneOrientation := h.signedArea_pos
    have hdet_pos : 0 < intDet2 (z 1 - z 0) (z 2 - z 0) := by
      have : (0 : ℝ) < (intDet2 (z 1 - z 0) (z 2 - z 0) : ℝ) := by
        rw [intDet2_cast_eq_stdPlaneOrientation_areaForm, map_sub (intToEuclidean 2),
          map_sub (intToEuclidean 2), ← hz 0, ← hz 1, ← hz 2]
        rw [signedArea_three] at harea_pos; simpa [vsub_eq_sub] using (by linarith :
          0 < stdPlaneOrientation.areaForm (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0))
      exact_mod_cast this
    have hsum_eq : ∑ i : Fin 3, intDet2 (z i) (z (finRotate 3 i)) =
        intDet2 (z 1 - z 0) (z 2 - z 0) := by
      rw [Fin.sum_univ_three]
      have hrot : finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 := by decide
      rw [hrot.1, hrot.2.1, hrot.2.2]; simp only [intDet2_def, Pi.sub_apply]; ring
    rw [hsum_eq, hpoly_eq, latticeTriPoly_hull]
    have htri := pick_latticeTriangle (z 0) (z 1) (z 2) hdet_pos.ne'
    rwa [Int.natAbs_of_nonneg hdet_pos.le] at htri
  | succ k ih =>
    intro poly h z hz
    exact pick_convex_polygon_step h hz
      (ih _ (eraseVertex_last_isStrictlyPosConvex h) (fun i ↦ z i.castSucc)
        (fun i ↦ by simp [Fin.succAbove_last, hz]))

/-- **Pick's Theorem (integer shoelace form)**: for any strictly positively convex lattice
polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) n` with integer vertex coordinates `z`,
`∑ i, intDet2 (z i) (z (finRotate n i)) = 2 N - B - 2`, where `N` and `B` are the numbers of
lattice points in `poly.hull ℝ` and `frontier (poly.hull ℝ)`. -/
theorem IsStrictlyPosConvex.pick_theorem_int {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {z : Fin n → Fin 2 → ℤ}
    (hz : ∀ i : Fin n, poly i = AlgebraicGeometry.intToEuclidean 2 (z i)) :
    ∑ i : Fin n, intDet2 (z i) (z (finRotate n i)) =
      2 * ((latticePoints (poly.hull ℝ)).ncard : ℤ) -
        ((latticePoints (frontier (poly.hull ℝ))).ncard : ℤ) - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel h.three_le).symm⟩
  exact pick_convex_polygon_aux m poly h z hz

/-- **Pick's Theorem**: for any strictly positively convex lattice polygon
`poly : Polygon (EuclideanSpace ℝ (Fin 2)) n`,
`volume.real (poly.hull ℝ) = N - B / 2 - 1`, where `N` is the number of lattice points in
`poly.hull ℝ` and `B` is the number of lattice points in `frontier (poly.hull ℝ)`. -/
theorem IsStrictlyPosConvex.pick_theorem {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hlat : poly.IsLatticePolygon) :
    volume.real (poly.hull ℝ) =
      ((latticePoints (poly.hull ℝ)).ncard : ℝ) -
        ((latticePoints (frontier (poly.hull ℝ))).ncard : ℝ) / 2 - 1 := by
  choose z hz using hlat
  have hcast : ((∑ i : Fin n, intDet2 (z i) (z (finRotate n i)) : ℤ) : ℝ) =
      2 * ((latticePoints (poly.hull ℝ)).ncard : ℝ) -
        ((latticePoints (frontier (poly.hull ℝ))).ncard : ℝ) - 2 := by
    have := congrArg (Int.cast (R := ℝ)) (h.pick_theorem_int hz); simpa using this
  have h2 := shoelace_intDet2_eq_two_mul_signedArea hz
  rw [h.measureReal_hull_eq_signedArea]; linarith

/-- **Pick's Theorem (interior-plus-boundary form)**: for any strictly positively convex lattice
polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) n`,
`volume.real (poly.hull ℝ) = I + B / 2 - 1`, where `I` is the number of lattice points in
`interior (poly.hull ℝ)` and `B` is the number of lattice points in `frontier (poly.hull ℝ)`. -/
theorem IsStrictlyPosConvex.pick_theorem_interior {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hlat : poly.IsLatticePolygon) :
    volume.real (poly.hull ℝ) =
      ((latticePoints (interior (poly.hull ℝ))).ncard : ℝ) +
        ((latticePoints (frontier (poly.hull ℝ))).ncard : ℝ) / 2 - 1 := by
  have hclosed : IsClosed (poly.hull ℝ) := poly.isCompact_hull.isClosed
  have hsplit : poly.hull ℝ = interior (poly.hull ℝ) ∪ frontier (poly.hull ℝ) := by
    rw [hclosed.frontier_eq, union_sdiff_cancel interior_subset]
  have hdisj : Disjoint (latticePoints (interior (poly.hull ℝ)))
      (latticePoints (frontier (poly.hull ℝ))) :=
    Set.disjoint_iff.mpr fun _ ⟨hi, hf⟩ ↦ hf.2 hi
  have hfin := finite_latticePoints_of_isBounded poly.isBounded_hull
  have hcard : (latticePoints (poly.hull ℝ)).ncard =
      (latticePoints (interior (poly.hull ℝ))).ncard +
        (latticePoints (frontier (poly.hull ℝ))).ncard := by
    conv_lhs => rw [hsplit]
    rw [latticePoints_union,
      Set.ncard_union_eq hdisj (hfin.subset (latticePoints_subset_latticePoints interior_subset))
        (hfin.subset (latticePoints_subset_latticePoints hclosed.frontier_subset))]
  rw [h.pick_theorem hlat, hcard, Nat.cast_add]; ring

end PickPolygon

/-! ### Section 6: Positive and Sharpness Witnesses -/

section Witnesses

/-- `Polygon.unitSquarePolygon` is a lattice polygon. -/
theorem isLatticePolygon_unitSquarePolygon : unitSquarePolygon.IsLatticePolygon := by
  intro i; fin_cases i
  · exact ⟨![0, 0], by ext j; fin_cases j <;> simp⟩
  · exact ⟨![1, 0], by ext j; fin_cases j <;> simp⟩
  · exact ⟨![1, 1], by ext j; fin_cases j <;> simp⟩
  · exact ⟨![0, 1], by ext j; fin_cases j <;> simp⟩

/-- `Polygon.unitSquarePolygon` has convex-hull Lebesgue measure `1`. -/
theorem measureReal_hull_unitSquarePolygon : volume.real (unitSquarePolygon.hull ℝ) = 1 := by
  rw [isStrictlyPosConvex_unitSquarePolygon.measureReal_hull_eq_signedArea,
    signedArea_unitSquarePolygon]

private lemma latticePoints_hull_unitSquarePolygon :
    latticePoints (unitSquarePolygon.hull ℝ) = {![0, 0], ![1, 0], ![1, 1], ![0, 1]} := by
  ext z
  rw [mem_latticePoints, isStrictlyPosConvex_unitSquarePolygon.hull_eq_iInter_closedEdgeHalfPlane,
    mem_iInter]
  simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, mem_insert_iff,
    mem_singleton_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [finRotate_apply, Fin.reduceAdd, unitSquarePolygon_zero, unitSquarePolygon_one,
      unitSquarePolygon_two, unitSquarePolygon_three, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply, intToEuclidean_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1 h2 h3
    have hz0 : 0 ≤ z 0 ∧ z 0 ≤ 1 := ⟨by exact_mod_cast (by linarith : (0 : ℝ) ≤ z 0),
      by exact_mod_cast (by linarith : (z 0 : ℝ) ≤ 1)⟩
    have hz1 : 0 ≤ z 1 ∧ z 1 ≤ 1 := ⟨by exact_mod_cast (by linarith : (0 : ℝ) ≤ z 1),
      by exact_mod_cast (by linarith : (z 1 : ℝ) ≤ 1)⟩
    rcases (by omega : (z 0 = 0 ∨ z 0 = 1) ∧ (z 1 = 0 ∨ z 1 = 1)) with ⟨hx | hx, hy | hy⟩
    · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [hx, hy])
    · exact Or.inr (Or.inr (Or.inr (funext fun i ↦ by fin_cases i <;> simp [hx, hy])))
    · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [hx, hy]))
    · exact Or.inr (Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [hx, hy])))
  · rintro (rfl | rfl | rfl | rfl) i <;> fin_cases i <;> simp [finRotate_apply, Fin.reduceAdd]

/-- `Polygon.unitSquarePolygon` contains `4` lattice points in its closed convex hull. -/
theorem ncard_latticePoints_hull_unitSquarePolygon :
    (latticePoints (unitSquarePolygon.hull ℝ)).ncard = 4 := by
  rw [latticePoints_hull_unitSquarePolygon, Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]

/-- `Polygon.unitSquarePolygon` contains `4` lattice points on its frontier. -/
theorem ncard_latticePoints_frontier_unitSquarePolygon :
    (latticePoints (frontier (unitSquarePolygon.hull ℝ))).ncard = 4 := by
  have heq : latticePoints (frontier (unitSquarePolygon.hull ℝ)) =
      latticePoints (unitSquarePolygon.hull ℝ) := by
    refine Subset.antisymm
      (latticePoints_subset_latticePoints unitSquarePolygon.isCompact_hull.isClosed.frontier_subset)
      fun z hz ↦ ?_
    rw [latticePoints_hull_unitSquarePolygon] at hz
    rw [mem_latticePoints, isStrictlyPosConvex_unitSquarePolygon.frontier_hull_eq_boundary]
    have hmem : ∀ (i : Fin 4) (v : Fin 2 → ℤ), intToEuclidean 2 v = unitSquarePolygon i →
        intToEuclidean 2 v ∈ unitSquarePolygon.boundary ℝ :=
      fun i _ hv ↦ hv ▸ unitSquarePolygon.apply_mem_boundary ℝ i
    rcases hz with rfl | rfl | rfl | rfl
    · exact hmem 0 _ (by ext j; fin_cases j <;> simp)
    · exact hmem 1 _ (by ext j; fin_cases j <;> simp)
    · exact hmem 2 _ (by ext j; fin_cases j <;> simp)
    · exact hmem 3 _ (by ext j; fin_cases j <;> simp)
  rw [heq, ncard_latticePoints_hull_unitSquarePolygon]

/-- Counterclockwise half-unit square `((0, 0), (1/2, 0), (1/2, 1/2), (0, 1/2))` in
`EuclideanSpace ℝ (Fin 2)`, serving as a sharpness witness showing that Pick's theorem fails
without the lattice-polygon hypothesis. -/
noncomputable def halfUnitSquarePolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[2⁻¹, 0], !₂[2⁻¹, 2⁻¹], !₂[0, 2⁻¹]]⟩

/-- Definitional unfolding of `Polygon.halfUnitSquarePolygon`. -/
theorem halfUnitSquarePolygon_def :
    halfUnitSquarePolygon = ⟨![!₂[0, 0], !₂[2⁻¹, 0], !₂[2⁻¹, 2⁻¹], !₂[0, 2⁻¹]]⟩ := by rfl

/-- Vertex `0` of `Polygon.halfUnitSquarePolygon` is `(0, 0)`. -/
@[simp, grind =] theorem halfUnitSquarePolygon_zero : halfUnitSquarePolygon 0 = !₂[0, 0] := by rfl

/-- Vertex `1` of `Polygon.halfUnitSquarePolygon` is `(1/2, 0)`. -/
@[simp, grind =] theorem halfUnitSquarePolygon_one : halfUnitSquarePolygon 1 = !₂[2⁻¹, 0] := by rfl

/-- Vertex `2` of `Polygon.halfUnitSquarePolygon` is `(1/2, 1/2)`. -/
@[simp, grind =] theorem halfUnitSquarePolygon_two :
    halfUnitSquarePolygon 2 = !₂[2⁻¹, 2⁻¹] := by rfl

/-- Vertex `3` of `Polygon.halfUnitSquarePolygon` is `(0, 1/2)`. -/
@[simp, grind =] theorem halfUnitSquarePolygon_three :
    halfUnitSquarePolygon 3 = !₂[0, 2⁻¹] := by rfl

/-- `Polygon.halfUnitSquarePolygon` is strictly positively convex under `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_halfUnitSquarePolygon :
    halfUnitSquarePolygon.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | (simp [finRotate_apply, Fin.reduceAdd])

/-- `Polygon.halfUnitSquarePolygon` is not a lattice polygon. -/
theorem not_isLatticePolygon_halfUnitSquarePolygon : ¬ halfUnitSquarePolygon.IsLatticePolygon := by
  intro hlat; obtain ⟨z, hz⟩ := hlat 1
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hz
  simp only [halfUnitSquarePolygon_one, Matrix.cons_val_zero, intToEuclidean_apply] at h0
  have : (2 * z 0 : ℤ) = 1 := by apply Int.cast_injective (α := ℝ); push_cast; linarith
  omega

/-- `Polygon.halfUnitSquarePolygon` has convex-hull Lebesgue measure `4⁻¹`. -/
theorem measureReal_hull_halfUnitSquarePolygon :
    volume.real (halfUnitSquarePolygon.hull ℝ) = 4⁻¹ := by
  rw [isStrictlyPosConvex_halfUnitSquarePolygon.measureReal_hull_eq_signedArea,
    signedArea_four_eq_diag]; simp; norm_num

private lemma latticePoints_hull_halfUnitSquarePolygon :
    latticePoints (halfUnitSquarePolygon.hull ℝ) = {0} := by
  ext z
  rw [mem_latticePoints,
    isStrictlyPosConvex_halfUnitSquarePolygon.hull_eq_iInter_closedEdgeHalfPlane, mem_iInter]
  simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h i ↦ by subst h; fin_cases i <;> simp [finRotate_apply]⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [finRotate_apply, Fin.reduceAdd, halfUnitSquarePolygon_zero, halfUnitSquarePolygon_one,
    halfUnitSquarePolygon_two, halfUnitSquarePolygon_three, PiLp.sub_apply,
    stdPlaneOrientation_areaForm_apply, intToEuclidean_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1 h2 h3
  have hz0_ge : 0 ≤ z 0 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ z 0)
  have hz0_lt : z 0 < 1 := by exact_mod_cast (by linarith : (z 0 : ℝ) < 1)
  have hz1_ge : 0 ≤ z 1 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ z 1)
  have hz1_lt : z 1 < 1 := by exact_mod_cast (by linarith : (z 1 : ℝ) < 1)
  funext i; fin_cases i <;> simp <;> omega

/-- `Polygon.halfUnitSquarePolygon` contains exactly `1` lattice point in its closed hull. -/
theorem ncard_latticePoints_hull_halfUnitSquarePolygon :
    (latticePoints (halfUnitSquarePolygon.hull ℝ)).ncard = 1 := by
  rw [latticePoints_hull_halfUnitSquarePolygon, ncard_singleton]

/-- `Polygon.halfUnitSquarePolygon` contains exactly `1` lattice point on its frontier. -/
theorem ncard_latticePoints_frontier_halfUnitSquarePolygon :
    (latticePoints (frontier (halfUnitSquarePolygon.hull ℝ))).ncard = 1 := by
  have heq : latticePoints (frontier (halfUnitSquarePolygon.hull ℝ)) = {0} :=
    Subset.antisymm (latticePoints_hull_halfUnitSquarePolygon ▸ latticePoints_subset_latticePoints
      halfUnitSquarePolygon.isCompact_hull.isClosed.frontier_subset) (by
      rw [singleton_subset_iff, mem_latticePoints,
        isStrictlyPosConvex_halfUnitSquarePolygon.frontier_hull_eq_boundary]
      exact (show intToEuclidean 2 0 = halfUnitSquarePolygon 0 by ext j; fin_cases j <;> simp) ▸
        halfUnitSquarePolygon.apply_mem_boundary ℝ 0)
  rw [heq, ncard_singleton]

/-- **Sharpness witness**: `Polygon.halfUnitSquarePolygon` is strictly positively convex yet fails
Pick's area formula because it is not a lattice polygon (`4⁻¹ ≠ 1 - 1 / 2 - 1`). -/
theorem halfUnitSquarePolygon_fails_pick :
    volume.real (halfUnitSquarePolygon.hull ℝ) ≠
      ((latticePoints (halfUnitSquarePolygon.hull ℝ)).ncard : ℝ) -
        ((latticePoints (frontier (halfUnitSquarePolygon.hull ℝ))).ncard : ℝ) / 2 - 1 := by
  rw [measureReal_hull_halfUnitSquarePolygon, ncard_latticePoints_hull_halfUnitSquarePolygon,
    ncard_latticePoints_frontier_halfUnitSquarePolygon]
  norm_num

end Witnesses

end Polygon
