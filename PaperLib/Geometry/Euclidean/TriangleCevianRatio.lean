module

public import PaperLib.Geometry.Euclidean.SimplexBarycentric

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normal Intersecting Centers and Cevian Ratios on Euclidean Triangles

This module defines normal intersecting centers (`Affine.Triangle.IsNormalCevian`) and directed
triangle cevian / intersecting ratios (`Affine.Triangle.cevianRatio`) for arbitrary triangles in a
Euclidean affine space, expresses `cevianRatio` as a ratio of barycentric coordinates, proves the
generalized Ceva product theorem (`= 1`) and transitivity for all normal intersecting centers
(interior or exterior), establishes the inverse and symmetric barycentric frame formulas, proves
the vertex-to-foot fractional and integral ratio identities (`λ_{V_i F_i}(P) = λ_{ij} + λ_{ik}`),
and provides concrete interior, exterior, and Steiner-circumellipse sharpness witnesses.

## Main declarations

* `Affine.Triangle.IsNormalCevian`, `Affine.Triangle.isNormalCevian_def`,
  `Affine.Triangle.isNormalCevian_iff_ne_zero_ne_one`,
  `Affine.Triangle.IsNormalCevian.of_mem_interior`,
  `Affine.Triangle.IsNormalCevian.mem_affineSpan`,
  `Affine.Triangle.IsNormalCevian.barycentricCoord_ne_zero`,
  `Affine.Triangle.IsNormalCevian.barycentricCoord_ne_one`: normal intersecting center predicate.
* `Affine.Triangle.cevianRatio`, `Affine.Triangle.cevianRatio_def`,
  `Affine.Triangle.cevianRatio_apply`,
  `Affine.Triangle.cevianRatio_eq_barycentricCoord_div`,
  `Affine.Triangle.IsNormalCevian.cevianRatio_eq_div`: directed cevian ratio and barycentric
  quotient identity.
* `Affine.Triangle.cevianRatio_ne_zero`, `Affine.Triangle.cevianRatio_mul_symm`,
  `Affine.Triangle.cevianRatio_mul_eq_one`, `Affine.Triangle.cevianRatio_mul_cyc`,
  `Affine.Triangle.cevianRatio_trans`: Ceva product and multiplicative laws.
* `Affine.Triangle.one_add_cevianRatio_add_ne_zero`,
  `Affine.Triangle.barycentricCoord_eq_inv_one_add_cevianRatio`,
  `Affine.Triangle.barycentricCoord_eq_cevianRatio_div`,
  `Affine.Triangle.barycentricCoord_eq_symm`: inverse and symmetric frame-component formulas.
* `Affine.Triangle.segmentFractionalRatio_cevianPoint_eq_cevianRatio_add`,
  `Affine.Triangle.segmentIntegralRatio_cevianPoint_eq`,
  `Affine.Triangle.segmentIntegralRatio_cevianPoint_eq_one_sub`: vertex-to-foot ratio formulas.
* `Affine.Triangle.cevianRatio_witness_interior`,
  `Affine.Triangle.cevianRatio_witness_exterior`,
  `Affine.Triangle.cevianRatio_witness_vanishing_denom`: concrete 2D witnesses.
-/

public section

namespace Affine.Triangle

open PaperLib.Affine.Simplex

section Definitions

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V P]

/-- A point `P₀` is a normal intersecting center of a triangle `T` if it lies in the affine
plane spanned by `T` and all three barycentric coordinates of `P₀` avoid both `0` (the sidelines)
and `1` (the lines through each vertex parallel to the opposite side). -/
def IsNormalCevian (T : Triangle ℝ P) (P₀ : P) : Prop :=
  P₀ ∈ affineSpan ℝ (Set.range T.points) ∧
    ∀ i : Fin 3, barycentricCoord T P₀ i ≠ 0 ∧ barycentricCoord T P₀ i ≠ 1

/-- Definitional unfolding of `Affine.Triangle.IsNormalCevian`. -/
theorem isNormalCevian_def (T : Triangle ℝ P) (P₀ : P) :
    T.IsNormalCevian P₀ ↔
      P₀ ∈ affineSpan ℝ (Set.range T.points) ∧
        ∀ i : Fin 3, barycentricCoord T P₀ i ≠ 0 ∧ barycentricCoord T P₀ i ≠ 1 := by
  rfl

/-- Explicit three-vertex characterization of `Affine.Triangle.IsNormalCevian`. -/
theorem isNormalCevian_iff_ne_zero_ne_one (T : Triangle ℝ P) (P₀ : P) :
    T.IsNormalCevian P₀ ↔
      P₀ ∈ affineSpan ℝ (Set.range T.points) ∧
        barycentricCoord T P₀ 0 ≠ 0 ∧ barycentricCoord T P₀ 0 ≠ 1 ∧
        barycentricCoord T P₀ 1 ≠ 0 ∧ barycentricCoord T P₀ 1 ≠ 1 ∧
        barycentricCoord T P₀ 2 ≠ 0 ∧ barycentricCoord T P₀ 2 ≠ 1 := by
  rw [isNormalCevian_def, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  tauto

/-- Every point in the open interior of `T` is a normal intersecting center. -/
theorem IsNormalCevian.of_mem_interior {T : Triangle ℝ P} {P₀ : P} (hP₀ : P₀ ∈ T.interior) :
    T.IsNormalCevian P₀ := by
  refine ⟨T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hP₀),
    fun i ↦ ⟨?_, ?_⟩⟩
  · exact (barycentricCoord_pos_of_mem_interior T hP₀ i).ne'
  · exact (barycentricCoord_lt_one_of_mem_interior T hP₀ i).ne

/-- A normal intersecting center lies in the affine plane of `T`. -/
theorem IsNormalCevian.mem_affineSpan {T : Triangle ℝ P} {P₀ : P} (h : T.IsNormalCevian P₀) :
    P₀ ∈ affineSpan ℝ (Set.range T.points) :=
  h.1

/-- Every barycentric coordinate of a normal intersecting center is nonzero. -/
theorem IsNormalCevian.barycentricCoord_ne_zero {T : Triangle ℝ P} {P₀ : P}
    (h : T.IsNormalCevian P₀) (i : Fin 3) :
    barycentricCoord T P₀ i ≠ 0 :=
  (h.2 i).1

/-- Every barycentric coordinate of a normal intersecting center differs from `1`. -/
theorem IsNormalCevian.barycentricCoord_ne_one {T : Triangle ℝ P} {P₀ : P}
    (h : T.IsNormalCevian P₀) (i : Fin 3) :
    barycentricCoord T P₀ i ≠ 1 :=
  (h.2 i).2

/-- The directed cevian / intersecting ratio $\lambda_{V_i V_j}^{P_0}$ of `P₀` along edge
`(T.points i, T.points j)`, defined as the directed fractional ratio of the opposite cevian foot
`cevianPoint T P₀ (-(i + j))` along `(T.points i, T.points j)`. -/
noncomputable def cevianRatio (T : Triangle ℝ P) (P₀ : P) (i j : Fin 3) : ℝ :=
  EuclideanGeometry.segmentFractionalRatio (T.points i) (T.points j)
    (cevianPoint T P₀ (-(i + j)))

/-- Definitional function-level unfolding of `Affine.Triangle.cevianRatio`. -/
theorem cevianRatio_def (T : Triangle ℝ P) (P₀ : P) :
    (T.cevianRatio P₀ : Fin 3 → Fin 3 → ℝ) = fun i j ↦
      EuclideanGeometry.segmentFractionalRatio (T.points i) (T.points j)
        (cevianPoint T P₀ (-(i + j))) := by
  rfl

/-- Pointwise evaluation formula for `Affine.Triangle.cevianRatio`. -/
@[grind =]
theorem cevianRatio_apply (T : Triangle ℝ P) (P₀ : P) (i j : Fin 3) :
    T.cevianRatio P₀ i j =
      EuclideanGeometry.segmentFractionalRatio (T.points i) (T.points j)
        (cevianPoint T P₀ (-(i + j))) := by
  rfl

end Definitions

section CevianAlgebra

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V P]

private lemma neg_add_ne_left {i j : Fin 3} (hij : i ≠ j) : -(i + j) ≠ i := by
  revert i j hij; decide

private lemma neg_add_ne_right {i j : Fin 3} (hij : i ≠ j) : -(i + j) ≠ j := by
  revert i j hij; decide

private lemma sum_fin3_eq_three {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 3 → ℝ) :
    ∑ m : Fin 3, f m = f i + f j + f k := by
  revert i j k hij hik hjk
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_three] <;>
    ring

omit [InnerProductSpace ℝ V] in
private lemma sum_fin3_vsub_eq_three {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 3 → V) :
    ∑ m : Fin 3, f m = f i + f j + f k := by
  revert i j k hij hik hjk
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_three] <;>
    abel

/-- Fundamental barycentric-quotient formula for `Affine.Triangle.cevianRatio`: for `i ≠ j`, if
`P₀` lies in the triangle's affine plane with `β_{-(i+j)}(P₀) ≠ 1` and `β_i(P₀) ≠ 0`, then
$\lambda_{V_i V_j}^{P_0} = \beta_j(P_0) / \beta_i(P_0)$. -/
theorem cevianRatio_eq_barycentricCoord_div (T : Triangle ℝ P) {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range T.points)) {i j : Fin 3} (hij : i ≠ j)
    (hk1 : barycentricCoord T P₀ (-(i + j)) ≠ 1) (hi0 : barycentricCoord T P₀ i ≠ 0) :
    T.cevianRatio P₀ i j = barycentricCoord T P₀ j / barycentricCoord T P₀ i := by
  set k : Fin 3 := -(i + j)
  have hki : k ≠ i := neg_add_ne_left hij
  have hkj : k ≠ j := neg_add_ne_right hij
  have hsumP₀ :
      barycentricCoord T P₀ i + barycentricCoord T P₀ j + barycentricCoord T P₀ k = 1 := by
    rw [← sum_fin3_eq_three hij hki.symm hkj.symm (barycentricCoord T P₀)]
    exact sum_barycentricCoord_eq_one T hP₀
  have h1k : 1 - barycentricCoord T P₀ k ≠ 0 := sub_ne_zero.mpr hk1.symm
  set r : ℝ := barycentricCoord T P₀ j / barycentricCoord T P₀ i
  have h1r_eq : 1 + r = (1 - barycentricCoord T P₀ k) / barycentricCoord T P₀ i := by
    dsimp [r]
    field_simp [hi0]
    linarith
  have h1r : 1 + r ≠ 0 := by
    rw [h1r_eq]
    exact div_ne_zero h1k hi0
  have hr_div : r / (1 + r) = barycentricCoord T P₀ j / (1 - barycentricCoord T P₀ k) := by
    rw [h1r_eq]
    dsimp [r]
    field_simp [hi0, h1k]
  set Fk := cevianPoint T P₀ k
  have hFk_span : Fk ∈ affineSpan ℝ (Set.range T.points) :=
    T.cevianPoint_mem_affineSpan_of_ne hP₀ hk1
  have hFk_coord := T.barycentricCoord_cevianPoint_of_ne hP₀ hk1
  have hvFk : Fk -ᵥ T.points i = (r / (1 + r)) • (T.points j -ᵥ T.points i) := by
    rw [T.vsub_eq_sum_barycentricCoord_smul hFk_span (T.points i),
      sum_fin3_vsub_eq_three hij hki.symm hkj.symm
        (fun m ↦ barycentricCoord T Fk m • (T.points m -ᵥ T.points i))]
    have hFk_k : barycentricCoord T Fk k = 0 := by
      simpa using congrFun hFk_coord k
    have hFk_j : barycentricCoord T Fk j = r / (1 + r) := by
      simpa [hkj.symm, hr_div] using congrFun hFk_coord j
    rw [vsub_self, smul_zero, zero_add, hFk_k, zero_smul, add_zero, hFk_j]
  have hFk_line : Fk = AffineMap.lineMap (T.points i) (T.points j) (r / (1 + r)) := by
    apply eq_of_vsub_eq_zero
    rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, hvFk, sub_self]
  rw [cevianRatio_apply]
  change EuclideanGeometry.segmentFractionalRatio (T.points i) (T.points j) Fk = r
  rw [hFk_line]
  exact EuclideanGeometry.segmentFractionalRatio_lineMap (T.independent.injective.ne hij) h1r

/-- Barycentric quotient formula specialized to a normal intersecting center `hP₀`. -/
theorem IsNormalCevian.cevianRatio_eq_div {T : Triangle ℝ P} {P₀ : P} (hP₀ : T.IsNormalCevian P₀)
    {i j : Fin 3} (hij : i ≠ j) :
    T.cevianRatio P₀ i j = barycentricCoord T P₀ j / barycentricCoord T P₀ i :=
  T.cevianRatio_eq_barycentricCoord_div hP₀.mem_affineSpan hij
    (hP₀.barycentricCoord_ne_one _) (hP₀.barycentricCoord_ne_zero i)

/-- Every directed cevian ratio of a normal intersecting center is nonzero. -/
theorem cevianRatio_ne_zero {T : Triangle ℝ P} {P₀ : P} (hP₀ : T.IsNormalCevian P₀)
    {i j : Fin 3} (hij : i ≠ j) :
    T.cevianRatio P₀ i j ≠ 0 := by
  rw [hP₀.cevianRatio_eq_div hij]
  exact div_ne_zero (hP₀.barycentricCoord_ne_zero j) (hP₀.barycentricCoord_ne_zero i)

/-- Reversing the orientation of an edge inverts the directed cevian ratio:
$\lambda_{V_i V_j}^{P_0} \cdot \lambda_{V_j V_i}^{P_0} = 1$. -/
theorem cevianRatio_mul_symm {T : Triangle ℝ P} {P₀ : P} (hP₀ : T.IsNormalCevian P₀)
    {i j : Fin 3} (hij : i ≠ j) :
    T.cevianRatio P₀ i j * T.cevianRatio P₀ j i = 1 := by
  rw [hP₀.cevianRatio_eq_div hij, hP₀.cevianRatio_eq_div hij.symm]
  have hi := hP₀.barycentricCoord_ne_zero i
  have hj := hP₀.barycentricCoord_ne_zero j
  field_simp [hi, hj]

/-- Generalized Ceva's theorem in intersecting-ratio form for any three distinct vertices
`i, j, k`: $\lambda_{V_i V_j}^{P_0} \cdot \lambda_{V_j V_k}^{P_0} \cdot \lambda_{V_k V_i}^{P_0}
= 1$. -/
theorem cevianRatio_mul_eq_one {T : Triangle ℝ P} {P₀ : P} (hP₀ : T.IsNormalCevian P₀)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    T.cevianRatio P₀ i j * T.cevianRatio P₀ j k * T.cevianRatio P₀ k i = 1 := by
  rw [hP₀.cevianRatio_eq_div hij, hP₀.cevianRatio_eq_div hjk, hP₀.cevianRatio_eq_div hki]
  have hi := hP₀.barycentricCoord_ne_zero i
  have hj := hP₀.barycentricCoord_ne_zero j
  have hk := hP₀.barycentricCoord_ne_zero k
  field_simp [hi, hj, hk]

/-- Standard cyclic Ceva product $\lambda_{AB}^P \lambda_{BC}^P \lambda_{CA}^P = 1$. -/
theorem cevianRatio_mul_cyc {T : Triangle ℝ P} {P₀ : P} (hP₀ : T.IsNormalCevian P₀) :
    T.cevianRatio P₀ 0 1 * T.cevianRatio P₀ 1 2 * T.cevianRatio P₀ 2 0 = 1 :=
  cevianRatio_mul_eq_one hP₀ (by decide) (by decide) (by decide)

/-- Multiplicative transitivity of cevian ratios around a triangle:
$\lambda_{V_i V_j}^{P_0} \cdot \lambda_{V_j V_k}^{P_0} = \lambda_{V_i V_k}^{P_0}$. -/
theorem cevianRatio_trans {T : Triangle ℝ P} {P₀ : P} (hP₀ : T.IsNormalCevian P₀)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    T.cevianRatio P₀ i j * T.cevianRatio P₀ j k = T.cevianRatio P₀ i k := by
  rw [hP₀.cevianRatio_eq_div hij, hP₀.cevianRatio_eq_div hjk, hP₀.cevianRatio_eq_div hik]
  have hi := hP₀.barycentricCoord_ne_zero i
  have hj := hP₀.barycentricCoord_ne_zero j
  field_simp [hi, hj]

end CevianAlgebra

section FrameComponents

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V P]

/-- Nonvanishing of the cevian-ratio denominator `1 + λ_{ij} + λ_{ik}`. -/
theorem one_add_cevianRatio_add_ne_zero {T : Triangle ℝ P} {P₀ : P} (hP₀ : T.IsNormalCevian P₀)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    1 + T.cevianRatio P₀ i j + T.cevianRatio P₀ i k ≠ 0 := by
  rw [hP₀.cevianRatio_eq_div hij, hP₀.cevianRatio_eq_div hik]
  have hi := hP₀.barycentricCoord_ne_zero i
  have hsum :
      barycentricCoord T P₀ i + barycentricCoord T P₀ j + barycentricCoord T P₀ k = 1 := by
    rw [← sum_fin3_eq_three hij hik hjk (barycentricCoord T P₀)]
    exact sum_barycentricCoord_eq_one T hP₀.mem_affineSpan
  have heq :
      1 + barycentricCoord T P₀ j / barycentricCoord T P₀ i +
          barycentricCoord T P₀ k / barycentricCoord T P₀ i =
        (barycentricCoord T P₀ i)⁻¹ := by
    field_simp [hi]
    exact hsum
  rw [heq]
  exact inv_ne_zero hi

/-- First triangular frame component in terms of cevian ratios:
$\beta_i(P_0) = (1 + \lambda_{V_i V_j}^{P_0} + \lambda_{V_i V_k}^{P_0})^{-1}$. -/
theorem barycentricCoord_eq_inv_one_add_cevianRatio {T : Triangle ℝ P} {P₀ : P}
    (hP₀ : T.IsNormalCevian P₀) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    barycentricCoord T P₀ i =
      (1 + T.cevianRatio P₀ i j + T.cevianRatio P₀ i k)⁻¹ := by
  rw [hP₀.cevianRatio_eq_div hij, hP₀.cevianRatio_eq_div hik]
  have hi := hP₀.barycentricCoord_ne_zero i
  have hsum :
      barycentricCoord T P₀ i + barycentricCoord T P₀ j + barycentricCoord T P₀ k = 1 := by
    rw [← sum_fin3_eq_three hij hik hjk (barycentricCoord T P₀)]
    exact sum_barycentricCoord_eq_one T hP₀.mem_affineSpan
  field_simp [hi]
  rw [hsum]

/-- Adjacent triangular frame component in terms of cevian ratios:
$\beta_j(P_0) = \lambda_{V_i V_j}^{P_0} / (1 + \lambda_{V_i V_j}^{P_0} +
\lambda_{V_i V_k}^{P_0})$. -/
theorem barycentricCoord_eq_cevianRatio_div {T : Triangle ℝ P} {P₀ : P}
    (hP₀ : T.IsNormalCevian P₀) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    barycentricCoord T P₀ j =
      T.cevianRatio P₀ i j / (1 + T.cevianRatio P₀ i j + T.cevianRatio P₀ i k) := by
  calc
    barycentricCoord T P₀ j
        = (barycentricCoord T P₀ j / barycentricCoord T P₀ i) * barycentricCoord T P₀ i := by
          rw [div_mul_cancel₀ _ (hP₀.barycentricCoord_ne_zero i)]
    _ = T.cevianRatio P₀ i j * (1 + T.cevianRatio P₀ i j + T.cevianRatio P₀ i k)⁻¹ := by
          rw [← hP₀.cevianRatio_eq_div hij,
            ← T.barycentricCoord_eq_inv_one_add_cevianRatio hP₀ hij hik hjk]
    _ = T.cevianRatio P₀ i j / (1 + T.cevianRatio P₀ i j + T.cevianRatio P₀ i k) := by
          rw [div_eq_mul_inv]

/-- Symmetric form of the triangular frame components, valid wherever the symmetric denominator
$\sum_m (1 + \lambda_{j_m i_m}^{P_0} + \lambda_{k_m i_m}^{P_0}) \ne 0$ (i.e. away from the
Steiner circumellipse). -/
theorem barycentricCoord_eq_symm {T : Triangle ℝ P} {P₀ : P} (hP₀ : T.IsNormalCevian P₀)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hden :
      (1 + T.cevianRatio P₀ j i + T.cevianRatio P₀ k i) +
        (1 + T.cevianRatio P₀ k j + T.cevianRatio P₀ i j) +
        (1 + T.cevianRatio P₀ i k + T.cevianRatio P₀ j k) ≠ 0) :
    barycentricCoord T P₀ i =
      (1 + T.cevianRatio P₀ j i + T.cevianRatio P₀ k i) /
        ((1 + T.cevianRatio P₀ j i + T.cevianRatio P₀ k i) +
          (1 + T.cevianRatio P₀ k j + T.cevianRatio P₀ i j) +
          (1 + T.cevianRatio P₀ i k + T.cevianRatio P₀ j k)) := by
  have hi := hP₀.barycentricCoord_ne_zero i
  have hj := hP₀.barycentricCoord_ne_zero j
  have hk := hP₀.barycentricCoord_ne_zero k
  have hsum :
      barycentricCoord T P₀ i + barycentricCoord T P₀ j + barycentricCoord T P₀ k = 1 := by
    rw [← sum_fin3_eq_three hij hik hjk (barycentricCoord T P₀)]
    exact sum_barycentricCoord_eq_one T hP₀.mem_affineSpan
  rw [hP₀.cevianRatio_eq_div hij.symm, hP₀.cevianRatio_eq_div hik.symm,
    hP₀.cevianRatio_eq_div hjk.symm, hP₀.cevianRatio_eq_div hij,
    hP₀.cevianRatio_eq_div hik, hP₀.cevianRatio_eq_div hjk]
  rw [hP₀.cevianRatio_eq_div hij.symm, hP₀.cevianRatio_eq_div hik.symm,
    hP₀.cevianRatio_eq_div hjk.symm, hP₀.cevianRatio_eq_div hij,
    hP₀.cevianRatio_eq_div hik, hP₀.cevianRatio_eq_div hjk] at hden
  set S :=
    (barycentricCoord T P₀ i)⁻¹ + (barycentricCoord T P₀ j)⁻¹ + (barycentricCoord T P₀ k)⁻¹
  have hnum_i :
      1 + barycentricCoord T P₀ i / barycentricCoord T P₀ j +
          barycentricCoord T P₀ i / barycentricCoord T P₀ k =
        barycentricCoord T P₀ i * S := by
    dsimp [S]
    field_simp [hi, hj, hk]
  have hnum_j :
      1 + barycentricCoord T P₀ j / barycentricCoord T P₀ k +
          barycentricCoord T P₀ j / barycentricCoord T P₀ i =
        barycentricCoord T P₀ j * S := by
    dsimp [S]
    field_simp [hi, hj, hk]
    ring
  have hnum_k :
      1 + barycentricCoord T P₀ k / barycentricCoord T P₀ i +
          barycentricCoord T P₀ k / barycentricCoord T P₀ j =
        barycentricCoord T P₀ k * S := by
    dsimp [S]
    field_simp [hi, hj, hk]
    ring
  have hden_eq :
      barycentricCoord T P₀ i * S + barycentricCoord T P₀ j * S + barycentricCoord T P₀ k * S =
        S := by
    calc
      barycentricCoord T P₀ i * S + barycentricCoord T P₀ j * S + barycentricCoord T P₀ k * S
          = (barycentricCoord T P₀ i + barycentricCoord T P₀ j + barycentricCoord T P₀ k) * S := by
            ring
      _ = 1 * S := by rw [hsum]
      _ = S := one_mul S
  rw [hnum_i, hnum_j, hnum_k, hden_eq] at hden ⊢
  exact (mul_div_cancel_right₀ _ hden).symm

end FrameComponents

section VertexToFoot

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V P]

/-- Vertex-to-foot fractional ratio theorem: for any normal intersecting center `P₀` and distinct
vertices `i, j, k`, $\lambda_{V_i F_i}(P_0) = \lambda_{V_i V_j}^{P_0} +
\lambda_{V_i V_k}^{P_0}$. -/
theorem segmentFractionalRatio_cevianPoint_eq_cevianRatio_add {T : Triangle ℝ P} {P₀ : P}
    (hP₀ : T.IsNormalCevian P₀) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    EuclideanGeometry.segmentFractionalRatio (T.points i) (cevianPoint T P₀ i) P₀ =
      T.cevianRatio P₀ i j + T.cevianRatio P₀ i k := by
  rw [T.segmentFractionalRatio_point_cevianPoint_of_ne hP₀.mem_affineSpan
    (hP₀.barycentricCoord_ne_zero i) (hP₀.barycentricCoord_ne_one i),
    hP₀.cevianRatio_eq_div hij, hP₀.cevianRatio_eq_div hik]
  have hsum :
      barycentricCoord T P₀ i + barycentricCoord T P₀ j + barycentricCoord T P₀ k = 1 := by
    rw [← sum_fin3_eq_three hij hik hjk (barycentricCoord T P₀)]
    exact sum_barycentricCoord_eq_one T hP₀.mem_affineSpan
  have hi := hP₀.barycentricCoord_ne_zero i
  field_simp [hi]
  linarith

/-- Vertex-to-foot integral ratio formula in fractional-quotient form:
$\kappa_{V_i F_i}(P_0) = (\lambda_{ij} + \lambda_{ik}) / (1 + \lambda_{ij} + \lambda_{ik})$. -/
theorem segmentIntegralRatio_cevianPoint_eq {T : Triangle ℝ P} {P₀ : P}
    (hP₀ : T.IsNormalCevian P₀) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    EuclideanGeometry.segmentIntegralRatio (T.points i) (cevianPoint T P₀ i) P₀ =
      (T.cevianRatio P₀ i j + T.cevianRatio P₀ i k) /
        (1 + T.cevianRatio P₀ i j + T.cevianRatio P₀ i k) := by
  rw [T.segmentIntegralRatio_point_cevianPoint_of_ne hP₀.mem_affineSpan
    (hP₀.barycentricCoord_ne_one i),
    T.barycentricCoord_eq_inv_one_add_cevianRatio hP₀ hij hik hjk]
  have hne := T.one_add_cevianRatio_add_ne_zero hP₀ hij hik hjk
  field_simp [hne]
  ring

/-- Vertex-to-foot integral ratio formula in complement form:
$\kappa_{V_i F_i}(P_0) = 1 - (1 + \lambda_{ij} + \lambda_{ik})^{-1}$. -/
theorem segmentIntegralRatio_cevianPoint_eq_one_sub {T : Triangle ℝ P} {P₀ : P}
    (hP₀ : T.IsNormalCevian P₀) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    EuclideanGeometry.segmentIntegralRatio (T.points i) (cevianPoint T P₀ i) P₀ =
      1 - (1 + T.cevianRatio P₀ i j + T.cevianRatio P₀ i k)⁻¹ := by
  rw [T.segmentIntegralRatio_point_cevianPoint_of_ne hP₀.mem_affineSpan
    (hP₀.barycentricCoord_ne_one i),
    T.barycentricCoord_eq_inv_one_add_cevianRatio hP₀ hij hik hjk]

end VertexToFoot

section Witnesses

private def stdRightTriangle2DVertices : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]

private lemma affineIndependent_stdRightTriangle2DVertices :
    AffineIndependent ℝ stdRightTriangle2DVertices := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum i
  rw [Finset.univ.weightedVSub_eq_linear_combination hw, Fin.sum_univ_three] at hsum
  have hw0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
  have hw1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
  rw [Fin.sum_univ_three] at hw
  have h1 : w 1 = 0 := by simpa [stdRightTriangle2DVertices] using hw0
  have h2 : w 2 = 0 := by simpa [stdRightTriangle2DVertices] using hw1
  have h0 : w 0 = 0 := by linarith
  fin_cases i <;> first | exact h0 | exact h1 | exact h2

private def stdRightTriangle2D : Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨stdRightTriangle2DVertices, affineIndependent_stdRightTriangle2DVertices⟩

private lemma stdRightTriangle2D_barycentricCoord (x y : ℝ) :
    (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈
        affineSpan ℝ (Set.range stdRightTriangle2D.points) ∧
      barycentricCoord stdRightTriangle2D !₂[x, y] = ![1 - x - y, x, y] := by
  have hw : ∑ i : Fin 3, (![1 - x - y, x, y] : Fin 3 → ℝ) i = 1 := by
    rw [Fin.sum_univ_three]
    simp
    ring
  have hcomb :
      Finset.univ.affineCombination ℝ stdRightTriangle2D.points ![1 - x - y, x, y] = !₂[x, y] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    ext j
    fin_cases j <;>
      simp [Fin.sum_univ_three, stdRightTriangle2D, stdRightTriangle2DVertices]
  have hmem :
      (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈
        affineSpan ℝ (Set.range stdRightTriangle2D.points) := by
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hw stdRightTriangle2D.points
  refine ⟨hmem, ?_⟩
  rw [← hcomb]
  exact barycentricCoord_affineCombination stdRightTriangle2D hw

/-- Concrete 2D interior witness (centroid `(1/3, 1/3)` of a right triangle). -/
theorem cevianRatio_witness_interior :
    ∃ (T : Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (P₀ : EuclideanSpace ℝ (Fin 2)),
      T.points = ![!₂[0, 0], !₂[1, 0], !₂[0, 1]] ∧
        P₀ = !₂[1 / 3, 1 / 3] ∧
        T.IsNormalCevian P₀ ∧
        T.cevianRatio P₀ 0 1 = 1 ∧
        T.cevianRatio P₀ 1 2 = 1 ∧
        T.cevianRatio P₀ 2 0 = 1 ∧
        EuclideanGeometry.segmentFractionalRatio (T.points 0) (cevianPoint T P₀ 0) P₀ = 2 ∧
        EuclideanGeometry.segmentIntegralRatio (T.points 0) (cevianPoint T P₀ 0) P₀ = 2 / 3 := by
  obtain ⟨hmem, hcoord⟩ := stdRightTriangle2D_barycentricCoord (1 / 3) (1 / 3)
  have hnorm : stdRightTriangle2D.IsNormalCevian !₂[1 / 3, 1 / 3] := by
    rw [isNormalCevian_iff_ne_zero_ne_one]
    refine ⟨hmem, ?_⟩
    rw [hcoord]
    norm_num
  refine ⟨stdRightTriangle2D, !₂[1 / 3, 1 / 3], rfl, rfl, hnorm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm.cevianRatio_eq_div (by decide), hcoord]; norm_num
  · rw [hnorm.cevianRatio_eq_div (by decide), hcoord]; norm_num
  · rw [hnorm.cevianRatio_eq_div (by decide), hcoord]; norm_num
  · rw [stdRightTriangle2D.segmentFractionalRatio_cevianPoint_eq_cevianRatio_add hnorm
      (j := 1) (k := 2) (by decide) (by decide) (by decide),
      hnorm.cevianRatio_eq_div (by decide), hnorm.cevianRatio_eq_div (by decide), hcoord]
    norm_num
  · rw [stdRightTriangle2D.segmentIntegralRatio_cevianPoint_eq hnorm
      (j := 1) (k := 2) (by decide) (by decide) (by decide),
      hnorm.cevianRatio_eq_div (by decide), hnorm.cevianRatio_eq_div (by decide), hcoord]
    norm_num

/-- Concrete 2D exterior normal-cevian witness at `P₀ = (2, -1/2)` with weights
`(-1/2, 2, -1/2)`. -/
theorem cevianRatio_witness_exterior :
    ∃ (T : Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (P₀ : EuclideanSpace ℝ (Fin 2)),
      T.points = ![!₂[0, 0], !₂[1, 0], !₂[0, 1]] ∧
        P₀ = !₂[2, -1 / 2] ∧
        P₀ ∉ T.interior ∧
        T.IsNormalCevian P₀ ∧
        T.cevianRatio P₀ 0 1 = -4 ∧
        T.cevianRatio P₀ 1 2 = -1 / 4 ∧
        T.cevianRatio P₀ 2 0 = 1 ∧
        T.cevianRatio P₀ 0 1 * T.cevianRatio P₀ 1 2 * T.cevianRatio P₀ 2 0 = 1 := by
  obtain ⟨hmem, hcoord⟩ := stdRightTriangle2D_barycentricCoord 2 (-1 / 2)
  have hnot : (!₂[2, -1 / 2] : EuclideanSpace ℝ (Fin 2)) ∉ stdRightTriangle2D.interior := by
    intro hint
    have hpos := barycentricCoord_pos_of_mem_interior stdRightTriangle2D hint 0
    rw [hcoord] at hpos
    norm_num at hpos
  have hnorm : stdRightTriangle2D.IsNormalCevian !₂[2, -1 / 2] := by
    rw [isNormalCevian_iff_ne_zero_ne_one]
    refine ⟨hmem, ?_⟩
    rw [hcoord]
    norm_num
  refine ⟨stdRightTriangle2D, !₂[2, -1 / 2], rfl, rfl, hnot, hnorm, ?_, ?_, ?_, ?_⟩
  · rw [hnorm.cevianRatio_eq_div (by decide), hcoord]; norm_num
  · rw [hnorm.cevianRatio_eq_div (by decide), hcoord]; norm_num
  · rw [hnorm.cevianRatio_eq_div (by decide), hcoord]; norm_num
  · exact stdRightTriangle2D.cevianRatio_mul_cyc hnorm

/-- Sharpness witness on the Steiner circumellipse at `(6/7, -2/7)` with weights `(3/7, 6/7, -2/7)`:
`P₀` is a normal intersecting center, yet the symmetric denominator vanishes identically. -/
theorem cevianRatio_witness_vanishing_denom :
    ∃ (T : Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (P₀ : EuclideanSpace ℝ (Fin 2)),
      T.IsNormalCevian P₀ ∧
        (1 + T.cevianRatio P₀ 1 0 + T.cevianRatio P₀ 2 0) +
          (1 + T.cevianRatio P₀ 2 1 + T.cevianRatio P₀ 0 1) +
          (1 + T.cevianRatio P₀ 0 2 + T.cevianRatio P₀ 1 2) = 0 := by
  obtain ⟨hmem, hcoord⟩ := stdRightTriangle2D_barycentricCoord (6 / 7) (-2 / 7)
  have hnorm : stdRightTriangle2D.IsNormalCevian !₂[6 / 7, -2 / 7] := by
    rw [isNormalCevian_iff_ne_zero_ne_one]
    refine ⟨hmem, ?_⟩
    rw [hcoord]
    norm_num
  refine ⟨stdRightTriangle2D, !₂[6 / 7, -2 / 7], hnorm, ?_⟩
  rw [hnorm.cevianRatio_eq_div (by decide), hnorm.cevianRatio_eq_div (by decide),
    hnorm.cevianRatio_eq_div (by decide), hnorm.cevianRatio_eq_div (by decide),
    hnorm.cevianRatio_eq_div (by decide), hnorm.cevianRatio_eq_div (by decide), hcoord]
  norm_num

end Witnesses

end Affine.Triangle
