module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Geometry.Polygon.DeltaMove
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.Girard
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Data.Fin.Basic
import TauCeti.Geometry.Polygon.Basic
import TauCeti.Geometry.Polygon.Simple

/-!
# Polygonal Crofton Formula, Fenchel Inequality, and Fáry–Milnor Bridge Bound

This module develops directed edge vectors, exterior turning angles, total polygonal turning
curvature, local height extrema, generic height directions, polygonal bridge and stick numbers,
the spherical Crofton integral formula, Fenchel's inequality for closed polygons, and the
Fáry–Milnor polygonal bridge bound. All results are proved under standard Lean axioms.

## Main declarations

- `polyEdgeVec`, `polyTurningAngle`, `polygonalTotalCurvature`: directed edge vectors, exterior
  turning angles, and total polygonal curvature.
- `polygonalLocalMaxCount`, `polygonalLocalMinCount`, `IsGenericHeightDir`: directional extrema
  counts and generic height directions.
- `polygonalBridgeCount`, `polygonalBridgeNumber`, `polygonalStickNumber`: polygonal bridge and
  stick number invariants.
- `polygonalTotalCurvature_croftonIntegral_eq`: Crofton spherical integral formula for total
  turning curvature.
- `two_pi_le_polygonalTotalCurvature`, `planarEquilateralTriangle_totalCurvature_eq_two_pi`:
  Fenchel's inequality and sharp planar triangle witness.
- `polygonalBridgeNumber_le_totalCurvature_div2Pi`,
  `two_mul_polygonalBridgeNumber_add_one_le_stickNumber`: Fáry–Milnor polygonal bridge bound and
  consequent vertex/stick lower bounds.
-/

namespace PaperLib.KnotTheory.RandomKnot

public section

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

/-! ## Section 1: Directed Edge Vectors, Turning Angles, and Total Curvature -/

section BasicEdge
variable {V W : Type*} {n : ℕ}

/-- Directed edge vector of a polygon `P` starting at vertex `i`. -/
def polyEdgeVec [Sub V] (P : Polygon V n) (i : Fin n) : V := P (finRotate n i) - P i

theorem polyEdgeVec_def [Sub V] :
    (polyEdgeVec : Polygon V n → Fin n → V) = fun P i ↦ P (finRotate n i) - P i := by rfl

@[grind =] theorem polyEdgeVec_apply [Sub V] (P : Polygon V n) (i : Fin n) :
    polyEdgeVec P i = P (finRotate n i) - P i := by rfl

theorem polyEdgeVec_ne_zero_iff [AddCommGroup V] (P : Polygon V n) (i : Fin n) :
    polyEdgeVec P i ≠ 0 ↔ P i ≠ P (finRotate n i) := by rw [polyEdgeVec_apply, sub_ne_zero, ne_comm]

theorem polyEdgeVec_ne_zero_of_hasNondegenerateEdges [AddCommGroup V] {P : Polygon V n}
    (hP : P.HasNondegenerateEdges) (i : Fin n) : polyEdgeVec P i ≠ 0 :=
  (polyEdgeVec_ne_zero_iff P i).2 (hP i)

theorem sum_polyEdgeVec_eq_zero [AddCommGroup V] (P : Polygon V n) :
    ∑ i : Fin n, polyEdgeVec P i = 0 := by
  simp only [polyEdgeVec_apply, Finset.sum_sub_distrib]
  rw [Fintype.sum_equiv (finRotate n) _ (fun i ↦ P i) fun _ ↦ rfl, sub_self]

@[simp, grind =] theorem polyEdgeVec_rotate [Sub V] (P : Polygon V n) (i : Fin n) :
    polyEdgeVec P.rotate i = polyEdgeVec P (finRotate n i) := by
  simp [polyEdgeVec_apply, Polygon.rotate_apply]

@[simp, grind =] theorem polyEdgeVec_reverse [AddCommGroup V] (P : Polygon V n) (i : Fin n) :
    polyEdgeVec P.reverse i = -polyEdgeVec P (-finRotate n i) := by
  simp only [polyEdgeVec_apply, Polygon.reverse_apply, Fin.finRotate_neg_finRotate, neg_sub]

@[simp, grind =] theorem polyEdgeVec_map_linearIsometry [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : V →ₗᵢ[ℝ] W)
    (P : Polygon V n) (i : Fin n) : polyEdgeVec (P.map e) i = e (polyEdgeVec P i) := by
  simp [polyEdgeVec_apply, Polygon.map_apply, map_sub]

@[simp, grind =] theorem polyEdgeVec_map_smul [AddCommGroup V] [Module ℝ V] (c : ℝ)
    (P : Polygon V n) (i : Fin n) :
    polyEdgeVec (P.map (fun x ↦ c • x)) i = c • polyEdgeVec P i := by
  simp [polyEdgeVec_apply, Polygon.map_apply, smul_sub]

theorem polyEdgeVec_map_vadd [AddCommGroup V] (v : V) (P : Polygon V n) (i : Fin n) :
    polyEdgeVec (P.map (· + v)) i = polyEdgeVec P i := by
  simp [polyEdgeVec_apply, Polygon.map_apply]

end BasicEdge

section InnerCurv
variable {V W : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Exterior turning angle of `P` at vertex `finRotate n i`. -/
noncomputable def polyTurningAngle (P : Polygon V n) (i : Fin n) : ℝ :=
  InnerProductGeometry.angle (polyEdgeVec P i) (polyEdgeVec P (finRotate n i))

theorem polyTurningAngle_def : (polyTurningAngle : Polygon V n → Fin n → ℝ) = fun P i ↦
    InnerProductGeometry.angle (polyEdgeVec P i) (polyEdgeVec P (finRotate n i)) := by rfl

@[grind =] theorem polyTurningAngle_apply (P : Polygon V n) (i : Fin n) :
    polyTurningAngle P i =
      InnerProductGeometry.angle (polyEdgeVec P i) (polyEdgeVec P (finRotate n i)) := by rfl

theorem polyTurningAngle_nonneg (P : Polygon V n) (i : Fin n) : 0 ≤ polyTurningAngle P i :=
  InnerProductGeometry.angle_nonneg _ _

theorem polyTurningAngle_le_pi (P : Polygon V n) (i : Fin n) : polyTurningAngle P i ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi _ _

private theorem three_le_ne_finRotate (hn : 3 ≤ n) (i : Fin n) : i ≠ finRotate n i := by
  intro h; have hv := congrArg Fin.val h
  rw [Fin.coe_finRotate_eq_ite] at hv; split_ifs at hv <;> omega

private theorem three_le_ne_finRotate_finRotate (hn : 3 ≤ n) (i : Fin n) :
    i ≠ finRotate n (finRotate n i) := by
  intro h; have hv := congrArg Fin.val h
  rw [Fin.coe_finRotate_eq_ite, Fin.coe_finRotate_eq_ite] at hv; split_ifs at hv <;> omega

theorem polyTurningAngle_lt_pi_of_isSimple {P : Polygon V n} (hP : P.IsSimple ℝ) [NeZero n]
    (i : Fin n) : polyTurningAngle P i < Real.pi := by
  refine lt_of_le_of_ne (polyTurningAngle_le_pi P i) fun heq ↦ ?_
  rw [polyTurningAngle_apply, InnerProductGeometry.angle_eq_pi_iff] at heq
  rcases heq with ⟨_, r, hr, hrel⟩
  have h3 := hP.three_le; set j := finRotate n i; set k := finRotate n j
  have hvec : P k - P j = r • (P j - P i) := by simpa [polyEdgeVec_apply, j, k] using hrel
  by_cases hr1 : -1 ≤ r
  · refine hP.apply_notMem_edgeSet (three_le_ne_finRotate_finRotate h3 i).symm
      (three_le_ne_finRotate h3 j).symm ?_
    rw [Polygon.edgeSet_eq_image_edgePath]; refine ⟨1 + r, ⟨by linarith, by linarith⟩, ?_⟩
    change AffineMap.lineMap (P i) (P j) (1 + r) = P k
    rw [AffineMap.lineMap_apply_module, eq_add_of_sub_eq hvec]; module
  · have hrneg : 0 < -r := by linarith
    refine hP.apply_notMem_edgeSet (three_le_ne_finRotate h3 i)
      (three_le_ne_finRotate_finRotate h3 i) ?_
    rw [Polygon.edgeSet_eq_image_edgePath]
    refine ⟨(-r)⁻¹, ⟨(inv_pos.mpr hrneg).le, (inv_le_one_iff₀).2 (Or.inr (by linarith))⟩, ?_⟩
    change AffineMap.lineMap (P j) (P k) (-r)⁻¹ = P i; rw [AffineMap.lineMap_apply_module]
    have h1 : P j - P i = (-r)⁻¹ • (P j - P k) := by
      have h' : (-r) • (P j - P i) = P j - P k := by rw [neg_smul, ← hvec, neg_sub]
      rw [← h', smul_smul, inv_mul_cancel₀ hrneg.ne', one_smul]
    rw [show P i = P j - (-r)⁻¹ • (P j - P k) from by rw [← h1]; abel]; module

@[simp, grind =] theorem polyTurningAngle_rotate (P : Polygon V n) (i : Fin n) :
    polyTurningAngle P.rotate i = polyTurningAngle P (finRotate n i) := by
  simp [polyTurningAngle_apply]

theorem polyTurningAngle_reverse (P : Polygon V n) (i : Fin n) :
    polyTurningAngle P.reverse i = polyTurningAngle P (-finRotate n (finRotate n i)) := by
  rw [polyTurningAngle_apply, polyTurningAngle_apply, Fin.finRotate_neg_finRotate,
    polyEdgeVec_reverse, polyEdgeVec_reverse, InnerProductGeometry.angle_neg_neg,
    InnerProductGeometry.angle_comm]

@[simp, grind =] theorem polyTurningAngle_map_linearIsometry [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (e : V →ₗᵢ[ℝ] W) (P : Polygon V n) (i : Fin n) :
    polyTurningAngle (P.map e) i = polyTurningAngle P i := by
  rw [polyTurningAngle_apply, polyTurningAngle_apply, polyEdgeVec_map_linearIsometry,
    polyEdgeVec_map_linearIsometry, LinearIsometry.angle_map]

theorem polyTurningAngle_map_smul {c : ℝ} (hc : 0 < c) (P : Polygon V n) (i : Fin n) :
    polyTurningAngle (P.map (fun x ↦ c • x)) i = polyTurningAngle P i := by
  rw [polyTurningAngle_apply, polyTurningAngle_apply, polyEdgeVec_map_smul,
    polyEdgeVec_map_smul, InnerProductGeometry.angle_smul_smul hc.ne']

theorem polyTurningAngle_map_vadd (v : V) (P : Polygon V n) (i : Fin n) :
    polyTurningAngle (P.map (· + v)) i = polyTurningAngle P i := by
  rw [polyTurningAngle_apply, polyTurningAngle_apply, polyEdgeVec_map_vadd, polyEdgeVec_map_vadd]

/-- Total polygonal turning curvature `∑ i, polyTurningAngle P i`. -/
noncomputable def polygonalTotalCurvature (P : Polygon V n) : ℝ := ∑ i : Fin n, polyTurningAngle P i

theorem polygonalTotalCurvature_def : (polygonalTotalCurvature : Polygon V n → ℝ) =
    fun P ↦ ∑ i : Fin n, polyTurningAngle P i := by rfl

@[grind =] theorem polygonalTotalCurvature_apply (P : Polygon V n) :
    polygonalTotalCurvature P = ∑ i : Fin n, polyTurningAngle P i := by rfl

theorem polygonalTotalCurvature_nonneg (P : Polygon V n) : 0 ≤ polygonalTotalCurvature P :=
  Finset.sum_nonneg fun i _ ↦ polyTurningAngle_nonneg P i

theorem polygonalTotalCurvature_le (P : Polygon V n) :
    polygonalTotalCurvature P ≤ (n : ℝ) * Real.pi :=
  (Finset.sum_le_sum fun i _ ↦ polyTurningAngle_le_pi P i).trans (by simp)

theorem polygonalTotalCurvature_lt_of_isSimple {P : Polygon V n} (hP : P.IsSimple ℝ)
    [NeZero n] : polygonalTotalCurvature P < (n : ℝ) * Real.pi :=
  (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
    polyTurningAngle_lt_pi_of_isSimple hP i).trans_eq (by simp)

@[simp, grind =] theorem polygonalTotalCurvature_rotate (P : Polygon V n) :
    polygonalTotalCurvature P.rotate = polygonalTotalCurvature P := by
  simp only [polygonalTotalCurvature_apply, polyTurningAngle_rotate]
  exact Fintype.sum_equiv (finRotate n) _ (fun i ↦ polyTurningAngle P i) fun _ ↦ rfl

private def revTurnEquiv (n : ℕ) : Equiv.Perm (Fin n) :=
  (finRotate n).trans ((finRotate n).trans (Equiv.neg (Fin n)))

@[simp, grind =] theorem polygonalTotalCurvature_reverse (P : Polygon V n) :
    polygonalTotalCurvature P.reverse = polygonalTotalCurvature P := by
  simp only [polygonalTotalCurvature_apply, polyTurningAngle_reverse]
  exact Fintype.sum_equiv (revTurnEquiv n) _ (fun i ↦ polyTurningAngle P i) fun _ ↦ rfl

@[simp, grind =] theorem polygonalTotalCurvature_map_linearIsometry [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (e : V →ₗᵢ[ℝ] W) (P : Polygon V n) :
    polygonalTotalCurvature (P.map e) = polygonalTotalCurvature P := by
  simp only [polygonalTotalCurvature_apply, polyTurningAngle_map_linearIsometry]

theorem polygonalTotalCurvature_map_smul {c : ℝ} (hc : 0 < c) (P : Polygon V n) :
    polygonalTotalCurvature (P.map (fun x ↦ c • x)) = polygonalTotalCurvature P := by
  simp only [polygonalTotalCurvature_apply, polyTurningAngle_map_smul hc]

theorem polygonalTotalCurvature_map_vadd (v : V) (P : Polygon V n) :
    polygonalTotalCurvature (P.map (· + v)) = polygonalTotalCurvature P := by
  simp only [polygonalTotalCurvature_apply, polyTurningAngle_map_vadd]

end InnerCurv

/-! ## Section 2: Local Extrema, Generic Height Directions, Bridge and Stick Numbers -/

section Extrema
variable {V W : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Number of strict local maxima of the height `x ↦ ⟪x, u⟫_ℝ` along `P`. -/
noncomputable def polygonalLocalMaxCount (P : Polygon V n) (u : V) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin n ↦
    0 < ⟪polyEdgeVec P i, u⟫_ℝ ∧ ⟪polyEdgeVec P (finRotate n i), u⟫_ℝ < 0).card

theorem polygonalLocalMaxCount_eq_card (P : Polygon V n) (u : V) [DecidablePred fun i : Fin n ↦
    0 < ⟪polyEdgeVec P i, u⟫_ℝ ∧ ⟪polyEdgeVec P (finRotate n i), u⟫_ℝ < 0] :
    polygonalLocalMaxCount P u = (Finset.univ.filter fun i : Fin n ↦
      0 < ⟪polyEdgeVec P i, u⟫_ℝ ∧ ⟪polyEdgeVec P (finRotate n i), u⟫_ℝ < 0).card := by
  classical unfold polygonalLocalMaxCount; congr

theorem polygonalLocalMaxCount_le (P : Polygon V n) (u : V) : polygonalLocalMaxCount P u ≤ n := by
  classical rw [polygonalLocalMaxCount_eq_card]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

@[simp, grind =] theorem polygonalLocalMaxCount_rotate (P : Polygon V n) (u : V) :
    polygonalLocalMaxCount P.rotate u = polygonalLocalMaxCount P u := by
  classical rw [polygonalLocalMaxCount_eq_card, polygonalLocalMaxCount_eq_card]
  refine Finset.card_equiv (finRotate n) fun i ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, polyEdgeVec_rotate]

/-- Positive scaling of the viewing direction leaves `polygonalLocalMaxCount` unchanged. -/
theorem polygonalLocalMaxCount_smul_pos (P : Polygon V n) {c : ℝ} (hc : 0 < c) (u : V) :
    polygonalLocalMaxCount P (c • u) = polygonalLocalMaxCount P u := by
  classical rw [polygonalLocalMaxCount_eq_card, polygonalLocalMaxCount_eq_card]
  refine Finset.card_equiv (Equiv.refl _) fun i ↦ ?_
  simp only [Equiv.refl_apply, Finset.mem_filter, Finset.mem_univ, true_and, inner_smul_right]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

@[simp, grind =] theorem polygonalLocalMaxCount_map_linearIsometryEquiv [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W) (P : Polygon V n) (u : V) :
    polygonalLocalMaxCount (P.map e) (e u) = polygonalLocalMaxCount P u := by
  classical rw [polygonalLocalMaxCount_eq_card, polygonalLocalMaxCount_eq_card]
  refine Finset.card_equiv (Equiv.refl _) fun i ↦ ?_
  simp only [Equiv.refl_apply, Finset.mem_filter, Finset.mem_univ, true_and,
    polyEdgeVec_apply, Polygon.map_apply, ← map_sub, LinearIsometryEquiv.inner_map_map]

theorem polygonalLocalMaxCount_map_smul {c : ℝ} (hc : 0 < c) (P : Polygon V n) (u : V) :
    polygonalLocalMaxCount (P.map (fun x ↦ c • x)) u = polygonalLocalMaxCount P u := by
  classical rw [polygonalLocalMaxCount_eq_card, polygonalLocalMaxCount_eq_card]
  refine Finset.card_equiv (Equiv.refl _) fun i ↦ ?_
  simp only [Equiv.refl_apply, Finset.mem_filter, Finset.mem_univ, true_and, polyEdgeVec_map_smul,
    real_inner_smul_left]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

theorem polygonalLocalMaxCount_map_vadd (v : V) (P : Polygon V n) (u : V) :
    polygonalLocalMaxCount (P.map (· + v)) u = polygonalLocalMaxCount P u := by
  classical rw [polygonalLocalMaxCount_eq_card, polygonalLocalMaxCount_eq_card]
  refine Finset.card_equiv (Equiv.refl _) fun i ↦ ?_
  simp only [Equiv.refl_apply, Finset.mem_filter, Finset.mem_univ, true_and, polyEdgeVec_map_vadd]

/-- Number of strict local minima of `x ↦ ⟪x, u⟫_ℝ` along `P`. -/
noncomputable def polygonalLocalMinCount (P : Polygon V n) (u : V) : ℕ :=
  polygonalLocalMaxCount P (-u)

theorem polygonalLocalMinCount_def : (polygonalLocalMinCount : Polygon V n → V → ℕ) =
    fun P u ↦ polygonalLocalMaxCount P (-u) := by rfl

@[simp, grind =] theorem polygonalLocalMinCount_apply (P : Polygon V n) (u : V) :
    polygonalLocalMinCount P u = polygonalLocalMaxCount P (-u) := by rfl

theorem polygonalLocalMinCount_eq_card (P : Polygon V n) (u : V) [DecidablePred fun i : Fin n ↦
    ⟪polyEdgeVec P i, u⟫_ℝ < 0 ∧ 0 < ⟪polyEdgeVec P (finRotate n i), u⟫_ℝ] :
    polygonalLocalMinCount P u = (Finset.univ.filter fun i : Fin n ↦
      ⟪polyEdgeVec P i, u⟫_ℝ < 0 ∧ 0 < ⟪polyEdgeVec P (finRotate n i), u⟫_ℝ).card := by
  classical rw [polygonalLocalMinCount_apply, polygonalLocalMaxCount_eq_card]
  refine Finset.card_equiv (Equiv.refl _) fun i ↦ ?_; simp [inner_neg_right]

@[simp, grind =] theorem polygonalLocalMaxCount_reverse (P : Polygon V n) (u : V) :
    polygonalLocalMaxCount P.reverse u = polygonalLocalMaxCount P u := by
  classical rw [polygonalLocalMaxCount_eq_card, polygonalLocalMaxCount_eq_card]
  refine Finset.card_equiv (revTurnEquiv n) fun i ↦ ?_
  simp only [revTurnEquiv, Equiv.trans_apply, Equiv.neg_apply, polyEdgeVec_reverse,
    inner_neg_left, Left.neg_pos_iff, Left.neg_neg_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, Fin.finRotate_neg_finRotate]; exact and_comm

/-- A height direction `u` is generic for `P` when no edge is orthogonal to `u`. -/
def IsGenericHeightDir (P : Polygon V n) (u : V) : Prop := ∀ i : Fin n, ⟪polyEdgeVec P i, u⟫_ℝ ≠ 0

theorem isGenericHeightDir_def : (IsGenericHeightDir : Polygon V n → V → Prop) =
    fun P u ↦ ∀ i : Fin n, ⟪polyEdgeVec P i, u⟫_ℝ ≠ 0 := by rfl

@[grind =] theorem isGenericHeightDir_iff (P : Polygon V n) (u : V) :
    IsGenericHeightDir P u ↔ ∀ i : Fin n, ⟪polyEdgeVec P i, u⟫_ℝ ≠ 0 := by rfl

@[simp, grind =] theorem isGenericHeightDir_neg_iff (P : Polygon V n) (u : V) :
    IsGenericHeightDir P (-u) ↔ IsGenericHeightDir P u := by simp [isGenericHeightDir_iff]

theorem isGenericHeightDir_smul_iff (P : Polygon V n) {c : ℝ} (hc : c ≠ 0) (u : V) :
    IsGenericHeightDir P (c • u) ↔ IsGenericHeightDir P u := by
  simp [isGenericHeightDir_iff, real_inner_smul_right, hc]

@[simp, grind =] theorem isGenericHeightDir_rotate_iff (P : Polygon V n) (u : V) :
    IsGenericHeightDir P.rotate u ↔ IsGenericHeightDir P u := by
  simp only [isGenericHeightDir_iff, polyEdgeVec_rotate]
  exact Equiv.forall_congr (finRotate n) fun _ ↦ Iff.rfl

@[simp, grind =] theorem isGenericHeightDir_reverse_iff (P : Polygon V n) (u : V) :
    IsGenericHeightDir P.reverse u ↔ IsGenericHeightDir P u := by
  simp only [isGenericHeightDir_iff, polyEdgeVec_reverse, inner_neg_left, neg_ne_zero]
  exact Equiv.forall_congr ((finRotate n).trans (Equiv.neg (Fin n))) fun _ ↦ Iff.rfl

theorem polygonalLocalMinCount_eq_localMaxCount_of_isGeneric {P : Polygon V n} {u : V}
    (hu : IsGenericHeightDir P u) : polygonalLocalMinCount P u = polygonalLocalMaxCount P u := by
  classical
  let f : Fin n → ℤ := fun i ↦ if 0 < ⟪polyEdgeVec P i, u⟫_ℝ then 1 else 0
  have hsum : ∑ i : Fin n, (f i - f (finRotate n i)) = 0 := by
    rw [Finset.sum_sub_distrib, Fintype.sum_equiv (finRotate n) _ f fun _ ↦ rfl, sub_self]
  have hexpr : ∑ i : Fin n, (f i - f (finRotate n i)) =
      (polygonalLocalMaxCount P u : ℤ) - (polygonalLocalMinCount P u : ℤ) := by
    rw [polygonalLocalMaxCount_eq_card, polygonalLocalMinCount_eq_card]
    have hpt : ∀ i : Fin n, f i - f (finRotate n i) =
        (if 0 < ⟪polyEdgeVec P i, u⟫_ℝ ∧ ⟪polyEdgeVec P (finRotate n i), u⟫_ℝ < 0 then 1 else 0) -
        (if ⟪polyEdgeVec P i, u⟫_ℝ < 0 ∧ 0 < ⟪polyEdgeVec P (finRotate n i), u⟫_ℝ then 1 else 0) :=
      fun i ↦ by
        dsimp only [f]; rcases lt_or_gt_of_ne (hu i) with h1 | h1 <;>
          rcases lt_or_gt_of_ne (hu (finRotate n i)) with h2 | h2 <;>
          · split_ifs <;> first | rfl | tauto | linarith
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole]
  omega

private theorem finRotate_succ_apply_eq {m : ℕ} (i : Fin (m + 1)) :
    finRotate (m + 1) i = i + 1 := by
  cases m with
  | zero => rw [Fin.eq_zero i]; rfl
  | succ k =>
    rw [Fin.ext_iff, Fin.coe_finRotate_eq_ite, Fin.val_add_eq_ite, Fin.val_one_of_two_le (by omega)]
    split_ifs <;> omega

private theorem iterate_finRotate_zero_add {m : ℕ} (k : ℕ) (i : Fin (m + 1)) :
    (finRotate (m + 1))^[k] i = i + ⟨k % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, finRotate_succ_apply_eq]
    cases m with
    | zero => ext; omega
    | succ r =>
      ext; simp only [Fin.val_add, Fin.val_one_of_two_le (by omega : 2 ≤ r + 2),
        Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]; rw [add_comm 1 k]

theorem one_le_polygonalLocalMaxCount_of_isGeneric (hn : 1 ≤ n) {P : Polygon V n} {u : V}
    (hu : IsGenericHeightDir P u) : 1 ≤ polygonalLocalMaxCount P u := by
  classical rcases n with _ | m; · omega
  have hsum : ∑ i : Fin (m + 1), ⟪polyEdgeVec P i, u⟫_ℝ = 0 := by
    rw [← sum_inner, sum_polyEdgeVec_eq_zero, inner_zero_left]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (m + 1), 0 < ⟪polyEdgeVec P i, u⟫_ℝ := by
    by_contra hno; push Not at hno
    linarith [Finset.sum_neg' (fun i _ ↦ hno i)
      ⟨0, Finset.mem_univ 0, lt_of_le_of_ne (hno 0) (hu 0)⟩]
  obtain ⟨i₁, hi₁⟩ : ∃ i : Fin (m + 1), ⟪polyEdgeVec P i, u⟫_ℝ < 0 := by
    by_contra hno; push Not at hno
    linarith [Finset.sum_pos' (fun i _ ↦ hno i)
      ⟨0, Finset.mem_univ 0, lt_of_le_of_ne (hno 0) (hu 0).symm⟩]
  by_contra hzero; have hc0 : polygonalLocalMaxCount P u = 0 := by omega
  rw [polygonalLocalMaxCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc0
  have hiter : ∀ k : ℕ, 0 < ⟪polyEdgeVec P ((finRotate (m + 1))^[k] i₀), u⟫_ℝ := fun k ↦ by
    induction k with
    | zero => simpa using hi₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hni := hc0 (x := (finRotate (m + 1))^[k] i₀) (Finset.mem_univ _)
      simp only [not_and, not_lt] at hni
      exact lt_of_le_of_ne (hni ih) (hu _).symm
  have hhit : (finRotate (m + 1))^[(i₁ - i₀).1] i₀ = i₁ := by
    rw [iterate_finRotate_zero_add,
      show (⟨(i₁ - i₀).1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = i₁ - i₀ from
        Fin.ext (Nat.mod_eq_of_lt (i₁ - i₀).isLt), add_sub_cancel]
  linarith [hhit ▸ hiter (i₁ - i₀).1]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
/-- Almost every unit direction on `S²` is generic for a polygon with nondegenerate edges. -/
theorem ae_isGenericHeightDir_uniformSphereMeasure
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (hP : P.HasNondegenerateEdges) :
    ∀ᵐ (u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)),
      IsGenericHeightDir P (u : EuclideanSpace ℝ (Fin 3)) := by
  have hnull : ∀ i : Fin n, TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      {u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) |
        ⟪polyEdgeVec P i, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0} = 0 := fun i ↦ by
    rw [TauCeti.Probability.uniformSphereMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hgc := InnerProductGeometry.toSphere_volume_greatCircle_eq_zero
      (polyEdgeVec_ne_zero_of_hasNondegenerateEdges hP i)
    have hset : {u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) |
        ⟪polyEdgeVec P i, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0} =
        {u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) |
          ⟪(u : EuclideanSpace ℝ (Fin 3)), polyEdgeVec P i⟫_ℝ = 0} := by
      ext u; simp [real_inner_comm]
    rw [hset, hgc, mul_zero]
  exact ae_all_iff.2 fun i ↦ by rw [ae_iff]; simpa [not_ne_iff] using hnull i

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
/-- Every polygon in `ℝ³` with nondegenerate edges admits a generic unit height direction on
`S²`. -/
theorem exists_isGenericHeightDir_sphere
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (hP : P.HasNondegenerateEdges) :
    ∃ u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsGenericHeightDir P (u : EuclideanSpace ℝ (Fin 3)) :=
  (ae_isGenericHeightDir_uniformSphereMeasure P hP).exists

/-- Minimum number of local maxima of a generic height function on `P`. -/
noncomputable def polygonalBridgeCount (P : Polygon V n) : ℕ :=
  sInf {k : ℕ | ∃ u : V, u ≠ 0 ∧ IsGenericHeightDir P u ∧ polygonalLocalMaxCount P u = k}

theorem polygonalBridgeCount_def : (polygonalBridgeCount : Polygon V n → ℕ) = fun P ↦
    sInf {k : ℕ | ∃ u : V, u ≠ 0 ∧ IsGenericHeightDir P u ∧ polygonalLocalMaxCount P u = k} := by
  rfl

theorem polygonalBridgeCount_le_of_isGeneric {P : Polygon V n} {u : V} (hu0 : u ≠ 0)
    (hu : IsGenericHeightDir P u) : polygonalBridgeCount P ≤ polygonalLocalMaxCount P u :=
  Nat.sInf_le ⟨u, hu0, hu, rfl⟩

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem one_le_polygonalBridgeCount (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (hn : 1 ≤ n)
    (hP : P.HasNondegenerateEdges) : 1 ≤ polygonalBridgeCount P := by
  obtain ⟨u, hu⟩ := exists_isGenericHeightDir_sphere P hP
  have hne : {k : ℕ | ∃ v : EuclideanSpace ℝ (Fin 3),
      v ≠ 0 ∧ IsGenericHeightDir P v ∧ polygonalLocalMaxCount P v = k}.Nonempty :=
    ⟨_, u, Metric.ne_of_mem_sphere u.2 one_ne_zero, hu, rfl⟩
  rw [polygonalBridgeCount_def]
  exact le_csInf hne fun k ⟨v, _, hv, h⟩ ↦ h ▸ one_le_polygonalLocalMaxCount_of_isGeneric hn hv

@[simp, grind =] theorem polygonalBridgeCount_rotate (P : Polygon V n) :
    polygonalBridgeCount P.rotate = polygonalBridgeCount P := by
  simp only [polygonalBridgeCount_def, isGenericHeightDir_rotate_iff, polygonalLocalMaxCount_rotate]

@[simp, grind =] theorem polygonalBridgeCount_map_linearIsometryEquiv [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W) (P : Polygon V n) :
    polygonalBridgeCount (P.map e) = polygonalBridgeCount P := by
  simp only [polygonalBridgeCount_def]; refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨w, hw0, hw, rfl⟩
    refine ⟨e.symm w, by simpa using hw0, fun i ↦ ?_, ?_⟩
    · have hi := hw i
      rw [polyEdgeVec_apply, Polygon.map_apply, Polygon.map_apply, ← map_sub,
        ← polyEdgeVec_apply] at hi
      rwa [← e.inner_map_map (polyEdgeVec P i) (e.symm w), e.apply_symm_apply]
    · simpa using (polygonalLocalMaxCount_map_linearIsometryEquiv e P (e.symm w)).symm
  · rintro ⟨u, hu0, hu, rfl⟩
    refine ⟨e u, by simpa using hu0, fun i ↦ ?_,
      polygonalLocalMaxCount_map_linearIsometryEquiv e P u⟩
    rw [polyEdgeVec_apply, Polygon.map_apply, Polygon.map_apply, ← map_sub, ← polyEdgeVec_apply,
      e.inner_map_map]; exact hu i

theorem polygonalBridgeCount_map_smul {c : ℝ} (hc : 0 < c) (P : Polygon V n) :
    polygonalBridgeCount (P.map (fun x ↦ c • x)) = polygonalBridgeCount P := by
  simp only [polygonalBridgeCount_def]
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩) <;> rintro ⟨u, hu0, hu, rfl⟩
  · refine ⟨u, hu0, fun i ↦ ?_, (polygonalLocalMaxCount_map_smul hc P u).symm⟩
    have hi := hu i; rw [polyEdgeVec_map_smul, real_inner_smul_left] at hi
    exact right_ne_zero_of_mul hi
  · refine ⟨u, hu0, fun i ↦ ?_, polygonalLocalMaxCount_map_smul hc P u⟩
    rw [polyEdgeVec_map_smul, real_inner_smul_left]; exact mul_ne_zero hc.ne' (hu i)

theorem polygonalBridgeCount_map_vadd (v : V) (P : Polygon V n) :
    polygonalBridgeCount (P.map (· + v)) = polygonalBridgeCount P := by
  simp only [polygonalBridgeCount_def, isGenericHeightDir_iff, polyEdgeVec_map_vadd,
    polygonalLocalMaxCount_map_vadd]

@[simp, grind =] theorem polygonalBridgeCount_reverse (P : Polygon V n) :
    polygonalBridgeCount P.reverse = polygonalBridgeCount P := by
  simp only [polygonalBridgeCount_def, isGenericHeightDir_reverse_iff,
    polygonalLocalMaxCount_reverse]

end Extrema

/-- Polygonal bridge number of a simple spatial polygon (minimum over combinatorial type). -/
noncomputable def polygonalBridgeNumber
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))) : ℕ :=
  sInf {k : ℕ | ∃ Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)),
    TauCeti.SimplePolygon.CombinatoriallyEquivalent P Q ∧ polygonalBridgeCount Q.toPolygon = k}

theorem polygonalBridgeNumber_def : polygonalBridgeNumber = fun P ↦ sInf {k : ℕ |
    ∃ Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)),
      TauCeti.SimplePolygon.CombinatoriallyEquivalent P Q ∧
        polygonalBridgeCount Q.toPolygon = k} := by rfl

/-- Polygonal stick number of a simple spatial polygon (minimum vertex count over its type). -/
noncomputable def polygonalStickNumber
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))) : ℕ :=
  sInf {n : ℕ | ∃ Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)),
    TauCeti.SimplePolygon.CombinatoriallyEquivalent P Q ∧ Q.numVertices = n}

theorem polygonalStickNumber_def : polygonalStickNumber = fun P ↦ sInf {n : ℕ |
    ∃ Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)),
      TauCeti.SimplePolygon.CombinatoriallyEquivalent P Q ∧ Q.numVertices = n} := by rfl

theorem polygonalBridgeNumber_le_bridgeCount
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))) :
    polygonalBridgeNumber P ≤ polygonalBridgeCount P.toPolygon :=
  Nat.sInf_le ⟨P, TauCeti.SimplePolygon.CombinatoriallyEquivalent.refl P, rfl⟩

theorem polygonalBridgeNumber_le_of_combinatoriallyEquivalent
    {P Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))}
    (hPQ : TauCeti.SimplePolygon.CombinatoriallyEquivalent P Q) :
    polygonalBridgeNumber P ≤ polygonalBridgeCount Q.toPolygon := Nat.sInf_le ⟨Q, hPQ, rfl⟩

theorem polygonalBridgeNumber_eq_of_combinatoriallyEquivalent
    {P Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))}
    (hPQ : TauCeti.SimplePolygon.CombinatoriallyEquivalent P Q) :
    polygonalBridgeNumber P = polygonalBridgeNumber Q := by
  simp only [polygonalBridgeNumber_def]
  exact congrArg sInf (Set.ext fun k ↦ ⟨fun ⟨R, hPR, hR⟩ ↦ ⟨R, hPQ.symm.trans hPR, hR⟩,
    fun ⟨R, hQR, hR⟩ ↦ ⟨R, hPQ.trans hQR, hR⟩⟩)

theorem polygonalStickNumber_le_numVertices
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))) :
    polygonalStickNumber P ≤ P.numVertices :=
  Nat.sInf_le ⟨P, TauCeti.SimplePolygon.CombinatoriallyEquivalent.refl P, rfl⟩

theorem polygonalStickNumber_le_of_combinatoriallyEquivalent
    {P Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))}
    (hPQ : TauCeti.SimplePolygon.CombinatoriallyEquivalent P Q) :
    polygonalStickNumber P ≤ Q.numVertices := Nat.sInf_le ⟨Q, hPQ, rfl⟩

theorem polygonalStickNumber_eq_of_combinatoriallyEquivalent
    {P Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))}
    (hPQ : TauCeti.SimplePolygon.CombinatoriallyEquivalent P Q) :
    polygonalStickNumber P = polygonalStickNumber Q := by
  simp only [polygonalStickNumber_def]
  exact congrArg sInf (Set.ext fun n ↦ ⟨fun ⟨R, hPR, hR⟩ ↦ ⟨R, hPQ.symm.trans hPR, hR⟩,
    fun ⟨R, hQR, hR⟩ ↦ ⟨R, hPQ.trans hQR, hR⟩⟩)

private theorem one_le_numVertices_of_isElementaryMove
    {P Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))}
    (h : TauCeti.SimplePolygon.IsElementaryMove P Q) : 1 ≤ P.numVertices ↔ 1 ≤ Q.numVertices := by
  cases h with
  | rotate => simp [TauCeti.SimplePolygon.rotate_numVertices]
  | deltaMove i _ _ =>
    simp only [TauCeti.SimplePolygon.deltaMove_numVertices]
    exact ⟨fun _ ↦ by omega, fun _ ↦ Fin.pos i⟩
  | subdivide i _ _ _ =>
    simp only [TauCeti.SimplePolygon.insertVertex_numVertices]
    exact ⟨fun _ ↦ by omega, fun _ ↦ Fin.pos i⟩

theorem one_le_numVertices_iff_of_combinatoriallyEquivalent
    {P Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))}
    (hPQ : TauCeti.SimplePolygon.CombinatoriallyEquivalent P Q) :
    1 ≤ P.numVertices ↔ 1 ≤ Q.numVertices :=
  TauCeti.SimplePolygon.CombinatoriallyEquivalent.induction
    (fun h ↦ one_le_numVertices_of_isElementaryMove h) (fun _ ↦ Iff.rfl)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) hPQ

theorem one_le_polygonalBridgeNumber
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))} (hP : 1 ≤ P.numVertices) :
    1 ≤ polygonalBridgeNumber P := by
  have hne : {k : ℕ | ∃ Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)),
      TauCeti.SimplePolygon.CombinatoriallyEquivalent P Q ∧
      polygonalBridgeCount Q.toPolygon = k}.Nonempty :=
    ⟨_, P, TauCeti.SimplePolygon.CombinatoriallyEquivalent.refl P, rfl⟩
  rw [polygonalBridgeNumber_def]
  refine le_csInf hne fun k ⟨Q, hPQ, h⟩ ↦ h ▸ one_le_polygonalBridgeCount Q.toPolygon ?_ ?_
  · exact (one_le_numVertices_iff_of_combinatoriallyEquivalent hPQ).1 hP
  · exact Q.isSimple.hasNondegenerateEdges

theorem le_polygonalStickNumber_of_combinatoriallyEquivalent
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))} {k : ℕ}
    (h : ∀ Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)),
      TauCeti.SimplePolygon.CombinatoriallyEquivalent P Q → k ≤ Q.numVertices) :
    k ≤ polygonalStickNumber P := by
  have hne : {n : ℕ | ∃ Q : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)),
      TauCeti.SimplePolygon.CombinatoriallyEquivalent P Q ∧ Q.numVertices = n}.Nonempty :=
    ⟨P.numVertices, P, TauCeti.SimplePolygon.CombinatoriallyEquivalent.refl P, rfl⟩
  rw [polygonalStickNumber_def]
  exact le_csInf hne fun _ ⟨Q, hPQ, hQ⟩ ↦ hQ ▸ h Q hPQ

theorem three_le_polygonalStickNumber
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))} (hP : 1 ≤ P.numVertices) :
    3 ≤ polygonalStickNumber P := by
  refine le_polygonalStickNumber_of_combinatoriallyEquivalent fun Q hPQ ↦ ?_
  have hQ := (one_le_numVertices_iff_of_combinatoriallyEquivalent hPQ).1 hP
  have : NeZero Q.numVertices := ⟨by omega⟩; exact Q.isSimple.three_le

/-! ## Section 3: Crofton Integral Formula and Fenchel's Inequality -/

private theorem uniformSphereMeasure_sphericalLune_toReal
    {n₁ n₂ : EuclideanSpace ℝ (Fin 3)} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      (InnerProductGeometry.sphericalLune n₁ n₂)).toReal =
      (Real.pi - InnerProductGeometry.angle n₁ n₂) / (2 * Real.pi) := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    InnerProductGeometry.toSphere_volume_univ_fin3,
    InnerProductGeometry.toSphere_volume_sphericalLune_of_ne_zero hn₁ hn₂,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (sub_nonneg.mpr (InnerProductGeometry.angle_le_pi n₁ n₂)))]
  field_simp [Real.pi_pos.ne']; ring

private theorem polygonalLocalMaxCount_eq_sum_lunes {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) :
    (fun u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      (polygonalLocalMaxCount P (u : EuclideanSpace ℝ (Fin 3)) : ℝ)) =
      fun u ↦ ∑ i : Fin n, (InnerProductGeometry.sphericalLune
        (polyEdgeVec P i) (-polyEdgeVec P (finRotate n i))).indicator (fun _ ↦ (1 : ℝ)) u := by
  classical ext u; rw [polygonalLocalMaxCount_eq_card, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hu : u ∈ InnerProductGeometry.sphericalLune
      (polyEdgeVec P i) (-polyEdgeVec P (finRotate n i))
  · have hu' : 0 < ⟪polyEdgeVec P i, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ ∧
        ⟪polyEdgeVec P (finRotate n i), (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ < 0 := by
      simp only [InnerProductGeometry.mem_sphericalLune_iff, inner_neg_right, neg_pos] at hu
      simpa only [real_inner_comm] using hu
    rw [Set.indicator_of_mem hu, ite_eq_left_iff.mpr fun h ↦ absurd hu' h, Nat.cast_one]
  · have hu' : ¬(0 < ⟪polyEdgeVec P i, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ ∧
        ⟪polyEdgeVec P (finRotate n i), (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ < 0) := by
      simp only [InnerProductGeometry.mem_sphericalLune_iff, inner_neg_right, neg_pos] at hu
      simpa only [real_inner_comm] using hu
    rw [Set.indicator_of_notMem hu, ite_eq_right_iff.mpr fun h ↦ absurd h hu', Nat.cast_zero]

/-- The directional local maximum count is integrable with respect to the uniform measure on
`S²`. -/
theorem integrable_polygonalLocalMaxCount {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) :
    Integrable (fun u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      (polygonalLocalMaxCount P (u : EuclideanSpace ℝ (Fin 3)) : ℝ))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  rw [polygonalLocalMaxCount_eq_sum_lunes]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_indicator_iff (InnerProductGeometry.measurableSet_sphericalLune
      (polyEdgeVec P i) (-polyEdgeVec P (finRotate n i)))).2
      (integrableOn_const (hs := measure_ne_top _ _))

/-- **Polygonal Crofton Integral Formula**: `2 * π` times the uniform spherical average of
`polygonalLocalMaxCount P u` over `S²` equals `polygonalTotalCurvature P`. -/
theorem polygonalTotalCurvature_croftonIntegral_eq {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (hP : P.HasNondegenerateEdges) :
    2 * Real.pi *
        ∫ u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          (polygonalLocalMaxCount P (u : EuclideanSpace ℝ (Fin 3)) : ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      polygonalTotalCurvature P := by
  let E3 := EuclideanSpace ℝ (Fin 3); let μ := TauCeti.Probability.uniformSphereMeasure E3
  let S : Fin n → Set ↥(Metric.sphere (0 : E3) 1) := fun i ↦
    InnerProductGeometry.sphericalLune (polyEdgeVec P i) (-polyEdgeVec P (finRotate n i))
  let f : Fin n → ↥(Metric.sphere (0 : E3) 1) → ℝ := fun i u ↦ (S i).indicator (fun _ ↦ (1 : ℝ)) u
  have hint : ∀ i : Fin n, Integrable (f i) μ := fun i ↦
    (integrable_indicator_iff (InnerProductGeometry.measurableSet_sphericalLune _ _)).2
      (integrableOn_const (hs := measure_ne_top μ (S i)))
  have heach : ∀ i : Fin n, ∫ u, f i u ∂μ = polyTurningAngle P i / (2 * Real.pi) := fun i ↦ by
    change ∫ u, (S i).indicator (fun _ ↦ (1 : ℝ)) u ∂μ = _
    rw [integral_indicator (InnerProductGeometry.measurableSet_sphericalLune _ _),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      uniformSphereMeasure_sphericalLune_toReal (polyEdgeVec_ne_zero_of_hasNondegenerateEdges hP i)
        (neg_ne_zero.mpr (polyEdgeVec_ne_zero_of_hasNondegenerateEdges hP (finRotate n i))),
      InnerProductGeometry.angle_neg_right, sub_sub_cancel, polyTurningAngle_apply]
  calc 2 * Real.pi * ∫ u, (polygonalLocalMaxCount P (u : E3) : ℝ) ∂μ
        = 2 * Real.pi * ∫ u, ∑ i : Fin n, f i u ∂μ := by rw [polygonalLocalMaxCount_eq_sum_lunes P]
    _ = 2 * Real.pi * ∑ i : Fin n, ∫ u, f i u ∂μ := by
        rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint i]
    _ = 2 * Real.pi * ∑ i : Fin n, polyTurningAngle P i / (2 * Real.pi) := by simp_rw [heach]
    _ = ∑ i : Fin n, 2 * Real.pi * (polyTurningAngle P i / (2 * Real.pi)) := by rw [Finset.mul_sum]
    _ = ∑ i : Fin n, polyTurningAngle P i :=
        Finset.sum_congr rfl fun i _ ↦ by field_simp [Real.pi_pos.ne']
    _ = polygonalTotalCurvature P := (polygonalTotalCurvature_apply P).symm

/-- Crofton spherical integral formula for the directional local minimum count. -/
theorem polygonalLocalMinCount_croftonIntegral_eq {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (hP : P.HasNondegenerateEdges) :
    2 * Real.pi *
        ∫ u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          (polygonalLocalMinCount P (u : EuclideanSpace ℝ (Fin 3)) : ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      polygonalTotalCurvature P := by
  have hae : (fun u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      (polygonalLocalMinCount P (u : EuclideanSpace ℝ (Fin 3)) : ℝ)) =ᵐ[
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))]
      fun u ↦ (polygonalLocalMaxCount P (u : EuclideanSpace ℝ (Fin 3)) : ℝ) := by
    filter_upwards [ae_isGenericHeightDir_uniformSphereMeasure P hP] with u hu
    rw [polygonalLocalMinCount_eq_localMaxCount_of_isGeneric hu]
  rw [integral_congr_ae hae]; exact polygonalTotalCurvature_croftonIntegral_eq P hP

/-- Crofton spherical integral formula equating the average total extrema count to
`polygonalTotalCurvature P / π`. -/
theorem polygonalExtrema_croftonIntegral_eq {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (hP : P.HasNondegenerateEdges) :
    ∫ u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        ((polygonalLocalMaxCount P (u : EuclideanSpace ℝ (Fin 3)) +
          polygonalLocalMinCount P (u : EuclideanSpace ℝ (Fin 3)) : ℕ) : ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      polygonalTotalCurvature P / Real.pi := by
  let E3 := EuclideanSpace ℝ (Fin 3); let μ := TauCeti.Probability.uniformSphereMeasure E3
  have hae : (fun u : ↥(Metric.sphere (0 : E3) 1) ↦
      ((polygonalLocalMaxCount P (u : E3) + polygonalLocalMinCount P (u : E3) : ℕ) : ℝ)) =ᵐ[μ]
      fun u ↦ 2 * (polygonalLocalMaxCount P (u : E3) : ℝ) := by
    filter_upwards [ae_isGenericHeightDir_uniformSphereMeasure P hP] with u hu
    rw [Nat.cast_add, polygonalLocalMinCount_eq_localMaxCount_of_isGeneric hu, two_mul]
  rw [integral_congr_ae hae, integral_const_mul]
  have hcr := polygonalTotalCurvature_croftonIntegral_eq P hP
  field_simp [Real.pi_pos.ne']; linarith [hcr]

/-- **Fenchel's Inequality for Closed Polygons**: total curvature is at least `2 * π`. -/
theorem two_pi_le_polygonalTotalCurvature {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (hn : 1 ≤ n) (hP : P.HasNondegenerateEdges) :
    2 * Real.pi ≤ polygonalTotalCurvature P := by
  let E3 := EuclideanSpace ℝ (Fin 3); let μ := TauCeti.Probability.uniformSphereMeasure E3
  have hae : (fun _ : ↥(Metric.sphere (0 : E3) 1) ↦ (1 : ℝ)) ≤ᵐ[μ]
      fun u ↦ (polygonalLocalMaxCount P (u : E3) : ℝ) := by
    filter_upwards [ae_isGenericHeightDir_uniformSphereMeasure P hP] with u hu
    exact_mod_cast one_le_polygonalLocalMaxCount_of_isGeneric hn hu
  have hmono : (1 : ℝ) ≤ ∫ u : ↥(Metric.sphere (0 : E3) 1),
      (polygonalLocalMaxCount P (u : E3) : ℝ) ∂μ := by
    calc (1 : ℝ) = ∫ _ : ↥(Metric.sphere (0 : E3) 1), (1 : ℝ) ∂μ := by simp
      _ ≤ _ := integral_mono_ae (integrable_const 1) (integrable_polygonalLocalMaxCount P) hae
  have hmul : 2 * Real.pi * 1 ≤ 2 * Real.pi *
      ∫ u : ↥(Metric.sphere (0 : E3) 1), (polygonalLocalMaxCount P (u : E3) : ℝ) ∂μ :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  rwa [mul_one, polygonalTotalCurvature_croftonIntegral_eq P hP] at hmul

/-- Explicit non-degenerate planar triangle witness achieving `polygonalTotalCurvature = 2 * π`. -/
theorem planarEquilateralTriangle_totalCurvature_eq_two_pi :
    ∃ T : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)),
      T.numVertices = 3 ∧ polygonalTotalCurvature T.toPolygon = 2 * Real.pi := by
  let p0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
  let p1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let p2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  have hind : AffineIndependent ℝ ![p0, p1, p2] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p0, p1, p2] 0]
    refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
    have hsum : g ⟨1, by decide⟩ • (p1 - p0) + g ⟨2, by decide⟩ • (p2 - p0) = 0 := by
      have hg' : ∑ k : {x : Fin 3 // x ≠ 0}, g k • (![p0, p1, p2] k -ᵥ ![p0, p1, p2] 0) = 0 := hg
      have hsub : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rwa [hsub, Finset.sum_pair (by decide)] at hg'
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hsum
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply,
      p0, p1, p2, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rcases i with ⟨i, hi⟩; fin_cases i
    · exact absurd rfl hi
    · simpa using h0
    · simpa using h1
  let tri : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)) := ⟨![p0, p1, p2], hind⟩
  refine ⟨tri.toSimplePolygon, Affine.Triangle.toSimplePolygon_numVertices tri, ?_⟩
  let Q : Polygon (EuclideanSpace ℝ (Fin 3)) 3 := ⟨![p0, p1, p2]⟩
  change polygonalTotalCurvature Q = 2 * Real.pi
  rw [polygonalTotalCurvature_apply, Fin.sum_univ_three]
  have hcos : ∀ {a b : EuclideanSpace ℝ (Fin 3)}, ⟪a, b⟫_ℝ = -1 → ‖a‖ * ‖b‖ = Real.sqrt 2 →
      InnerProductGeometry.angle a b = 3 * Real.pi / 4 := fun {a b} hab hnm ↦ by
    rw [← Real.injOn_cos.eq_iff
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩, InnerProductGeometry.cos_angle, hab, hnm,
      show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hn10 : ‖p1 - p0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, p0, p1]
  have hn21 : ‖p2 - p1‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, p1, p2]; norm_num
  have hn02 : ‖p0 - p2‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, p0, p2]
  have ha0 : polyTurningAngle Q 0 = 3 * Real.pi / 4 := by
    change InnerProductGeometry.angle (p1 - p0) (p2 - p1) = _
    exact hcos (by simp [PiLp.inner_apply, Fin.sum_univ_three, p0, p1, p2])
      (by rw [hn10, hn21, one_mul])
  have ha1 : polyTurningAngle Q 1 = 3 * Real.pi / 4 := by
    change InnerProductGeometry.angle (p2 - p1) (p0 - p2) = _
    exact hcos (by simp [PiLp.inner_apply, Fin.sum_univ_three, p0, p1, p2])
      (by rw [hn21, hn02, mul_one])
  have ha2 : polyTurningAngle Q 2 = Real.pi / 2 := by
    change InnerProductGeometry.angle (p0 - p2) (p1 - p0) = _
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_three, p0, p1, p2]
  rw [ha0, ha1, ha2]; ring

/-! ## Section 4: Fáry–Milnor Polygonal Bridge Bound -/

/-- **Fáry–Milnor Polygonal Bridge Bound**:
For any simple spatial polygon `P` with `1 ≤ P.numVertices`,
`2 * π * polygonalBridgeNumber P ≤ polygonalTotalCurvature P.toPolygon < P.numVertices * π`. -/
theorem polygonalBridgeNumber_le_totalCurvature_div2Pi
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))) (hP : 1 ≤ P.numVertices) :
    2 * Real.pi * (polygonalBridgeNumber P : ℝ) ≤ polygonalTotalCurvature P.toPolygon ∧
      polygonalTotalCurvature P.toPolygon < (P.numVertices : ℝ) * Real.pi := by
  let E3 := EuclideanSpace ℝ (Fin 3); let μ := TauCeti.Probability.uniformSphereMeasure E3
  have : NeZero P.numVertices := ⟨by omega⟩
  refine ⟨?_, polygonalTotalCurvature_lt_of_isSimple P.isSimple⟩
  have hae : (fun _ : ↥(Metric.sphere (0 : E3) 1) ↦ (polygonalBridgeNumber P : ℝ)) ≤ᵐ[μ]
      fun u ↦ (polygonalLocalMaxCount P.toPolygon (u : E3) : ℝ) := by
    filter_upwards [ae_isGenericHeightDir_uniformSphereMeasure P.toPolygon
      P.isSimple.hasNondegenerateEdges] with u hu
    exact_mod_cast (polygonalBridgeNumber_le_bridgeCount P).trans
      (polygonalBridgeCount_le_of_isGeneric (Metric.ne_of_mem_sphere u.2 one_ne_zero) hu)
  have hmono : (polygonalBridgeNumber P : ℝ) ≤ ∫ u : ↥(Metric.sphere (0 : E3) 1),
      (polygonalLocalMaxCount P.toPolygon (u : E3) : ℝ) ∂μ := by
    calc (polygonalBridgeNumber P : ℝ) =
          ∫ _ : ↥(Metric.sphere (0 : E3) 1), (polygonalBridgeNumber P : ℝ) ∂μ := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _)
          (integrable_polygonalLocalMaxCount P.toPolygon) hae
  rw [← polygonalTotalCurvature_croftonIntegral_eq P.toPolygon P.isSimple.hasNondegenerateEdges]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

/-- Every nonempty simple spatial polygon in `ℝ³` satisfies `2 * br(P) + 1 ≤ P.numVertices`. -/
theorem two_mul_polygonalBridgeNumber_add_one_le_numVertices
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))) (hP : 1 ≤ P.numVertices) :
    2 * polygonalBridgeNumber P + 1 ≤ P.numVertices := by
  obtain ⟨hle, hlt⟩ := polygonalBridgeNumber_le_totalCurvature_div2Pi P hP
  have hnat : 2 * polygonalBridgeNumber P < P.numVertices := by
    exact_mod_cast (show (2 * polygonalBridgeNumber P : ℝ) < P.numVertices by
      nlinarith [Real.pi_pos, lt_of_le_of_lt hle hlt])
  omega

/-- Every nonempty simple spatial polygon in `ℝ³` satisfies `2 * br(P) + 1 ≤ st(P)`. -/
theorem two_mul_polygonalBridgeNumber_add_one_le_stickNumber
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))) (hP : 1 ≤ P.numVertices) :
    2 * polygonalBridgeNumber P + 1 ≤ polygonalStickNumber P := by
  refine le_polygonalStickNumber_of_combinatoriallyEquivalent fun Q hPQ ↦ ?_
  rw [polygonalBridgeNumber_eq_of_combinatoriallyEquivalent hPQ]
  exact two_mul_polygonalBridgeNumber_add_one_le_numVertices Q
    ((one_le_numVertices_iff_of_combinatoriallyEquivalent hPQ).1 hP)
end

end PaperLib.KnotTheory.RandomKnot
