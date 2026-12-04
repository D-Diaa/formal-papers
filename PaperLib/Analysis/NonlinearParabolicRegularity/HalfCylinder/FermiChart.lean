module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Barriers
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Coordinate Reflections and Cross-Sectional Fermi Charts

Coordinate-wise reflections (`reflectCoordLinear`, `reflectCoordAt`), absolute-value folding
(`absCoord`), and boundary-flattening cross-sectional `C²` Fermi coordinate charts
(`CrossFermiChart`) on smooth bounded domains `Ω ⊆ ℝ^{d+1}`.

At every point `q ∈ ball 0 (2 * r)`, a `CrossFermiChart` satisfies Gauss's normal-orthogonality
identities `DΦ(q) e_{last} = ν(q)` and `DΦ(q)† ν(q) = e_{last}`, flattens `Ω` onto the open
half-space `{q_{last} > 0}`, and supplies explicit inward unit normals along `{q_{last} = 0}`.

## Main declarations

* `TauCeti.PDE.reflectCoordLinear`, `TauCeti.PDE.reflectCoordAt`, `TauCeti.PDE.absCoord`:
  linear and affine coordinate reflections and coordinate-wise absolute-value folding, together
  with their algebraic, isometry, derivative, measure-preserving, and cylindrical-projection APIs.
* `TauCeti.PDE.CrossFermiChart`: boundary-flattening `C²` cross-sectional Fermi coordinate chart
  centered at a boundary point `y₀ ∈ frontier Ω`, equipped with Gauss normal-orthogonality,
  inward unit normal field `ν`, and uniform derivative and Jacobian bounds.
* `TauCeti.PDE.CrossFermiChart.exists_of_mem_frontier`: existence of a `CrossFermiChart` at every
  boundary point of a smooth bounded domain `Ω ⊆ ℝ^{d+1}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal

namespace TauCeti.PDE

/-! ### Section 1: Coordinate reflections and absolute-value folding -/

section CoordReflections

variable {k : ℕ}

/-- Linear reflection negating coordinate `i` of `EuclideanSpace ℝ (Fin k)`. -/
def reflectCoordLinear (i : Fin k) :
    EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun x := WithLp.toLp 2 (fun j ↦ if j = i then -(x j) else x j)
  invFun x := WithLp.toLp 2 (fun j ↦ if j = i then -(x j) else x j)
  left_inv x := by ext j; by_cases h : j = i <;> simp [h]
  right_inv x := by ext j; by_cases h : j = i <;> simp [h]
  map_add' x y := by
    ext j; by_cases h : j = i
    · subst h; simp; ring
    · simp [h]
  map_smul' r x := by ext j; by_cases h : j = i <;> simp [h]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
    by_cases h : j = i <;> simp [h]

/-- Coordinate evaluation of `reflectCoordLinear i x`. -/
@[simp]
theorem reflectCoordLinear_apply (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    reflectCoordLinear i x j = if j = i then -(x j) else x j := by
  rw [reflectCoordLinear]; rfl

/-- Applying `reflectCoordLinear i` negates coordinate `i`. -/
theorem reflectCoordLinear_apply_self (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    reflectCoordLinear i x i = -(x i) := by simp

/-- Applying `reflectCoordLinear i` leaves coordinates `j ≠ i` unchanged. -/
theorem reflectCoordLinear_apply_of_ne {i j : Fin k} (h : j ≠ i)
    (x : EuclideanSpace ℝ (Fin k)) : reflectCoordLinear i x j = x j := by simp [h]

/-- Linear reflection across `{x i = 0}` is an involution. -/
@[simp]
theorem reflectCoordLinear_involutive (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    reflectCoordLinear i (reflectCoordLinear i x) = x := by
  ext j; by_cases h : j = i <;> simp [h]

/-- The inverse of `reflectCoordLinear i` is itself. -/
@[simp]
theorem reflectCoordLinear_symm (i : Fin k) :
    (reflectCoordLinear i).symm = reflectCoordLinear i := by
  ext x j
  rw [reflectCoordLinear]; rfl

/-- Linear reflections in two coordinates commute. -/
theorem reflectCoordLinear_comm (i j : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    reflectCoordLinear i (reflectCoordLinear j x) =
      reflectCoordLinear j (reflectCoordLinear i x) := by
  ext l
  by_cases hi : l = i
  · subst hi; by_cases hj : l = j <;> simp [hj]
  · by_cases hj : l = j
    · subst hj; simp [hi]
    · simp [hi, hj]

/-- Householder formula `reflectCoordLinear i x = x - (2 * x i) • eᵢ`. -/
theorem reflectCoordLinear_eq_sub_smul (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    reflectCoordLinear i x = x - (2 * x i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i
  · subst h; simp; ring
  · simp [h]

/-- Reflecting coordinate `i` negates the `i`-th standard basis vector. -/
@[simp]
theorem reflectCoordLinear_single_self (i : Fin k) :
    reflectCoordLinear i (EuclideanSpace.single i (1 : ℝ)) =
      -EuclideanSpace.single i (1 : ℝ) := by
  ext j; by_cases h : j = i <;> simp [h]

/-- Reflecting coordinate `i` fixes standard basis vectors `eⱼ` for `j ≠ i`. -/
theorem reflectCoordLinear_single_of_ne {i j : Fin k} (h : j ≠ i) :
    reflectCoordLinear i (EuclideanSpace.single j (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℝ) := by
  ext l
  by_cases hli : l = i
  · subst hli; simp [h.symm]
  · simp [hli]

/-- `reflectCoordLinear i` is symmetric with respect to the Euclidean inner product. -/
theorem inner_reflectCoordLinear_left (i : Fin k) (x y : EuclideanSpace ℝ (Fin k)) :
    ⟪reflectCoordLinear i x, y⟫_ℝ = ⟪x, reflectCoordLinear i y⟫_ℝ := by
  have h := (reflectCoordLinear i).inner_map_map x (reflectCoordLinear i y)
  simpa using h

/-- `reflectCoordLinear i` is self-adjoint as a continuous linear map. -/
theorem adjoint_reflectCoordLinear (i : Fin k) :
    (reflectCoordLinear i).toContinuousLinearMap.adjoint =
      (reflectCoordLinear i).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (inner_reflectCoordLinear_left i x y).symm

/-- Linear coordinate reflection preserves Lebesgue measure. -/
theorem measurePreserving_reflectCoordLinear (i : Fin k) :
    MeasurePreserving (reflectCoordLinear i) volume volume :=
  (reflectCoordLinear i).measurePreserving

/-- Affine reflection of coordinate `i` across the hyperplane `{x i = c}`. -/
def reflectCoordAt (i : Fin k) (c : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ if j = i then 2 * c - x j else x j)

/-- Coordinate evaluation of `reflectCoordAt i c x`. -/
@[simp]
theorem reflectCoordAt_apply (i : Fin k) (c : ℝ) (x : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    reflectCoordAt i c x j = if j = i then 2 * c - x j else x j := by
  rw [reflectCoordAt]

/-- Applying `reflectCoordAt i c` maps coordinate `i` to `2 * c - x i`. -/
theorem reflectCoordAt_apply_self (i : Fin k) (c : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    reflectCoordAt i c x i = 2 * c - x i := by simp

/-- Applying `reflectCoordAt i c` leaves coordinates `j ≠ i` unchanged. -/
theorem reflectCoordAt_apply_of_ne {i j : Fin k} (h : j ≠ i) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : reflectCoordAt i c x j = x j := by simp [h]

/-- Expresses `reflectCoordAt i c` as a translation of `reflectCoordLinear i`. -/
theorem reflectCoordAt_eq_add (i : Fin k) (c : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    reflectCoordAt i c x =
      reflectCoordLinear i x + (2 * c) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i
  · subst h; simp [sub_eq_neg_add]
  · simp [h]

/-- Affine reflection across `{x i = 0}` equals `reflectCoordLinear i`. -/
@[simp]
theorem reflectCoordAt_zero (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    reflectCoordAt i 0 x = reflectCoordLinear i x := by
  rw [reflectCoordAt_eq_add]; simp

/-- Affine reflection across `{x i = c}` is an involution. -/
@[simp]
theorem reflectCoordAt_involutive (i : Fin k) (c : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    reflectCoordAt i c (reflectCoordAt i c x) = x := by
  ext j; by_cases h : j = i <;> simp [h]

/-- Affine reflections in distinct coordinates commute. -/
theorem reflectCoordAt_comm {i j : Fin k} (hij : i ≠ j) (c₁ c₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    reflectCoordAt i c₁ (reflectCoordAt j c₂ x) =
      reflectCoordAt j c₂ (reflectCoordAt i c₁ x) := by
  ext l
  by_cases hi : l = i
  · subst hi; simp [hij]
  · by_cases hj : l = j
    · subst hj; simp [hij.symm]
    · simp [hi, hj]

/-- Points on the hyperplane `{x i = c}` are fixed by `reflectCoordAt i c`. -/
theorem reflectCoordAt_eq_self {i : Fin k} {c : ℝ} {x : EuclideanSpace ℝ (Fin k)}
    (hx : x i = c) : reflectCoordAt i c x = x := by
  ext j; by_cases h : j = i
  · subst h; simp [hx]; ring
  · simp [h]

/-- Affine coordinate reflection is an isometry. -/
theorem isometry_reflectCoordAt (i : Fin k) (c : ℝ) :
    Isometry (reflectCoordAt i c) := by
  have hfun : reflectCoordAt i c =
      fun x ↦ reflectCoordLinear i x + (2 * c) • EuclideanSpace.single i (1 : ℝ) :=
    funext (reflectCoordAt_eq_add i c)
  rw [hfun]
  exact (isometry_add_right _).comp (reflectCoordLinear i).isometry

/-- Affine coordinate reflection preserves Lebesgue measure. -/
theorem measurePreserving_reflectCoordAt (i : Fin k) (c : ℝ) :
    MeasurePreserving (reflectCoordAt i c) volume volume := by
  have hfun : reflectCoordAt i c =
      fun x ↦ reflectCoordLinear i x + (2 * c) • EuclideanSpace.single i (1 : ℝ) :=
    funext (reflectCoordAt_eq_add i c)
  rw [hfun]
  exact (measurePreserving_add_right volume _).comp (measurePreserving_reflectCoordLinear i)

/-- The Fréchet derivative of `reflectCoordAt i c` at `x` is `reflectCoordLinear i`. -/
theorem hasFDerivAt_reflectCoordAt (i : Fin k) (c : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (reflectCoordAt i c) (reflectCoordLinear i).toContinuousLinearMap x := by
  have hfun : reflectCoordAt i c =
      fun y ↦ reflectCoordLinear i y + (2 * c) • EuclideanSpace.single i (1 : ℝ) :=
    funext (reflectCoordAt_eq_add i c)
  rw [hfun]
  exact (reflectCoordLinear i).toContinuousLinearMap.hasFDerivAt.add_const _

/-- Explicit `fderiv` of `reflectCoordAt i c` at `x`. -/
theorem fderiv_reflectCoordAt (i : Fin k) (c : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (reflectCoordAt i c) x = (reflectCoordLinear i).toContinuousLinearMap :=
  (hasFDerivAt_reflectCoordAt i c x).fderiv

/-- Affine coordinate reflection is smooth (`C^∞`). -/
theorem contDiff_reflectCoordAt (i : Fin k) (c : ℝ) :
    ContDiff ℝ ∞ (reflectCoordAt i c) := by
  have hfun : reflectCoordAt i c =
      fun y ↦ reflectCoordLinear i y + (2 * c) • EuclideanSpace.single i (1 : ℝ) :=
    funext (reflectCoordAt_eq_add i c)
  rw [hfun]
  exact (reflectCoordLinear i).toContinuousLinearMap.contDiff.add contDiff_const

/-- A ball centered on `{x₀ i = c}` is invariant under `reflectCoordAt i c`. -/
theorem reflectCoordAt_mem_ball_iff {i : Fin k} {c r : ℝ} {x₀ x : EuclideanSpace ℝ (Fin k)}
    (hx₀ : x₀ i = c) : reflectCoordAt i c x ∈ ball x₀ r ↔ x ∈ ball x₀ r := by
  rw [mem_ball, mem_ball, ← reflectCoordAt_eq_self hx₀, (isometry_reflectCoordAt i c).dist_eq,
    reflectCoordAt_eq_self hx₀]

/-- Coordinate-wise absolute value folding `x i ↦ |x i|`, leaving all other coordinates fixed. -/
def absCoord (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ if j = i then |x j| else x j)

/-- Coordinate evaluation of `absCoord i x`. -/
@[simp]
theorem absCoord_apply (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    absCoord i x j = if j = i then |x j| else x j := by
  rw [absCoord]

/-- Folding coordinate `i` replaces `x i` with `|x i|`. -/
theorem absCoord_apply_self (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    absCoord i x i = |x i| := by simp

/-- Folding coordinate `i` leaves coordinates `j ≠ i` unchanged. -/
theorem absCoord_apply_of_ne {i j : Fin k} (h : j ≠ i) (x : EuclideanSpace ℝ (Fin k)) :
    absCoord i x j = x j := by simp [h]

/-- Folding coordinate `i` is the identity on the half-space `{0 ≤ x i}`. -/
theorem absCoord_eq_self {i : Fin k} {x : EuclideanSpace ℝ (Fin k)} (hx : 0 ≤ x i) :
    absCoord i x = x := by
  ext j; by_cases h : j = i
  · subst h; simp [abs_of_nonneg hx]
  · simp [h]

/-- Folding coordinate `i` agrees with `reflectCoordLinear i` on `{x i ≤ 0}`. -/
theorem absCoord_eq_reflect {i : Fin k} {x : EuclideanSpace ℝ (Fin k)} (hx : x i ≤ 0) :
    absCoord i x = reflectCoordLinear i x := by
  ext j; by_cases h : j = i
  · subst h; simp [abs_of_nonpos hx]
  · simp [h]

/-- Folding coordinate `i` is invariant under `reflectCoordLinear i`. -/
@[simp]
theorem absCoord_reflectCoordLinear (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    absCoord i (reflectCoordLinear i x) = absCoord i x := by
  ext j; by_cases h : j = i <;> simp [h]

/-- Folding coordinate `i` commutes with affine reflection in any coordinate `j ≠ i`. -/
theorem absCoord_reflectCoordAt_of_ne {i j : Fin k} (hij : i ≠ j) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    absCoord i (reflectCoordAt j c x) = reflectCoordAt j c (absCoord i x) := by
  ext l
  by_cases hi : l = i
  · subst hi; simp [hij]
  · by_cases hj : l = j
    · subst hj; simp [hij.symm]
    · simp [hi, hj]

/-- Coordinate-wise absolute-value folding preserves the Euclidean norm. -/
@[simp]
theorem norm_absCoord (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    ‖absCoord i x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
  by_cases h : j = i <;> simp [h]

/-- Coordinate-wise absolute-value folding is `1`-Lipschitz. -/
theorem lipschitzWith_absCoord (i : Fin k) : LipschitzWith 1 (absCoord i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  by_cases h : j = i
  · subst h
    simp only [absCoord_apply_self]
    exact sq_le_sq.2 (by simpa [abs_abs] using abs_abs_sub_abs_le_abs_sub (x j) (y j))
  · simp [h]

/-- Cross-sectional projection commutes with folding the last coordinate in `ℝ^{d+2}`. -/
theorem cylCrossProj_absCoord_last {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 2))) :
    cylCrossProj (absCoord (Fin.last (d + 1)) y) = absCoord (Fin.last d) (cylCrossProj y) := by
  ext j
  rw [cylCrossProj_apply (Nat.succ_pos _), absCoord_apply, absCoord_apply,
    cylCrossProj_apply (Nat.succ_pos _)]
  by_cases hj : j = Fin.last d
  · subst hj
    have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
      Fin.ext (by simp [Fin.val_last])
    simp only [heq, ↓reduceIte]
  · have hne : (⟨j.1 + 1, by omega⟩ : Fin (d + 2)) ≠ Fin.last (d + 1) := by
      intro h; apply hj; apply Fin.ext
      have h1 := congrArg Fin.val h
      simp only [Fin.val_last] at h1 ⊢
      omega
    simp only [hne, hj, ↓reduceIte]

/-- Folding the last coordinate in `ℝ^{d+2}` preserves the axial coordinate. -/
theorem axialCoord_absCoord_last {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 2))) :
    axialCoord (absCoord (Fin.last (d + 1)) y) = axialCoord y := by
  rw [axialCoord_of_pos (Nat.succ_pos _), axialCoord_of_pos (Nat.succ_pos _)]
  have hne : (⟨0, Nat.succ_pos _⟩ : Fin (d + 2)) ≠ Fin.last (d + 1) := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  exact absCoord_apply_of_ne hne y

/-- Reflecting coordinate `0` across `a` preserves the cross-sectional projection. -/
theorem cylCrossProj_reflectCoordAt_zero {d : ℕ} (a : ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 2))) :
    cylCrossProj (reflectCoordAt (0 : Fin (d + 2)) a y) = cylCrossProj y := by
  ext j
  rw [cylCrossProj_apply (Nat.succ_pos _), cylCrossProj_apply (Nat.succ_pos _)]
  have hne : (⟨j.1 + 1, by omega⟩ : Fin (d + 2)) ≠ (0 : Fin (d + 2)) := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  exact reflectCoordAt_apply_of_ne hne a y

/-- Reflecting coordinate `0` across `a` maps `axialCoord y` to `2 * a - axialCoord y`. -/
theorem axialCoord_reflectCoordAt_zero {d : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin (d + 2))) :
    axialCoord (reflectCoordAt (0 : Fin (d + 2)) a y) = 2 * a - axialCoord y := by
  rw [axialCoord_of_pos (Nat.succ_pos _), axialCoord_of_pos (Nat.succ_pos _)]
  exact reflectCoordAt_apply_self (0 : Fin (d + 2)) a y

/-- Reflecting coordinate `last` preserves the axial coordinate in `ℝ^{d+2}`. -/
theorem axialCoord_reflectCoordLinear_last {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 2))) :
    axialCoord (reflectCoordLinear (Fin.last (d + 1)) y) = axialCoord y := by
  rw [axialCoord_of_pos (Nat.succ_pos _), axialCoord_of_pos (Nat.succ_pos _)]
  have hne : (⟨0, Nat.succ_pos _⟩ : Fin (d + 2)) ≠ Fin.last (d + 1) := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  exact reflectCoordLinear_apply_of_ne hne y

/-- Cross-sectional projection commutes with linear reflection of the last coordinate. -/
theorem cylCrossProj_reflectCoordLinear_last {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 2))) :
    cylCrossProj (reflectCoordLinear (Fin.last (d + 1)) y) =
      reflectCoordLinear (Fin.last d) (cylCrossProj y) := by
  ext j
  rw [cylCrossProj_apply (Nat.succ_pos _), reflectCoordLinear_apply, reflectCoordLinear_apply,
    cylCrossProj_apply (Nat.succ_pos _)]
  by_cases hj : j = Fin.last d
  · subst hj
    have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
      Fin.ext (by simp [Fin.val_last])
    simp only [heq, ↓reduceIte]
  · have hne : (⟨j.1 + 1, by omega⟩ : Fin (d + 2)) ≠ Fin.last (d + 1) := by
      intro h; apply hj; apply Fin.ext
      have h1 := congrArg Fin.val h
      simp only [Fin.val_last] at h1 ⊢
      omega
    simp only [hne, hj, ↓reduceIte]

end CoordReflections

/-! ### Section 2: Cross-sectional Fermi charts -/

section CrossFermi

/-- A boundary-flattening `C²` Fermi coordinate chart centered at `y₀ ∈ frontier Ω` for a
smooth bounded domain `Ω ⊆ ℝ^{d+1}`. The chart is defined on `ball 0 (2 * r)` with open image
`U = Φ '' ball 0 (2 * r)` and satisfies Gauss's normal-orthogonality identity everywhere on
`ball 0 (2 * r)`. -/
structure CrossFermiChart {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (y₀ : EuclideanSpace ℝ (Fin (d + 1))) where
  /-- Half-radius of the chart domain `ball 0 (2 * r)`. -/
  r : ℝ
  /-- Positivity of the half-radius `r`. -/
  hr : 0 < r
  /-- Boundary-flattening `C²` Fermi chart map from `ball 0 (2 * r)` onto `U`. -/
  Φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))
  /-- Inverse `C²` chart map from `U` onto `ball 0 (2 * r)`. -/
  Ψ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))
  /-- Open neighborhood of `y₀` covered by the chart `Φ '' ball 0 (2 * r)`. -/
  U : Set (EuclideanSpace ℝ (Fin (d + 1)))
  /-- Unit inward normal field parameterized on `ball 0 (2 * r)`, agreeing with
  `HasInwardUnitNormalAt Ω (ν q) (Φ q)` whenever `q (Fin.last d) = 0`. -/
  ν : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))
  /-- Openness of the chart image `U`. -/
  hU_open : IsOpen U
  /-- Centering condition `Φ 0 = y₀`. -/
  hΦ0 : Φ 0 = y₀
  /-- Identification `Φ '' ball 0 (2 * r) = U` of the chart image. -/
  hU_eq : Φ '' ball 0 (2 * r) = U
  /-- The inverse chart `Ψ` maps `U` into `ball 0 (2 * r)`. -/
  hΨ_maps : MapsTo Ψ U (ball 0 (2 * r))
  /-- Left inverse identity `Ψ (Φ q) = q` on `ball 0 (2 * r)`. -/
  hΨΦ : LeftInvOn Ψ Φ (ball 0 (2 * r))
  /-- Right inverse identity `Φ (Ψ x) = x` on `U`. -/
  hΦΨ : RightInvOn Ψ Φ U
  /-- `C²` regularity of the chart map `Φ` on `ball 0 (2 * r)`. -/
  hΦ_cd : ContDiffOn ℝ 2 Φ (ball 0 (2 * r))
  /-- `C²` regularity of the inverse chart map `Ψ` on `U`. -/
  hΨ_cd : ContDiffOn ℝ 2 Ψ U
  /-- Unit-norm normalization `‖ν q‖ = 1` on `ball 0 (2 * r)`. -/
  hν_norm : ∀ q ∈ ball 0 (2 * r), ‖ν q‖ = 1
  /-- Gauss normal-derivative identity `DΦ(q) e_{last} = ν q` on `ball 0 (2 * r)`. -/
  hΦ_fderiv_last : ∀ q ∈ ball 0 (2 * r),
    fderiv ℝ Φ q (EuclideanSpace.single (Fin.last d) 1) = ν q
  /-- Gauss normal-orthogonality adjoint identity `DΦ(q)† (ν q) = e_{last}` on `ball 0 (2 * r)`. -/
  hΦ_adjoint_ν : ∀ q ∈ ball 0 (2 * r),
    (fderiv ℝ Φ q).adjoint (ν q) = EuclideanSpace.single (Fin.last d) 1
  /-- Boundary flattening of the open domain: `Φ q ∈ Ω ↔ 0 < q (Fin.last d)`. -/
  hmem_Ω : ∀ q ∈ ball 0 (2 * r), Φ q ∈ Ω ↔ 0 < q (Fin.last d)
  /-- Boundary flattening of the closure: `Φ q ∈ closure Ω ↔ 0 ≤ q (Fin.last d)`. -/
  hmem_closure : ∀ q ∈ ball 0 (2 * r), Φ q ∈ closure Ω ↔ 0 ≤ q (Fin.last d)
  /-- Boundary flattening of the frontier: `Φ q ∈ frontier Ω ↔ q (Fin.last d) = 0`. -/
  hmem_frontier : ∀ q ∈ ball 0 (2 * r), Φ q ∈ frontier Ω ↔ q (Fin.last d) = 0
  /-- Along `{q (Fin.last d) = 0}`, `ν q` is an inward unit normal to `Ω` at `Φ q`. -/
  hnormal : ∀ q ∈ ball 0 (2 * r), q (Fin.last d) = 0 → HasInwardUnitNormalAt Ω (ν q) (Φ q)
  /-- Uniform Lipschitz derivative bound `‖fderiv ℝ Φ q‖ ≤ 2` on `ball 0 (2 * r)`. -/
  hLΦ : ∀ q ∈ ball 0 (2 * r), ‖fderiv ℝ Φ q‖ ≤ 2
  /-- Uniform Lipschitz derivative bound `‖fderiv ℝ Ψ x‖ ≤ 2` on `U`. -/
  hLΨ : ∀ x ∈ U, ‖fderiv ℝ Ψ x‖ ≤ 2
  /-- Uniform Jacobian determinant bound `1 / 2 ≤ |(fderiv ℝ Φ q).det|` on `ball 0 (2 * r)`. -/
  hdet : ∀ q ∈ ball 0 (2 * r), 1 / 2 ≤ |(fderiv ℝ Φ q).det|
  /-- Uniform inverse Jacobian determinant bound `1 / 2 ≤ |(fderiv ℝ Ψ x).det|` on `U`. -/
  hΨdet : ∀ x ∈ U, 1 / 2 ≤ |(fderiv ℝ Ψ x).det|

private lemma abs_det_linearIsometryEquiv {k : ℕ}
    (Q : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :
    |(Q.toContinuousLinearMap).det| = 1 := by
  let M : Matrix (Fin k) (Fin k) ℝ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm Q.toContinuousLinearMap
  have hMQ : Matrix.toEuclideanCLM (𝕜 := ℝ) M = Q.toContinuousLinearMap :=
    StarAlgEquiv.apply_symm_apply _ _
  have hunit : M ∈ Matrix.unitaryGroup (Fin k) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM, hMQ]
    intro x y
    exact Q.inner_map_map x y
  have hmul : Mᵀ * M = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hunit
  have hdet_sq : M.det * M.det = 1 := by
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    exact h1
  have habs : |M.det| = 1 := by
    have hsq : |M.det| ^ 2 = 1 ^ 2 := by rw [sq_abs, sq, hdet_sq]; ring
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 hsq
  rwa [← hMQ, Matrix.det_toEuclideanCLM]

private def projTanCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  ({ toFun := fun q ↦
        WithLp.toLp 2 (Fin.lastCases (motive := fun _ ↦ ℝ) 0 (fun j : Fin d ↦ q j.castSucc))
     map_add' := fun x y ↦ by
       ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
     map_smul' := fun r x ↦ by
       ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp } :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d + 1))).toContinuousLinearMap

private lemma projTanCLM_apply_last (d : ℕ) (q : EuclideanSpace ℝ (Fin (d + 1))) :
    projTanCLM d q (Fin.last d) = 0 := by
  change Fin.lastCases (motive := fun _ ↦ ℝ) 0 (fun j : Fin d ↦ q j.castSucc) (Fin.last d) = 0
  simp

private lemma projTanCLM_apply_castSucc (d : ℕ)
    (q : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin d) :
    projTanCLM d q j.castSucc = q j.castSucc := by
  change Fin.lastCases (motive := fun _ ↦ ℝ) 0 (fun j : Fin d ↦ q j.castSucc) j.castSucc =
    q j.castSucc
  simp

private lemma projTanCLM_add_last_smul (d : ℕ) (q : EuclideanSpace ℝ (Fin (d + 1))) :
    projTanCLM d q + (q (Fin.last d)) • EuclideanSpace.single (Fin.last d) (1 : ℝ) = q := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [projTanCLM_apply_last]
  · have hne : j.castSucc ≠ Fin.last d := Fin.castSucc_ne_last j
    simp [projTanCLM_apply_castSucc, hne]

private lemma projTanCLM_add_smul_single_last (d : ℕ) (q : EuclideanSpace ℝ (Fin (d + 1)))
    (s : ℝ) :
    projTanCLM d (q + s • EuclideanSpace.single (Fin.last d) (1 : ℝ)) = projTanCLM d q := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [projTanCLM_apply_last]
  · have hne : j.castSucc ≠ Fin.last d := Fin.castSucc_ne_last j
    simp [projTanCLM_apply_castSucc, hne]

private lemma projTanCLM_idemp (d : ℕ) (q : EuclideanSpace ℝ (Fin (d + 1))) :
    projTanCLM d (projTanCLM d q) = projTanCLM d q := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
    simp [projTanCLM_apply_last, projTanCLM_apply_castSucc]

private lemma norm_sq_projTanCLM_add_smul (d : ℕ)
    (q : EuclideanSpace ℝ (Fin (d + 1))) (s : ℝ) :
    ‖projTanCLM d q + s • EuclideanSpace.single (Fin.last d) (1 : ℝ)‖ ^ 2 =
      ‖projTanCLM d q‖ ^ 2 + s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, projTanCLM_apply_last]
  simp [sq]

private lemma norm_projTanCLM_add_smul_le (d : ℕ) (q : EuclideanSpace ℝ (Fin (d + 1))) {s : ℝ}
    (hs : |s| ≤ |q (Fin.last d)|) :
    ‖projTanCLM d q + s • EuclideanSpace.single (Fin.last d) (1 : ℝ)‖ ≤ ‖q‖ := by
  have hq : ‖q‖ ^ 2 = ‖projTanCLM d q‖ ^ 2 + (q (Fin.last d)) ^ 2 := by
    conv_lhs => rw [← projTanCLM_add_last_smul d q]
    exact norm_sq_projTanCLM_add_smul d q (q (Fin.last d))
  have hs2 : s ^ 2 ≤ (q (Fin.last d)) ^ 2 := sq_le_sq.2 hs
  have hle :
      ‖projTanCLM d q + s • EuclideanSpace.single (Fin.last d) (1 : ℝ)‖ ^ 2 ≤ ‖q‖ ^ 2 := by
    rw [norm_sq_projTanCLM_add_smul, hq]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hle

private lemma exists_fermi_orth_equiv {d : ℕ} {ν₀ : EuclideanSpace ℝ (Fin (d + 1))}
    (hν₀ : ‖ν₀‖ = 1) :
    ∃ Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      Q (EuclideanSpace.single (Fin.last d) 1) = ν₀ := by
  have hv : Orthonormal ℝ (({Fin.last d} : Set (Fin (d + 1))).domRestrict (fun _ ↦ ν₀)) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : (⟨i, hi⟩ : ({Fin.last d} : Set (Fin (d + 1)))) = ⟨j, hj⟩ :=
      Subtype.ext (by simp only [mem_singleton_iff] at hi hj; exact hi.trans hj.symm)
    simp [hij, hν₀]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun (Fin (d + 1)) ℝ).equiv b (Equiv.refl _), ?_⟩
  have he : EuclideanSpace.single (Fin.last d) (1 : ℝ) =
      EuclideanSpace.basisFun (Fin (d + 1)) ℝ (Fin.last d) := by
    ext i; simp [EuclideanSpace.basisFun_apply]
  rw [he, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hb (Fin.last d) (mem_singleton _)]

private lemma contDiff_gradient_two {d : ℕ} {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ 2 (gradient φ) := by
  have hf : ContDiff ℝ 2 (fderiv ℝ φ) :=
    (hφ.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ ∞)).fderiv_right (by norm_num)
  have hgrad : gradient φ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm ∘ fderiv ℝ φ := rfl
  rw [hgrad]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.comp hf

private lemma hasFDerivAt_fermiH {d : ℕ} {y₀ ν₀ : EuclideanSpace ℝ (Fin (d + 1))}
    {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hφ : ContDiff ℝ ∞ φ)
    (hν₀ : ν₀ = -(‖∇ φ y₀‖⁻¹) • ∇ φ y₀)
    (hQ : Q (EuclideanSpace.single (Fin.last d) 1) = ν₀) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin (d + 1)) ↦
        WithLp.toLp 2 (Fin.lastCases (motive := fun _ ↦ ℝ)
          (-φ (y₀ + Q q) / ‖∇ φ y₀‖) (fun j : Fin d ↦ q j.castSucc)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))) 0 := by
  let L : (Fin (d + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearMap
  have hcoord : ∀ i : Fin (d + 1),
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin (d + 1)) ↦
          Fin.lastCases (motive := fun _ ↦ ℝ)
            (-φ (y₀ + Q q) / ‖∇ φ y₀‖) (fun j : Fin d ↦ q j.castSucc) i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) 0 := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.lastCases_last]
      have hcomp : HasFDerivAt (fun q ↦ φ (y₀ + Q q))
          ((fderiv ℝ φ y₀).comp Q.toContinuousLinearMap) 0 := by
        have h1 : HasFDerivAt (fun q ↦ y₀ + Q q) Q.toContinuousLinearMap 0 := by
          exact Q.toContinuousLinearMap.hasFDerivAt.const_add y₀
        have h2 : HasFDerivAt φ (fderiv ℝ φ (y₀ + Q 0)) (y₀ + Q 0) :=
          ((hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero
            _).hasFDerivAt
        have hc := h2.comp (0 : EuclideanSpace ℝ (Fin (d + 1))) h1
        have h0 : y₀ + Q 0 = y₀ := by simp
        rw [h0] at hc
        exact hc
      have hdiv : HasFDerivAt (fun q ↦ -φ (y₀ + Q q) / ‖∇ φ y₀‖)
          ((‖∇ φ y₀‖⁻¹) • -((fderiv ℝ φ y₀).comp Q.toContinuousLinearMap)) 0 := by
        refine ((hcomp.neg).const_mul (‖∇ φ y₀‖⁻¹)).congr_of_eventuallyEq
          (.of_forall fun q ↦ ?_)
        simp [div_eq_inv_mul]
      refine hdiv.congr_fderiv ?_
      ext v
      change ‖∇ φ y₀‖⁻¹ * -(fderiv ℝ φ y₀ (Q v)) = v (Fin.last d)
      have hfd : fderiv ℝ φ y₀ (Q v) = ⟪∇ φ y₀, Q v⟫_ℝ := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [hfd]
      have hinner :
          ‖∇ φ y₀‖⁻¹ * -(⟪∇ φ y₀, Q v⟫_ℝ) = ⟪ν₀, Q v⟫_ℝ := by
        rw [hν₀, inner_smul_left]; simp
      rw [hinner, ← hQ, Q.inner_map_map, EuclideanSpace.inner_single_left]
      simp
    · simp only [Fin.lastCases_castSucc]
      exact (EuclideanSpace.proj j.castSucc :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).hasFDerivAt
  have hpi := hasFDerivAt_pi.2 hcoord
  refine (L.hasFDerivAt.comp 0 hpi).congr_fderiv ?_
  ext v i
  simp [L]

private lemma contDiff_fermiH {d : ℕ} {y₀ : EuclideanSpace ℝ (Fin (d + 1))}
    {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ 3
      (fun q : EuclideanSpace ℝ (Fin (d + 1)) ↦
        WithLp.toLp 2 (Fin.lastCases (motive := fun _ ↦ ℝ)
          (-φ (y₀ + Q q) / ‖∇ φ y₀‖) (fun j : Fin d ↦ q j.castSucc))) := by
  let L : (Fin (d + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearMap
  refine L.contDiff.comp (contDiff_pi.2 fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.lastCases_last]
    exact (((hφ.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ ∞)).comp
      (contDiff_const.add Q.toContinuousLinearMap.contDiff)).neg).div_const _
  · simp only [Fin.lastCases_castSucc]
    exact (EuclideanSpace.proj j.castSucc : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff

/-- **Existence of a boundary-flattening cross-sectional Fermi chart** at any boundary point
`y₀ ∈ frontier Ω` of a smooth bounded domain `Ω ⊆ ℝ^{d+1}`. -/
theorem CrossFermiChart.exists_of_mem_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {y₀ : EuclideanSpace ℝ (Fin (d + 1))} (hy₀ : y₀ ∈ frontier Ω) :
    Nonempty (CrossFermiChart Ω y₀) := by
  obtain ⟨hΩ_open, -, hloc⟩ := isSmoothBoundedDomain_iff.1 hΩ
  obtain ⟨V, φ, hV_open, hy₀V, hφ, hφ0, hgrad0, hVΩ⟩ := hloc y₀ hy₀
  have hg₀_pos : 0 < ‖∇ φ y₀‖ := norm_pos_iff.2 hgrad0
  let ν₀ : EuclideanSpace ℝ (Fin (d + 1)) := -(‖∇ φ y₀‖⁻¹) • ∇ φ y₀
  have hν₀_norm : ‖ν₀‖ = 1 := by
    simp [ν₀, norm_smul, hg₀_pos.ne']
  obtain ⟨Q, hQ_last⟩ := exists_fermi_orth_equiv hν₀_norm
  let H : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun q ↦ WithLp.toLp 2 (Fin.lastCases (motive := fun _ ↦ ℝ)
      (-φ (y₀ + Q q) / ‖∇ φ y₀‖) (fun j : Fin d ↦ q j.castSucc))
  have hH0 : H 0 = 0 := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [H, hφ0]
  have hH_cd : ContDiff ℝ 3 H := contDiff_fermiH hφ
  have hH_fd : HasFDerivAt H
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (d + 1))) : _ →L[ℝ] _) 0 :=
    hasFDerivAt_fermiH hφ rfl hQ_last
  let Hinv := (hH_cd.contDiffAt (x := 0)).localInverse hH_fd (by norm_num)
  have hHinv0 : Hinv 0 = 0 := by
    have h := (hH_cd.contDiffAt (x := 0)).localInverse_apply_image hH_fd (by norm_num)
    rwa [hH0] at h
  have hHinv_cd : ContDiffAt ℝ 3 Hinv 0 := by
    have h := (hH_cd.contDiffAt (x := 0)).to_localInverse hH_fd (by norm_num)
    rwa [hH0] at h
  have hHinv_fd : HasFDerivAt Hinv (ContinuousLinearMap.id ℝ _) 0 := by
    have h := ((hH_cd.contDiffAt (x := 0)).hasStrictFDerivAt hH_fd
      (by norm_num)).to_localInverse.hasFDerivAt
    rw [hH0] at h
    exact h
  have hH_rinv : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))), H (Hinv p) = p := by
    have h := ((hH_cd.contDiffAt (x := 0)).hasStrictFDerivAt hH_fd
      (by norm_num)).eventually_right_inverse
    rw [hH0] at h
    exact h
  let γ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun q ↦ y₀ + Q (Hinv (projTanCLM d q))
  let ν : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun q ↦ -(‖∇ φ (γ q)‖⁻¹) • ∇ φ (γ q)
  let Φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun q ↦ γ q + (q (Fin.last d)) • ν q
  have hpt0 : projTanCLM d 0 = 0 := map_zero (projTanCLM d)
  have hγ0 : γ 0 = y₀ := by simp [γ, hpt0, hHinv0]
  have hν0 : ν 0 = ν₀ := by simp [ν, ν₀, hγ0]
  have hΦ0 : Φ 0 = y₀ := by simp [Φ, hγ0]
  have hγ_cd : ContDiffAt ℝ 2 γ 0 := by
    refine contDiffAt_const.add (Q.toContinuousLinearMap.contDiff.contDiffAt.comp 0 ?_)
    have h1 : ContDiffAt ℝ 2 Hinv (projTanCLM d 0) := by
      rw [hpt0]; exact hHinv_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    exact h1.comp (0 : EuclideanSpace ℝ (Fin (d + 1))) (projTanCLM d).contDiff.contDiffAt
  have hgradφ_cd : ContDiff ℝ 2 (∇ φ) := contDiff_gradient_two hφ
  have hgradγ_cd : ContDiffAt ℝ 2 (fun q ↦ ∇ φ (γ q)) 0 :=
    hgradφ_cd.contDiffAt.comp 0 hγ_cd
  have hν_cd : ContDiffAt ℝ 2 ν 0 := by
    have hnorm_cd : ContDiffAt ℝ 2 (fun q ↦ ‖∇ φ (γ q)‖) 0 :=
      hgradγ_cd.norm ℝ (by simpa [hγ0] using hgrad0)
    have hinv_cd : ContDiffAt ℝ 2 (fun q ↦ -(‖∇ φ (γ q)‖⁻¹)) 0 :=
      (hnorm_cd.inv (by simpa [hγ0] using hg₀_pos.ne')).neg
    exact hinv_cd.smul hgradγ_cd
  have hΦ_cd : ContDiffAt ℝ 2 Φ 0 :=
    hγ_cd.add ((EuclideanSpace.proj (Fin.last d) :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff.contDiffAt.smul hν_cd)
  have hγ_fd0 : HasFDerivAt γ (Q.toContinuousLinearMap.comp (projTanCLM d)) 0 := by
    have h1 : HasFDerivAt (fun q ↦ Hinv (projTanCLM d q)) (projTanCLM d) 0 := by
      have hfd' : HasFDerivAt Hinv (ContinuousLinearMap.id ℝ _) (projTanCLM d 0) := by
        rwa [hpt0]
      have hc := hfd'.comp (0 : EuclideanSpace ℝ (Fin (d + 1))) (projTanCLM d).hasFDerivAt
      rw [ContinuousLinearMap.id_comp] at hc
      exact hc
    exact (Q.toContinuousLinearMap.hasFDerivAt.comp 0 h1).const_add y₀
  have hΦ_fd0 : HasFDerivAt Φ (Q.toContinuousLinearEquiv : _ →L[ℝ] _) 0 := by
    have hsm : HasFDerivAt (fun q ↦ (q (Fin.last d)) • ν q)
        ((EuclideanSpace.proj (Fin.last d) :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).smulRight ν₀) 0 := by
      have h := (EuclideanSpace.proj (Fin.last d) :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).hasFDerivAt.smul
        (hν_cd.differentiableAt (by norm_num)).hasFDerivAt
      refine (h.congr_of_eventuallyEq (.of_forall fun q ↦ rfl)).congr_fderiv ?_
      ext v
      simp [hν0]
    refine (hγ_fd0.add hsm).congr_fderiv ?_
    ext v : 1
    change (Q (projTanCLM d v) + (v (Fin.last d)) • ν₀) = Q v
    rw [← hQ_last, ← map_smul, ← map_add, projTanCLM_add_last_smul]
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (d + 1)))
      (EuclideanSpace ℝ (Fin (d + 1))) :=
    hΦ_cd.toOpenPartialHomeomorph Φ hΦ_fd0 (by norm_num)
  let Ψ := e.symm
  have he_coe : (e : _ → _) = Φ := rfl
  have hΨ_cd0 : ContDiffAt ℝ 2 Ψ y₀ := by
    have h := hΦ_cd.to_localInverse hΦ_fd0 (by norm_num)
    rw [hΦ0] at h
    exact h
  have hΨ_fd0 : HasFDerivAt Ψ Q.symm.toContinuousLinearMap y₀ := by
    have h := (hΦ_cd.hasStrictFDerivAt hΦ_fd0 (by norm_num)).to_localInverse.hasFDerivAt
    rw [hΦ0] at h
    exact h
  have hfdΨ_cont : ContinuousAt (fderiv ℝ Ψ) (Φ 0) := by
    rw [hΦ0]
    exact (hΨ_cd0.fderiv_right (m := 1) (by norm_num)).continuousAt
  -- Gather all finitely many local neighborhood properties near `0`.
  have hev_src : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))), q ∈ e.source :=
    e.open_source.mem_nhds (hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_fd0 (by norm_num))
  have hev_V : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))), Φ q ∈ V :=
    hΦ_cd.continuousAt.eventually (hV_open.mem_nhds (by simpa [hΦ0] using hy₀V))
  have hev_Φcd : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))), ContDiffAt ℝ 2 Φ q :=
    hΦ_cd.eventually (by norm_num)
  have hev_Ψcd :
      ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))), ContDiffAt ℝ 2 Ψ (Φ q) :=
    hΦ_cd.continuousAt.eventually (by simpa [hΦ0] using hΨ_cd0.eventually (by norm_num))
  have hev_γcd : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))), ContDiffAt ℝ 2 γ q :=
    hγ_cd.eventually (by norm_num)
  have hev_νcd : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))), ContDiffAt ℝ 2 ν q :=
    hν_cd.eventually (by norm_num)
  have hev_Hinv : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))),
      H (Hinv (projTanCLM d q)) = projTanCLM d q := by
    have hcont : ContinuousAt (projTanCLM d) (0 : EuclideanSpace ℝ (Fin (d + 1))) :=
      (projTanCLM d).continuous.continuousAt
    have hr' : ∀ᶠ p in 𝓝 (projTanCLM d 0), H (Hinv p) = p := by rwa [hpt0]
    exact hcont.eventually hr'
  have hev_gpos : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))), ∇ φ (γ q) ≠ 0 :=
    hgradγ_cd.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa [hγ0] using hgrad0))
  have hev_inneg :
      ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))), ⟪∇ φ (Φ q), ν q⟫_ℝ < 0 := by
    have hcont : ContinuousAt (fun q ↦ ⟪∇ φ (Φ q), ν q⟫_ℝ) 0 :=
      (hgradφ_cd.continuous.continuousAt.comp hΦ_cd.continuousAt).inner hν_cd.continuousAt
    refine hcont.eventually (Iio_mem_nhds ?_)
    dsimp only
    rw [hΦ0, hν0]
    simp only [ν₀, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcalc : ‖∇ φ y₀‖⁻¹ * ‖∇ φ y₀‖ ^ 2 = ‖∇ φ y₀‖ := by field_simp [hg₀_pos.ne']
    linarith
  have hQ_coe_eq :
      (Q.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) =
        Q.toContinuousLinearMap := by
    ext v : 1; rfl
  have hev_LΦ :
      ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))), ‖fderiv ℝ Φ q‖ ≤ 2 := by
    have hcont : ContinuousAt (fun q ↦ ‖fderiv ℝ Φ q‖) 0 :=
      (hΦ_cd.fderiv_right (m := 1) (by norm_num)).continuousAt.norm
    refine hcont.eventually (Iic_mem_nhds ?_)
    dsimp only
    rw [hΦ_fd0.fderiv, hQ_coe_eq]
    have hnormQ : ‖Q.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v ↦ by simp)
    linarith
  have hev_LΨ :
      ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))), ‖fderiv ℝ Ψ (Φ q)‖ ≤ 2 := by
    have hcont : ContinuousAt (fun q ↦ ‖fderiv ℝ Ψ (Φ q)‖) 0 :=
      (hfdΨ_cont.comp hΦ_cd.continuousAt).norm
    refine hcont.eventually (Iic_mem_nhds ?_)
    dsimp only
    rw [hΦ0, hΨ_fd0.fderiv]
    have hnormQ : ‖Q.symm.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v ↦ by simp)
    linarith
  have hev_detΦ : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))),
      1 / 2 ≤ |(fderiv ℝ Φ q).det| := by
    have hcont : ContinuousAt (fun q ↦ |(fderiv ℝ Φ q).det|) 0 :=
      (continuous_abs.comp ContinuousLinearMap.continuous_det).continuousAt.comp
        (hΦ_cd.fderiv_right (m := 1) (by norm_num)).continuousAt
    refine hcont.eventually (Ici_mem_nhds ?_)
    dsimp only
    rw [hΦ_fd0.fderiv, hQ_coe_eq]
    have h1 : |(Q.toContinuousLinearMap).det| = 1 := abs_det_linearIsometryEquiv Q
    linarith
  have hev_detΨ : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))),
      1 / 2 ≤ |(fderiv ℝ Ψ (Φ q)).det| := by
    have hcont : ContinuousAt (fun q ↦ |(fderiv ℝ Ψ (Φ q)).det|) 0 :=
      (continuous_abs.comp ContinuousLinearMap.continuous_det).continuousAt.comp
        (hfdΨ_cont.comp hΦ_cd.continuousAt)
    refine hcont.eventually (Ici_mem_nhds ?_)
    dsimp only
    rw [hΦ0, hΨ_fd0.fderiv]
    have h1 : |(Q.symm.toContinuousLinearMap).det| = 1 := abs_det_linearIsometryEquiv Q.symm
    linarith
  have hall := hev_src.and <| hev_V.and <| hev_Φcd.and <| hev_Ψcd.and <| hev_γcd.and <|
    hev_νcd.and <| hev_Hinv.and <| hev_gpos.and <| hev_inneg.and <| hev_LΦ.and <|
    hev_LΨ.and <| hev_detΦ.and hev_detΨ
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff_ball.1 hall
  let r : ℝ := r₂ / 2
  have hr_pos : 0 < r := half_pos hr₂_pos
  have h2r : 2 * r = r₂ := by dsimp [r]; ring
  let B := ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * r)
  let U := Φ '' B
  have hB_sub : B ⊆ e.source := fun q hq ↦ (hr₂ q (h2r ▸ hq)).1
  have hU_open : IsOpen U := e.isOpen_image_of_subset_source isOpen_ball hB_sub
  have hΨ_maps : MapsTo Ψ U B := by
    rintro _ ⟨q, hq, rfl⟩
    have := e.left_inv (hB_sub hq)
    simpa [Ψ, he_coe] using this.symm ▸ hq
  have hΨΦ : LeftInvOn Ψ Φ B := fun q hq ↦ e.left_inv (hB_sub hq)
  have hΦΨ : RightInvOn Ψ Φ U := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hΨΦ hq]
  have hΦ_cdB : ContDiffOn ℝ 2 Φ B := fun q hq ↦
    (hr₂ q (h2r ▸ hq)).2.2.1.contDiffWithinAt
  have hΨ_cdU : ContDiffOn ℝ 2 Ψ U := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hr₂ q (h2r ▸ hq)).2.2.2.1.contDiffWithinAt
  have hν_norm : ∀ q ∈ B, ‖ν q‖ = 1 := fun q hq ↦ by
    have hgn : ∇ φ (γ q) ≠ 0 := (hr₂ q (h2r ▸ hq)).2.2.2.2.2.2.2.1
    have hgp : 0 < ‖∇ φ (γ q)‖ := norm_pos_iff.2 hgn
    simp [ν, norm_smul, hgp.ne']
  have hφ_γ : ∀ q ∈ B, φ (γ q) = 0 := fun q hq ↦ by
    have hH := (hr₂ q (h2r ▸ hq)).2.2.2.2.2.2.1
    have hlast := congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z (Fin.last d)) hH
    simp only [H, projTanCLM_apply_last, Fin.lastCases_last] at hlast
    have h1 : -φ (γ q) / ‖∇ φ y₀‖ = 0 := hlast
    rw [div_eq_zero_iff] at h1
    rcases h1 with h2 | h2
    · linarith
    · exact absurd h2 hg₀_pos.ne'
  -- Gauss's lemma: `DΦ q e_{last} = ν q` and `(DΦ q)† (ν q) = e_{last}` everywhere on `B`.
  have hγ_const_last : ∀ q (s : ℝ),
      γ (q + s • EuclideanSpace.single (Fin.last d) 1) = γ q := fun q s ↦ by
    simp only [γ, projTanCLM_add_smul_single_last]
  have hν_const_last : ∀ q (s : ℝ),
      ν (q + s • EuclideanSpace.single (Fin.last d) 1) = ν q := fun q s ↦ by
    simp only [ν, hγ_const_last]
  have hΦ_fderiv_last : ∀ q ∈ B,
      fderiv ℝ Φ q (EuclideanSpace.single (Fin.last d) 1) = ν q := fun q hq ↦ by
    have hline : (fun s : ℝ ↦ Φ (q + s • EuclideanSpace.single (Fin.last d) 1)) =
        fun s ↦ Φ q + s • ν q := funext fun s ↦ by
      simp only [Φ, hγ_const_last, hν_const_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.ofLp_single, Pi.single_eq_same, mul_one, add_smul]
      abel_nf
    have hd1 : HasDerivAt (fun s : ℝ ↦ Φ (q + s • EuclideanSpace.single (Fin.last d) 1))
        (fderiv ℝ Φ q (EuclideanSpace.single (Fin.last d) 1)) 0 := by
      have hfd := ((hr₂ q (h2r ▸ hq)).2.2.1.differentiableAt (by norm_num)).hasFDerivAt
      have harg : HasDerivAt (fun s : ℝ ↦ q + s • EuclideanSpace.single (Fin.last d) 1)
          (EuclideanSpace.single (Fin.last d) 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (Fin.last d) (1 : ℝ))).const_add q
      have hq0 : q + (0 : ℝ) • EuclideanSpace.single (Fin.last d) (1 : ℝ) = q := by simp
      have hfd' : HasFDerivAt Φ (fderiv ℝ Φ q)
          (q + (0 : ℝ) • EuclideanSpace.single (Fin.last d) (1 : ℝ)) := by rwa [hq0]
      exact hfd'.comp_hasDerivAt 0 harg
    have hd2 : HasDerivAt (fun s : ℝ ↦ Φ q + s • ν q) (ν q) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ν q)).const_add (Φ q)
    rw [hline] at hd1
    exact hd1.unique hd2
  have hΦ_adjoint_ν : ∀ q ∈ B,
      (fderiv ℝ Φ q).adjoint (ν q) = EuclideanSpace.single (Fin.last d) 1 := fun q hq ↦ by
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_right]
    have hγd : DifferentiableAt ℝ γ q :=
      (hr₂ q (h2r ▸ hq)).2.2.2.2.1.differentiableAt (by norm_num)
    have hνd : DifferentiableAt ℝ ν q :=
      (hr₂ q (h2r ▸ hq)).2.2.2.2.2.1.differentiableAt (by norm_num)
    have hΦ_fd : HasFDerivAt Φ
        (fderiv ℝ γ q +
          ((q (Fin.last d)) • fderiv ℝ ν q +
            (EuclideanSpace.proj (Fin.last d) :
              EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).smulRight (ν q))) q := by
      have hsm := (EuclideanSpace.proj (Fin.last d) :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).hasFDerivAt.smul hνd.hasFDerivAt
      exact hγd.hasFDerivAt.add (hsm.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl))
    have hDγ_orth : ⟪fderiv ℝ γ q v, ν q⟫_ℝ = 0 := by
      have hzero : HasFDerivAt (fun p ↦ φ (γ p))
          (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) q := by
        have hloc0 : (fun p ↦ φ (γ p)) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hq] with p hp
          exact hφ_γ p hp
        exact (hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hloc0
      have hchain : HasFDerivAt (fun p ↦ φ (γ p))
          ((fderiv ℝ φ (γ q)).comp (fderiv ℝ γ q)) q :=
        (((hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero
          (γ q)).hasFDerivAt).comp q hγd.hasFDerivAt
      have heq := congrArg (fun L ↦ L v) (hchain.unique hzero)
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at heq
      have hfd :
          fderiv ℝ φ (γ q) (fderiv ℝ γ q v) = ⟪∇ φ (γ q), fderiv ℝ γ q v⟫_ℝ := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [hfd, real_inner_comm] at heq
      simp only [ν, inner_smul_right, heq, mul_zero]
    have hDν_orth : ⟪fderiv ℝ ν q v, ν q⟫_ℝ = 0 := by
      have hconst : HasFDerivAt (fun p ↦ ⟪ν p, ν p⟫_ℝ)
          (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) q := by
        have hloc1 : (fun p ↦ ⟪ν p, ν p⟫_ℝ) =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hq] with p hp
          rw [real_inner_self_eq_norm_sq, hν_norm p hp, one_pow]
        exact (hasFDerivAt_const (1 : ℝ) q).congr_of_eventuallyEq hloc1
      have hprod := hνd.hasFDerivAt.inner ℝ hνd.hasFDerivAt
      have heq := congrArg (fun L ↦ L v) (hprod.unique hconst)
      simp only [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply] at heq
      have hsym :
          ⟪ν q, fderiv ℝ ν q v⟫_ℝ = ⟪fderiv ℝ ν q v, ν q⟫_ℝ := real_inner_comm _ _
      linarith
    rw [hΦ_fd.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      inner_add_left, inner_smul_left, hDγ_orth, hDν_orth, real_inner_self_eq_norm_sq,
      hν_norm q hq, conj_trivial]
    change (0 + (q (Fin.last d) * 0 + (v (Fin.last d)) * 1 ^ 2)) = 1 * v (Fin.last d)
    ring
  -- Flattening: `Φ q ∈ Ω ↔ 0 < q (Fin.last d)`.
  have hmem_Ω : ∀ q ∈ B, Φ q ∈ Ω ↔ 0 < q (Fin.last d) := fun q hq ↦ by
    have hV : Φ q ∈ V := (hr₂ q (h2r ▸ hq)).2.1
    have hiffV : Φ q ∈ Ω ↔ φ (Φ q) < 0 := by
      have h1 : Φ q ∈ V ∩ Ω ↔ Φ q ∈ V ∩ {x | φ x < 0} := by rw [hVΩ]
      simpa [hV] using h1
    rw [hiffV]
    let g : ℝ → ℝ := fun s ↦ φ (γ q + s • ν q)
    have hptan : ∀ s : ℝ,
        projTanCLM d (projTanCLM d q + s • EuclideanSpace.single (Fin.last d) 1) =
          projTanCLM d q := fun s ↦ by
      rw [projTanCLM_add_smul_single_last, projTanCLM_idemp]
    have hgs_eq : ∀ s : ℝ, Φ (projTanCLM d q + s • EuclideanSpace.single (Fin.last d) 1) =
        γ q + s • ν q := fun s ↦ by
      have hlast :
          ((projTanCLM d q + s • EuclideanSpace.single (Fin.last d) (1 : ℝ)) :
            EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) = s := by
        simp [projTanCLM_apply_last]
      change γ (projTanCLM d q + s • EuclideanSpace.single (Fin.last d) 1) +
        ((projTanCLM d q + s • EuclideanSpace.single (Fin.last d) (1 : ℝ)) :
          EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) •
          ν (projTanCLM d q + s • EuclideanSpace.single (Fin.last d) 1) = γ q + s • ν q
      rw [hlast]
      simp only [γ, ν, hptan s]
    have hg0 : g 0 = 0 := by simpa [g] using hφ_γ q hq
    have hgq : g (q (Fin.last d)) = φ (Φ q) := rfl
    have hg_deriv : ∀ s : ℝ,
        HasDerivAt g ⟪∇ φ (γ q + s • ν q), ν q⟫_ℝ s := fun s ↦ by
      have hfd :=
        ((hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero
          (γ q + s • ν q)).hasFDerivAt
      have harg : HasDerivAt (fun t : ℝ ↦ γ q + t • ν q) (ν q) s := by
        simpa using ((hasDerivAt_id s).smul_const (ν q)).const_add (γ q)
      have hc := hfd.comp_hasDerivAt s harg
      rwa [gradient, InnerProductSpace.toDual_symm_apply]
    have hg_neg : ∀ s : ℝ, |s| ≤ |q (Fin.last d)| →
        ⟪∇ φ (γ q + s • ν q), ν q⟫_ℝ < 0 := by
      intro s hs
      have hmemB : projTanCLM d q + s • EuclideanSpace.single (Fin.last d) 1 ∈ B := by
        rw [mem_ball, dist_zero_right] at hq ⊢
        exact (norm_projTanCLM_add_smul_le d q hs).trans_lt hq
      have hneg := (hr₂ _ (by simpa [B, h2r] using hmemB)).2.2.2.2.2.2.2.2.1
      have hνeq : ν (projTanCLM d q + s • EuclideanSpace.single (Fin.last d) 1) = ν q := by
        simp only [ν, γ, hptan s]
      rwa [hgs_eq s, hνeq] at hneg
    rcases lt_trichotomy (0 : ℝ) (q (Fin.last d)) with hpos | hzero | hneg
    · refine ⟨fun _ ↦ hpos, fun _ ↦ ?_⟩
      obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope g _ hpos
        (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hg_deriv s)
      have hle : |c| ≤ |q (Fin.last d)| := by
        rw [abs_of_pos hc.1, abs_of_pos hpos]; exact hc.2.le
      have hslope : (g (q (Fin.last d)) - g 0) / (q (Fin.last d) - 0) < 0 :=
        hmvt ▸ hg_neg c hle
      rw [hgq, hg0, sub_zero, sub_zero, div_lt_iff₀ hpos, zero_mul] at hslope
      exact hslope
    · refine ⟨fun hlt ↦ ?_, fun hlt ↦ absurd hzero hlt.ne⟩
      rw [← hgq, ← hzero, hg0] at hlt
      exact absurd hlt (lt_irrefl 0)
    · refine ⟨fun hlt ↦ ?_, fun hpos ↦ absurd hpos (not_lt.2 hneg.le)⟩
      obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope g _ hneg
        (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hg_deriv s)
      have hle : |c| ≤ |q (Fin.last d)| := by
        rw [abs_of_neg hc.2, abs_of_neg hneg]; linarith [hc.1]
      have hslope : (g 0 - g (q (Fin.last d))) / (0 - q (Fin.last d)) < 0 :=
        hmvt ▸ hg_neg c hle
      rw [hgq, hg0, zero_sub, zero_sub, div_lt_iff₀ (neg_pos.2 hneg), zero_mul] at hslope
      linarith
  -- Closure and frontier characterizations follow directly from `hmem_Ω` and openness of `Ω`.
  have hmem_closure : ∀ q ∈ B, Φ q ∈ closure Ω ↔ 0 ≤ q (Fin.last d) := fun q hq ↦ by
    constructor
    · intro hcl
      by_contra hlt
      push Not at hlt
      let W : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
        Φ '' (B ∩ {p | p (Fin.last d) < 0})
      have hW_open : IsOpen W :=
        e.isOpen_image_of_subset_source
          (isOpen_ball.inter (isOpen_lt
            (EuclideanSpace.proj (Fin.last d) :
              EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).continuous
            continuous_const))
          (inter_subset_left.trans hB_sub)
      have hqW : Φ q ∈ W := ⟨q, ⟨hq, hlt⟩, rfl⟩
      obtain ⟨x, hxW, hxΩ⟩ := mem_closure_iff.1 hcl W hW_open hqW
      rcases hxW with ⟨p, ⟨hpB, hpneg⟩, rfl⟩
      exact absurd ((hmem_Ω p hpB).1 hxΩ) (not_lt.2 (show p (Fin.last d) < 0 from hpneg).le)
    · intro hnn
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hcont : ContinuousAt Φ q := hΦ_cdB.continuousOn.continuousAt (isOpen_ball.mem_nhds hq)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hcont ε hε
      have hgap : 0 < 2 * r - ‖q‖ :=
        sub_pos.2 (by simpa [B, mem_ball, dist_zero_right] using hq)
      let t : ℝ := min (δ / 2) ((2 * r - ‖q‖) / 2)
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (half_pos hgap)
      let p : EuclideanSpace ℝ (Fin (d + 1)) := q + t • EuclideanSpace.single (Fin.last d) 1
      have hpB : p ∈ B := by
        rw [mem_ball, dist_zero_right]
        calc ‖p‖ ≤ ‖q‖ + ‖t • EuclideanSpace.single (Fin.last d) (1 : ℝ)‖ :=
              norm_add_le _ _
          _ = ‖q‖ + t := by simp [norm_smul, abs_of_pos ht_pos]
          _ < 2 * r := by linarith [min_le_right (δ / 2) ((2 * r - ‖q‖) / 2)]
      have hpΩ : Φ p ∈ Ω := (hmem_Ω p hpB).2 (by simp [p]; linarith)
      refine ⟨Φ p, hpΩ, ?_⟩
      rw [dist_comm]
      refine hδ ?_
      rw [dist_eq_norm]
      have hnorm : ‖p - q‖ = t := by
        have hsub : p - q = t • EuclideanSpace.single (Fin.last d) (1 : ℝ) := by
          dsimp [p]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        simp
      rw [hnorm]
      exact lt_of_le_of_lt (min_le_left (δ / 2) ((2 * r - ‖q‖) / 2)) (half_lt_self hδ_pos)
  have hmem_frontier : ∀ q ∈ B, Φ q ∈ frontier Ω ↔ q (Fin.last d) = 0 := fun q hq ↦ by
    rw [frontier, hΩ_open.interior_eq, Set.mem_sdiff, hmem_closure q hq, hmem_Ω q hq]
    constructor
    · rintro ⟨h1, h2⟩; linarith
    · intro h; rw [h]; exact ⟨le_rfl, lt_irrefl 0⟩
  -- Inward unit normal witness on `B ∩ {q (Fin.last d) = 0}`.
  have hnormal : ∀ q ∈ B, q (Fin.last d) = 0 → HasInwardUnitNormalAt Ω (ν q) (Φ q) := by
    intro q hq hq0
    refine hasInwardUnitNormalAt_iff.2 ⟨(hmem_frontier q hq).2 hq0, hν_norm q hq, ?_, ?_⟩
    · refine ⟨2 * r - ‖q‖, sub_pos.2 (by simpa [B, mem_ball, dist_zero_right] using hq),
        fun t ht ↦ ?_⟩
      let p := q + t • EuclideanSpace.single (Fin.last d) 1
      have hpB : p ∈ B := by
        rw [mem_ball, dist_zero_right]
        calc ‖p‖ ≤ ‖q‖ + ‖t • EuclideanSpace.single (Fin.last d) (1 : ℝ)‖ :=
              norm_add_le _ _
          _ = ‖q‖ + t := by simp [norm_smul, abs_of_pos ht.1]
          _ < 2 * r := by linarith [ht.2]
      have hΦp : Φ p = Φ q + t • ν q := by
        simp only [Φ, p, hγ_const_last, hν_const_last, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.ofLp_single, Pi.single_eq_same, mul_one, hq0, zero_add, zero_smul,
          add_zero]
      rw [← hΦp]
      exact (hmem_Ω p hpB).2 (by simp [p, hq0, ht.1])
    · intro τ hτ
      let w : EuclideanSpace ℝ (Fin (d + 1)) := fderiv ℝ Ψ (Φ q) τ
      have hcomp_id :
          (fderiv ℝ Φ q).comp (fderiv ℝ Ψ (Φ q)) = ContinuousLinearMap.id ℝ _ :=
        TauCeti.fderiv_comp_fderiv_eq_id_of_invOn
          (U := ⟨B, isOpen_ball⟩) (V := ⟨U, hU_open⟩) (Φ := Φ) (Ψ := Ψ)
          (hΦ_cdB.differentiableOn (by norm_num)) (fun p hp ↦ ⟨p, hp, rfl⟩)
          (hΨ_cdU.differentiableOn (by norm_num)) hΦΨ hΨΦ hq
      have hDΦw : fderiv ℝ Φ q w = τ := by
        simpa [w] using congrArg (fun L ↦ L τ) hcomp_id
      have hw_last : w (Fin.last d) = 0 := by
        calc w (Fin.last d) = ⟪w, EuclideanSpace.single (Fin.last d) 1⟫_ℝ := by
              rw [EuclideanSpace.inner_single_right]; simp
          _ = ⟪w, (fderiv ℝ Φ q).adjoint (ν q)⟫_ℝ := by rw [hΦ_adjoint_ν q hq]
          _ = ⟪fderiv ℝ Φ q w, ν q⟫_ℝ := ContinuousLinearMap.adjoint_inner_right _ _ _
          _ = ⟪τ, ν q⟫_ℝ := by rw [hDΦw]
          _ = 0 := hτ
      refine ⟨fun s ↦ Φ (q + s • w), by simp, ?_, ?_⟩
      · have hfd := ((hr₂ q (h2r ▸ hq)).2.2.1.differentiableAt (by norm_num)).hasFDerivAt
        have harg : HasDerivAt (fun s : ℝ ↦ q + s • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
        have hq0w : q + (0 : ℝ) • w = q := by simp
        have hfd' : HasFDerivAt Φ (fderiv ℝ Φ q) (q + (0 : ℝ) • w) := by rwa [hq0w]
        have hc := hfd'.comp_hasDerivAt 0 harg
        rw [hDΦw] at hc
        exact hc
      · have hcont : ContinuousAt (fun s : ℝ ↦ q + s • w) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        have hqB : q + (0 : ℝ) • w ∈ B := by simpa using hq
        filter_upwards [hcont.eventually (isOpen_ball.mem_nhds hqB)] with s hs
        refine (hmem_frontier (q + s • w) hs).2 ?_
        simp [hq0, hw_last]
  exact ⟨{
    r := r
    hr := hr_pos
    Φ := Φ
    Ψ := Ψ
    U := U
    ν := ν
    hU_open := hU_open
    hΦ0 := hΦ0
    hU_eq := rfl
    hΨ_maps := hΨ_maps
    hΨΦ := hΨΦ
    hΦΨ := hΦΨ
    hΦ_cd := hΦ_cdB
    hΨ_cd := hΨ_cdU
    hν_norm := hν_norm
    hΦ_fderiv_last := hΦ_fderiv_last
    hΦ_adjoint_ν := hΦ_adjoint_ν
    hmem_Ω := hmem_Ω
    hmem_closure := hmem_closure
    hmem_frontier := hmem_frontier
    hnormal := hnormal
    hLΦ := fun q hq ↦ (hr₂ q (h2r ▸ hq)).2.2.2.2.2.2.2.2.2.1
    hLΨ := by rintro _ ⟨q, hq, rfl⟩; exact (hr₂ q (h2r ▸ hq)).2.2.2.2.2.2.2.2.2.2.1
    hdet := fun q hq ↦ (hr₂ q (h2r ▸ hq)).2.2.2.2.2.2.2.2.2.2.2.1
    hΨdet := by
      rintro _ ⟨q, hq, rfl⟩
      exact (hr₂ q (h2r ▸ hq)).2.2.2.2.2.2.2.2.2.2.2.2 }⟩

end CrossFermi

end TauCeti.PDE
