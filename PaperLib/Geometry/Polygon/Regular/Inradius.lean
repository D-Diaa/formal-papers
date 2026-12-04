module

public import PaperLib.Geometry.Polygon.Regular.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Inradius-Parameterized Regular Polygons and Miller--Dorff--Hall Derivative Identities

Regular planar `n`-gons parameterized by inradius (apothem) `r`, shape constant
`Polygon.regularShapeConst n = n * tan (π / n)`, apothem distance and tangent edge-support bounds,
metric/perimeter/signed-area/hull-volume formulas, Miller's (1978) derivative theorem (`dA/dr = P`)
and difference-quotient limits, Dorff--Hall's (2003) homogeneous scaling ratio and planar disk
derivative, Archimedes' circumscribed exhaustion limits, and concrete `n = 3, 4, 6` evaluations
including the axis-aligned square `[-r, r]²`.

## Main declarations

* `Polygon.regularShapeConst`, `Polygon.regularShapeConst_three`, `Polygon.regularShapeConst_four`,
  `Polygon.regularShapeConst_six`, `Polygon.pi_lt_regularShapeConst`,
  `Polygon.regularShapeConst_pos`, `Polygon.strictAntiOn_regularShapeConst`,
  `Polygon.tendsto_regularShapeConst`.
* `Polygon.regularOfInradiusBasis`, `Polygon.regularOfInradius`,
  `Polygon.dist_center_midpoint_regularOfInradiusBasis`,
  `Polygon.le_dist_center_of_mem_affineSegment_regularOfInradiusBasis`,
  `Polygon.le_dist_center_of_mem_segment_regularOfInradiusBasis`,
  `Polygon.edgeLength_regularOfInradiusBasis`, `Polygon.perimeter_regularOfInradiusBasis`,
  `Polygon.signedArea_regularOfInradiusBasis`, `Polygon.measureReal_hull_regularOfInradius`,
  `Polygon.euclideanHausdorffMeasure_real_hull_regularOfInradiusBasis`,
  `Polygon.signedArea_regularOfInradius_eq_half_mul_inradius_mul_perimeter`,
  `Polygon.signedArea_div_perimeter_regularOfInradius` (plus `Basis` and `regularOfInradius` forms).
* `Polygon.hasDerivAt_signedArea_regularOfInradiusBasis`,
  `Polygon.hasDerivAt_signedArea_regularOfInradius`,
  `Polygon.hasDerivAt_measureReal_hull_regularOfInradius`,
  `Polygon.tendsto_signedArea_sub_div_regularOfInradius`,
  `Polygon.tendsto_measureReal_hull_sub_div_regularOfInradius`.
* `Polygon.hasDerivAt_mul_pow`, `Polygon.deriv_mul_pow`, `Polygon.mul_pow_div_deriv_mul_pow`,
  `Polygon.mul_pow_div_deriv`, `Polygon.measureReal_closedBall_fin_two`,
  `Polygon.hasDerivAt_measureReal_closedBall_fin_two`,
  `Polygon.deriv_measureReal_closedBall_fin_two`,
  `Polygon.tendsto_measureReal_closedBall_sub_div_fin_two`.
* `Polygon.tendsto_perimeter_regularOfInradiusBasis`,
  `Polygon.tendsto_signedArea_regularOfInradiusBasis`,
  `Polygon.tendsto_perimeter_regularOfInradius`, `Polygon.tendsto_signedArea_regularOfInradius`,
  `Polygon.tendsto_measureReal_hull_regularOfInradius`,
  `Polygon.strictAntiOn_perimeter_regularOfInradius`,
  `Polygon.strictAntiOn_signedArea_regularOfInradius`.
* `Polygon.regularOfInradius_three_witness`, `Polygon.regularOfInradius_four_axisAligned`,
  `Polygon.hull_regularOfInradius_four_axisAligned`, `Polygon.regularOfInradius_six_witness`.
-/

public section

open Filter MeasureTheory Module Topology EuclideanGeometry
open scoped Real RealInnerProductSpace

namespace Polygon

private lemma pi_div_mem_Ioo {n : ℕ} (hn : 3 ≤ n) :
    Real.pi / n ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨div_pos Real.pi_pos hn_pos,
    (div_lt_div_iff₀ hn_pos two_pos).mpr (by nlinarith [Real.pi_pos])⟩

private lemma cos_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (Real.pi / n) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(pi_div_mem_Ioo hn).1, Real.pi_pos], (pi_div_mem_Ioo hn).2⟩

private lemma finRotate_val_or_last {n : ℕ} (k : Fin n) :
    ((finRotate n k : ℕ) = (k : ℕ) + 1) ∨ ((finRotate n k : ℕ) = 0 ∧ (k : ℕ) + 1 = n) := by
  rw [Fin.coe_finRotate_eq_ite]; split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

/-! ### Section 1: Regular Polygon Shape Constant -/

/-- Shape constant `n * tan (π / n)` of an inradius-parameterized regular `n`-gon. -/
noncomputable def regularShapeConst (n : ℕ) : ℝ := (n : ℝ) * Real.tan (Real.pi / n)

/-- Definitional expansion of `Polygon.regularShapeConst`. -/
theorem regularShapeConst_def (n : ℕ) : regularShapeConst n = (n : ℝ) * Real.tan (Real.pi / n) := by
  rfl

/-- At `n = 0`, `regularShapeConst 0 = 0`. -/
@[simp] theorem regularShapeConst_zero : regularShapeConst 0 = 0 := by
  rw [regularShapeConst_def]; simp

/-- Exact shape constant for an equilateral triangle: `3 * tan (π / 3) = 3 * √3`. -/
@[simp] theorem regularShapeConst_three : regularShapeConst 3 = 3 * Real.sqrt 3 := by
  rw [regularShapeConst_def]; norm_num [Real.tan_pi_div_three]

/-- Exact shape constant for a square: `4 * tan (π / 4) = 4`. -/
@[simp] theorem regularShapeConst_four : regularShapeConst 4 = 4 := by
  rw [regularShapeConst_def]; norm_num [Real.tan_pi_div_four]

/-- Exact shape constant for a regular hexagon: `6 * tan (π / 6) = 2 * √3`. -/
@[simp] theorem regularShapeConst_six : regularShapeConst 6 = 2 * Real.sqrt 3 := by
  rw [regularShapeConst_def, Nat.cast_ofNat, Real.tan_pi_div_six]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  rw [Real.sq_sqrt (by norm_num)]; ring

/-- Strictly sharper lower bound `π < regularShapeConst n` for `3 ≤ n`. -/
theorem pi_lt_regularShapeConst {n : ℕ} (hn : 3 ≤ n) : Real.pi < regularShapeConst n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [regularShapeConst_def]
  simpa [mul_div_cancel₀ _ hn_pos.ne'] using mul_lt_mul_of_pos_left
    (Real.lt_tan (pi_div_mem_Ioo hn).1 (pi_div_mem_Ioo hn).2) hn_pos

/-- Positivity of `Polygon.regularShapeConst n` for `3 ≤ n`. -/
theorem regularShapeConst_pos {n : ℕ} (hn : 3 ≤ n) : 0 < regularShapeConst n :=
  Real.pi_pos.trans (pi_lt_regularShapeConst hn)

private lemma strictMonoOn_tan_div_self :
    StrictMonoOn (fun x : ℝ ↦ Real.tan x / x) (Set.Ioo 0 (Real.pi / 2)) := by
  have hcos : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt (fun t : ℝ ↦ Real.tan t / t)
      ((1 / Real.cos x ^ 2 * x - Real.tan x * 1) / x ^ 2) x := fun x hx ↦
    (Real.hasDerivAt_tan (hcos x hx).ne').div (hasDerivAt_id x) hx.1.ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2))
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hderiv x hx).deriv]
  have hsin : Real.sin (2 * x) < 2 * x := Real.sin_lt (by linarith [hx.1])
  have hc := hcos x hx
  rw [show 1 / Real.cos x ^ 2 * x - Real.tan x * 1 =
      (2 * x - Real.sin (2 * x)) / (2 * Real.cos x ^ 2) by
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]; field_simp [hc.ne']]
  exact div_pos (div_pos (by linarith) (by positivity)) (pow_pos hx.1 2)

/-- `Polygon.regularShapeConst` is strictly decreasing on `{n : ℕ | 3 ≤ n}`. -/
theorem strictAntiOn_regularShapeConst : StrictAntiOn regularShapeConst {n : ℕ | 3 ≤ n} := by
  intro m hm n hn hmn; dsimp at hm hn ⊢
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmono := strictMonoOn_tan_div_self (pi_div_mem_Ioo hn) (pi_div_mem_Ioo hm)
    (div_lt_div_of_pos_left Real.pi_pos hm_pos (by exact_mod_cast hmn))
  rw [regularShapeConst_def, regularShapeConst_def,
    show (n : ℝ) * Real.tan (Real.pi / n) = Real.pi * (Real.tan (Real.pi / n) / (Real.pi / n)) by
      field_simp [Real.pi_ne_zero, hn_pos.ne'],
    show (m : ℝ) * Real.tan (Real.pi / m) = Real.pi * (Real.tan (Real.pi / m) / (Real.pi / m)) by
      field_simp [Real.pi_ne_zero, hm_pos.ne']]
  exact mul_lt_mul_of_pos_left hmono Real.pi_pos

/-- Limit of `Polygon.regularShapeConst n` as `n → ∞` is `π`. -/
theorem tendsto_regularShapeConst : Tendsto regularShapeConst atTop (𝓝 Real.pi) := by
  have hdiv : Tendsto (fun n : ℕ ↦ Real.pi / (n : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact Set.mem_compl_singleton_iff.mpr
        (div_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))⟩
  refine ((Real.tendsto_tan_div_nhdsNE_zero.comp hdiv).const_mul Real.pi).congr' ?_ |> fun h ↦ by
    rwa [mul_one] at h
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp [regularShapeConst]; field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr hn.ne']

/-! ### Section 2: Inradius-Parameterized Regular Polygons -/

section InradiusDefs
variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddTorsor E P]

/-- Regular `n`-gon over `b : OrthonormalBasis (Fin 2) ℝ E` parameterized by inradius `r`. -/
noncomputable def regularOfInradiusBasis (b : OrthonormalBasis (Fin 2) ℝ E) (n : ℕ) (c : P)
    (r θ₀ : ℝ) : Polygon P n := regularOfBasis b n c (r / Real.cos (Real.pi / n)) θ₀

/-- Definitional expansion of `Polygon.regularOfInradiusBasis`. -/
theorem regularOfInradiusBasis_def (b : OrthonormalBasis (Fin 2) ℝ E) (n : ℕ) (c : P) (r θ₀ : ℝ) :
    regularOfInradiusBasis b n c r θ₀ = regularOfBasis b n c (r / Real.cos (Real.pi / n)) θ₀ := by
  rfl

/-- Evaluation of `Polygon.regularOfInradiusBasis` at vertex `k : Fin n`. -/
@[simp, grind =] theorem regularOfInradiusBasis_apply (b : OrthonormalBasis (Fin 2) ℝ E) (n : ℕ)
    (c : P) (r θ₀ : ℝ) (k : Fin n) : regularOfInradiusBasis b n c r θ₀ k =
      ((r / Real.cos (Real.pi / n) * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n)) • b 0 +
        (r / Real.cos (Real.pi / n) * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n)) • b 1) +ᵥ c := by
  rw [regularOfInradiusBasis_def, regularOfBasis_apply]

private lemma regularOfInradiusBasis_next_vec (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (c : P)
    (r θ₀ : ℝ) (k : Fin n) : regularOfInradiusBasis b n c r θ₀ (finRotate n k) -ᵥ c =
      (r / Real.cos (Real.pi / n) * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n + 2 * Real.pi / n))
        • b 0 + (r / Real.cos (Real.pi / n) *
          Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n + 2 * Real.pi / n)) • b 1 := by
  rw [regularOfInradiusBasis_apply, vadd_vsub]
  rcases finRotate_val_or_last k with h | ⟨h0, hkn⟩
  · rw [h, Nat.cast_add, Nat.cast_one, show θ₀ + 2 * Real.pi * ((k : ℝ) + 1) / n =
      θ₀ + 2 * Real.pi * (k : ℝ) / n + 2 * Real.pi / n by ring]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkn' : (n : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hkn.symm
    rw [h0, Nat.cast_zero, mul_zero, zero_div, add_zero,
      show θ₀ + 2 * Real.pi * (k : ℝ) / n + 2 * Real.pi / n = θ₀ + 2 * Real.pi by
        rw [hkn']; field_simp [hn0]; ring, Real.cos_add_two_pi, Real.sin_add_two_pi]
end InradiusDefs

/-- Canonical inradius-parameterized regular planar `n`-gon on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def regularOfInradius (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) n := regular n c (r / Real.cos (Real.pi / n)) θ₀

/-- Definitional expansion of `Polygon.regularOfInradius`. -/
theorem regularOfInradius_def (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    regularOfInradius n c r θ₀ = regular n c (r / Real.cos (Real.pi / n)) θ₀ := by rfl

/-- Connection between `Polygon.regularOfInradius` and `Polygon.regularOfInradiusBasis`. -/
theorem regularOfInradius_eq_regularOfInradiusBasis (n : ℕ) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) : regularOfInradius n c r θ₀ =
      regularOfInradiusBasis (EuclideanSpace.basisFun (Fin 2) ℝ) n c r θ₀ := by
  rw [regularOfInradius_def, regular_def, regularOfInradiusBasis_def]

/-- Coordinate evaluation of vertex `k` of `Polygon.regularOfInradius`. -/
@[simp, grind =] theorem regularOfInradius_apply (n : ℕ) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) (k : Fin n) (i : Fin 2) : regularOfInradius n c r θ₀ k i =
      c i + if i = 0 then r / Real.cos (Real.pi / n) * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n)
        else r / Real.cos (Real.pi / n) * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n) := by
  rw [regularOfInradius_def, regular_apply]

section RegularityAndSimplicity
variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fact (finrank ℝ E = 2)] [AddTorsor E P]

/-- Every `regularOfInradiusBasis` (`3 ≤ n`, `0 ≤ r`, oriented `b`) is `IsPosRegular o`. -/
theorem isPosRegular_regularOfInradiusBasis {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n) (c : P)
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) : (regularOfInradiusBasis b n c r θ₀).IsPosRegular o :=
  (regularOfInradiusBasis_def b n c r θ₀).symm ▸
    isPosRegular_regularOfBasis hb n c (div_nonneg hr (cos_pi_div_pos hn).le) θ₀

/-- Every `regularOfInradiusBasis` (`3 ≤ n`, `0 ≤ r`, oriented `b`) is `IsRegular o`. -/
theorem isRegular_regularOfInradiusBasis {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n) (c : P)
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) : (regularOfInradiusBasis b n c r θ₀).IsRegular o :=
  (isPosRegular_regularOfInradiusBasis hb hn c hr θ₀).isRegular

/-- Every nondegenerate `regularOfInradiusBasis` (`3 ≤ n`, `0 < r`) is strictly convex. -/
theorem isStrictlyPosConvex_regularOfInradiusBasis {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n) (c : P)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) : (regularOfInradiusBasis b n c r θ₀).IsStrictlyPosConvex o :=
  (regularOfInradiusBasis_def b n c r θ₀).symm ▸
    isStrictlyPosConvex_regularOfBasis hb hn c (div_pos hr (cos_pi_div_pos hn)) θ₀

/-- Every nondegenerate `regularOfInradiusBasis` (`3 ≤ n`, `0 < r`) is simple. -/
theorem isSimple_regularOfInradiusBasis (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 3 ≤ n)
    (c : P) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) : (regularOfInradiusBasis b n c r θ₀).IsSimple ℝ :=
  (regularOfInradiusBasis_def b n c r θ₀).symm ▸
    isSimple_regularOfBasis b hn c (div_pos hr (cos_pi_div_pos hn)) θ₀
end RegularityAndSimplicity

/-- Every `regularOfInradius` (`3 ≤ n`, `0 ≤ r`) is positively oriented regular. -/
theorem isPosRegular_regularOfInradius {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) : (regularOfInradius n c r θ₀).IsPosRegular stdPlaneOrientation :=
  regularOfInradius_eq_regularOfInradiusBasis .. ▸
    isPosRegular_regularOfInradiusBasis stdPlaneOrientation_def.symm hn c hr θ₀

/-- Every `regularOfInradius` (`3 ≤ n`, `0 ≤ r`) is regular. -/
theorem isRegular_regularOfInradius {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) : (regularOfInradius n c r θ₀).IsRegular stdPlaneOrientation :=
  (isPosRegular_regularOfInradius hn c hr θ₀).isRegular

/-- Every nondegenerate `regularOfInradius` (`3 ≤ n`, `0 < r`) is strictly positively convex. -/
theorem isStrictlyPosConvex_regularOfInradius {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    (regularOfInradius n c r θ₀).IsStrictlyPosConvex stdPlaneOrientation :=
  regularOfInradius_eq_regularOfInradiusBasis .. ▸
    isStrictlyPosConvex_regularOfInradiusBasis stdPlaneOrientation_def.symm hn c hr θ₀

/-- Every nondegenerate `regularOfInradius` (`3 ≤ n`, `0 < r`) is simple. -/
theorem isSimple_regularOfInradius {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) : (regularOfInradius n c r θ₀).IsSimple ℝ :=
  regularOfInradius_eq_regularOfInradiusBasis .. ▸
    isSimple_regularOfInradiusBasis _ hn c hr θ₀

/-! ### Section 3: Geometric Apothem Distance and Tangent Edge Support -/

section ApothemGeometry
variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MetricSpace P] [NormedAddTorsor E P]

private lemma norm_polar_vec (b : OrthonormalBasis (Fin 2) ℝ E) (s θ : ℝ) :
    ‖(s * Real.cos θ) • b 0 + (s * Real.sin θ) • b 1‖ = |s| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  rw [norm_add_sq_real, norm_smul, norm_smul, b.orthonormal.1 0, b.orthonormal.1 1,
    inner_smul_left, inner_smul_right, b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, mul_pow, sq_abs]
  linear_combination s ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma inner_polar_unit_vec (b : OrthonormalBasis (Fin 2) ℝ E) (s α β : ℝ) :
    ⟪(Real.cos β) • b 0 + (Real.sin β) • b 1,
      (s * Real.cos α) • b 0 + (s * Real.sin α) • b 1⟫ = s * Real.cos (β - α) := by
  have h00 : ⟪b 0, b 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  have h11 : ⟪b 1, b 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    h00, h11, b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
    b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero, zero_add]
  rw [Real.cos_sub]; ring

/-- Every edge midpoint of `regularOfInradiusBasis` (`3 ≤ n`, `0 ≤ r`) has distance `r` from `c`. -/
theorem dist_center_midpoint_regularOfInradiusBasis (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ}
    (hn : 3 ≤ n) (c : P) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) (k : Fin n) :
    dist c (midpoint ℝ (regularOfInradiusBasis b n c r θ₀ k)
      (regularOfInradiusBasis b n c r θ₀ (finRotate n k))) = r := by
  set α : ℝ := θ₀ + 2 * Real.pi * (k : ℕ) / n; set β : ℝ := α + Real.pi / n
  set R : ℝ := r / Real.cos (Real.pi / n)
  have hcos : Real.cos (Real.pi / n) ≠ 0 := (cos_pi_div_pos hn).ne'
  have hmid_vsub : ∀ p q : P, midpoint ℝ p q -ᵥ c = (2⁻¹ : ℝ) • ((p -ᵥ c) + (q -ᵥ c)) :=
    fun p q ↦ by
      rw [← vsub_add_vsub_cancel (midpoint ℝ p q) p c, midpoint_vsub_left,
        show q -ᵥ p = (q -ᵥ c) - (p -ᵥ c) from (vsub_sub_vsub_cancel_right q p c).symm,
        invOf_eq_inv]; module
  have hca : Real.cos α + Real.cos (α + 2 * Real.pi / n) =
      2 * Real.cos β * Real.cos (Real.pi / n) := by
    have h := (show ∀ x y : ℝ, Real.cos (x - y) + Real.cos (x + y) = 2 * Real.cos x * Real.cos y
      from fun x y ↦ by rw [Real.cos_sub, Real.cos_add]; ring) β (Real.pi / n)
    simpa [show β - Real.pi / n = α by dsimp [β]; ring,
      show β + Real.pi / n = α + 2 * Real.pi / n by dsimp [β]; ring] using h
  have hsa : Real.sin α + Real.sin (α + 2 * Real.pi / n) =
      2 * Real.sin β * Real.cos (Real.pi / n) := by
    have h := (show ∀ x y : ℝ, Real.sin (x - y) + Real.sin (x + y) = 2 * Real.sin x * Real.cos y
      from fun x y ↦ by rw [Real.sin_sub, Real.sin_add]; ring) β (Real.pi / n)
    simpa [show β - Real.pi / n = α by dsimp [β]; ring,
      show β + Real.pi / n = α + 2 * Real.pi / n by dsimp [β]; ring] using h
  have hmid : midpoint ℝ (regularOfInradiusBasis b n c r θ₀ k)
      (regularOfInradiusBasis b n c r θ₀ (finRotate n k)) -ᵥ c =
      (r * Real.cos β) • b 0 + (r * Real.sin β) • b 1 := by
    rw [hmid_vsub, regularOfInradiusBasis_apply, vadd_vsub, regularOfInradiusBasis_next_vec]
    change (2⁻¹ : ℝ) • (((R * Real.cos α) • b 0 + (R * Real.sin α) • b 1) +
        ((R * Real.cos (α + 2 * Real.pi / n)) • b 0 +
          (R * Real.sin (α + 2 * Real.pi / n)) • b 1)) = _
    rw [show (2⁻¹ : ℝ) • (((R * Real.cos α) • b 0 + (R * Real.sin α) • b 1) +
        ((R * Real.cos (α + 2 * Real.pi / n)) • b 0 +
          (R * Real.sin (α + 2 * Real.pi / n)) • b 1)) =
        (2⁻¹ * R * (Real.cos α + Real.cos (α + 2 * Real.pi / n))) • b 0 +
          (2⁻¹ * R * (Real.sin α + Real.sin (α + 2 * Real.pi / n))) • b 1 by module, hca, hsa]
    congr 2 <;> (dsimp [R]; field_simp [hcos])
  rw [dist_comm, dist_eq_norm_vsub E, hmid, norm_polar_vec, abs_of_nonneg hr]

/-- Every point on any affine edge segment of `regularOfInradiusBasis` (`3 ≤ n`) has
`r ≤ dist c p`. -/
theorem le_dist_center_of_mem_affineSegment_regularOfInradiusBasis
    (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 3 ≤ n) (c : P) (r θ₀ : ℝ) (k : Fin n)
    {p : P} (hp : p ∈ affineSegment ℝ (regularOfInradiusBasis b n c r θ₀ k)
      (regularOfInradiusBasis b n c r θ₀ (finRotate n k))) : r ≤ dist c p := by
  set poly := regularOfInradiusBasis b n c r θ₀
  set α : ℝ := θ₀ + 2 * Real.pi * (k : ℕ) / n; set β : ℝ := α + Real.pi / n
  set u : E := (Real.cos β) • b 0 + (Real.sin β) • b 1
  have hcos : Real.cos (Real.pi / n) ≠ 0 := (cos_pi_div_pos hn).ne'
  have hu : ‖u‖ = 1 := by simpa [u] using norm_polar_vec b 1 β
  obtain ⟨t, _, rfl⟩ := hp
  have hv0 : ⟪u, poly k -ᵥ c⟫ = r := by
    rw [regularOfInradiusBasis_apply, vadd_vsub, inner_polar_unit_vec,
      show β - α = Real.pi / n by dsimp [β]; ring]; exact div_mul_cancel₀ r hcos
  have hv1 : ⟪u, poly (finRotate n k) -ᵥ c⟫ = r := by
    rw [regularOfInradiusBasis_next_vec, inner_polar_unit_vec,
      show β - (α + 2 * Real.pi / n) = -(Real.pi / n) by dsimp [β]; ring, Real.cos_neg]
    exact div_mul_cancel₀ r hcos
  have hlin : AffineMap.lineMap (poly k) (poly (finRotate n k)) t -ᵥ c =
      (1 - t) • (poly k -ᵥ c) + t • (poly (finRotate n k) -ᵥ c) := by
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, show poly (finRotate n k) -ᵥ poly k =
      (poly (finRotate n k) -ᵥ c) - (poly k -ᵥ c) from
        (vsub_sub_vsub_cancel_right _ _ c).symm]; module
  have hinner : ⟪u, AffineMap.lineMap (poly k) (poly (finRotate n k)) t -ᵥ c⟫ = r := by
    rw [hlin, inner_add_right, inner_smul_right, inner_smul_right, hv0, hv1]; ring
  calc r = ⟪u, _⟫ := hinner.symm
    _ ≤ ‖u‖ * ‖_‖ := real_inner_le_norm _ _
    _ = dist c _ := by rw [hu, one_mul, dist_comm, dist_eq_norm_vsub E]

/-- Vector-space `segment ℝ` specialization of the tangent edge-support bound (`3 ≤ n`). -/
theorem le_dist_center_of_mem_segment_regularOfInradiusBasis (b : OrthonormalBasis (Fin 2) ℝ E)
    {n : ℕ} (hn : 3 ≤ n) (c : E) (r θ₀ : ℝ) (k : Fin n) {p : E}
    (hp : p ∈ segment ℝ (regularOfInradiusBasis b n c r θ₀ k)
      (regularOfInradiusBasis b n c r θ₀ (finRotate n k))) : r ≤ dist c p :=
  le_dist_center_of_mem_affineSegment_regularOfInradiusBasis b hn c r θ₀ k
    (by rwa [affineSegment_eq_segment])

/-- Every edge midpoint of `regularOfInradius` (`3 ≤ n`, `0 ≤ r`) has distance `r` from `c`. -/
theorem dist_center_midpoint_regularOfInradius {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) (k : Fin n) :
    dist c (midpoint ℝ (regularOfInradius n c r θ₀ k)
      (regularOfInradius n c r θ₀ (finRotate n k))) = r := by
  rw [regularOfInradius_eq_regularOfInradiusBasis]
  exact dist_center_midpoint_regularOfInradiusBasis _ hn c hr θ₀ k

/-- Every point on any edge segment of `regularOfInradius` (`3 ≤ n`) satisfies `r ≤ dist c p`. -/
theorem le_dist_center_of_mem_segment_regularOfInradius {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) (k : Fin n) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ segment ℝ (regularOfInradius n c r θ₀ k)
      (regularOfInradius n c r θ₀ (finRotate n k))) : r ≤ dist c p := by
  rw [regularOfInradius_eq_regularOfInradiusBasis] at hp
  exact le_dist_center_of_mem_segment_regularOfInradiusBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ) hn c r θ₀ k hp
end ApothemGeometry

/-! ### Section 4: Exact Metric, Perimeter, Signed-Area, and Hull-Volume Formulas -/

section MetricAreaFormulas
variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Edge length of `regularOfInradiusBasis` (`3 ≤ n`, `0 ≤ r`): `2 * r * tan (π / n)`. -/
theorem edgeLength_regularOfInradiusBasis [MetricSpace P] [NormedAddTorsor E P]
    (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 3 ≤ n) (c : P) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) (k : Fin n) :
    (regularOfInradiusBasis b n c r θ₀).edgeLength k = 2 * r * Real.tan (Real.pi / n) := by
  rw [regularOfInradiusBasis_def,
    edgeLength_regularOfBasis b (by omega) c (div_nonneg hr (cos_pi_div_pos hn).le) θ₀ k,
    Real.tan_eq_sin_div_cos]; ring

/-- Edge length of `regularOfInradius` (`3 ≤ n`, `0 ≤ r`): `2 * r * tan (π / n)`. -/
theorem edgeLength_regularOfInradius {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) (k : Fin n) :
    (regularOfInradius n c r θ₀).edgeLength k = 2 * r * Real.tan (Real.pi / n) :=
  regularOfInradius_eq_regularOfInradiusBasis .. ▸ edgeLength_regularOfInradiusBasis _ hn c hr θ₀ k

/-- Perimeter of `regularOfInradiusBasis` (`3 ≤ n`, `0 ≤ r`): `2 * regularShapeConst n * r`. -/
theorem perimeter_regularOfInradiusBasis [MetricSpace P] [NormedAddTorsor E P]
    (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 3 ≤ n) (c : P) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) : (regularOfInradiusBasis b n c r θ₀).perimeter = 2 * regularShapeConst n * r := by
  rw [regularOfInradiusBasis_def,
    perimeter_regularOfBasis b (by omega) c (div_nonneg hr (cos_pi_div_pos hn).le) θ₀,
    regularShapeConst_def, Real.tan_eq_sin_div_cos]; ring

/-- Perimeter of `regularOfInradiusBasis` in trigonometric form (`3 ≤ n`, `0 ≤ r`). -/
theorem perimeter_regularOfInradiusBasis_eq_tan [MetricSpace P] [NormedAddTorsor E P]
    (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 3 ≤ n) (c : P) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) :
    (regularOfInradiusBasis b n c r θ₀).perimeter = 2 * (n : ℝ) * r * Real.tan (Real.pi / n) := by
  rw [perimeter_regularOfInradiusBasis b hn c hr θ₀, regularShapeConst_def]; ring

/-- Perimeter of `regularOfInradius` (`3 ≤ n`, `0 ≤ r`): `2 * regularShapeConst n * r`. -/
theorem perimeter_regularOfInradius {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    (regularOfInradius n c r θ₀).perimeter = 2 * regularShapeConst n * r :=
  regularOfInradius_eq_regularOfInradiusBasis .. ▸ perimeter_regularOfInradiusBasis _ hn c hr θ₀

/-- Perimeter of `regularOfInradius` in trigonometric form (`3 ≤ n`, `0 ≤ r`). -/
theorem perimeter_regularOfInradius_eq_tan {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    (regularOfInradius n c r θ₀).perimeter = 2 * (n : ℝ) * r * Real.tan (Real.pi / n) := by
  rw [perimeter_regularOfInradius hn c hr θ₀, regularShapeConst_def]; ring

/-- Signed area of `regularOfInradiusBasis` (`3 ≤ n`): `regularShapeConst n * r ^ 2`. -/
theorem signedArea_regularOfInradiusBasis [Fact (finrank ℝ E = 2)] [AddTorsor E P]
    {b : OrthonormalBasis (Fin 2) ℝ E} {o : Orientation ℝ E (Fin 2)}
    (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n) (c : P) (r θ₀ : ℝ) :
    (regularOfInradiusBasis b n c r θ₀).signedArea o = regularShapeConst n * r ^ 2 := by
  rw [regularOfInradiusBasis_def, signedArea_regularOfBasis_eq_sin_mul_cos hb n c _ θ₀,
    regularShapeConst_def, Real.tan_eq_sin_div_cos]; field_simp [(cos_pi_div_pos hn).ne']

/-- Signed area of `regularOfInradiusBasis` in trigonometric form (`3 ≤ n`). -/
theorem signedArea_regularOfInradiusBasis_eq_tan [Fact (finrank ℝ E = 2)] [AddTorsor E P]
    {b : OrthonormalBasis (Fin 2) ℝ E} {o : Orientation ℝ E (Fin 2)}
    (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n) (c : P) (r θ₀ : ℝ) :
    (regularOfInradiusBasis b n c r θ₀).signedArea o =
      (n : ℝ) * r ^ 2 * Real.tan (Real.pi / n) := by
  rw [signedArea_regularOfInradiusBasis hb hn c r θ₀, regularShapeConst_def]; ring

/-- Signed area of `regularOfInradius` (`3 ≤ n`): `regularShapeConst n * r ^ 2`. -/
theorem signedArea_regularOfInradius {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) : (regularOfInradius n c r θ₀).signedArea stdPlaneOrientation =
      regularShapeConst n * r ^ 2 :=
  regularOfInradius_eq_regularOfInradiusBasis .. ▸
    signedArea_regularOfInradiusBasis stdPlaneOrientation_def.symm hn c r θ₀

/-- Signed area of `regularOfInradius` in trigonometric form (`3 ≤ n`). -/
theorem signedArea_regularOfInradius_eq_tan {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) : (regularOfInradius n c r θ₀).signedArea stdPlaneOrientation =
      (n : ℝ) * r ^ 2 * Real.tan (Real.pi / n) := by
  rw [signedArea_regularOfInradius hn c r θ₀, regularShapeConst_def]; ring

/-- Two-dimensional Euclidean Hausdorff area of `(regularOfInradiusBasis ...).hull ℝ`. -/
theorem euclideanHausdorffMeasure_real_hull_regularOfInradiusBasis [Fact (finrank ℝ E = 2)]
    [MeasurableSpace E] [BorelSpace E] {b : OrthonormalBasis (Fin 2) ℝ E} {n : ℕ} (hn : 3 ≤ n)
    (c : E) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    μHE[2].real ((regularOfInradiusBasis b n c r θ₀).hull ℝ) = regularShapeConst n * r ^ 2 := by
  rw [regularOfInradiusBasis_def,
    euclideanHausdorffMeasure_real_hull_regularOfBasis rfl hn c (div_pos hr (cos_pi_div_pos hn)) θ₀]
  exact signedArea_regularOfInradiusBasis rfl hn c r θ₀

/-- Lebesgue real area of `(regularOfInradius n c r θ₀).hull ℝ` (`3 ≤ n`, `0 ≤ r`), covering both
the nondegenerate (`0 < r`) and degenerate singleton (`r = 0`) cases. -/
theorem measureReal_hull_regularOfInradius {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    volume.real ((regularOfInradius n c r θ₀).hull ℝ) = regularShapeConst n * r ^ 2 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hverts : (regularOfInradius n c 0 θ₀).vertexSet = {c} := by
      ext x; simp only [vertexSet_def, Set.mem_range, Set.mem_singleton_iff]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨⟨0, by omega⟩, ?_⟩⟩
      · subst hk; ext i; simp [regularOfInradius_apply]
      · subst hx; ext i; simp [regularOfInradius_apply]
    rw [hull_def, hverts, convexHull_singleton]; simp [measureReal_def]
  · rw [regularOfInradius_def, measureReal_hull_regular hn c (div_pos hr_pos (cos_pi_div_pos hn))]
    exact signedArea_regularOfInradius hn c r θ₀

/-- Apothem--area--perimeter identity `A = r * P / 2` for `regularOfInradiusBasis`. -/
theorem signedArea_regularOfInradiusBasis_eq_half_mul_inradius_mul_perimeter
    [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    {b : OrthonormalBasis (Fin 2) ℝ E} {o : Orientation ℝ E (Fin 2)}
    (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n) (c : P) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) : (regularOfInradiusBasis b n c r θ₀).signedArea o =
      r * (regularOfInradiusBasis b n c r θ₀).perimeter / 2 := by
  rw [signedArea_regularOfInradiusBasis hb hn c r θ₀,
    perimeter_regularOfInradiusBasis b hn c hr θ₀]; ring

/-- Apothem--area--perimeter identity `A = r * P / 2` for `regularOfInradius` (`3 ≤ n`, `0 ≤ r`). -/
theorem signedArea_regularOfInradius_eq_half_mul_inradius_mul_perimeter {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    (regularOfInradius n c r θ₀).signedArea stdPlaneOrientation =
      r * (regularOfInradius n c r θ₀).perimeter / 2 :=
  regularOfInradius_eq_regularOfInradiusBasis .. ▸
    signedArea_regularOfInradiusBasis_eq_half_mul_inradius_mul_perimeter
      stdPlaneOrientation_def.symm hn c hr θ₀

/-- Guarded ratio `A / P = r / 2` for `regularOfInradiusBasis` (`3 ≤ n`, `0 < r`). -/
theorem signedArea_div_perimeter_regularOfInradiusBasis [Fact (finrank ℝ E = 2)] [MetricSpace P]
    [NormedAddTorsor E P] {b : OrthonormalBasis (Fin 2) ℝ E} {o : Orientation ℝ E (Fin 2)}
    (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n) (c : P) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) : (regularOfInradiusBasis b n c r θ₀).signedArea o /
      (regularOfInradiusBasis b n c r θ₀).perimeter = r / 2 := by
  rw [signedArea_regularOfInradiusBasis hb hn c r θ₀,
    perimeter_regularOfInradiusBasis b hn c hr.le θ₀]
  field_simp [(regularShapeConst_pos hn).ne', hr.ne']

/-- Guarded area-to-perimeter ratio `A / P = r / 2` for `regularOfInradius` (`3 ≤ n`, `0 < r`). -/
theorem signedArea_div_perimeter_regularOfInradius {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    (regularOfInradius n c r θ₀).signedArea stdPlaneOrientation /
      (regularOfInradius n c r θ₀).perimeter = r / 2 :=
  regularOfInradius_eq_regularOfInradiusBasis .. ▸
    signedArea_div_perimeter_regularOfInradiusBasis stdPlaneOrientation_def.symm hn c hr θ₀
end MetricAreaFormulas

/-! ### Section 5: Miller (1978) Derivative Theorem and Difference-Quotient Limits -/

section MillerDerivative
variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- Miller (1978): `d/dr (signedArea (regularOfInradiusBasis)) = perimeter` (`3 ≤ n`, `0 ≤ r`). -/
theorem hasDerivAt_signedArea_regularOfInradiusBasis {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n) (c : P)
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (regularOfInradiusBasis b n c t θ₀).signedArea o)
      (regularOfInradiusBasis b n c r θ₀).perimeter r := by
  have hfun : (fun t : ℝ ↦ (regularOfInradiusBasis b n c t θ₀).signedArea o) =
      fun t : ℝ ↦ regularShapeConst n * t ^ 2 :=
    funext fun t ↦ signedArea_regularOfInradiusBasis hb hn c t θ₀
  rw [hfun, perimeter_regularOfInradiusBasis b hn c hr θ₀]
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    ((hasDerivAt_pow 2 r).const_mul (regularShapeConst n))

/-- `deriv` form of Miller's theorem for `regularOfInradiusBasis` (`3 ≤ n`, `0 ≤ r`). -/
theorem deriv_signedArea_regularOfInradiusBasis {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n) (c : P)
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    deriv (fun t : ℝ ↦ (regularOfInradiusBasis b n c t θ₀).signedArea o) r =
      (regularOfInradiusBasis b n c r θ₀).perimeter :=
  (hasDerivAt_signedArea_regularOfInradiusBasis hb hn c hr θ₀).deriv

/-- Miller (1978): `HasDerivAt` for `signedArea` of `regularOfInradius` (`3 ≤ n`, `0 ≤ r`). -/
theorem hasDerivAt_signedArea_regularOfInradius {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) : HasDerivAt
      (fun t : ℝ ↦ (regularOfInradius n c t θ₀).signedArea stdPlaneOrientation)
      (regularOfInradius n c r θ₀).perimeter r := by
  simp_rw [regularOfInradius_eq_regularOfInradiusBasis]
  exact hasDerivAt_signedArea_regularOfInradiusBasis stdPlaneOrientation_def.symm hn c hr θ₀

/-- `deriv` form of Miller's theorem for `regularOfInradius` (`3 ≤ n`, `0 ≤ r`). -/
theorem deriv_signedArea_regularOfInradius {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) : deriv
      (fun t : ℝ ↦ (regularOfInradius n c t θ₀).signedArea stdPlaneOrientation) r =
      (regularOfInradius n c r θ₀).perimeter :=
  (hasDerivAt_signedArea_regularOfInradius hn c hr θ₀).deriv

/-- Miller (1978) for Lebesgue convex-hull area (`3 ≤ n`, `0 < r`). -/
theorem hasDerivAt_measureReal_hull_regularOfInradius {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ volume.real ((regularOfInradius n c t θ₀).hull ℝ))
      (regularOfInradius n c r θ₀).perimeter r := by
  refine (hasDerivAt_signedArea_regularOfInradius hn c hr.le θ₀).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with t ht
  rw [measureReal_hull_regularOfInradius hn c ht.le θ₀, signedArea_regularOfInradius hn c t θ₀]

/-- `deriv` form of Miller's theorem for Lebesgue convex-hull area (`3 ≤ n`, `0 < r`). -/
theorem deriv_measureReal_hull_regularOfInradius {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    deriv (fun t : ℝ ↦ volume.real ((regularOfInradius n c t θ₀).hull ℝ)) r =
      (regularOfInradius n c r θ₀).perimeter :=
  (hasDerivAt_measureReal_hull_regularOfInradius hn c hr θ₀).deriv

/-- Difference-quotient limit of signed area for `regularOfInradius` (`3 ≤ n`, `0 ≤ r`). -/
theorem tendsto_signedArea_sub_div_regularOfInradius {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    Tendsto (fun h : ℝ ↦ ((regularOfInradius n c (r + h) θ₀).signedArea stdPlaneOrientation -
          (regularOfInradius n c r θ₀).signedArea stdPlaneOrientation) / h)
      (𝓝[≠] 0) (𝓝 (regularOfInradius n c r θ₀).perimeter) := by
  simpa [smul_eq_mul, inv_mul_eq_div] using
    (hasDerivAt_signedArea_regularOfInradius hn c hr θ₀).tendsto_slope_zero

/-- Difference-quotient limit of Lebesgue hull area for `regularOfInradius` (`3 ≤ n`, `0 < r`). -/
theorem tendsto_measureReal_hull_sub_div_regularOfInradius {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    Tendsto (fun h : ℝ ↦ (volume.real ((regularOfInradius n c (r + h) θ₀).hull ℝ) -
          volume.real ((regularOfInradius n c r θ₀).hull ℝ)) / h)
      (𝓝[≠] 0) (𝓝 (regularOfInradius n c r θ₀).perimeter) := by
  simpa [smul_eq_mul, inv_mul_eq_div] using
    (hasDerivAt_measureReal_hull_regularOfInradius hn c hr θ₀).tendsto_slope_zero
end MillerDerivative

/-! ### Section 6: Dorff--Hall (2003) Homogeneous Scaling and Planar Disk Derivative -/

/-- Power-law derivative `d/dr (c * r ^ d) = d * c * r ^ (d - 1)` for all `d : ℕ`. -/
theorem hasDerivAt_mul_pow (c : ℝ) (d : ℕ) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * t ^ d) ((d : ℝ) * c * r ^ (d - 1)) r := by
  simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow d r).const_mul c

/-- `deriv` form of `d/dr (c * r ^ d) = d * c * r ^ (d - 1)`. -/
theorem deriv_mul_pow (c : ℝ) (d : ℕ) (r : ℝ) :
    deriv (fun t : ℝ ↦ c * t ^ d) r = (d : ℝ) * c * r ^ (d - 1) :=
  (hasDerivAt_mul_pow c d r).deriv

/-- Dorff--Hall (2003) ratio (`c ≠ 0`, `1 ≤ d`, `r ≠ 0`): coefficient `c` cancels to `r / d`. -/
theorem mul_pow_div_deriv_mul_pow {c r : ℝ} {d : ℕ} (hc : c ≠ 0) (hd : 1 ≤ d) (hr : r ≠ 0) :
    (c * r ^ d) / ((d : ℝ) * c * r ^ (d - 1)) = r / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : r ^ d = r * r ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  rw [hpow]; field_simp [hc, hd0, pow_ne_zero (d - 1) hr]

/-- Dorff--Hall (2003) ratio in `deriv` form: `(c * r ^ d) / deriv (c * t ^ d) = r / d`. -/
theorem mul_pow_div_deriv {c r : ℝ} {d : ℕ} (hc : c ≠ 0) (hd : 1 ≤ d) (hr : r ≠ 0) :
    (c * r ^ d) / deriv (fun t : ℝ ↦ c * t ^ d) r = r / (d : ℝ) := by
  rw [deriv_mul_pow]; exact mul_pow_div_deriv_mul_pow hc hd hr

/-- Real Lebesgue area of the closed Euclidean disk `Metric.closedBall c r` in `ℝ²` (`0 ≤ r`). -/
theorem measureReal_closedBall_fin_two (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall c r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- Derivative of the 2D closed disk area with respect to radius `r > 0` equals `2 * π * r`. -/
theorem hasDerivAt_measureReal_closedBall_fin_two (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ volume.real (Metric.closedBall c t)) (2 * Real.pi * r) r := by
  refine (by simpa [Nat.cast_ofNat, pow_one] using hasDerivAt_mul_pow Real.pi 2 r :
    HasDerivAt (fun t : ℝ ↦ Real.pi * t ^ 2) (2 * Real.pi * r) r).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with t ht; exact measureReal_closedBall_fin_two c ht.le

/-- `deriv` form of the 2D closed disk area derivative (`0 < r`). -/
theorem deriv_measureReal_closedBall_fin_two (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    deriv (fun t : ℝ ↦ volume.real (Metric.closedBall c t)) r = 2 * Real.pi * r :=
  (hasDerivAt_measureReal_closedBall_fin_two c hr).deriv

/-- Difference-quotient limit of the 2D closed disk area (`0 < r`). -/
theorem tendsto_measureReal_closedBall_sub_div_fin_two (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) : Tendsto (fun h : ℝ ↦
        (volume.real (Metric.closedBall c (r + h)) - volume.real (Metric.closedBall c r)) / h)
      (𝓝[≠] 0) (𝓝 (2 * Real.pi * r)) := by
  simpa [smul_eq_mul, inv_mul_eq_div] using
    (hasDerivAt_measureReal_closedBall_fin_two c hr).tendsto_slope_zero

/-! ### Section 7: Archimedes' Circumscribed Exhaustion Limits -/

section CircumscribedLimits
variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Archimedes' circumscribed perimeter limit (`0 ≤ r`): `perimeter → 2 * π * r`. -/
theorem tendsto_perimeter_regularOfInradiusBasis [MetricSpace P] [NormedAddTorsor E P]
    (b : OrthonormalBasis (Fin 2) ℝ E) (c : P) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (regularOfInradiusBasis b n c r θ₀).perimeter) atTop
      (𝓝 (2 * Real.pi * r)) := by
  refine ((tendsto_regularShapeConst.const_mul 2).mul_const r).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [perimeter_regularOfInradiusBasis b hn c hr θ₀]

/-- Archimedes' circumscribed signed-area limit: `signedArea → π * r ^ 2`. -/
theorem tendsto_signedArea_regularOfInradiusBasis [Fact (finrank ℝ E = 2)] [AddTorsor E P]
    {b : OrthonormalBasis (Fin 2) ℝ E} {o : Orientation ℝ E (Fin 2)}
    (hb : b.toBasis.orientation = o) (c : P) (r θ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (regularOfInradiusBasis b n c r θ₀).signedArea o) atTop
      (𝓝 (Real.pi * r ^ 2)) := by
  refine (tendsto_regularShapeConst.mul_const (r ^ 2)).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [signedArea_regularOfInradiusBasis hb hn c r θ₀]

/-- Archimedes' circumscribed perimeter limit on `EuclideanSpace ℝ (Fin 2)` (`0 ≤ r`). -/
theorem tendsto_perimeter_regularOfInradius (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (regularOfInradius n c r θ₀).perimeter) atTop (𝓝 (2 * Real.pi * r)) := by
  simp_rw [regularOfInradius_eq_regularOfInradiusBasis]
  exact tendsto_perimeter_regularOfInradiusBasis _ c hr θ₀

/-- Archimedes' circumscribed signed-area limit on `EuclideanSpace ℝ (Fin 2)`. -/
theorem tendsto_signedArea_regularOfInradius (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (regularOfInradius n c r θ₀).signedArea stdPlaneOrientation)
      atTop (𝓝 (Real.pi * r ^ 2)) := by
  simp_rw [regularOfInradius_eq_regularOfInradiusBasis]
  exact tendsto_signedArea_regularOfInradiusBasis stdPlaneOrientation_def.symm c r θ₀

/-- Archimedes' circumscribed hull-area limit on `EuclideanSpace ℝ (Fin 2)` (`0 ≤ r`). -/
theorem tendsto_measureReal_hull_regularOfInradius (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ volume.real ((regularOfInradius n c r θ₀).hull ℝ)) atTop
      (𝓝 (volume.real (Metric.closedBall c r))) := by
  rw [measureReal_closedBall_fin_two c hr]
  refine (tendsto_signedArea_regularOfInradius c r θ₀).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [measureReal_hull_regularOfInradius hn c hr θ₀, signedArea_regularOfInradius hn c r θ₀]

/-- Strict antitonicity of `(regularOfInradius n c r θ₀).perimeter` on `{n | 3 ≤ n}` (`0 < r`). -/
theorem strictAntiOn_perimeter_regularOfInradius (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) :
    StrictAntiOn (fun n : ℕ ↦ (regularOfInradius n c r θ₀).perimeter) {n : ℕ | 3 ≤ n} := by
  intro m hm n hn hmn; dsimp at hm hn ⊢
  rw [perimeter_regularOfInradius hm c hr.le θ₀, perimeter_regularOfInradius hn c hr.le θ₀]
  have hanti := strictAntiOn_regularShapeConst hm hn hmn; nlinarith

/-- Strict antitonicity of `(regularOfInradius n c r θ₀).signedArea` on `{n | 3 ≤ n}` (`r ≠ 0`). -/
theorem strictAntiOn_signedArea_regularOfInradius (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : r ≠ 0) (θ₀ : ℝ) : StrictAntiOn
      (fun n : ℕ ↦ (regularOfInradius n c r θ₀).signedArea stdPlaneOrientation)
      {n : ℕ | 3 ≤ n} := by
  intro m hm n hn hmn; dsimp at hm hn ⊢
  rw [signedArea_regularOfInradius hm c r θ₀, signedArea_regularOfInradius hn c r θ₀]
  exact mul_lt_mul_of_pos_right (strictAntiOn_regularShapeConst hm hn hmn) (sq_pos_of_ne_zero hr)
end CircumscribedLimits

/-! ### Section 8: Concrete Evaluations and Axis-Aligned Square Witness (`n = 3, 4, 6`) -/

/-- Bundled witness for the equilateral triangle (`n = 3`, `0 ≤ r`): edge length, perimeter,
signed area, hull volume, apothem distance, and area derivative. -/
theorem regularOfInradius_three_witness (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) : (∀ k : Fin 3, (regularOfInradius 3 c r θ₀).edgeLength k = 2 * r * Real.sqrt 3) ∧
      (regularOfInradius 3 c r θ₀).perimeter = 6 * Real.sqrt 3 * r ∧
      (regularOfInradius 3 c r θ₀).signedArea stdPlaneOrientation = 3 * Real.sqrt 3 * r ^ 2 ∧
      volume.real ((regularOfInradius 3 c r θ₀).hull ℝ) = 3 * Real.sqrt 3 * r ^ 2 ∧
      (∀ k : Fin 3, dist c (midpoint ℝ (regularOfInradius 3 c r θ₀ k)
        (regularOfInradius 3 c r θ₀ (finRotate 3 k))) = r) ∧
      deriv (fun t : ℝ ↦ (regularOfInradius 3 c t θ₀).signedArea stdPlaneOrientation) r =
        6 * Real.sqrt 3 * r := by
  refine ⟨fun k ↦ by
    rw [edgeLength_regularOfInradius (by decide) c hr θ₀ k, Nat.cast_ofNat, Real.tan_pi_div_three],
    by rw [perimeter_regularOfInradius (by decide) c hr θ₀, regularShapeConst_three]; ring,
    by rw [signedArea_regularOfInradius (by decide) c r θ₀, regularShapeConst_three],
    by rw [measureReal_hull_regularOfInradius (by decide) c hr θ₀, regularShapeConst_three],
    fun k ↦ dist_center_midpoint_regularOfInradius (by decide) c hr θ₀ k,
    by rw [deriv_signedArea_regularOfInradius (by decide) c hr θ₀,
      perimeter_regularOfInradius (by decide) c hr θ₀, regularShapeConst_three]; ring⟩

/-- Edge length of `regularOfInradius 4 c r θ₀` (`0 ≤ r`): `2 * r`. -/
theorem edgeLength_regularOfInradius_four (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) (k : Fin 4) : (regularOfInradius 4 c r θ₀).edgeLength k = 2 * r := by
  rw [edgeLength_regularOfInradius (by decide) c hr θ₀ k, Nat.cast_ofNat, Real.tan_pi_div_four,
    mul_one]

/-- Perimeter of `regularOfInradius 4 c r θ₀` (`0 ≤ r`): `8 * r`. -/
theorem perimeter_regularOfInradius_four (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) : (regularOfInradius 4 c r θ₀).perimeter = 8 * r := by
  rw [perimeter_regularOfInradius (by decide) c hr θ₀, regularShapeConst_four]; ring

/-- Signed area of `regularOfInradius 4 c r θ₀`: `4 * r ^ 2`. -/
theorem signedArea_regularOfInradius_four (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    (regularOfInradius 4 c r θ₀).signedArea stdPlaneOrientation = 4 * r ^ 2 := by
  rw [signedArea_regularOfInradius (by decide) c r θ₀, regularShapeConst_four]

/-- Lebesgue hull area of `regularOfInradius 4 c r θ₀` (`0 ≤ r`): `4 * r ^ 2`. -/
theorem measureReal_hull_regularOfInradius_four (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ : ℝ) : volume.real ((regularOfInradius 4 c r θ₀).hull ℝ) = 4 * r ^ 2 := by
  rw [measureReal_hull_regularOfInradius (by decide) c hr θ₀, regularShapeConst_four]

/-- Derivative witness for `regularOfInradius 4 c r θ₀` (`0 ≤ r`): `dA/dr = 8 * r`. -/
theorem deriv_signedArea_regularOfInradius_four (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ : ℝ) :
    deriv (fun t : ℝ ↦ (regularOfInradius 4 c t θ₀).signedArea stdPlaneOrientation) r = 8 * r := by
  rw [deriv_signedArea_regularOfInradius (by decide) c hr θ₀,
    perimeter_regularOfInradius_four c hr θ₀]

/-- Vertex `0` of the axis-aligned square `regularOfInradius 4 0 r (π / 4)` is `(r, r)`. -/
@[simp] theorem regularOfInradius_four_axisAligned_zero (r : ℝ) :
    regularOfInradius 4 0 r (Real.pi / 4) 0 = !₂[r, r] := by
  ext i; fin_cases i <;> simp [regularOfInradius_apply]

/-- Vertex `1` of the axis-aligned square `regularOfInradius 4 0 r (π / 4)` is `(-r, r)`. -/
@[simp] theorem regularOfInradius_four_axisAligned_one (r : ℝ) :
    regularOfInradius 4 0 r (Real.pi / 4) 1 = !₂[-r, r] := by
  have hθ : Real.pi / 4 + 2 * Real.pi / 4 = Real.pi / 4 + Real.pi / 2 := by ring
  ext i; fin_cases i <;>
    simp [regularOfInradius_apply, hθ, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Vertex `2` of the axis-aligned square `regularOfInradius 4 0 r (π / 4)` is `(-r, -r)`. -/
@[simp] theorem regularOfInradius_four_axisAligned_two (r : ℝ) :
    regularOfInradius 4 0 r (Real.pi / 4) 2 = !₂[-r, -r] := by
  have hθ : Real.pi / 4 + 2 * Real.pi * 2 / 4 = Real.pi / 4 + Real.pi := by ring
  ext i; fin_cases i <;> simp [regularOfInradius_apply, hθ, Real.cos_add_pi, Real.sin_add_pi]

/-- Vertex `3` of the axis-aligned square `regularOfInradius 4 0 r (π / 4)` is `(r, -r)`. -/
@[simp] theorem regularOfInradius_four_axisAligned_three (r : ℝ) :
    regularOfInradius 4 0 r (Real.pi / 4) 3 = !₂[r, -r] := by
  have hθ : Real.pi / 4 + 2 * Real.pi * 3 / 4 = (Real.pi / 4 + Real.pi / 2) + Real.pi := by ring
  ext i; fin_cases i <;> simp [regularOfInradius_apply, hθ, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Exact vertex listing of the axis-aligned square `regularOfInradius 4 0 r (π / 4)`. -/
theorem regularOfInradius_four_axisAligned (r : ℝ) :
    regularOfInradius 4 0 r (Real.pi / 4) =
      ⟨![!₂[r, r], !₂[-r, r], !₂[-r, -r], !₂[r, -r]]⟩ := by
  refine Polygon.ext fun k ↦ ?_; fin_cases k
  · exact regularOfInradius_four_axisAligned_zero r
  · exact regularOfInradius_four_axisAligned_one r
  · exact regularOfInradius_four_axisAligned_two r
  · exact regularOfInradius_four_axisAligned_three r

/-- For `0 ≤ r`, the convex hull of `regularOfInradius 4 0 r (π / 4)` is `[-r, r] × [-r, r]`. -/
theorem hull_regularOfInradius_four_axisAligned {r : ℝ} (hr : 0 ≤ r) :
    (regularOfInradius 4 0 r (Real.pi / 4)).hull ℝ =
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ r ∧ |x 1| ≤ r} := by
  set sq := regularOfInradius 4 0 r (Real.pi / 4)
  refine Set.Subset.antisymm ?_ ?_
  · rw [hull_def]; refine convexHull_min ?_ fun x hx y hy a b ha hb hab ↦ ?_
    · rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [sq, abs_of_nonneg hr]
    · have hbnd : ∀ i : Fin 2, |x i| ≤ r → |y i| ≤ r → |a * x i + b * y i| ≤ r := fun i hi hj ↦
        calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hi ha)
                (mul_le_mul_of_nonneg_left hj hb)
          _ = r := by rw [← add_mul, hab, one_mul]
      exact ⟨hbnd 0 hx.1 hy.1, hbnd 1 hx.2 hy.2⟩
  · intro x hx; rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hx0 : x = sq 0 := by ext i; fin_cases i <;>
        simp [sq, abs_nonpos_iff.mp hx.1, abs_nonpos_iff.mp hx.2]
      rw [hx0, hull_def]; exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · set u : ℝ := (x 0 + r) / (2 * r); set v : ℝ := (x 1 + r) / (2 * r)
      have hvmem : ∀ k : Fin 4, sq k ∈ sq.hull ℝ := fun k ↦ by
        rw [hull_def]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
      have hconv := sq.convex_hull ℝ
      have hu0 : 0 ≤ u := div_nonneg (by linarith [(abs_le.mp hx.1).1]) (by linarith)
      have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr <|
        (div_le_one (by linarith)).mpr (by linarith [(abs_le.mp hx.1).2])
      have hv0 : 0 ≤ v := div_nonneg (by linarith [(abs_le.mp hx.2).1]) (by linarith)
      have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr <|
        (div_le_one (by linarith)).mpr (by linarith [(abs_le.mp hx.2).2])
      have hpt : v • (u • sq 0 + (1 - u) • sq 1) + (1 - v) • (u • sq 3 + (1 - u) • sq 2) ∈
          sq.hull ℝ := hconv (hconv (hvmem 0) (hvmem 1) hu0 hu1 (by ring))
        (hconv (hvmem 3) (hvmem 2) hu0 hu1 (by ring)) hv0 hv1 (by ring)
      convert hpt using 1; ext i; fin_cases i
      · simp [sq, u]; field_simp [hr_pos.ne']; ring
      · simp [sq, v]; field_simp [hr_pos.ne']; ring

/-- Exact apothem distance witness for `regularOfInradius 4 0 r (π / 4)` (`0 ≤ r`). -/
theorem dist_center_midpoint_regularOfInradius_four_axisAligned {r : ℝ} (hr : 0 ≤ r) (k : Fin 4) :
    dist (0 : EuclideanSpace ℝ (Fin 2))
      (midpoint ℝ (regularOfInradius 4 0 r (Real.pi / 4) k)
        (regularOfInradius 4 0 r (Real.pi / 4) (finRotate 4 k))) = r :=
  dist_center_midpoint_regularOfInradius (by decide) 0 hr (Real.pi / 4) k

/-- Bundled witness for the regular hexagon (`n = 6`, `0 ≤ r`): edge length, perimeter, signed
area, hull volume, apothem distance, and area derivative. -/
theorem regularOfInradius_six_witness (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) : (∀ k : Fin 6, (regularOfInradius 6 c r θ₀).edgeLength k = 2 * r / Real.sqrt 3) ∧
      (regularOfInradius 6 c r θ₀).perimeter = 4 * Real.sqrt 3 * r ∧
      (regularOfInradius 6 c r θ₀).signedArea stdPlaneOrientation = 2 * Real.sqrt 3 * r ^ 2 ∧
      volume.real ((regularOfInradius 6 c r θ₀).hull ℝ) = 2 * Real.sqrt 3 * r ^ 2 ∧
      (∀ k : Fin 6, dist c (midpoint ℝ (regularOfInradius 6 c r θ₀ k)
        (regularOfInradius 6 c r θ₀ (finRotate 6 k))) = r) ∧
      deriv (fun t : ℝ ↦ (regularOfInradius 6 c t θ₀).signedArea stdPlaneOrientation) r =
        4 * Real.sqrt 3 * r := by
  refine ⟨fun k ↦ by
    rw [edgeLength_regularOfInradius (by decide) c hr θ₀ k, Nat.cast_ofNat, Real.tan_pi_div_six];
    ring, by rw [perimeter_regularOfInradius (by decide) c hr θ₀, regularShapeConst_six]; ring,
    by rw [signedArea_regularOfInradius (by decide) c r θ₀, regularShapeConst_six],
    by rw [measureReal_hull_regularOfInradius (by decide) c hr θ₀, regularShapeConst_six],
    fun k ↦ dist_center_midpoint_regularOfInradius (by decide) c hr θ₀ k,
    by rw [deriv_signedArea_regularOfInradius (by decide) c hr θ₀,
      perimeter_regularOfInradius (by decide) c hr θ₀, regularShapeConst_six]; ring⟩

end Polygon
