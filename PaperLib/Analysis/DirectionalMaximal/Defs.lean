module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Directional Maximal Operators and Kakeya Blows

This module develops foundational definitions and unconditional results for planar directional
maximal operators on `EuclideanSpace ℝ (Fin 2)`: oriented rectangles, the slope-to-angle
bijection, angle-based and slope-based directional maximal operators, their lower semicontinuity
and Borel measurability, $L^p$ operator norms and Chebyshev level-set lower bounds, and Kakeya
blows together with their obstruction to $L^p$ boundedness.

## Main declarations

* `MeasureTheory.PlanarRect`: planar oriented rectangles on `EuclideanSpace ℝ (Fin 2)` with
  direction/perpendicular unit vectors `dirVec`, `perpVec`, underlying compact set `toSet`,
  dilation `dilate`, slope predicate `HasSlopeIn`, constructor `ofSlope`, and Lebesgue volume
  formula `volume_toSet`.
* `MeasureTheory.slopeToAngle`: bijection from real slopes to `[0, π) \ {π / 2}` with inverse
  `Real.tan` (`tan_slopeToAngle`, `slopeToAngle_tan`,
  `hasSlopeIn_iff_angle_mem_slopeToAngle_image`).
* `MeasureTheory.directionalMaximalAngleOp`, `MeasureTheory.directionalMaximalOp`: uncentered
  angle-based and slope-based planar directional maximal operators, with open superlevel sets
  (`isOpen_lt_directionalMaximalAngleOp`) and Borel measurability
  (`measurable_directionalMaximalAngleOp`, `measurable_directionalMaximalOp`).
* `MeasureTheory.directionalMaximalAngleLpNorm`, `MeasureTheory.directionalMaximalLpNorm`,
  `MeasureTheory.IsDirectionalMaximalAngleBounded`, `MeasureTheory.IsDirectionalMaximalBounded`:
  $L^p$ operator norms, boundedness predicates, and Chebyshev level-set lower bounds
  (`le_directionalMaximalAngleLpNorm_pow_of_levelSet`,
  `le_directionalMaximalLpNorm_pow_of_levelSet`).
* `MeasureTheory.HasKakeyaBlowAngle`, `MeasureTheory.HasKakeyaBlow`: Kakeya blow conditions and
  unconditional $L^p$-unboundedness (`HasKakeyaBlowAngle.not_isDirectionalMaximalAngleBounded`,
  `HasKakeyaBlow.not_isDirectionalMaximalBounded`).
-/

public section

namespace MeasureTheory

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Real

/-! ### Planar oriented rectangles -/

/-- A planar oriented rectangle in `EuclideanSpace ℝ (Fin 2)` determined by its center,
orientation angle in `[0, π)`, half-length along the long axis, and half-width along the
perpendicular axis, satisfying `0 < halfWidth ≤ halfLength`. -/
@[ext]
structure PlanarRect where
  /-- Center of the rectangle. -/
  center : EuclideanSpace ℝ (Fin 2)
  /-- Orientation angle of the long axis in `[0, π)`. -/
  angle : ℝ
  /-- Half-length along the long axis. -/
  halfLength : ℝ
  /-- Half-width along the perpendicular axis. -/
  halfWidth : ℝ
  /-- The orientation angle is nonnegative. -/
  angle_nonneg : 0 ≤ angle
  /-- The orientation angle is strictly less than `π`. -/
  angle_lt_pi : angle < Real.pi
  /-- The half-width is strictly positive. -/
  halfWidth_pos : 0 < halfWidth
  /-- The half-width does not exceed the half-length. -/
  halfWidth_le_halfLength : halfWidth ≤ halfLength

namespace PlanarRect

/-- The half-length of a planar rectangle is strictly positive. -/
lemma halfLength_pos (R : PlanarRect) : 0 < R.halfLength :=
  lt_of_lt_of_le R.halfWidth_pos R.halfWidth_le_halfLength

/-- Unit vector pointing in direction angle `θ`. -/
noncomputable def dirVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Unit vector orthogonal to `dirVec θ`, obtained by a counterclockwise quarter-turn. -/
noncomputable def perpVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

lemma dirVec_def (θ : ℝ) : dirVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

lemma perpVec_def (θ : ℝ) : perpVec θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := by rfl

@[simp, grind =] lemma dirVec_apply_zero (θ : ℝ) : dirVec θ 0 = Real.cos θ := by rfl

@[simp, grind =] lemma dirVec_apply_one (θ : ℝ) : dirVec θ 1 = Real.sin θ := by rfl

@[simp, grind =] lemma perpVec_apply_zero (θ : ℝ) : perpVec θ 0 = -Real.sin θ := by rfl

@[simp, grind =] lemma perpVec_apply_one (θ : ℝ) : perpVec θ 1 = Real.cos θ := by rfl

lemma inner_dirVec_eq (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    inner ℝ x (dirVec θ) = x 0 * Real.cos θ + x 1 * Real.sin θ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma inner_perpVec_eq (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    inner ℝ x (perpVec θ) = -x 0 * Real.sin θ + x 1 * Real.cos θ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma inner_dirVec_self (θ : ℝ) : inner ℝ (dirVec θ) (dirVec θ) = 1 := by
  rw [inner_dirVec_eq, dirVec_apply_zero, dirVec_apply_one]
  simpa [sq] using Real.cos_sq_add_sin_sq θ

lemma inner_perpVec_self (θ : ℝ) : inner ℝ (perpVec θ) (perpVec θ) = 1 := by
  rw [inner_perpVec_eq, perpVec_apply_zero, perpVec_apply_one]
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith

@[simp] lemma inner_dirVec_perpVec (θ : ℝ) : inner ℝ (dirVec θ) (perpVec θ) = 0 := by
  rw [inner_perpVec_eq, dirVec_apply_zero, dirVec_apply_one]; ring

@[simp] lemma inner_perpVec_dirVec (θ : ℝ) : inner ℝ (perpVec θ) (dirVec θ) = 0 := by
  rw [real_inner_comm, inner_dirVec_perpVec]

@[simp] lemma norm_dirVec (θ : ℝ) : ‖dirVec θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_dirVec_self, Real.sqrt_one]

@[simp] lemma norm_perpVec (θ : ℝ) : ‖perpVec θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_perpVec_self, Real.sqrt_one]

/-- The closed subset of `EuclideanSpace ℝ (Fin 2)` occupied by the rectangle `R`. -/
def toSet (R : PlanarRect) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |inner ℝ (x - R.center) (dirVec R.angle)| ≤ R.halfLength ∧
    |inner ℝ (x - R.center) (perpVec R.angle)| ≤ R.halfWidth}

lemma toSet_def (R : PlanarRect) :
    R.toSet = {x | |inner ℝ (x - R.center) (dirVec R.angle)| ≤ R.halfLength ∧
      |inner ℝ (x - R.center) (perpVec R.angle)| ≤ R.halfWidth} := by rfl

@[simp, grind =]
lemma mem_toSet_iff (R : PlanarRect) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ R.toSet ↔ |inner ℝ (x - R.center) (dirVec R.angle)| ≤ R.halfLength ∧
      |inner ℝ (x - R.center) (perpVec R.angle)| ≤ R.halfWidth := by rfl

/-- Every planar rectangle contains its center. -/
lemma center_mem_toSet (R : PlanarRect) : R.center ∈ R.toSet := by
  simp [mem_toSet_iff, R.halfLength_pos.le, R.halfWidth_pos.le]

/-- Concentric dilation of a planar rectangle by a positive factor `c`. -/
def dilate (c : ℝ) (hc : 0 < c) (R : PlanarRect) : PlanarRect where
  center := R.center
  angle := R.angle
  halfLength := c * R.halfLength
  halfWidth := c * R.halfWidth
  angle_nonneg := R.angle_nonneg
  angle_lt_pi := R.angle_lt_pi
  halfWidth_pos := mul_pos hc R.halfWidth_pos
  halfWidth_le_halfLength := mul_le_mul_of_nonneg_left R.halfWidth_le_halfLength hc.le

@[simp, grind =]
lemma dilate_center (c : ℝ) (hc : 0 < c) (R : PlanarRect) : (R.dilate c hc).center = R.center := by
  rfl

@[simp, grind =]
lemma dilate_angle (c : ℝ) (hc : 0 < c) (R : PlanarRect) : (R.dilate c hc).angle = R.angle := by
  rfl

@[simp, grind =]
lemma dilate_halfLength (c : ℝ) (hc : 0 < c) (R : PlanarRect) :
    (R.dilate c hc).halfLength = c * R.halfLength := by rfl

@[simp, grind =]
lemma dilate_halfWidth (c : ℝ) (hc : 0 < c) (R : PlanarRect) :
    (R.dilate c hc).halfWidth = c * R.halfWidth := by rfl

/-- The slope `tan θ` of the long axis of `R`. -/
noncomputable def slope (R : PlanarRect) : ℝ :=
  Real.tan R.angle

lemma slope_def (R : PlanarRect) : R.slope = Real.tan R.angle := by rfl

/-- Predicate stating that `R` is non-vertical (`angle ≠ π / 2`) and has slope in `Ω`. -/
def HasSlopeIn (R : PlanarRect) (Ω : Set ℝ) : Prop :=
  R.angle ≠ Real.pi / 2 ∧ Real.tan R.angle ∈ Ω

@[simp, grind =]
lemma hasSlopeIn_iff (R : PlanarRect) (Ω : Set ℝ) :
    R.HasSlopeIn Ω ↔ R.angle ≠ Real.pi / 2 ∧ Real.tan R.angle ∈ Ω := by rfl

lemma dilate_hasSlopeIn_iff (c : ℝ) (hc : 0 < c) (R : PlanarRect) (Ω : Set ℝ) :
    (R.dilate c hc).HasSlopeIn Ω ↔ R.HasSlopeIn Ω := by rfl

/-- The underlying set of a planar rectangle is closed. -/
lemma isClosed_toSet (R : PlanarRect) : IsClosed R.toSet := by
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      |inner ℝ (x - R.center) (dirVec R.angle)| :=
    continuous_abs.comp ((continuous_id.sub continuous_const).inner continuous_const)
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      |inner ℝ (x - R.center) (perpVec R.angle)| :=
    continuous_abs.comp ((continuous_id.sub continuous_const).inner continuous_const)
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

/-- The underlying set of a planar rectangle is Borel measurable. -/
lemma measurableSet_toSet (R : PlanarRect) : MeasurableSet R.toSet :=
  R.isClosed_toSet.measurableSet

/-- Rotation into the `(dirVec θ, perpVec θ)` orthonormal frame as a linear isometry equivalence. -/
private noncomputable def rotEquiv (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let toLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![inner ℝ x (dirVec θ), inner ℝ x (perpVec θ)]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [inner_add_left]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [inner_smul_left] }
  let invLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ y 0 • dirVec θ + y 1 • perpVec θ
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap toLin invLin
        (by
          ext y i
          fin_cases i <;> simp [toLin, invLin, inner_add_left, inner_smul_left])
        (by
          ext x i
          fin_cases i
          · simp only [LinearMap.comp_apply, LinearMap.id_apply, toLin, invLin,
              LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, inner_dirVec_eq, inner_perpVec_eq]
            have h := Real.cos_sq_add_sin_sq θ
            calc (x 0 * Real.cos θ + x 1 * Real.sin θ) * Real.cos θ +
                    (-x 0 * Real.sin θ + x 1 * Real.cos θ) * -Real.sin θ
                = x 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = x 0 := by rw [h, mul_one]
          · simp only [LinearMap.comp_apply, LinearMap.id_apply, toLin, invLin,
              LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, inner_dirVec_eq, inner_perpVec_eq]
            have h := Real.cos_sq_add_sin_sq θ
            calc (x 0 * Real.cos θ + x 1 * Real.sin θ) * Real.sin θ +
                    (-x 0 * Real.sin θ + x 1 * Real.cos θ) * Real.cos θ
                = x 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = x 1 := by rw [h, mul_one])
    norm_map' := fun x ↦ by
      change ‖toLin x‖ = ‖x‖
      have hsq : ‖toLin x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [toLin, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
        change (inner ℝ x (dirVec θ)) ^ 2 + (inner ℝ x (perpVec θ)) ^ 2 = x 0 ^ 2 + x 1 ^ 2
        rw [inner_dirVec_eq, inner_perpVec_eq]
        have h := Real.cos_sq_add_sin_sq θ
        calc (x 0 * Real.cos θ + x 1 * Real.sin θ) ^ 2 +
                (-x 0 * Real.sin θ + x 1 * Real.cos θ) ^ 2
            = (x 0 ^ 2 + x 1 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = x 0 ^ 2 + x 1 ^ 2 := by rw [h, mul_one]
      nlinarith [norm_nonneg (toLin x), norm_nonneg x] }

private noncomputable def coordHomeomorph (R : PlanarRect) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ) :=
  ((Homeomorph.subRight R.center).trans (rotEquiv R.angle).toHomeomorph).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toHomeomorph

private lemma coordHomeomorph_apply (R : PlanarRect) (x : EuclideanSpace ℝ (Fin 2)) :
    coordHomeomorph R x = ![inner ℝ (x - R.center) (dirVec R.angle),
      inner ℝ (x - R.center) (perpVec R.angle)] := by
  ext i
  fin_cases i <;> rfl

private lemma measurePreserving_coordHomeomorph (R : PlanarRect) :
    MeasurePreserving (coordHomeomorph R) volume volume := by
  have h1 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - R.center) volume volume :=
    measurePreserving_sub_right volume R.center
  have h2 : MeasurePreserving (rotEquiv R.angle) volume volume :=
    (rotEquiv R.angle).measurePreserving
  have h3 : MeasurePreserving (WithLp.ofLp (p := 2) (V := Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  exact h3.comp (h2.comp h1)

private lemma toSet_eq_preimage_coordHomeomorph (R : PlanarRect) :
    R.toSet = coordHomeomorph R ⁻¹'
      Set.univ.pi ![Set.Icc (-R.halfLength) R.halfLength,
        Set.Icc (-R.halfWidth) R.halfWidth] := by
  ext x
  simp only [mem_toSet_iff, mem_preimage, mem_univ_pi, coordHomeomorph_apply,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc, abs_le]

/-- The underlying set of a planar rectangle is compact. -/
lemma isCompact_toSet (R : PlanarRect) : IsCompact R.toSet := by
  rw [toSet_eq_preimage_coordHomeomorph, (coordHomeomorph R).isCompact_preimage]
  refine isCompact_univ_pi fun i ↦ ?_
  fin_cases i <;> exact isCompact_Icc

/-- Dilating a planar rectangle by `c ≥ 1` enlarges its underlying set. -/
lemma toSet_subset_dilate {c : ℝ} (hc : 1 ≤ c) (R : PlanarRect) :
    R.toSet ⊆ (R.dilate c (lt_of_lt_of_le zero_lt_one hc)).toSet := by
  intro x hx
  simp only [mem_toSet_iff, dilate_center, dilate_angle, dilate_halfLength,
    dilate_halfWidth] at hx ⊢
  exact ⟨hx.1.trans (le_mul_of_one_le_left R.halfLength_pos.le hc),
    hx.2.trans (le_mul_of_one_le_left R.halfWidth_pos.le hc)⟩

/-- Dilating a planar rectangle by `c > 1` places the original rectangle inside the interior
of the dilated rectangle. -/
lemma toSet_subset_interior_dilate {c : ℝ} (hc : 1 < c) (R : PlanarRect) :
    R.toSet ⊆ interior (R.dilate c (lt_trans zero_lt_one hc)).toSet := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | |inner ℝ (x - R.center) (dirVec R.angle)| < c * R.halfLength ∧
      |inner ℝ (x - R.center) (perpVec R.angle)| < c * R.halfWidth}
  have hU_open : IsOpen U := by
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        |inner ℝ (x - R.center) (dirVec R.angle)| :=
      continuous_abs.comp ((continuous_id.sub continuous_const).inner continuous_const)
    have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        |inner ℝ (x - R.center) (perpVec R.angle)| :=
      continuous_abs.comp ((continuous_id.sub continuous_const).inner continuous_const)
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  have hU_sub : U ⊆ (R.dilate c (lt_trans zero_lt_one hc)).toSet :=
    fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
  have hR_sub : R.toSet ⊆ U := fun _ hx ↦
    ⟨lt_of_le_of_lt hx.1 (lt_mul_of_one_lt_left R.halfLength_pos hc),
      lt_of_le_of_lt hx.2 (lt_mul_of_one_lt_left R.halfWidth_pos hc)⟩
  exact hR_sub.trans (interior_maximal hU_sub hU_open)

/-- The planar Lebesgue measure of a rectangle equals `4 * halfLength * halfWidth`. -/
theorem volume_toSet (R : PlanarRect) :
    volume R.toSet = ENNReal.ofReal (4 * R.halfLength * R.halfWidth) := by
  rw [toSet_eq_preimage_coordHomeomorph]
  let B : Set (Fin 2 → ℝ) :=
    Set.univ.pi ![Set.Icc (-R.halfLength) R.halfLength, Set.Icc (-R.halfWidth) R.halfWidth]
  have hB_meas : MeasurableSet B := by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    fin_cases i <;> exact measurableSet_Icc
  rw [(measurePreserving_coordHomeomorph R).measure_preimage hB_meas.nullMeasurableSet]
  rw [volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith [R.halfLength_pos])]
  congr 1
  ring

/-- Every planar rectangle has strictly positive Lebesgue measure. -/
lemma volume_toSet_pos (R : PlanarRect) : 0 < volume R.toSet := by
  rw [volume_toSet, ENNReal.ofReal_pos]
  exact mul_pos (mul_pos (by norm_num) R.halfLength_pos) R.halfWidth_pos

/-- Every planar rectangle has finite Lebesgue measure. -/
lemma volume_toSet_ne_top (R : PlanarRect) : volume R.toSet ≠ ⊤ := by
  rw [volume_toSet]
  exact ENNReal.ofReal_ne_top

/-- Scaling a planar rectangle by `c > 0` scales its planar Lebesgue measure by `c ^ 2`. -/
theorem volume_dilate (c : ℝ) (hc : 0 < c) (R : PlanarRect) :
    volume (R.dilate c hc).toSet = ENNReal.ofReal (c ^ 2) * volume R.toSet := by
  rw [volume_toSet, volume_toSet, dilate_halfLength, dilate_halfWidth,
    ← ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1
  ring

end PlanarRect

/-! ### Slope-to-angle parametrization -/

/-- Canonical angle in `[0, π) \ {π / 2}` corresponding to a real slope `s`. -/
noncomputable def slopeToAngle (s : ℝ) : ℝ :=
  if 0 ≤ s then Real.arctan s else Real.arctan s + Real.pi

lemma slopeToAngle_def (s : ℝ) :
    slopeToAngle s = if 0 ≤ s then Real.arctan s else Real.arctan s + Real.pi := by rfl

lemma slopeToAngle_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    slopeToAngle s = Real.arctan s := by
  simp [slopeToAngle_def, hs]

lemma slopeToAngle_of_neg {s : ℝ} (hs : s < 0) :
    slopeToAngle s = Real.arctan s + Real.pi := by
  simp [slopeToAngle_def, not_le.mpr hs]

/-- `slopeToAngle s` is always nonnegative. -/
lemma slopeToAngle_nonneg (s : ℝ) : 0 ≤ slopeToAngle s := by
  rw [slopeToAngle_def]
  split_ifs with hs
  · simpa [Real.arctan_zero] using Real.arctan_mono hs
  · linarith [Real.neg_pi_div_two_lt_arctan s, Real.pi_pos]

/-- `slopeToAngle s` is always strictly less than `π`. -/
lemma slopeToAngle_lt_pi (s : ℝ) : slopeToAngle s < Real.pi := by
  rw [slopeToAngle_def]
  split_ifs with hs
  · linarith [Real.arctan_lt_pi_div_two s, Real.pi_pos]
  · have hlt : Real.arctan s < Real.arctan 0 := Real.arctan_strictMono (not_le.mp hs)
    rw [Real.arctan_zero] at hlt
    linarith

/-- `slopeToAngle s` is never equal to `π / 2`. -/
@[simp] lemma slopeToAngle_ne_pi_div_two (s : ℝ) : slopeToAngle s ≠ Real.pi / 2 := by
  rw [slopeToAngle_def]
  split_ifs with hs
  · exact (Real.arctan_lt_pi_div_two s).ne
  · linarith [Real.neg_pi_div_two_lt_arctan s]

/-- Taking the tangent recovers the slope from `slopeToAngle`. -/
@[simp, grind =]
lemma tan_slopeToAngle (s : ℝ) : Real.tan (slopeToAngle s) = s := by
  rw [slopeToAngle_def]
  split_ifs with hs
  · exact Real.tan_arctan s
  · rw [Real.tan_add_pi, Real.tan_arctan]

/-- `slopeToAngle` is the left inverse of `Real.tan` on `[0, π) \ {π / 2}`. -/
lemma slopeToAngle_tan {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ < Real.pi) (hne : θ ≠ Real.pi / 2) :
    slopeToAngle (Real.tan θ) = θ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have htan_nonneg : 0 ≤ Real.tan θ :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 hlt.le
    rw [slopeToAngle_of_nonneg htan_nonneg]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hlt
  · have hsub_gt : -(Real.pi / 2) < θ - Real.pi := by linarith
    have hsub_lt : θ - Real.pi < 0 := by linarith
    have htan_eq : Real.tan θ = Real.tan (θ - Real.pi) := by
      have h := Real.tan_add_pi (θ - Real.pi)
      rw [sub_add_cancel] at h
      exact h
    have htan_neg : Real.tan θ < 0 := by
      rw [htan_eq]
      have hsin : Real.sin (θ - Real.pi) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt hsub_lt (by linarith [Real.pi_pos])
      have hcos : 0 < Real.cos (θ - Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨hsub_gt, by linarith [Real.pi_pos]⟩
      rw [Real.tan_eq_sin_div_cos]
      exact div_neg_of_neg_of_pos hsin hcos
    rw [slopeToAngle_of_neg htan_neg, htan_eq,
      Real.arctan_tan hsub_gt (by linarith [Real.pi_pos])]
    ring

/-- A planar rectangle has slope in `Ω` if and only if its angle lies in `slopeToAngle '' Ω`. -/
lemma hasSlopeIn_iff_angle_mem_slopeToAngle_image (R : PlanarRect) (Ω : Set ℝ) :
    R.HasSlopeIn Ω ↔ R.angle ∈ slopeToAngle '' Ω := by
  constructor
  · rintro ⟨hne, hmem⟩
    exact ⟨Real.tan R.angle, hmem, slopeToAngle_tan R.angle_nonneg R.angle_lt_pi hne⟩
  · rintro ⟨s, hs, hθ⟩
    rw [PlanarRect.hasSlopeIn_iff, ← hθ]
    exact ⟨slopeToAngle_ne_pi_div_two s, by rwa [tan_slopeToAngle]⟩

namespace PlanarRect

/-- Construct a planar rectangle with prescribed center, slope, half-length, and half-width. -/
noncomputable def ofSlope (c : EuclideanSpace ℝ (Fin 2)) (s hL hW : ℝ)
    (hW_pos : 0 < hW) (hWL : hW ≤ hL) : PlanarRect where
  center := c
  angle := slopeToAngle s
  halfLength := hL
  halfWidth := hW
  angle_nonneg := slopeToAngle_nonneg s
  angle_lt_pi := slopeToAngle_lt_pi s
  halfWidth_pos := hW_pos
  halfWidth_le_halfLength := hWL

@[simp, grind =] lemma ofSlope_center (c : EuclideanSpace ℝ (Fin 2)) (s hL hW : ℝ)
    (hW_pos : 0 < hW) (hWL : hW ≤ hL) : (ofSlope c s hL hW hW_pos hWL).center = c := by rfl

@[simp, grind =] lemma ofSlope_angle (c : EuclideanSpace ℝ (Fin 2)) (s hL hW : ℝ)
    (hW_pos : 0 < hW) (hWL : hW ≤ hL) :
    (ofSlope c s hL hW hW_pos hWL).angle = slopeToAngle s := by rfl

@[simp, grind =] lemma ofSlope_halfLength (c : EuclideanSpace ℝ (Fin 2)) (s hL hW : ℝ)
    (hW_pos : 0 < hW) (hWL : hW ≤ hL) : (ofSlope c s hL hW hW_pos hWL).halfLength = hL := by rfl

@[simp, grind =] lemma ofSlope_halfWidth (c : EuclideanSpace ℝ (Fin 2)) (s hL hW : ℝ)
    (hW_pos : 0 < hW) (hWL : hW ≤ hL) : (ofSlope c s hL hW hW_pos hWL).halfWidth = hW := by rfl

@[simp, grind =] lemma ofSlope_slope (c : EuclideanSpace ℝ (Fin 2)) (s hL hW : ℝ)
    (hW_pos : 0 < hW) (hWL : hW ≤ hL) :
    (ofSlope c s hL hW hW_pos hWL).slope = s := tan_slopeToAngle s

@[grind =]
lemma ofSlope_hasSlopeIn_iff (c : EuclideanSpace ℝ (Fin 2)) (s hL hW : ℝ)
    (hW_pos : 0 < hW) (hWL : hW ≤ hL) (Ω : Set ℝ) :
    (ofSlope c s hL hW hW_pos hWL).HasSlopeIn Ω ↔ s ∈ Ω := by
  simp [HasSlopeIn]

/-- A rectangle constructed by `ofSlope` with slope `s ∈ Ω` satisfies `HasSlopeIn Ω`. -/
lemma ofSlope_hasSlopeIn (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hL hW : ℝ)
    (hW_pos : 0 < hW) (hWL : hW ≤ hL) {Ω : Set ℝ} (hs : s ∈ Ω) :
    (ofSlope c s hL hW hW_pos hWL).HasSlopeIn Ω :=
  (ofSlope_hasSlopeIn_iff c s hL hW hW_pos hWL Ω).mpr hs

end PlanarRect

/-! ### Angle-based and slope-based directional maximal operators -/

/-- The uncentered planar directional maximal operator associated with a set of angles `Θ`. -/
noncomputable def directionalMaximalAngleOp (Θ : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨆ (R : PlanarRect) (_ : R.angle ∈ Θ) (_ : x ∈ R.toSet),
    (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ

/-- The uncentered planar directional maximal operator associated with a set of slopes `Ω`. -/
noncomputable def directionalMaximalOp (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨆ (R : PlanarRect) (_ : R.HasSlopeIn Ω) (_ : x ∈ R.toSet),
    (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ

lemma directionalMaximalAngleOp_def (Θ : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOp Θ f x =
      ⨆ (R : PlanarRect) (_ : R.angle ∈ Θ) (_ : x ∈ R.toSet),
        (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ := by rfl

lemma directionalMaximalOp_def (Ω : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOp Ω f x =
      ⨆ (R : PlanarRect) (_ : R.HasSlopeIn Ω) (_ : x ∈ R.toSet),
        (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ := by rfl

/-- The slope-based directional maximal operator equals the angle-based operator for
`slopeToAngle '' Ω`. -/
lemma directionalMaximalOp_eq_angleOp (Ω : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOp Ω f x = directionalMaximalAngleOp (slopeToAngle '' Ω) f x := by
  simp only [directionalMaximalOp, directionalMaximalAngleOp,
    hasSlopeIn_iff_angle_mem_slopeToAngle_image]

/-- Lower bound for `directionalMaximalAngleOp` by the average over any admissible rectangle
containing `x`. -/
lemma avg_le_directionalMaximalAngleOp {Θ : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R : PlanarRect} (hθ : R.angle ∈ Θ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ R.toSet) :
    (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ ≤ directionalMaximalAngleOp Θ f x :=
  le_iSup_of_le R (le_iSup_of_le hθ (le_iSup_of_le hx le_rfl))

/-- Lower bound for `directionalMaximalOp` by the average over any admissible rectangle
containing `x`. -/
lemma avg_le_directionalMaximalOp {Ω : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R : PlanarRect} (hR : R.HasSlopeIn Ω) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ R.toSet) :
    (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ ≤ directionalMaximalOp Ω f x :=
  le_iSup_of_le R (le_iSup_of_le hR (le_iSup_of_le hx le_rfl))

lemma directionalMaximalAngleOp_le_iff {Θ : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {C : ℝ≥0∞} :
    directionalMaximalAngleOp Θ f x ≤ C ↔
      ∀ R : PlanarRect, R.angle ∈ Θ → x ∈ R.toSet →
        (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ ≤ C := by
  simp only [directionalMaximalAngleOp, iSup_le_iff]

lemma directionalMaximalOp_le_iff {Ω : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {C : ℝ≥0∞} :
    directionalMaximalOp Ω f x ≤ C ↔
      ∀ R : PlanarRect, R.HasSlopeIn Ω → x ∈ R.toSet →
        (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ ≤ C := by
  simp only [directionalMaximalOp, iSup_le_iff]

/-- Monotonicity of `directionalMaximalAngleOp` with respect to the angle set. -/
lemma directionalMaximalAngleOp_mono_angles {Θ₁ Θ₂ : Set ℝ} (h : Θ₁ ⊆ Θ₂)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOp Θ₁ f x ≤ directionalMaximalAngleOp Θ₂ f x :=
  directionalMaximalAngleOp_le_iff.mpr fun _ hθ hx ↦
    avg_le_directionalMaximalAngleOp (h hθ) hx

/-- Monotonicity of `directionalMaximalOp` with respect to the slope set. -/
lemma directionalMaximalOp_mono_slopes {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOp Ω₁ f x ≤ directionalMaximalOp Ω₂ f x := by
  rw [directionalMaximalOp_eq_angleOp, directionalMaximalOp_eq_angleOp]
  exact directionalMaximalAngleOp_mono_angles (image_mono h) f x

/-- Monotonicity of `directionalMaximalAngleOp` with respect to the function's pointwise norm. -/
lemma directionalMaximalAngleOp_mono_fun {Θ : Set ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOp Θ f x ≤ directionalMaximalAngleOp Θ g x :=
  directionalMaximalAngleOp_le_iff.mpr fun _ hθ hx ↦
    (mul_le_mul_right (lintegral_mono h) _).trans (avg_le_directionalMaximalAngleOp hθ hx)

/-- Monotonicity of `directionalMaximalOp` with respect to the function's pointwise norm. -/
lemma directionalMaximalOp_mono_fun {Ω : Set ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOp Ω f x ≤ directionalMaximalOp Ω g x := by
  rw [directionalMaximalOp_eq_angleOp, directionalMaximalOp_eq_angleOp]
  exact directionalMaximalAngleOp_mono_fun h x

@[simp]
lemma directionalMaximalAngleOp_zero (Θ : Set ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOp Θ 0 x = 0 := by
  simp [directionalMaximalAngleOp]

@[simp]
lemma directionalMaximalOp_zero (Ω : Set ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOp Ω 0 x = 0 := by
  simp [directionalMaximalOp]

@[simp]
lemma directionalMaximalAngleOp_empty (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOp ∅ f x = 0 := by
  simp [directionalMaximalAngleOp]

@[simp]
lemma directionalMaximalOp_empty (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOp ∅ f x = 0 := by
  simp [directionalMaximalOp, PlanarRect.HasSlopeIn]

/-- The angle-based directional maximal function of any indicator `X.indicator 1` is at most `1`. -/
lemma directionalMaximalAngleOp_indicator_one_le (Θ : Set ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOp Θ (X.indicator 1) x ≤ 1 := by
  rw [directionalMaximalAngleOp_le_iff]
  intro R _ _
  have hint : ∫⁻ y in R.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ ≤
      volume R.toSet := by
    calc ∫⁻ y in R.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ
        ≤ ∫⁻ _ in R.toSet, (1 : ℝ≥0∞) := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ X <;> simp [hy]
      _ = volume R.toSet := by simp
  calc (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ
      ≤ (volume R.toSet)⁻¹ * volume R.toSet := mul_le_mul_right hint _
    _ = 1 := ENNReal.inv_mul_cancel R.volume_toSet_pos.ne' R.volume_toSet_ne_top

/-- The slope-based directional maximal function of any indicator `X.indicator 1` is at most `1`. -/
lemma directionalMaximalOp_indicator_one_le (Ω : Set ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOp Ω (X.indicator 1) x ≤ 1 := by
  rw [directionalMaximalOp_eq_angleOp]
  exact directionalMaximalAngleOp_indicator_one_le (slopeToAngle '' Ω) X x

/-- Every strict superlevel set of `directionalMaximalAngleOp Θ f` is open. -/
theorem isOpen_lt_directionalMaximalAngleOp (Θ : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ≥0∞) :
    IsOpen {x | t < directionalMaximalAngleOp Θ f x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_ofPred_eq, directionalMaximalAngleOp, lt_iSup_iff] at hx
  rcases hx with ⟨R, hθ, hxR, htA⟩
  set A : ℝ≥0∞ := (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ
  have ht_ne_top : t ≠ ⊤ := ne_top_of_lt htA
  have hchoose : ∃ c : ℝ, 1 < c ∧ t < (ENNReal.ofReal (c ^ 2))⁻¹ * A := by
    by_cases hA_top : A = ⊤
    · refine ⟨2, by norm_num, ?_⟩
      have h4_ne_zero : (ENNReal.ofReal ((2 : ℝ) ^ 2))⁻¹ ≠ 0 := by
        simp [ENNReal.inv_eq_zero]
      rw [hA_top, ENNReal.mul_top h4_ne_zero]
      exact lt_top_iff_ne_top.mpr ht_ne_top
    · have ht_lt_A : t.toReal < A.toReal := ENNReal.toReal_strict_mono hA_top htA
      let m : ℝ := (t.toReal + A.toReal) / 2
      have hm_pos : 0 < m := by
        dsimp only [m]; linarith [ENNReal.toReal_nonneg (a := t)]
      have htm : t.toReal < m := by dsimp only [m]; linarith
      have hmA : m < A.toReal := by dsimp only [m]; linarith
      let r : ℝ := A.toReal / m
      have hr_gt_one : 1 < r := (one_lt_div hm_pos).mpr hmA
      let c : ℝ := Real.sqrt r
      have hc_gt_one : 1 < c := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one hr_gt_one
      have hc_sq : c ^ 2 = r := Real.sq_sqrt (le_trans zero_le_one hr_gt_one.le)
      have hc2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (c ^ 2) :=
        ENNReal.ofReal_pos.mpr (by rw [hc_sq]; linarith)
      refine ⟨c, hc_gt_one, ?_⟩
      have hmul : t * ENNReal.ofReal (c ^ 2) < A := by
        rw [← ENNReal.ofReal_toReal ht_ne_top, ← ENNReal.ofReal_toReal hA_top,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := t)])]
        rw [hc_sq]
        have hmr : m * r = A.toReal := mul_div_cancel₀ A.toReal hm_pos.ne'
        nlinarith [mul_lt_mul_of_pos_right htm (lt_trans zero_lt_one hr_gt_one)]
      have hinv : ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal (c ^ 2))⁻¹ = 1 :=
        ENNReal.mul_inv_cancel hc2_pos.ne' ENNReal.ofReal_ne_top
      have hlt' : t * ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal (c ^ 2))⁻¹ <
          A * (ENNReal.ofReal (c ^ 2))⁻¹ :=
        ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
          (ENNReal.inv_ne_top.mpr hc2_pos.ne') hmul
      rwa [mul_assoc, hinv, mul_one, mul_comm A] at hlt'
  rcases hchoose with ⟨c, hc1, htc⟩
  have hc0 : 0 < c := lt_trans zero_lt_one hc1
  let R' := R.dilate c hc0
  have hx_mem : x ∈ interior R'.toSet := R.toSet_subset_interior_dilate hc1 hxR
  refine Filter.mem_of_superset (isOpen_interior.mem_nhds hx_mem) ?_
  intro z hz
  have hzR' : z ∈ R'.toSet := interior_subset hz
  have hsub : R.toSet ⊆ R'.toSet := R.toSet_subset_dilate hc1.le
  have hc2_ne_zero : ENNReal.ofReal (c ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc0)).ne'
  have havg : (ENNReal.ofReal (c ^ 2))⁻¹ * A ≤
      (volume R'.toSet)⁻¹ * ∫⁻ y in R'.toSet, ‖f y‖ₑ := by
    rw [PlanarRect.volume_dilate c hc0 R,
      ENNReal.mul_inv (Or.inl hc2_ne_zero) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (lintegral_mono_set hsub) _) _
  exact lt_of_lt_of_le (lt_of_lt_of_le htc havg)
    (avg_le_directionalMaximalAngleOp (R := R') (by simpa [R'] using hθ) hzR')

/-- The angle-based planar directional maximal operator is Borel measurable for every function
`f : EuclideanSpace ℝ (Fin 2) → ℝ`. -/
theorem measurable_directionalMaximalAngleOp (Θ : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Measurable (directionalMaximalAngleOp Θ f) :=
  measurable_of_Ioi fun t ↦ (isOpen_lt_directionalMaximalAngleOp Θ f t).measurableSet

/-- The slope-based planar directional maximal operator is Borel measurable for every function
`f : EuclideanSpace ℝ (Fin 2) → ℝ`. -/
theorem measurable_directionalMaximalOp (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Measurable (directionalMaximalOp Ω f) := by
  have h : directionalMaximalOp Ω f = directionalMaximalAngleOp (slopeToAngle '' Ω) f :=
    funext (directionalMaximalOp_eq_angleOp Ω f)
  rw [h]
  exact measurable_directionalMaximalAngleOp (slopeToAngle '' Ω) f

/-! ### `L^p` operator norm and boundedness -/

/-- The `L^p` operator norm of the angle-based directional maximal operator. -/
noncomputable def directionalMaximalAngleLpNorm (Θ : Set ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
    eLpNorm (directionalMaximalAngleOp Θ f) p volume / eLpNorm f p volume

/-- The `L^p` operator norm of the slope-based directional maximal operator. -/
noncomputable def directionalMaximalLpNorm (Ω : Set ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
    eLpNorm (directionalMaximalOp Ω f) p volume / eLpNorm f p volume

lemma directionalMaximalAngleLpNorm_def (Θ : Set ℝ) (p : ℝ≥0∞) :
    directionalMaximalAngleLpNorm Θ p =
      ⨆ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
        eLpNorm (directionalMaximalAngleOp Θ f) p volume / eLpNorm f p volume := by rfl

lemma directionalMaximalLpNorm_def (Ω : Set ℝ) (p : ℝ≥0∞) :
    directionalMaximalLpNorm Ω p =
      ⨆ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
        eLpNorm (directionalMaximalOp Ω f) p volume / eLpNorm f p volume := by rfl

/-- The slope-based `L^p` norm equals the angle-based `L^p` norm on `slopeToAngle '' Ω`. -/
lemma directionalMaximalLpNorm_eq_angleLpNorm (Ω : Set ℝ) (p : ℝ≥0∞) :
    directionalMaximalLpNorm Ω p = directionalMaximalAngleLpNorm (slopeToAngle '' Ω) p := by
  simp only [directionalMaximalLpNorm, directionalMaximalAngleLpNorm]
  congr 1; ext f
  have h : directionalMaximalOp Ω f = directionalMaximalAngleOp (slopeToAngle '' Ω) f :=
    funext (directionalMaximalOp_eq_angleOp Ω f)
  rw [h]

/-- Predicate expressing `L^p` boundedness of the angle-based directional maximal operator. -/
def IsDirectionalMaximalAngleBounded (Θ : Set ℝ) (p : ℝ≥0∞) : Prop :=
  directionalMaximalAngleLpNorm Θ p < ⊤

/-- Predicate expressing `L^p` boundedness of the slope-based directional maximal operator. -/
def IsDirectionalMaximalBounded (Ω : Set ℝ) (p : ℝ≥0∞) : Prop :=
  directionalMaximalLpNorm Ω p < ⊤

lemma isDirectionalMaximalAngleBounded_iff (Θ : Set ℝ) (p : ℝ≥0∞) :
    IsDirectionalMaximalAngleBounded Θ p ↔ directionalMaximalAngleLpNorm Θ p < ⊤ := by rfl

lemma isDirectionalMaximalBounded_iff (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsDirectionalMaximalBounded Ω p ↔ directionalMaximalLpNorm Ω p < ⊤ := by rfl

/-- `L^p` boundedness of the slope-based operator is equivalent to `L^p` boundedness of the
angle-based operator on `slopeToAngle '' Ω`. -/
lemma isDirectionalMaximalBounded_iff_angleBounded (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsDirectionalMaximalBounded Ω p ↔ IsDirectionalMaximalAngleBounded (slopeToAngle '' Ω) p := by
  rw [IsDirectionalMaximalBounded, IsDirectionalMaximalAngleBounded,
    directionalMaximalLpNorm_eq_angleLpNorm]

/-- Monotonicity of `directionalMaximalAngleLpNorm` with respect to the angle set. -/
lemma directionalMaximalAngleLpNorm_mono {Θ₁ Θ₂ : Set ℝ} (h : Θ₁ ⊆ Θ₂) (p : ℝ≥0∞) :
    directionalMaximalAngleLpNorm Θ₁ p ≤ directionalMaximalAngleLpNorm Θ₂ p := by
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
  refine le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne ?_))
  gcongr
  exact eLpNorm_mono_eNorm (measurable_directionalMaximalAngleOp Θ₁ f).aestronglyMeasurable
    fun x ↦ directionalMaximalAngleOp_mono_angles h f x

/-- Monotonicity of `directionalMaximalLpNorm` with respect to the slope set. -/
lemma directionalMaximalLpNorm_mono_slopes {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂) (p : ℝ≥0∞) :
    directionalMaximalLpNorm Ω₁ p ≤ directionalMaximalLpNorm Ω₂ p := by
  rw [directionalMaximalLpNorm_eq_angleLpNorm, directionalMaximalLpNorm_eq_angleLpNorm]
  exact directionalMaximalAngleLpNorm_mono (image_mono h) p

@[simp]
lemma directionalMaximalAngleLpNorm_empty (p : ℝ≥0∞) :
    directionalMaximalAngleLpNorm ∅ p = 0 := by
  rw [directionalMaximalAngleLpNorm_def]
  refine le_antisymm (iSup_le fun f ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_) bot_le
  have hf0 : directionalMaximalAngleOp ∅ f = 0 := funext (directionalMaximalAngleOp_empty f)
  simp [hf0]

@[simp]
lemma directionalMaximalLpNorm_empty (p : ℝ≥0∞) :
    directionalMaximalLpNorm ∅ p = 0 := by
  rw [directionalMaximalLpNorm_eq_angleLpNorm, image_empty, directionalMaximalAngleLpNorm_empty]

lemma isDirectionalMaximalAngleBounded_empty (p : ℝ≥0∞) :
    IsDirectionalMaximalAngleBounded ∅ p := by simp [IsDirectionalMaximalAngleBounded]

lemma isDirectionalMaximalBounded_empty (p : ℝ≥0∞) :
    IsDirectionalMaximalBounded ∅ p := by simp [IsDirectionalMaximalBounded]

/-- Chebyshev level-set lower bound for `directionalMaximalAngleLpNorm` tested on the indicator
of a measurable set `X` with `0 < volume X < ⊤`, valid for every threshold `t : ℝ≥0∞`. -/
theorem le_directionalMaximalAngleLpNorm_pow_of_levelSet {Θ : Set ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX : MeasurableSet X) (hX_pos : 0 < volume X) (hX_ne_top : volume X ≠ ⊤)
    (t : ℝ≥0∞) :
    t ^ p.toReal *
        (volume {x | t < directionalMaximalAngleOp Θ (X.indicator 1) x} / volume X) ≤
      (directionalMaximalAngleLpNorm Θ p) ^ p.toReal := by
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := X.indicator 1
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hnorm_f : eLpNorm f p volume = (volume X) ^ (1 / p.toReal) := by
    have h := eLpNorm_indicator_const (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (s := X) (c := (1 : ℝ)) hX.nullMeasurableSet hp0 hp_top
    simpa [f, Pi.one_def] using h
  have hf_mem : MemLp f p volume := by
    rw [MemLp, hnorm_f]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hX_ne_top
  have hf_ne_zero : eLpNorm f p volume ≠ 0 := by
    rw [hnorm_f]
    exact (ENNReal.rpow_pos hX_pos hX_ne_top).ne'
  have hle_op : eLpNorm (directionalMaximalAngleOp Θ f) p volume / eLpNorm f p volume ≤
      directionalMaximalAngleLpNorm Θ p :=
    le_iSup_of_le f (le_iSup_of_le hf_mem (le_iSup_of_le hf_ne_zero le_rfl))
  have hpow_f : (eLpNorm f p volume) ^ p.toReal = volume X := by
    rw [hnorm_f, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hcheb : t ^ p.toReal * volume {x | t < directionalMaximalAngleOp Θ f x} ≤
      (eLpNorm (directionalMaximalAngleOp Θ f) p volume) ^ p.toReal := by
    calc t ^ p.toReal * volume {x | t < directionalMaximalAngleOp Θ f x}
        ≤ t ^ p.toReal * volume {x | t ≤ ‖directionalMaximalAngleOp Θ f x‖ₑ} := by
          gcongr
          exact fun hx ↦ le_of_lt hx
      _ ≤ (eLpNorm (directionalMaximalAngleOp Θ f) p volume) ^ p.toReal :=
          mul_meas_ge_le_pow_eLpNorm' volume hp0 hp_top t
  calc t ^ p.toReal * (volume {x | t < directionalMaximalAngleOp Θ f x} / volume X)
      = (t ^ p.toReal * volume {x | t < directionalMaximalAngleOp Θ f x}) / volume X := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]
    _ ≤ (eLpNorm (directionalMaximalAngleOp Θ f) p volume) ^ p.toReal / volume X :=
        ENNReal.div_le_div_right hcheb (volume X)
    _ = (eLpNorm (directionalMaximalAngleOp Θ f) p volume / eLpNorm f p volume) ^ p.toReal := by
        rw [ENNReal.div_rpow_of_nonneg _ _ hp_pos.le, hpow_f]
    _ ≤ (directionalMaximalAngleLpNorm Θ p) ^ p.toReal :=
        ENNReal.rpow_le_rpow hle_op hp_pos.le

/-- Chebyshev level-set lower bound for `directionalMaximalLpNorm` tested on the indicator
of a measurable set `X` with `0 < volume X < ⊤`, valid for every threshold `t : ℝ≥0∞`. -/
theorem le_directionalMaximalLpNorm_pow_of_levelSet {Ω : Set ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX : MeasurableSet X) (hX_pos : 0 < volume X) (hX_ne_top : volume X ≠ ⊤)
    (t : ℝ≥0∞) :
    t ^ p.toReal *
        (volume {x | t < directionalMaximalOp Ω (X.indicator 1) x} / volume X) ≤
      (directionalMaximalLpNorm Ω p) ^ p.toReal := by
  rw [directionalMaximalLpNorm_eq_angleLpNorm]
  have hset : {x | t < directionalMaximalOp Ω (X.indicator 1) x} =
      {x | t < directionalMaximalAngleOp (slopeToAngle '' Ω) (X.indicator 1) x} := by
    ext x
    simp only [mem_ofPred_eq, directionalMaximalOp_eq_angleOp]
  rw [hset]
  exact le_directionalMaximalAngleLpNorm_pow_of_levelSet hp0 hp_top hX hX_pos hX_ne_top t

/-! ### Kakeya blows and `L^p` unboundedness -/

/-- An angle set `Θ` admits Kakeya blows if finite collections of rectangles with angles in `Θ`
achieve arbitrarily large measure expansion under concentric dilation by factor `4`. -/
def HasKakeyaBlowAngle (Θ : Set ℝ) : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ (I : Finset PlanarRect),
      (∀ R ∈ I, R.angle ∈ Θ) ∧
      0 < volume (⋃ R ∈ I, R.toSet) ∧
      ENNReal.ofReal A * volume (⋃ R ∈ I, R.toSet) ≤
        volume (⋃ R ∈ I, (R.dilate 4 (by norm_num)).toSet)

/-- A slope set `Ω` admits Kakeya blows if finite collections of rectangles with slopes in `Ω`
achieve arbitrarily large measure expansion under concentric dilation by factor `4`. -/
def HasKakeyaBlow (Ω : Set ℝ) : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ (I : Finset PlanarRect),
      (∀ R ∈ I, R.HasSlopeIn Ω) ∧
      0 < volume (⋃ R ∈ I, R.toSet) ∧
      ENNReal.ofReal A * volume (⋃ R ∈ I, R.toSet) ≤
        volume (⋃ R ∈ I, (R.dilate 4 (by norm_num)).toSet)

/-- Existence of Kakeya blows for a slope set `Ω` is equivalent to existence of Kakeya blows for
the corresponding angle set `slopeToAngle '' Ω`. -/
lemma hasKakeyaBlow_iff_angle (Ω : Set ℝ) :
    HasKakeyaBlow Ω ↔ HasKakeyaBlowAngle (slopeToAngle '' Ω) := by
  simp only [HasKakeyaBlow, HasKakeyaBlowAngle, hasSlopeIn_iff_angle_mem_slopeToAngle_image]

/-- If an angle set `Θ` admits Kakeya blows, then the directional maximal operator along `Θ` is
not bounded on `L^p` for any `1 < p < ∞`. -/
theorem HasKakeyaBlowAngle.not_isDirectionalMaximalAngleBounded {Θ : Set ℝ}
    (hK : HasKakeyaBlowAngle Θ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p < ⊤) :
    ¬ IsDirectionalMaximalAngleBounded Θ p := by
  intro hB
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
  have hp_ne_top : p ≠ ⊤ := hp_top.ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_ne_top
  set M : ℝ≥0∞ := directionalMaximalAngleLpNorm Θ p
  have hM_lt_top : M < ⊤ := hB
  have hMpow_ne_top : M ^ p.toReal ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hM_lt_top.ne).ne
  set tReal : ℝ := (1 / 32 : ℝ)
  set t : ℝ≥0∞ := ENNReal.ofReal tReal
  have htReal_pos : 0 < tReal := by positivity
  have htpow_pos : 0 < tReal ^ p.toReal := Real.rpow_pos_of_pos htReal_pos p.toReal
  set A : ℝ := (M ^ p.toReal).toReal / (tReal ^ p.toReal) + 1
  have hA_pos : 0 < A := by
    have hnonneg : 0 ≤ (M ^ p.toReal).toReal / (tReal ^ p.toReal) :=
      div_nonneg ENNReal.toReal_nonneg htpow_pos.le
    linarith
  rcases hK A hA_pos with ⟨I, hI_ang, hX_pos, hblow⟩
  set X : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ R ∈ I, R.toSet
  set Y : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ R ∈ I, (R.dilate 4 (by norm_num)).toSet
  have hX_meas : MeasurableSet X :=
    Finset.measurableSet_biUnion I fun R _ ↦ R.measurableSet_toSet
  have hX_ne_top : volume X ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le I fun R ↦ R.toSet)
    exact (ENNReal.sum_lt_top.mpr fun R _ ↦ lt_top_iff_ne_top.mpr R.volume_toSet_ne_top).ne
  have hY_sub : Y ⊆ {x | t < directionalMaximalAngleOp Θ (X.indicator 1) x} := by
    intro x hx
    simp only [Y, mem_iUnion] at hx
    rcases hx with ⟨R, hRI, hxR'⟩
    let R' := R.dilate 4 (by norm_num)
    have hR_sub_R' : R.toSet ⊆ R'.toSet := R.toSet_subset_dilate (by norm_num)
    have hR_sub_X : R.toSet ⊆ X := subset_biUnion_of_mem (u := fun R : PlanarRect ↦ R.toSet) hRI
    have hint_ge : volume R.toSet ≤
        ∫⁻ y in R'.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ := by
      calc volume R.toSet
          = ∫⁻ _ in R.toSet, (1 : ℝ≥0∞) := by simp
        _ = ∫⁻ y in R.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ := by
            refine setLIntegral_congr_fun R.measurableSet_toSet fun y hy ↦ ?_
            simp [hR_sub_X hy]
        _ ≤ ∫⁻ y in R'.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ :=
            lintegral_mono_set hR_sub_R'
    have h16_ne_zero : ENNReal.ofReal ((4 : ℝ) ^ 2) ≠ 0 := by simp
    have havg_ge : (ENNReal.ofReal ((4 : ℝ) ^ 2))⁻¹ ≤
        (volume R'.toSet)⁻¹ *
          ∫⁻ y in R'.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ := by
      calc (ENNReal.ofReal ((4 : ℝ) ^ 2))⁻¹
          = (ENNReal.ofReal ((4 : ℝ) ^ 2))⁻¹ * ((volume R.toSet)⁻¹ * volume R.toSet) := by
              rw [ENNReal.inv_mul_cancel R.volume_toSet_pos.ne' R.volume_toSet_ne_top, mul_one]
        _ = (volume R'.toSet)⁻¹ * volume R.toSet := by
              rw [PlanarRect.volume_dilate 4 (by norm_num) R,
                ENNReal.mul_inv (Or.inl h16_ne_zero) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
        _ ≤ (volume R'.toSet)⁻¹ *
              ∫⁻ y in R'.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ :=
              mul_le_mul_right hint_ge _
    have ht_lt_16 : t < (ENNReal.ofReal ((4 : ℝ) ^ 2))⁻¹ := by
      have h16 : (ENNReal.ofReal ((4 : ℝ) ^ 2))⁻¹ = ENNReal.ofReal (1 / 16 : ℝ) := by
        rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [h16]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num [tReal])
    exact lt_of_lt_of_le (lt_of_lt_of_le ht_lt_16 havg_ge)
      (avg_le_directionalMaximalAngleOp (R := R') (by simpa [R'] using hI_ang R hRI) hxR')
  have hA_le_ratio : ENNReal.ofReal A ≤ volume Y / volume X :=
    (ENNReal.le_div_iff_mul_le (Or.inl hX_pos.ne') (Or.inl hX_ne_top)).mpr hblow
  have hcheb := le_directionalMaximalAngleLpNorm_pow_of_levelSet (Θ := Θ)
    hp0 hp_ne_top hX_meas hX_pos hX_ne_top t
  have hbound : t ^ p.toReal * ENNReal.ofReal A ≤ M ^ p.toReal := by
    calc t ^ p.toReal * ENNReal.ofReal A
        ≤ t ^ p.toReal * (volume Y / volume X) := mul_le_mul_right hA_le_ratio _
      _ ≤ t ^ p.toReal *
            (volume {x | t < directionalMaximalAngleOp Θ (X.indicator 1) x} / volume X) :=
          mul_le_mul_right (ENNReal.div_le_div_right (measure_mono hY_sub) _) _
      _ ≤ M ^ p.toReal := hcheb
  have hstrict : M ^ p.toReal < t ^ p.toReal * ENNReal.ofReal A := by
    have htpow : t ^ p.toReal = ENNReal.ofReal (tReal ^ p.toReal) :=
      ENNReal.ofReal_rpow_of_pos htReal_pos
    rw [htpow, ← ENNReal.ofReal_mul htpow_pos.le, ← ENNReal.ofReal_toReal hMpow_ne_top,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos htpow_pos hA_pos)]
    have hcalc : tReal ^ p.toReal * A = (M ^ p.toReal).toReal + tReal ^ p.toReal := by
      simp only [A, mul_add, mul_div_cancel₀ _ htpow_pos.ne', mul_one]
    linarith
  exact not_lt_of_ge hbound hstrict

/-- If a slope set `Ω` admits Kakeya blows, then the directional maximal operator along `Ω` is
not bounded on `L^p` for any `1 < p < ∞`. -/
theorem HasKakeyaBlow.not_isDirectionalMaximalBounded {Ω : Set ℝ}
    (hK : HasKakeyaBlow Ω) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p < ⊤) :
    ¬ IsDirectionalMaximalBounded Ω p := by
  rw [isDirectionalMaximalBounded_iff_angleBounded]
  exact ((hasKakeyaBlow_iff_angle Ω).mp hK).not_isDirectionalMaximalAngleBounded hp1 hp_top

end MeasureTheory
