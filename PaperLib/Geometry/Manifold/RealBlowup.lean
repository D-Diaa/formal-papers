module

public import PaperLib.Geometry.Manifold.CornerDefiningFunction
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Japanese Brackets, Radial Compactification, Real Blow-Ups, and Interior b-Maps

Geometric foundations for manifolds with corners, radial compactification of normed and
inner-product spaces, real polar and half-space blow-ups, joint boundary defining functions, and
interior b-maps:

1. **Japanese bracket**: defines `japaneseBracket x = √(1 + ‖x‖ ^ 2)` on seminormed additive
   commutative groups, establishes two-sided comparability with `1 + ‖x‖`, evenness, continuity,
   and `C^∞` smoothness on real inner-product spaces.
2. **Smooth radial compactification**: constructs the explicit radial compactification map
   `radialCompactMap x = (1 + ⟨x⟩)⁻¹ • x` onto the open unit ball `Metric.ball 0 1`, its explicit
   inverse `radialCompactInv y = (2 / (1 - ‖y‖ ^ 2)) • y`, the homeomorphism
   `radialCompactHomeomorph : E ≃ₜ Metric.ball (0 : E) 1`, the compact closure
   `RadialCompactification E = Metric.closedBall 0 1`, and the smooth boundary defining function
   `radialCompactBdf y = (1 - ‖y‖ ^ 2) / 2` with nonvanishing Fréchet differential on the unit
   sphere, connecting directly to `IsLocalBoundaryDefiningFunction`.
3. **Concrete real polar and half-space origin blow-ups**: defines `PolarBlowup E` (`[E; {0}]`)
   with blow-down `polarBlowdown` and front face `polarFrontFace E ≃ Metric.sphere 0 1`, proves
   the exact interior bijection
   `polarInteriorEquiv : {p : PolarBlowup E // 0 < p.1.1} ≃ {x // x ≠ 0}`, and constructs the
   half-space origin blow-up `HalfSpaceOriginBlowup n` with front face `{r = 0}`, lifted side face
   `{ω₀ = 0}`, and canonical total boundary defining function factorization
   `halfSpaceTotalBdf p = p.1.1 * (p.1.2 : EuclideanSpace ℝ (Fin (n + 1))) 0`.
4. **Joint boundary defining functions and interior b-maps**: defines `jointDefiningFunction` as a
   finite product of defining functions with nonnegativity, zero-locus, positivity, and smoothness
   theorems, defines `IsInteriorBMap`, `IsSimpleBMap`, and `IsBFibrationExponent` on arbitrary
   `ModelWithCorners ℝ E H`, proves `isInteriorBMap_id` (whose Kronecker exponent matrix is both
   simple and a b-fibration exponent), and proves closure under composition `IsInteriorBMap.comp`
   with matrix-product exponents.

## Main declarations

- `ManifoldCorner.japaneseBracket`, `ManifoldCorner.one_le_japaneseBracket`,
  `ManifoldCorner.japaneseBracket_pos`, `ManifoldCorner.norm_lt_japaneseBracket`,
  `ManifoldCorner.japaneseBracket_zero`, `ManifoldCorner.japaneseBracket_sq`,
  `ManifoldCorner.japaneseBracket_le_one_add_norm`,
  `ManifoldCorner.one_add_norm_le_sqrt_two_mul_japaneseBracket`,
  `ManifoldCorner.japaneseBracket_neg`, `ManifoldCorner.contDiff_japaneseBracket`.
- `ManifoldCorner.radialCompactMap`, `ManifoldCorner.radialCompactInv`,
  `ManifoldCorner.radialCompactBdf`, `ManifoldCorner.RadialCompactification`,
  `ManifoldCorner.norm_radialCompactMap_sq`, `ManifoldCorner.norm_radialCompactMap_lt_one`,
  `ManifoldCorner.radialCompactBdf_radialCompactMap`,
  `ManifoldCorner.radialCompactInv_radialCompactMap`,
  `ManifoldCorner.radialCompactMap_radialCompactInv`, `ManifoldCorner.radialCompactEquiv`,
  `ManifoldCorner.radialCompactHomeomorph`,
  `ManifoldCorner.radialCompactBdf_nonneg_of_mem_closedBall`,
  `ManifoldCorner.radialCompactBdf_eq_zero_iff_mem_sphere`,
  `ManifoldCorner.radialCompactBdf_pos_of_mem_ball`, `ManifoldCorner.contDiff_radialCompactBdf`,
  `ManifoldCorner.fderiv_radialCompactBdf_ne_zero_of_mem_sphere`,
  `ManifoldCorner.isLocalBoundaryDefiningFunction_radialCompactBdf`.
- `ManifoldCorner.PolarBlowup`, `ManifoldCorner.polarBlowdown`, `ManifoldCorner.polarFrontFace`,
  `ManifoldCorner.polarFrontFaceEquiv`, `ManifoldCorner.polarBlowdown_eq_zero_iff`,
  `ManifoldCorner.polarInteriorEquiv`, `ManifoldCorner.HalfSpaceOriginBlowup`,
  `ManifoldCorner.halfSpaceBlowdown`, `ManifoldCorner.halfSpaceFrontFace`,
  `ManifoldCorner.halfSpaceSideFace`, `ManifoldCorner.halfSpaceTotalBdf`,
  `ManifoldCorner.halfSpaceTotalBdf_eq_mul`, `ManifoldCorner.halfSpaceTotalBdf_nonneg`,
  `ManifoldCorner.halfSpaceTotalBdf_eq_zero_iff`, `ManifoldCorner.halfSpaceBlowdown_zero_nonneg`.
- `ManifoldCorner.jointDefiningFunction`, `ManifoldCorner.jointDefiningFunction_nonneg`,
  `ManifoldCorner.jointDefiningFunction_eq_zero_iff`, `ManifoldCorner.jointDefiningFunction_pos`,
  `ManifoldCorner.contMDiff_jointDefiningFunction`, `ManifoldCorner.IsInteriorBMap`,
  `ManifoldCorner.IsSimpleBMap`, `ManifoldCorner.IsBFibrationExponent`,
  `ManifoldCorner.isInteriorBMap_id`, `ManifoldCorner.IsInteriorBMap.comp`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace ManifoldCorner

/-! ### 1. Japanese Bracket -/

section JapaneseBracket

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The **Japanese bracket** `⟨x⟩ = √(1 + ‖x‖ ^ 2)` on a seminormed additive group. -/
def japaneseBracket (x : E) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

theorem japaneseBracket_def (x : E) : japaneseBracket x = Real.sqrt (1 + ‖x‖ ^ 2) := by rfl

/-- The Japanese bracket is bounded below by `1`. -/
theorem one_le_japaneseBracket (x : E) : 1 ≤ japaneseBracket x := by
  rw [japaneseBracket_def]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖x‖])

/-- The Japanese bracket is strictly positive everywhere. -/
theorem japaneseBracket_pos (x : E) : 0 < japaneseBracket x :=
  lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket x)

/-- The norm is strictly less than the Japanese bracket. -/
theorem norm_lt_japaneseBracket (x : E) : ‖x‖ < japaneseBracket x := by
  rw [japaneseBracket_def]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- At the origin, the Japanese bracket equals `1`. -/
@[simp]
theorem japaneseBracket_zero : japaneseBracket (0 : E) = 1 := by
  rw [japaneseBracket_def]
  simp

/-- The square of the Japanese bracket is `1 + ‖x‖ ^ 2`. -/
@[simp]
theorem japaneseBracket_sq (x : E) : japaneseBracket x ^ 2 = 1 + ‖x‖ ^ 2 := by
  rw [japaneseBracket_def]
  exact Real.sq_sqrt (by positivity)

/-- Upper bound `⟨x⟩ ≤ 1 + ‖x‖`. -/
theorem japaneseBracket_le_one_add_norm (x : E) : japaneseBracket x ≤ 1 + ‖x‖ := by
  rw [japaneseBracket_def]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg x]

/-- Lower bound `1 + ‖x‖ ≤ √2 * ⟨x⟩`. -/
theorem one_add_norm_le_sqrt_two_mul_japaneseBracket (x : E) :
    1 + ‖x‖ ≤ Real.sqrt 2 * japaneseBracket x := by
  have hsq : (1 + ‖x‖) ^ 2 ≤ (Real.sqrt 2 * japaneseBracket x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), japaneseBracket_sq]
    nlinarith [sq_nonneg (1 - ‖x‖)]
  have hnonneg : 0 ≤ Real.sqrt 2 * japaneseBracket x := by
    positivity [japaneseBracket_pos x]
  nlinarith [sq_nonneg (1 + ‖x‖ - Real.sqrt 2 * japaneseBracket x),
    norm_nonneg x, hnonneg]

/-- The Japanese bracket is even: `⟨-x⟩ = ⟨x⟩`. -/
@[simp]
theorem japaneseBracket_neg (x : E) : japaneseBracket (-x) = japaneseBracket x := by
  simp [japaneseBracket_def]

/-- The Japanese bracket is continuous on any seminormed additive group. -/
theorem continuous_japaneseBracket : Continuous (japaneseBracket (E := E)) := by
  have hfun : (japaneseBracket (E := E)) = fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ 2) :=
    funext japaneseBracket_def
  rw [hfun]
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

end JapaneseBracket

/-- On any real inner-product space, the Japanese bracket is `C^∞`. -/
theorem contDiff_japaneseBracket {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ ∞ (japaneseBracket (E := E)) := by
  have hfun : (japaneseBracket (E := E)) = fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ 2) :=
    funext japaneseBracket_def
  rw [hfun]
  refine ContDiff.sqrt ?_ fun x ↦ by linarith [sq_nonneg ‖x‖]
  exact contDiff_const.add (contDiff_id.norm_sq ℝ)

/-! ### 2. Smooth Radial Compactification of Real Normed and Inner-Product Spaces -/

/-- The **radial compactification** of `E`, modeled as the closed unit ball
`Metric.closedBall (0 : E) 1`. -/
def RadialCompactification (E : Type*) [SeminormedAddCommGroup E] : Set E :=
  Metric.closedBall (0 : E) 1

theorem RadialCompactification_def (E : Type*) [SeminormedAddCommGroup E] :
    RadialCompactification E = Metric.closedBall (0 : E) 1 := by rfl

/-- In a proper normed space (for instance any finite-dimensional space), `RadialCompactification E`
is compact. -/
theorem isCompact_RadialCompactification (E : Type*) [SeminormedAddCommGroup E] [ProperSpace E] :
    IsCompact (RadialCompactification E) := by
  rw [RadialCompactification_def]
  exact isCompact_closedBall 0 1

section RadialCompactification

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The **radial compactification map** `RC(x) = (1 + ⟨x⟩)⁻¹ • x`, mapping `E` into the open unit
ball `Metric.ball 0 1`. -/
def radialCompactMap [Module ℝ E] (x : E) : E :=
  (1 + japaneseBracket x)⁻¹ • x

theorem radialCompactMap_def [Module ℝ E] (x : E) :
    radialCompactMap x = (1 + japaneseBracket x)⁻¹ • x := by rfl

/-- The explicit inverse `RC⁻¹(y) = (2 / (1 - ‖y‖ ^ 2)) • y` of the radial compactification map
on the open unit ball. -/
def radialCompactInv [Module ℝ E] (y : E) : E :=
  (2 / (1 - ‖y‖ ^ 2)) • y

theorem radialCompactInv_def [Module ℝ E] (y : E) :
    radialCompactInv y = (2 / (1 - ‖y‖ ^ 2)) • y := by rfl

/-- The canonical smooth boundary defining function `ρ(y) = (1 - ‖y‖ ^ 2) / 2` for the unit
sphere inside the closed unit ball `RadialCompactification E`. -/
def radialCompactBdf (y : E) : ℝ :=
  (1 - ‖y‖ ^ 2) / 2

theorem radialCompactBdf_def (y : E) : radialCompactBdf y = (1 - ‖y‖ ^ 2) / 2 := by rfl

@[simp, grind =]
theorem mem_RadialCompactification_iff {x : E} :
    x ∈ RadialCompactification E ↔ ‖x‖ ≤ 1 := by
  rw [RadialCompactification_def, Metric.mem_closedBall, dist_zero_right]

section NormedSpace

variable [NormedSpace ℝ E]

/-- Norm-squared identity `‖RC(x)‖ ^ 2 = (⟨x⟩ - 1) / (⟨x⟩ + 1)`. -/
theorem norm_radialCompactMap_sq (x : E) :
    ‖radialCompactMap x‖ ^ 2 = (japaneseBracket x - 1) / (japaneseBracket x + 1) := by
  have hpos : 0 < 1 + japaneseBracket x := by linarith [one_le_japaneseBracket x]
  have hne1 : 1 + japaneseBracket x ≠ 0 := hpos.ne'
  have hne2 : japaneseBracket x + 1 ≠ 0 := by linarith [one_le_japaneseBracket x]
  have hsq : ‖x‖ ^ 2 = japaneseBracket x ^ 2 - 1 := by linarith [japaneseBracket_sq x]
  rw [radialCompactMap_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow,
    inv_pow, hsq]
  field_simp [hne1, hne2]
  ring

/-- The radial compactification map lands strictly inside the open unit ball. -/
theorem norm_radialCompactMap_lt_one (x : E) : ‖radialCompactMap x‖ < 1 := by
  have hpos : 0 < 1 + japaneseBracket x := by linarith [one_le_japaneseBracket x]
  rw [radialCompactMap_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_lt_iff₀ hpos, mul_one]
  linarith [norm_lt_japaneseBracket x]

/-- Pullback of the radial boundary defining function: `ρ(RC(x)) = (1 + ⟨x⟩)⁻¹`. -/
theorem radialCompactBdf_radialCompactMap (x : E) :
    radialCompactBdf (radialCompactMap x) = (1 + japaneseBracket x)⁻¹ := by
  have hne1 : 1 + japaneseBracket x ≠ 0 := by linarith [one_le_japaneseBracket x]
  have hne2 : japaneseBracket x + 1 ≠ 0 := by linarith [one_le_japaneseBracket x]
  rw [radialCompactBdf_def, norm_radialCompactMap_sq]
  field_simp [hne1, hne2]
  ring

/-- Left inverse identity `RC⁻¹(RC(x)) = x`. -/
theorem radialCompactInv_radialCompactMap (x : E) :
    radialCompactInv (radialCompactMap x) = x := by
  have hpos : 0 < 1 + japaneseBracket x := by linarith [one_le_japaneseBracket x]
  have h1 : 1 - ‖radialCompactMap x‖ ^ 2 = 2 * (1 + japaneseBracket x)⁻¹ := by
    have hb := radialCompactBdf_radialCompactMap x
    rw [radialCompactBdf_def] at hb
    linarith
  rw [radialCompactInv_def, h1, radialCompactMap_def, smul_smul]
  have hcoeff : 2 / (2 * (1 + japaneseBracket x)⁻¹) * (1 + japaneseBracket x)⁻¹ = 1 := by
    field_simp [hpos.ne']
  rw [hcoeff, one_smul]

/-- Right inverse identity `RC(RC⁻¹(y)) = y` for every `y` in the open unit ball `‖y‖ < 1`. -/
theorem radialCompactMap_radialCompactInv {y : E} (hy : ‖y‖ < 1) :
    radialCompactMap (radialCompactInv y) = y := by
  have hnorm_sq_lt : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
  have ht_pos : 0 < 1 - ‖y‖ ^ 2 := by linarith
  have hbr : japaneseBracket (radialCompactInv y) = (1 + ‖y‖ ^ 2) / (1 - ‖y‖ ^ 2) := by
    rw [japaneseBracket_def, radialCompactInv_def, norm_smul,
      Real.norm_of_nonneg (div_nonneg (by norm_num) ht_pos.le)]
    have hinside : 1 + (2 / (1 - ‖y‖ ^ 2) * ‖y‖) ^ 2 = ((1 + ‖y‖ ^ 2) / (1 - ‖y‖ ^ 2)) ^ 2 := by
      field_simp [ht_pos.ne']
      ring
    rw [hinside, Real.sqrt_sq (div_nonneg (by positivity) ht_pos.le)]
  rw [radialCompactMap_def, hbr, radialCompactInv_def, smul_smul]
  have hcoeff : (1 + (1 + ‖y‖ ^ 2) / (1 - ‖y‖ ^ 2))⁻¹ * (2 / (1 - ‖y‖ ^ 2)) = 1 := by
    field_simp [ht_pos.ne']
    ring
  rw [hcoeff, one_smul]

end NormedSpace

end RadialCompactification

section RadialCompactEquiv

/-- Explicit bijection `E ≃ Metric.ball (0 : E) 1` given by radial compactification. -/
def radialCompactEquiv (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    E ≃ Metric.ball (0 : E) 1 where
  toFun x := ⟨radialCompactMap x, by
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_radialCompactMap_lt_one x⟩
  invFun y := radialCompactInv y.1
  left_inv x := radialCompactInv_radialCompactMap x
  right_inv y := by
    ext
    have hy1 : ‖y.1‖ < 1 := by
      have h := y.2
      rwa [Metric.mem_ball, dist_zero_right] at h
    exact radialCompactMap_radialCompactInv hy1

/-- Explicit homeomorphism `E ≃ₜ Metric.ball (0 : E) 1` given by radial compactification. -/
def radialCompactHomeomorph (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    E ≃ₜ Metric.ball (0 : E) 1 where
  toEquiv := radialCompactEquiv E
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hfun : (radialCompactMap (E := E)) = fun x : E ↦ (1 + japaneseBracket x)⁻¹ • x :=
      funext radialCompactMap_def
    rw [hfun]
    refine Continuous.smul ?_ continuous_id
    refine Continuous.inv₀ (continuous_const.add continuous_japaneseBracket) fun x ↦ ?_
    linarith [one_le_japaneseBracket x]
  continuous_invFun := by
    have hfun : (fun y : Metric.ball (0 : E) 1 ↦ radialCompactInv y.1) =
        fun y : Metric.ball (0 : E) 1 ↦ (2 / (1 - ‖y.1‖ ^ 2)) • y.1 :=
      funext fun y ↦ radialCompactInv_def y.1
    change Continuous fun y : Metric.ball (0 : E) 1 ↦ radialCompactInv y.1
    rw [hfun]
    refine Continuous.smul ?_ continuous_subtype_val
    refine Continuous.div continuous_const
      (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)) fun y ↦ ?_
    have hy : ‖y.1‖ < 1 := by
      have h := y.2
      rwa [Metric.mem_ball, dist_zero_right] at h
    nlinarith [norm_nonneg y.1]

end RadialCompactEquiv

section RadialCompactificationProps

variable {E : Type*} [SeminormedAddCommGroup E]

@[simp]
theorem radialCompactEquiv_apply [NormedSpace ℝ E] (x : E) :
    (radialCompactEquiv E x : E) = radialCompactMap x := by rfl

@[simp]
theorem radialCompactEquiv_symm_apply [NormedSpace ℝ E] (y : Metric.ball (0 : E) 1) :
    (radialCompactEquiv E).symm y = radialCompactInv y.1 := by rfl

@[simp]
theorem radialCompactHomeomorph_apply [NormedSpace ℝ E] (x : E) :
    (radialCompactHomeomorph E x : E) = radialCompactMap x := by rfl

@[simp]
theorem radialCompactHomeomorph_symm_apply [NormedSpace ℝ E] (y : Metric.ball (0 : E) 1) :
    (radialCompactHomeomorph E).symm y = radialCompactInv y.1 := by rfl

/-- `radialCompactBdf` is nonnegative on the closed unit ball. -/
theorem radialCompactBdf_nonneg_of_mem_closedBall {y : E} (hy : y ∈ Metric.closedBall (0 : E) 1) :
    0 ≤ radialCompactBdf y := by
  have hy1 : ‖y‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hy
  rw [radialCompactBdf_def]
  nlinarith [norm_nonneg y]

/-- `radialCompactBdf` vanishes precisely on the unit sphere `Metric.sphere 0 1`. -/
theorem radialCompactBdf_eq_zero_iff_mem_sphere {y : E} :
    radialCompactBdf y = 0 ↔ y ∈ Metric.sphere (0 : E) 1 := by
  rw [radialCompactBdf_def, Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    have hsq : ‖y‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg y]
  · intro h
    rw [h]
    norm_num

/-- `radialCompactBdf` is strictly positive on the open unit ball. -/
theorem radialCompactBdf_pos_of_mem_ball {y : E} (hy : y ∈ Metric.ball (0 : E) 1) :
    0 < radialCompactBdf y := by
  have hy1 : ‖y‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hy
  rw [radialCompactBdf_def]
  nlinarith [norm_nonneg y]

end RadialCompactificationProps

section RadialCompactBdfSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any real inner-product space, `radialCompactBdf` is `C^∞`. -/
theorem contDiff_radialCompactBdf : ContDiff ℝ ∞ (radialCompactBdf (E := E)) := by
  have hfun : (radialCompactBdf (E := E)) = fun y : E ↦ (1 - ‖y‖ ^ 2) / 2 :=
    funext radialCompactBdf_def
  rw [hfun]
  exact (contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const 2

/-- The Fréchet differential of `radialCompactBdf` is nonzero at every point of the unit sphere. -/
theorem fderiv_radialCompactBdf_ne_zero_of_mem_sphere {y : E} (hy : y ∈ Metric.sphere (0 : E) 1) :
    fderiv ℝ (radialCompactBdf (E := E)) y ≠ 0 := by
  have hnorm : ‖y‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hy
  have hfun : (radialCompactBdf (E := E)) = fun z : E ↦ (1 - ‖z‖ ^ 2) / 2 :=
    funext radialCompactBdf_def
  have hsq : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) (2 • innerSL ℝ y) y := by
    convert (hasFDerivAt_id y).norm_sq using 1
    · rfl
    · ext v
      rfl
  have hsub : HasFDerivAt (fun z : E ↦ 1 - ‖z‖ ^ 2) (-(2 • innerSL ℝ y)) y := by
    have h1 : HasFDerivAt ((fun _ : E ↦ (1 : ℝ)) - fun z : E ↦ ‖z‖ ^ 2)
        (0 - 2 • innerSL ℝ y) y := (hasFDerivAt_const (1 : ℝ) y).sub hsq
    have heq : ((fun _ : E ↦ (1 : ℝ)) - fun z : E ↦ ‖z‖ ^ 2) = fun z : E ↦ 1 - ‖z‖ ^ 2 :=
      funext fun _ ↦ rfl
    rw [heq, zero_sub] at h1
    exact h1
  have hbdf : HasFDerivAt (radialCompactBdf (E := E)) (-(innerSL ℝ y)) y := by
    rw [hfun]
    have h1 := hsub.const_smul (2 : ℝ)⁻¹
    have hfn : ((2 : ℝ)⁻¹ • fun z : E ↦ 1 - ‖z‖ ^ 2) = fun z : E ↦ (1 - ‖z‖ ^ 2) / 2 := by
      funext z
      simp [div_eq_inv_mul]
    rw [hfn] at h1
    convert h1 using 1
    ext v
    simp
  intro hzero
  have heval : fderiv ℝ (radialCompactBdf (E := E)) y y = 0 := by rw [hzero]; simp
  rw [hbdf.fderiv] at heval
  simp only [neg_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hnorm, one_pow] at heval
  norm_num at heval

/-- On any nontrivial real inner-product space, `radialCompactBdf` is a genuine local boundary
defining function (in the sense of `IsLocalBoundaryDefiningFunction`) for `Metric.sphere 0 1`
on `RadialCompactification E`. -/
theorem isLocalBoundaryDefiningFunction_radialCompactBdf [Nontrivial E] :
    IsLocalBoundaryDefiningFunction 𝓘(ℝ, E) (RadialCompactification E)
      (Metric.sphere (0 : E) 1) (radialCompactBdf (E := E)) where
  inter_nonempty := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [mem_RadialCompactification_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  contMDiffOn := contDiff_radialCompactBdf.contMDiff.contMDiffOn
  nonneg_on y hy := by
    rw [RadialCompactification_def] at hy
    exact radialCompactBdf_nonneg_of_mem_closedBall hy
  zero_iff_mem _ _ := radialCompactBdf_eq_zero_iff_mem_sphere
  mvfderiv_ne_zero y hy := by
    intro hzero
    apply fderiv_radialCompactBdf_ne_zero_of_mem_sphere hy.2
    ext v
    let v' : TangentSpace 𝓘(ℝ, E) y := v
    have hv : (mvfderiv 𝓘(ℝ, E) (radialCompactBdf (E := E)) y) v' = 0 := by
      rw [hzero]
      rfl
    rw [TauCeti.mvfderiv_eq_fderiv_apply] at hv
    exact hv

end RadialCompactBdfSmooth

/-! ### 3. Concrete Real Polar Blow-Up `[E; {0}]` and Half-Space Origin Blow-Up
`[ℝ^{n+1}_+; {0}]` -/

section PolarBlowup

/-- The concrete **real polar blow-up** `[E; {0}] = [0, ∞) × S(E)` of a normed space at the
origin. -/
abbrev PolarBlowup (E : Type*) [NormedAddCommGroup E] : Type _ :=
  {p : ℝ × Metric.sphere (0 : E) 1 // 0 ≤ p.1}

/-- The **front face** `{r = 0}` of the real polar blow-up `[E; {0}]`. -/
def polarFrontFace (E : Type*) [NormedAddCommGroup E] : Set (PolarBlowup E) :=
  {p | p.1.1 = 0}

theorem polarFrontFace_def (E : Type*) [NormedAddCommGroup E] :
    polarFrontFace E = {p : PolarBlowup E | p.1.1 = 0} := by rfl

/-- The front face of `[E; {0}]` is canonically equivalent to the unit sphere
`Metric.sphere 0 1`. -/
def polarFrontFaceEquiv (E : Type*) [NormedAddCommGroup E] :
    polarFrontFace E ≃ Metric.sphere (0 : E) 1 where
  toFun p := p.1.1.2
  invFun u := ⟨⟨(0, u), le_rfl⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext p.2.symm rfl
  right_inv _ := rfl

/-- Away from the front face, the polar blow-down gives an exact bijection
`{p : PolarBlowup E // 0 < p.1.1} ≃ {x : E // x ≠ 0}`. -/
def polarInteriorEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    {p : PolarBlowup E // 0 < p.1.1} ≃ {x : E // x ≠ 0} where
  toFun p :=
    ⟨p.1.1.1 • (p.1.1.2 : E), by
      intro h0
      have hω_ne : (p.1.1.2 : E) ≠ 0 := by
        intro hω0
        have hnorm : ‖(p.1.1.2 : E)‖ = 1 := by
          have h := p.1.1.2.2
          rwa [Metric.mem_sphere, dist_zero_right] at h
        rw [hω0, norm_zero] at hnorm
        norm_num at hnorm
      rw [smul_eq_zero, or_iff_left hω_ne] at h0
      exact (ne_of_gt p.2) h0⟩
  invFun x :=
    ⟨⟨(‖x.1‖, ⟨‖x.1‖⁻¹ • x.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩),
      norm_nonneg x.1⟩,
      norm_pos_iff.mpr x.2⟩
  left_inv p := by
    have hω_norm : ‖(p.1.1.2 : E)‖ = 1 := by
      have h := p.1.1.2.2
      rwa [Metric.mem_sphere, dist_zero_right] at h
    have hnorm : ‖p.1.1.1 • (p.1.1.2 : E)‖ = p.1.1.1 := by
      rw [norm_smul, Real.norm_of_nonneg p.2.le, hω_norm, mul_one]
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext hnorm ?_
    apply Subtype.ext
    change ‖p.1.1.1 • (p.1.1.2 : E)‖⁻¹ • (p.1.1.1 • (p.1.1.2 : E)) = (p.1.1.2 : E)
    rw [hnorm, smul_smul, inv_mul_cancel₀ p.2.ne', one_smul]
  right_inv x := by
    apply Subtype.ext
    change ‖x.1‖ • (‖x.1‖⁻¹ • x.1) = x.1
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2), one_smul]

variable {E : Type*} [NormedAddCommGroup E]

/-- The **polar blow-down map** `β(r, ω) = r • ω` from `[E; {0}]` to `E`. -/
def polarBlowdown [Module ℝ E] (p : PolarBlowup E) : E :=
  p.1.1 • (p.1.2 : E)

theorem polarBlowdown_def [Module ℝ E] (p : PolarBlowup E) :
    polarBlowdown p = p.1.1 • (p.1.2 : E) := by rfl

@[simp, grind =]
theorem mem_polarFrontFace_iff {p : PolarBlowup E} :
    p ∈ polarFrontFace E ↔ p.1.1 = 0 := by rfl

@[simp]
theorem polarFrontFaceEquiv_apply (p : polarFrontFace E) :
    polarFrontFaceEquiv E p = p.1.1.2 := by rfl

@[simp]
theorem polarFrontFaceEquiv_symm_apply (u : Metric.sphere (0 : E) 1) :
    ((polarFrontFaceEquiv E).symm u : PolarBlowup E) = ⟨(0, u), le_rfl⟩ := by rfl

/-- The blow-down `polarBlowdown p` hits `0` if and only if `p` lies on the front face. -/
theorem polarBlowdown_eq_zero_iff [NormedSpace ℝ E] {p : PolarBlowup E} :
    polarBlowdown p = 0 ↔ p ∈ polarFrontFace E := by
  have hω_ne : (p.1.2 : E) ≠ 0 := by
    intro h0
    have hnorm : ‖(p.1.2 : E)‖ = 1 := by
      have h := p.1.2.2
      rwa [Metric.mem_sphere, dist_zero_right] at h
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  rw [polarBlowdown_def, smul_eq_zero, or_iff_left hω_ne, mem_polarFrontFace_iff]

@[simp]
theorem polarInteriorEquiv_apply [NormedSpace ℝ E] (p : {p : PolarBlowup E // 0 < p.1.1}) :
    (polarInteriorEquiv E p : E) = polarBlowdown p.1 := by rfl

@[simp]
theorem polarInteriorEquiv_symm_apply_fst [NormedSpace ℝ E] (x : {x : E // x ≠ 0}) :
    ((polarInteriorEquiv E).symm x).1.1.1 = ‖x.1‖ := by rfl

end PolarBlowup

section HalfSpaceBlowup

/-- The **half-space origin blow-up** `[ℝ^{n+1}_+; {0}] = [0, ∞) × S_+^n`, where the angular
coordinate lies in the closed upper hemisphere `ω₀ ≥ 0`. -/
abbrev HalfSpaceOriginBlowup (n : ℕ) : Type :=
  {p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 //
    0 ≤ p.1 ∧ 0 ≤ (p.2 : EuclideanSpace ℝ (Fin (n + 1))) 0}

/-- The **half-space blow-down map** `β(r, ω) = r • ω` into `EuclideanSpace ℝ (Fin (n + 1))`. -/
def halfSpaceBlowdown {n : ℕ} (p : HalfSpaceOriginBlowup n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  p.1.1 • (p.1.2 : EuclideanSpace ℝ (Fin (n + 1)))

theorem halfSpaceBlowdown_def {n : ℕ} (p : HalfSpaceOriginBlowup n) :
    halfSpaceBlowdown p = p.1.1 • (p.1.2 : EuclideanSpace ℝ (Fin (n + 1))) := by rfl

/-- The **front face** `{r = 0}` of the half-space origin blow-up. -/
def halfSpaceFrontFace (n : ℕ) : Set (HalfSpaceOriginBlowup n) :=
  {p | p.1.1 = 0}

theorem halfSpaceFrontFace_def (n : ℕ) :
    halfSpaceFrontFace n = {p : HalfSpaceOriginBlowup n | p.1.1 = 0} := by rfl

@[simp, grind =]
theorem mem_halfSpaceFrontFace_iff {n : ℕ} {p : HalfSpaceOriginBlowup n} :
    p ∈ halfSpaceFrontFace n ↔ p.1.1 = 0 := by rfl

/-- The **lifted side face** `{ω₀ = 0}` of the half-space origin blow-up. -/
def halfSpaceSideFace (n : ℕ) : Set (HalfSpaceOriginBlowup n) :=
  {p | (p.1.2 : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0}

theorem halfSpaceSideFace_def (n : ℕ) :
    halfSpaceSideFace n =
      {p : HalfSpaceOriginBlowup n | (p.1.2 : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0} := by rfl

@[simp, grind =]
theorem mem_halfSpaceSideFace_iff {n : ℕ} {p : HalfSpaceOriginBlowup n} :
    p ∈ halfSpaceSideFace n ↔ (p.1.2 : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 := by rfl

/-- The pulled-back total boundary defining function `β^* ρ₀ = (halfSpaceBlowdown p) 0`. -/
def halfSpaceTotalBdf {n : ℕ} (p : HalfSpaceOriginBlowup n) : ℝ :=
  halfSpaceBlowdown p 0

theorem halfSpaceTotalBdf_def {n : ℕ} (p : HalfSpaceOriginBlowup n) :
    halfSpaceTotalBdf p = halfSpaceBlowdown p 0 := by rfl

/-- Canonical factorization `β^* ρ₀ = r * ω₀` (product of the front-face and lifted side-face
defining functions) on the half-space origin blow-up. -/
theorem halfSpaceTotalBdf_eq_mul {n : ℕ} (p : HalfSpaceOriginBlowup n) :
    halfSpaceTotalBdf p = p.1.1 * (p.1.2 : EuclideanSpace ℝ (Fin (n + 1))) 0 := by
  rw [halfSpaceTotalBdf_def, halfSpaceBlowdown_def]
  rfl

/-- The pulled-back total boundary defining function is nonnegative everywhere on the blow-up. -/
theorem halfSpaceTotalBdf_nonneg {n : ℕ} (p : HalfSpaceOriginBlowup n) :
    0 ≤ halfSpaceTotalBdf p := by
  rw [halfSpaceTotalBdf_eq_mul]
  exact mul_nonneg p.2.1 p.2.2

/-- The pulled-back total boundary defining function vanishes precisely on the union of the front
face and the lifted side face. -/
theorem halfSpaceTotalBdf_eq_zero_iff {n : ℕ} (p : HalfSpaceOriginBlowup n) :
    halfSpaceTotalBdf p = 0 ↔ p ∈ halfSpaceFrontFace n ∨ p ∈ halfSpaceSideFace n := by
  rw [halfSpaceTotalBdf_eq_mul, mul_eq_zero, mem_halfSpaceFrontFace_iff, mem_halfSpaceSideFace_iff]

/-- The half-space blow-down lands in the closed half-space `{x₀ ≥ 0}`. -/
theorem halfSpaceBlowdown_zero_nonneg {n : ℕ} (p : HalfSpaceOriginBlowup n) :
    0 ≤ halfSpaceBlowdown p 0 :=
  halfSpaceTotalBdf_nonneg p

end HalfSpaceBlowup

/-! ### 4. Joint Boundary Defining Functions and Interior b-Maps -/

section JointDefiningFunction

/-- The **joint boundary defining function** `∏ i ∈ s, ρ i p` associated to a finite family of
boundary defining functions. -/
def jointDefiningFunction {M ι : Type*} (s : Finset ι) (ρ : ι → M → ℝ) (p : M) : ℝ :=
  ∏ i ∈ s, ρ i p

theorem jointDefiningFunction_def {M ι : Type*} (s : Finset ι) (ρ : ι → M → ℝ) (p : M) :
    jointDefiningFunction s ρ p = ∏ i ∈ s, ρ i p := by rfl

@[simp]
theorem jointDefiningFunction_empty {M ι : Type*} (ρ : ι → M → ℝ) (p : M) :
    jointDefiningFunction (∅ : Finset ι) ρ p = 1 := by
  simp [jointDefiningFunction_def]

/-- Nonnegativity of a joint boundary defining function when each factor is nonnegative. -/
theorem jointDefiningFunction_nonneg {M ι : Type*} {s : Finset ι} {ρ : ι → M → ℝ} {p : M}
    (h : ∀ i ∈ s, 0 ≤ ρ i p) : 0 ≤ jointDefiningFunction s ρ p := by
  rw [jointDefiningFunction_def]
  exact Finset.prod_nonneg h

/-- A joint boundary defining function vanishes at `p` iff some factor vanishes at `p`. -/
theorem jointDefiningFunction_eq_zero_iff {M ι : Type*} {s : Finset ι} {ρ : ι → M → ℝ} {p : M} :
    jointDefiningFunction s ρ p = 0 ↔ ∃ i ∈ s, ρ i p = 0 := by
  rw [jointDefiningFunction_def, Finset.prod_eq_zero_iff]

/-- Strict positivity of a joint boundary defining function when each factor is positive. -/
theorem jointDefiningFunction_pos {M ι : Type*} {s : Finset ι} {ρ : ι → M → ℝ} {p : M}
    (h : ∀ i ∈ s, 0 < ρ i p) : 0 < jointDefiningFunction s ρ p := by
  rw [jointDefiningFunction_def]
  exact Finset.prod_pos h

/-- A finite product of `C^∞` scalar functions on a manifold with corners is `C^∞`. -/
theorem contMDiff_jointDefiningFunction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {ι : Type*} (s : Finset ι) {ρ : ι → M → ℝ}
    (hρ : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) ∞ (ρ i)) :
    ContMDiff I 𝓘(ℝ) ∞ (jointDefiningFunction s ρ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hfun : jointDefiningFunction (∅ : Finset ι) ρ = fun _ ↦ (1 : ℝ) :=
        funext fun p ↦ jointDefiningFunction_empty ρ p
      rw [hfun]
      exact contMDiff_const
  | @insert a t hat ih =>
      have hfun : jointDefiningFunction (insert a t) ρ =
          fun p ↦ ρ a p * jointDefiningFunction t ρ p := by
        funext p
        rw [jointDefiningFunction_def, jointDefiningFunction_def, Finset.prod_insert hat]
      rw [hfun]
      exact (hρ a (Finset.mem_insert_self a t)).mul
        (ih fun i hi ↦ hρ i (Finset.mem_insert_of_mem hi))

end JointDefiningFunction

section InteriorBMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- An **interior b-map** `F : M → M'` with exponent matrix `e : ι → ι' → ℕ` relative to boundary
defining families `ρ` on `M` and `ρ'` on `M'`: `F` is smooth and each pullback `F^* (ρ'_j)`
factors as a strictly positive smooth function times `∏ i, (ρ_i)^{e(i, j)}`. -/
def IsInteriorBMap {ι ι' : Type*} [Fintype ι]
    (ρ : ι → M → ℝ) (ρ' : ι' → M' → ℝ) (e : ι → ι' → ℕ) (F : M → M') : Prop :=
  ContMDiff I I' ∞ F ∧
    ∀ j : ι', ∃ a : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ a ∧ (∀ p, 0 < a p) ∧
      ∀ p, ρ' j (F p) = a p * ∏ i : ι, ρ i p ^ e i j

theorem isInteriorBMap_def {ι ι' : Type*} [Fintype ι]
    (ρ : ι → M → ℝ) (ρ' : ι' → M' → ℝ) (e : ι → ι' → ℕ) (F : M → M') :
    IsInteriorBMap I I' ρ ρ' e F ↔
      ContMDiff I I' ∞ F ∧
        ∀ j : ι', ∃ a : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ a ∧ (∀ p, 0 < a p) ∧
          ∀ p, ρ' j (F p) = a p * ∏ i : ι, ρ i p ^ e i j := by rfl

theorem isInteriorBMap_iff {ι ι' : Type*} [Fintype ι]
    (ρ : ι → M → ℝ) (ρ' : ι' → M' → ℝ) (e : ι → ι' → ℕ) (F : M → M') :
    IsInteriorBMap I I' ρ ρ' e F ↔
      ContMDiff I I' ∞ F ∧
        ∀ j : ι', ∃ a : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ a ∧ (∀ p, 0 < a p) ∧
          ∀ p, ρ' j (F p) = a p * ∏ i : ι, ρ i p ^ e i j := by rfl

/-- An exponent matrix `e` defines a **simple b-map** if every entry is `0` or `1`. -/
def IsSimpleBMap {ι ι' : Type*} (e : ι → ι' → ℕ) : Prop :=
  ∀ i j, e i j ≤ 1

theorem isSimpleBMap_def {ι ι' : Type*} (e : ι → ι' → ℕ) :
    IsSimpleBMap e ↔ ∀ i j, e i j ≤ 1 := by rfl

theorem isSimpleBMap_iff {ι ι' : Type*} (e : ι → ι' → ℕ) :
    IsSimpleBMap e ↔ ∀ i j, e i j ≤ 1 := by rfl

/-- An exponent matrix `e` satisfies the **b-fibration condition** (no source boundary hypersurface
maps into a corner of codimension `≥ 2`) if each row has at most one nonzero entry. -/
def IsBFibrationExponent {ι ι' : Type*} (e : ι → ι' → ℕ) : Prop :=
  ∀ i j₁ j₂, e i j₁ ≠ 0 → e i j₂ ≠ 0 → j₁ = j₂

theorem isBFibrationExponent_def {ι ι' : Type*} (e : ι → ι' → ℕ) :
    IsBFibrationExponent e ↔ ∀ i j₁ j₂, e i j₁ ≠ 0 → e i j₂ ≠ 0 → j₁ = j₂ := by rfl

theorem isBFibrationExponent_iff {ι ι' : Type*} (e : ι → ι' → ℕ) :
    IsBFibrationExponent e ↔ ∀ i j₁ j₂, e i j₁ ≠ 0 → e i j₂ ≠ 0 → j₁ = j₂ := by rfl

/-- The Kronecker delta exponent matrix satisfies `IsSimpleBMap`. -/
theorem isSimpleBMap_kronecker {ι : Type*} [DecidableEq ι] :
    IsSimpleBMap (fun i j : ι ↦ if i = j then 1 else 0) := by
  intro i j
  dsimp only
  split_ifs <;> omega

/-- The Kronecker delta exponent matrix satisfies `IsBFibrationExponent`. -/
theorem isBFibrationExponent_kronecker {ι : Type*} [DecidableEq ι] :
    IsBFibrationExponent (fun i j : ι ↦ if i = j then 1 else 0) := by
  intro i j₁ j₂ h₁ h₂
  have h1 : i = j₁ := by
    by_contra hne
    exact h₁ (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
  have h2 : i = j₂ := by
    by_contra hne
    exact h₂ (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
  exact h1.symm.trans h2

/-- The identity map on any manifold with corners is an interior b-map with the Kronecker delta
exponent matrix. -/
theorem isInteriorBMap_id {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι → M → ℝ) :
    IsInteriorBMap I I ρ ρ (fun i j ↦ if i = j then 1 else 0) id := by
  rw [isInteriorBMap_def]
  refine ⟨contMDiff_id, fun j ↦ ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ zero_lt_one, fun p ↦ ?_⟩⟩
  simp [Finset.prod_ite_eq']

/-- Composition of interior b-maps is an interior b-map whose exponent matrix is the matrix product
`fun i k ↦ ∑ j, e₁ i j * e₂ j k`. -/
theorem IsInteriorBMap.comp
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {ι ι' ι'' : Type*} [Fintype ι] [Fintype ι']
    {ρ : ι → M → ℝ} {ρ' : ι' → M' → ℝ} {ρ'' : ι'' → M'' → ℝ}
    {e₁ : ι → ι' → ℕ} {e₂ : ι' → ι'' → ℕ}
    {F : M → M'} {G : M' → M''}
    (hG : IsInteriorBMap I' I'' ρ' ρ'' e₂ G)
    (hF : IsInteriorBMap I I' ρ ρ' e₁ F) :
    IsInteriorBMap I I'' ρ ρ'' (fun i k ↦ ∑ j : ι', e₁ i j * e₂ j k) (G ∘ F) := by
  rw [isInteriorBMap_def] at hG hF ⊢
  refine ⟨hG.1.comp hF.1, fun k ↦ ?_⟩
  obtain ⟨b, hb_diff, hb_pos, hb_eq⟩ := hG.2 k
  choose a ha_diff ha_pos ha_eq using hF.2
  refine ⟨fun p ↦ b (F p) * ∏ j : ι', a j p ^ e₂ j k, ?_, ?_, ?_⟩
  · have hprod : ContMDiff I 𝓘(ℝ) ∞ (fun p : M ↦ ∏ j : ι', a j p ^ e₂ j k) := by
      have hfun : (fun p : M ↦ ∏ j : ι', a j p ^ e₂ j k) =
          jointDefiningFunction (Finset.univ : Finset ι') (fun j p ↦ a j p ^ e₂ j k) := by
        funext p
        simp [jointDefiningFunction_def]
      rw [hfun]
      exact contMDiff_jointDefiningFunction (I := I) (Finset.univ : Finset ι')
        (ρ := fun j p ↦ a j p ^ e₂ j k) fun j _ ↦ (ha_diff j).pow (e₂ j k)
    exact (hb_diff.comp hF.1).mul hprod
  · intro p
    exact mul_pos (hb_pos (F p)) (Finset.prod_pos fun j _ ↦ pow_pos (ha_pos j p) _)
  · intro p
    calc ρ'' k ((G ∘ F) p)
        = b (F p) * ∏ j : ι', ρ' j (F p) ^ e₂ j k := hb_eq (F p)
      _ = b (F p) * ∏ j : ι', (a j p * ∏ i : ι, ρ i p ^ e₁ i j) ^ e₂ j k := by
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [ha_eq j p]
      _ = b (F p) * ∏ j : ι', (a j p ^ e₂ j k * (∏ i : ι, ρ i p ^ e₁ i j) ^ e₂ j k) := by
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ mul_pow _ _ _
      _ = (b (F p) * ∏ j : ι', a j p ^ e₂ j k) *
            ∏ j : ι', (∏ i : ι, ρ i p ^ e₁ i j) ^ e₂ j k := by
          rw [Finset.prod_mul_distrib, mul_assoc]
      _ = (b (F p) * ∏ j : ι', a j p ^ e₂ j k) *
            ∏ j : ι', ∏ i : ι, ρ i p ^ (e₁ i j * e₂ j k) := by
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Finset.prod_pow]
          simp_rw [← pow_mul]
      _ = (b (F p) * ∏ j : ι', a j p ^ e₂ j k) *
            ∏ i : ι, ∏ j : ι', ρ i p ^ (e₁ i j * e₂ j k) := by
          rw [Finset.prod_comm]
      _ = (b (F p) * ∏ j : ι', a j p ^ e₂ j k) *
            ∏ i : ι, ρ i p ^ (∑ j : ι', e₁ i j * e₂ j k) := by
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦
            Finset.prod_pow_eq_pow_sum (s := Finset.univ)
              (f := fun j ↦ e₁ i j * e₂ j k) (a := ρ i p)

end InteriorBMap

end ManifoldCorner
