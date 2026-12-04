module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

import Mathlib.NumberTheory.Modular

/-!
# Ford Circles, Horoball Packings, Farey Tangency, and $\mathrm{SL}_2(\mathbb{Z})$ Covariance

This module develops the Euclidean geometry and upper-half-plane horoball model of Ford circles,
their pairwise disjointness, Farey neighbor tangency, mediant triple tangency, and unconditional
$\mathrm{SL}_2(\mathbb{Z})$ covariance unifying finite cusps with the cusp at infinity, following:
* `ModularGroup.inftyHoroball`, `ModularGroup.closedInftyHoroball`,
  `ModularGroup.inftyHorocycle`: open and closed horoballs and horocycles at infinity of height `h`
  in the upper half-plane `ℍ`;
* `ModularGroup.fordHoroball`, `ModularGroup.closedFordHoroball`,
  `ModularGroup.fordHorocycle`: intrinsic division-free open and closed Ford horoballs and Ford
  horocycles in `ℍ` attached to integer pairs `(p, q) ∈ ℤ²`, recovering `inftyHoroball 1` at
  `(±1, 0)` and identifying with Euclidean disks and circles of center `fordCenter p q` and radius
  `fordRadius q` whenever `q ≠ 0`;
* `ModularGroup.dist_fordCenter_sq_sub_add_fordRadius_sq`: the exact center-distance identity
  `dist (fordCenter p₁ q₁) (fordCenter p₂ q₂) ^ 2 - (fordRadius q₁ + fordRadius q₂) ^ 2 =
  ((p₁ * q₂ - p₂ * q₁) ^ 2 - 1) / (q₁ ^ 2 * q₂ ^ 2)` for `q₁ ≠ 0` and `q₂ ≠ 0`;
* Disjointness of open Ford disks and horoballs for `p₁ * q₂ ≠ p₂ * q₁`, disjointness of closed
  Ford disks and horoballs for `1 < |p₁ * q₂ - p₂ * q₁|`, Farey neighbor tangency characterization
  with explicit tangency point `fordTangencyPoint`, and Farey mediant triple tangency;
* Unconditional $\mathrm{SL}_2(\mathbb{Z})$ covariance of `fordHoroball`, `closedFordHoroball`, and
  `fordHorocycle` under the linear action `(p, q) ↦ (a p + b q, c p + d q)`, identifying finite
  Ford horoballs with $\mathrm{SL}_2(\mathbb{Z})$-translates of `inftyHoroball 1`.

## Main declarations

- `ModularGroup.inftyHoroball`, `ModularGroup.closedInftyHoroball`,
  `ModularGroup.inftyHorocycle`: horoballs and horocycles at infinity in `ℍ`
- `ModularGroup.fordHoroball`, `ModularGroup.closedFordHoroball`, `ModularGroup.fordHorocycle`,
  `ModularGroup.fordCenter`, `ModularGroup.fordRadius`: intrinsic Ford horoballs/horocycles and
  Euclidean Ford centers and radii
- `ModularGroup.normSq_sub_fordCenter_sub_fordRadius_sq`,
  `ModularGroup.mem_fordHoroball_iff_mem_ball`,
  `ModularGroup.mem_closedFordHoroball_iff_mem_closedBall`,
  `ModularGroup.mem_fordHorocycle_iff_mem_sphere`,
  `ModularGroup.ofReal_mem_sphere_fordCenter_iff`,
  `ModularGroup.exists_re_eq_and_mem_fordHoroball_iff`: Euclidean disk equivalence, real-axis
  tangency, and vertical geodesic criterion
- `ModularGroup.dist_fordCenter_sq_sub_add_fordRadius_sq`: fundamental Ford center-distance
  identity
- `ModularGroup.disjoint_ball_fordCenter`, `ModularGroup.disjoint_fordHoroball`,
  `ModularGroup.disjoint_closedBall_fordCenter_of_one_lt_abs`,
  `ModularGroup.disjoint_closedFordHoroball_of_one_lt_abs`, `ModularGroup.fordTangencyPoint`,
  `ModularGroup.nonempty_sphere_fordCenter_inter_iff`,
  `ModularGroup.sphere_fordCenter_inter_eq_singleton`,
  `ModularGroup.fordHorocycle_inter_eq_singleton`: disjointness and Farey tangency theorem
- `ModularGroup.fordRadius_mediant_pos`, `ModularGroup.isCoprime_mediant_of_abs_sub_eq_one`,
  `ModularGroup.sphere_fordCenter_inter_mediant_left`,
  `ModularGroup.sphere_fordCenter_inter_mediant_right`,
  `ModularGroup.fordHorocycle_inter_mediant_left`,
  `ModularGroup.fordHorocycle_inter_mediant_right`: Farey mediant triple tangency
- `ModularGroup.fordLinearForm_smul`, `ModularGroup.normSq_fordLinearForm_smul_sub_im`,
  `ModularGroup.smul_fordHoroball`, `ModularGroup.smul_closedFordHoroball`,
  `ModularGroup.smul_fordHorocycle`, `ModularGroup.smul_inftyHoroball_one`,
  `ModularGroup.smul_inftyHoroball_one_of_c_eq_zero`,
  `ModularGroup.disjoint_fordHoroball_inftyHoroball_one`: $\mathrm{SL}_2(\mathbb{Z})$ covariance of
  the Ford horoball system
-/

public section

open UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace ModularGroup

/-! ### Cusp Horoballs at Infinity and Ford Circles -/

/-- The open horoball `{τ : ℍ | h < τ.im}` at infinity of height `h : ℝ` in the upper
half-plane `ℍ`. -/
def inftyHoroball (h : ℝ) : Set ℍ :=
  {τ : ℍ | h < τ.im}

/-- Explicit set-builder formula for `ModularGroup.inftyHoroball`. -/
theorem inftyHoroball_def (h : ℝ) : inftyHoroball h = {τ : ℍ | h < τ.im} := by
  rfl

/-- Membership characterization for `ModularGroup.inftyHoroball`. -/
@[simp, grind =]
theorem mem_inftyHoroball_iff {h : ℝ} {τ : ℍ} : τ ∈ inftyHoroball h ↔ h < τ.im :=
  Iff.rfl

/-- The closed horoball `{τ : ℍ | h ≤ τ.im}` at infinity of height `h : ℝ` in the upper
half-plane `ℍ`. -/
def closedInftyHoroball (h : ℝ) : Set ℍ :=
  {τ : ℍ | h ≤ τ.im}

/-- Explicit set-builder formula for `ModularGroup.closedInftyHoroball`. -/
theorem closedInftyHoroball_def (h : ℝ) : closedInftyHoroball h = {τ : ℍ | h ≤ τ.im} := by
  rfl

/-- Membership characterization for `ModularGroup.closedInftyHoroball`. -/
@[simp, grind =]
theorem mem_closedInftyHoroball_iff {h : ℝ} {τ : ℍ} : τ ∈ closedInftyHoroball h ↔ h ≤ τ.im :=
  Iff.rfl

/-- The horocycle `{τ : ℍ | τ.im = h}` at infinity of height `h : ℝ` in the upper half-plane `ℍ`. -/
def inftyHorocycle (h : ℝ) : Set ℍ :=
  {τ : ℍ | τ.im = h}

/-- Explicit set-builder formula for `ModularGroup.inftyHorocycle`. -/
theorem inftyHorocycle_def (h : ℝ) : inftyHorocycle h = {τ : ℍ | τ.im = h} := by
  rfl

/-- Membership characterization for `ModularGroup.inftyHorocycle`. -/
@[simp, grind =]
theorem mem_inftyHorocycle_iff {h : ℝ} {τ : ℍ} : τ ∈ inftyHorocycle h ↔ τ.im = h :=
  Iff.rfl

/-- The open Ford horoball `{τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) < τ.im}` in `ℍ` attached to
an integer pair `(p, q) ∈ ℤ²`. -/
def fordHoroball (p q : ℤ) : Set ℍ :=
  {τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) < τ.im}

/-- Explicit set-builder formula for `ModularGroup.fordHoroball`. -/
theorem fordHoroball_def (p q : ℤ) :
    fordHoroball p q = {τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) < τ.im} := by
  rfl

/-- Membership characterization for `ModularGroup.fordHoroball`. -/
@[simp, grind =]
theorem mem_fordHoroball_iff {p q : ℤ} {τ : ℍ} :
    τ ∈ fordHoroball p q ↔ Complex.normSq ((q : ℂ) * τ - p) < τ.im :=
  Iff.rfl

/-- The closed Ford horoball `{τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) ≤ τ.im}` in `ℍ` attached
to an integer pair `(p, q) ∈ ℤ²`. -/
def closedFordHoroball (p q : ℤ) : Set ℍ :=
  {τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) ≤ τ.im}

/-- Explicit set-builder formula for `ModularGroup.closedFordHoroball`. -/
theorem closedFordHoroball_def (p q : ℤ) :
    closedFordHoroball p q = {τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) ≤ τ.im} := by
  rfl

/-- Membership characterization for `ModularGroup.closedFordHoroball`. -/
@[simp, grind =]
theorem mem_closedFordHoroball_iff {p q : ℤ} {τ : ℍ} :
    τ ∈ closedFordHoroball p q ↔ Complex.normSq ((q : ℂ) * τ - p) ≤ τ.im :=
  Iff.rfl

/-- The Ford horocycle `{τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) = τ.im}` in `ℍ` attached to an
integer pair `(p, q) ∈ ℤ²`. -/
def fordHorocycle (p q : ℤ) : Set ℍ :=
  {τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) = τ.im}

/-- Explicit set-builder formula for `ModularGroup.fordHorocycle`. -/
theorem fordHorocycle_def (p q : ℤ) :
    fordHorocycle p q = {τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) = τ.im} := by
  rfl

/-- Membership characterization for `ModularGroup.fordHorocycle`. -/
@[simp, grind =]
theorem mem_fordHorocycle_iff {p q : ℤ} {τ : ℍ} :
    τ ∈ fordHorocycle p q ↔ Complex.normSq ((q : ℂ) * τ - p) = τ.im :=
  Iff.rfl

/-- The complex point `(p : ℂ) / q + Complex.I / (2 * (q : ℂ) ^ 2)` attached to `p, q : ℤ`, giving
the Euclidean center of the Ford circle at the cusp `p / q` whenever `q ≠ 0`. -/
noncomputable def fordCenter (p q : ℤ) : ℂ :=
  (p : ℂ) / q + Complex.I / (2 * (q : ℂ) ^ 2)

/-- Explicit defining formula for `ModularGroup.fordCenter`. -/
theorem fordCenter_def (p q : ℤ) :
    fordCenter p q = (p : ℂ) / q + Complex.I / (2 * (q : ℂ) ^ 2) := by
  rfl

/-- The real quantity `1 / (2 * (q : ℝ) ^ 2)` attached to `q : ℤ`, giving the Euclidean radius of
the Ford circle of denominator `q` whenever `q ≠ 0`. -/
noncomputable def fordRadius (q : ℤ) : ℝ :=
  1 / (2 * (q : ℝ) ^ 2)

/-- Explicit defining formula for `ModularGroup.fordRadius`. -/
theorem fordRadius_def (q : ℤ) : fordRadius q = 1 / (2 * (q : ℝ) ^ 2) := by
  rfl

/-- For every nonzero integer `q ≠ 0`, the Euclidean Ford radius `fordRadius q` is strictly
positive. -/
theorem fordRadius_pos {q : ℤ} (hq : q ≠ 0) : 0 < fordRadius q := by
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  rw [fordRadius]
  positivity

private lemma re_fordCenter (p q : ℤ) : (fordCenter p q).re = (p : ℝ) / q := by
  have h1 : ((p : ℂ) / q).re = (p : ℝ) / q := by
    change (((p : ℝ) : ℂ) / ((q : ℝ) : ℂ)).re = (p : ℝ) / q
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  have h2 : (Complex.I / (2 * (q : ℂ) ^ 2)).re = 0 := by
    have hqC : 2 * (q : ℂ) ^ 2 = ((2 * (q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hqC, Complex.div_ofReal_re, Complex.I_re, zero_div]
  rw [fordCenter, Complex.add_re, h1, h2, add_zero]

private lemma im_fordCenter (p q : ℤ) : (fordCenter p q).im = fordRadius q := by
  have h1 : ((p : ℂ) / q).im = 0 := by
    change (((p : ℝ) : ℂ) / ((q : ℝ) : ℂ)).im = 0
    rw [← Complex.ofReal_div, Complex.ofReal_im]
  have h2 : (Complex.I / (2 * (q : ℂ) ^ 2)).im = 1 / (2 * (q : ℝ) ^ 2) := by
    have hqC : 2 * (q : ℂ) ^ 2 = ((2 * (q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hqC, Complex.div_ofReal_im, Complex.I_im]
  rw [fordCenter, fordRadius, Complex.add_im, h1, h2, zero_add]

/-! ### Euclidean Disk Identification, Real Tangency, and Vertical Geodesic Criterion -/

/-- At `(p, q) = (1, 0)`, the open Ford horoball `fordHoroball 1 0` equals the cusp horoball
`inftyHoroball 1`. -/
@[simp]
theorem fordHoroball_one_zero : fordHoroball 1 0 = inftyHoroball 1 := by
  ext τ
  simp

/-- At `(p, q) = (-1, 0)`, the open Ford horoball `fordHoroball (-1) 0` equals the cusp horoball
`inftyHoroball 1`. -/
@[simp]
theorem fordHoroball_neg_one_zero : fordHoroball (-1) 0 = inftyHoroball 1 := by
  ext τ
  simp

/-- At `(p, q) = (1, 0)`, the closed Ford horoball `closedFordHoroball 1 0` equals
`closedInftyHoroball 1`. -/
@[simp]
theorem closedFordHoroball_one_zero : closedFordHoroball 1 0 = closedInftyHoroball 1 := by
  ext τ
  simp

/-- At `(p, q) = (-1, 0)`, the closed Ford horoball `closedFordHoroball (-1) 0` equals
`closedInftyHoroball 1`. -/
@[simp]
theorem closedFordHoroball_neg_one_zero : closedFordHoroball (-1) 0 = closedInftyHoroball 1 := by
  ext τ
  simp

/-- At `(p, q) = (1, 0)`, the Ford horocycle `fordHorocycle 1 0` equals `inftyHorocycle 1`. -/
@[simp]
theorem fordHorocycle_one_zero : fordHorocycle 1 0 = inftyHorocycle 1 := by
  ext τ
  simp [eq_comm]

/-- At `(p, q) = (-1, 0)`, the Ford horocycle `fordHorocycle (-1) 0` equals `inftyHorocycle 1`. -/
@[simp]
theorem fordHorocycle_neg_one_zero : fordHorocycle (-1) 0 = inftyHorocycle 1 := by
  ext τ
  simp [eq_comm]

/-- For every nonzero denominator `q ≠ 0` and every `z : ℂ`,
`Complex.normSq (z - fordCenter p q) - fordRadius q ^ 2 =
(Complex.normSq ((q : ℂ) * z - p) - z.im) / (q : ℝ) ^ 2`. -/
theorem normSq_sub_fordCenter_sub_fordRadius_sq {p q : ℤ} (hq : q ≠ 0) (z : ℂ) :
    Complex.normSq (z - fordCenter p q) - fordRadius q ^ 2 =
      (Complex.normSq ((q : ℂ) * z - p) - z.im) / (q : ℝ) ^ 2 := by
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, re_fordCenter, im_fordCenter, fordRadius]
  field_simp
  ring

/-- For `q ≠ 0` and `τ : ℍ`, `τ` belongs to the open Ford horoball `fordHoroball p q` if and only
if `(τ : ℂ)` belongs to the open Euclidean disk `Metric.ball (fordCenter p q) (fordRadius q)`. -/
theorem mem_fordHoroball_iff_mem_ball {p q : ℤ} (hq : q ≠ 0) {τ : ℍ} :
    τ ∈ fordHoroball p q ↔ (τ : ℂ) ∈ Metric.ball (fordCenter p q) (fordRadius q) := by
  have hq_sq : 0 < (q : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hq)
  have hr : 0 < fordRadius q := fordRadius_pos hq
  rw [mem_fordHoroball_iff, Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
    ← Complex.normSq_eq_norm_sq, ← sub_neg,
    ← sub_neg (a := Complex.normSq ((τ : ℂ) - fordCenter p q)),
    normSq_sub_fordCenter_sub_fordRadius_sq hq, div_neg_iff]
  constructor
  · intro h
    exact Or.inr ⟨by linarith [τ.coe_im], hq_sq⟩
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩) <;> linarith [τ.coe_im]

/-- For `q ≠ 0` and `τ : ℍ`, `τ` belongs to `closedFordHoroball p q` if and only if `(τ : ℂ)`
belongs to `Metric.closedBall (fordCenter p q) (fordRadius q)`. -/
theorem mem_closedFordHoroball_iff_mem_closedBall {p q : ℤ} (hq : q ≠ 0) {τ : ℍ} :
    τ ∈ closedFordHoroball p q ↔ (τ : ℂ) ∈ Metric.closedBall (fordCenter p q) (fordRadius q) := by
  have hq_sq : 0 < (q : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hq)
  have hr : 0 < fordRadius q := fordRadius_pos hq
  rw [mem_closedFordHoroball_iff, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) hr.le, ← Complex.normSq_eq_norm_sq, ← sub_nonpos,
    ← sub_nonpos (a := Complex.normSq ((τ : ℂ) - fordCenter p q)),
    normSq_sub_fordCenter_sub_fordRadius_sq hq, div_nonpos_iff]
  constructor
  · intro h
    exact Or.inr ⟨by linarith [τ.coe_im], hq_sq.le⟩
  · rintro (⟨_, hle⟩ | ⟨hle, _⟩) <;> linarith [τ.coe_im]

/-- For `q ≠ 0` and `τ : ℍ`, `τ` belongs to `fordHorocycle p q` if and only if `(τ : ℂ)` belongs
to the Euclidean Ford circle `Metric.sphere (fordCenter p q) (fordRadius q)`. -/
theorem mem_fordHorocycle_iff_mem_sphere {p q : ℤ} (hq : q ≠ 0) {τ : ℍ} :
    τ ∈ fordHorocycle p q ↔ (τ : ℂ) ∈ Metric.sphere (fordCenter p q) (fordRadius q) := by
  have hq_sq : (q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hq)
  have hr : 0 < fordRadius q := fordRadius_pos hq
  rw [mem_fordHorocycle_iff, Metric.mem_sphere, dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) hr.le, ← Complex.normSq_eq_norm_sq, ← sub_eq_zero,
    ← sub_eq_zero (a := Complex.normSq ((τ : ℂ) - fordCenter p q)),
    normSq_sub_fordCenter_sub_fordRadius_sq hq, div_eq_zero_iff, or_iff_left hq_sq, τ.coe_im]

/-- Every complex number `z : ℂ` inside the open Euclidean Ford disk
`Metric.ball (fordCenter p q) (fordRadius q)` (`q ≠ 0`) lies strictly in the upper half-plane
(`0 < z.im`). -/
theorem im_pos_of_mem_ball_fordCenter {p q : ℤ} (hq : q ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (fordCenter p q) (fordRadius q)) : 0 < z.im := by
  have hr : 0 < fordRadius q := fordRadius_pos hq
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have him : |z.im - fordRadius q| ≤ ‖z - fordCenter p q‖ := by
    simpa [Complex.sub_im, im_fordCenter] using Complex.abs_im_le_norm (z - fordCenter p q)
  have hlt : |z.im - fordRadius q| < fordRadius q := him.trans_lt hz
  linarith [(abs_lt.mp hlt).1, hr]

/-- Real-axis tangency of the Euclidean Ford circle (`q ≠ 0`): a real point `(x : ℂ)` belongs to
`Metric.sphere (fordCenter p q) (fordRadius q)` if and only if `x = (p : ℝ) / q`. -/
theorem ofReal_mem_sphere_fordCenter_iff {p q : ℤ} (hq : q ≠ 0) {x : ℝ} :
    (x : ℂ) ∈ Metric.sphere (fordCenter p q) (fordRadius q) ↔ x = (p : ℝ) / q := by
  have hr : 0 < fordRadius q := fordRadius_pos hq
  rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr.le,
    ← Complex.normSq_eq_norm_sq, ← sub_eq_zero]
  have hexp : Complex.normSq ((x : ℂ) - fordCenter p q) - fordRadius q ^ 2 =
      (x - (p : ℝ) / q) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      re_fordCenter, im_fordCenter]
    ring
  rw [hexp, sq_eq_zero_iff, sub_eq_zero]

/-- Vertical geodesic criterion (`q ≠ 0`): the vertical geodesic `{τ : ℍ | τ.re = x}` meets the
open Ford horoball `fordHoroball p q` if and only if `|x - (p : ℝ) / q| < 1 / (2 * (q : ℝ) ^ 2)`. -/
theorem exists_re_eq_and_mem_fordHoroball_iff {p q : ℤ} (hq : q ≠ 0) (x : ℝ) :
    (∃ τ : ℍ, τ.re = x ∧ τ ∈ fordHoroball p q) ↔
      |x - (p : ℝ) / q| < 1 / (2 * (q : ℝ) ^ 2) := by
  have hr : 0 < fordRadius q := fordRadius_pos hq
  constructor
  · rintro ⟨τ, rfl, hτ⟩
    have hball := (mem_fordHoroball_iff_mem_ball hq).mp hτ
    rw [Metric.mem_ball, dist_eq_norm] at hball
    have hre : |τ.re - (p : ℝ) / q| ≤ ‖(τ : ℂ) - fordCenter p q‖ := by
      simpa [Complex.sub_re, re_fordCenter] using Complex.abs_re_le_norm ((τ : ℂ) - fordCenter p q)
    exact (hre.trans_lt hball).trans_eq (fordRadius_def q)
  · intro hx
    let τ : ℍ := ⟨(x : ℂ) + (fordRadius q : ℂ) * Complex.I, by
      simp [fordRadius_pos hq]⟩
    refine ⟨τ, by simp [τ], (mem_fordHoroball_iff_mem_ball hq).mpr ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
      ← Complex.normSq_eq_norm_sq]
    have hnorm : Complex.normSq ((τ : ℂ) - fordCenter p q) = (x - (p : ℝ) / q) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [τ, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, re_fordCenter, im_fordCenter]
      ring
    rw [hnorm, sq_lt_sq, abs_of_pos hr, fordRadius_def]
    exact hx

/-! ### Fundamental Ford Center-Distance Identity -/

/-- For all integers `p₁, q₁, p₂, q₂` with `q₁ ≠ 0` and `q₂ ≠ 0`,
`dist (fordCenter p₁ q₁) (fordCenter p₂ q₂) ^ 2 - (fordRadius q₁ + fordRadius q₂) ^ 2 =
(((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) ^ 2 - 1) / ((q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2)`. -/
theorem dist_fordCenter_sq_sub_add_fordRadius_sq {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    dist (fordCenter p₁ q₁) (fordCenter p₂ q₂) ^ 2 - (fordRadius q₁ + fordRadius q₂) ^ 2 =
      (((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) ^ 2 - 1) / ((q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2) := by
  have hq₁R : (q₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq₁
  have hq₂R : (q₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq₂
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, re_fordCenter, im_fordCenter, fordRadius,
    Int.cast_sub, Int.cast_mul]
  field_simp
  ring

/-! ### Disjointness and Farey Tangency of Ford Circles -/

/-- If `0 < q₁`, `0 < q₂`, and `p₁ * q₂ ≠ p₂ * q₁`, then the open Euclidean Ford disks
`Metric.ball (fordCenter p₁ q₁) (fordRadius q₁)` and
`Metric.ball (fordCenter p₂ q₂) (fordRadius q₂)` are disjoint. -/
theorem disjoint_ball_fordCenter {p₁ q₁ p₂ q₂ : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hne : p₁ * q₂ ≠ p₂ * q₁) :
    Disjoint (Metric.ball (fordCenter p₁ q₁) (fordRadius q₁))
      (Metric.ball (fordCenter p₂ q₂) (fordRadius q₂)) := by
  apply Metric.ball_disjoint_ball
  have hsub_ne : p₁ * q₂ - p₂ * q₁ ≠ 0 := sub_ne_zero.mpr hne
  have hsq_ge : (1 : ℝ) ≤ ((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ (p₁ * q₂ - p₂ * q₁) ^ 2 := Int.one_le_abs hsub_ne |>.trans (by
      rw [← sq_abs]
      nlinarith [abs_nonneg (p₁ * q₂ - p₂ * q₁)])
    exact_mod_cast h1
  have hdiff_nonneg :
      0 ≤ dist (fordCenter p₁ q₁) (fordCenter p₂ q₂) ^ 2 -
        (fordRadius q₁ + fordRadius q₂) ^ 2 := by
    rw [dist_fordCenter_sq_sub_add_fordRadius_sq hq₁.ne' hq₂.ne']
    exact div_nonneg (by linarith) (by positivity)
  have hr_nonneg : 0 ≤ fordRadius q₁ + fordRadius q₂ :=
    add_nonneg (fordRadius_pos hq₁.ne').le (fordRadius_pos hq₂.ne').le
  nlinarith [dist_nonneg (x := fordCenter p₁ q₁) (y := fordCenter p₂ q₂)]

/-- If `0 < q₁`, `0 < q₂`, and `p₁ * q₂ ≠ p₂ * q₁`, then the open Ford horoballs
`fordHoroball p₁ q₁` and `fordHoroball p₂ q₂` are disjoint in `ℍ`. -/
theorem disjoint_fordHoroball {p₁ q₁ p₂ q₂ : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hne : p₁ * q₂ ≠ p₂ * q₁) :
    Disjoint (fordHoroball p₁ q₁) (fordHoroball p₂ q₂) := by
  rw [Set.disjoint_left]
  intro τ h₁ h₂
  exact Set.disjoint_left.mp (disjoint_ball_fordCenter hq₁ hq₂ hne)
    ((mem_fordHoroball_iff_mem_ball hq₁.ne').mp h₁)
    ((mem_fordHoroball_iff_mem_ball hq₂.ne').mp h₂)

/-- If `0 < q₁`, `0 < q₂`, and `1 < |p₁ * q₂ - p₂ * q₁|`, then the closed Euclidean Ford disks
`Metric.closedBall (fordCenter p₁ q₁) (fordRadius q₁)` and
`Metric.closedBall (fordCenter p₂ q₂) (fordRadius q₂)` are disjoint. -/
theorem disjoint_closedBall_fordCenter_of_one_lt_abs {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hgt : 1 < |p₁ * q₂ - p₂ * q₁|) :
    Disjoint (Metric.closedBall (fordCenter p₁ q₁) (fordRadius q₁))
      (Metric.closedBall (fordCenter p₂ q₂) (fordRadius q₂)) := by
  apply Metric.closedBall_disjoint_closedBall
  have hsq_gt : (1 : ℝ) < ((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) ^ 2 := by
    have h2 : (2 : ℤ) ≤ |p₁ * q₂ - p₂ * q₁| := hgt
    have h4 : (4 : ℤ) ≤ (p₁ * q₂ - p₂ * q₁) ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have h4R : (4 : ℝ) ≤ ((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) ^ 2 := by exact_mod_cast h4
    linarith
  have hq_pos : 0 < (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 := by
    have h1 : (0 : ℝ) < q₁ := Int.cast_pos.mpr hq₁
    have h2 : (0 : ℝ) < q₂ := Int.cast_pos.mpr hq₂
    positivity
  have hdiff_pos :
      0 < dist (fordCenter p₁ q₁) (fordCenter p₂ q₂) ^ 2 -
        (fordRadius q₁ + fordRadius q₂) ^ 2 := by
    rw [dist_fordCenter_sq_sub_add_fordRadius_sq hq₁.ne' hq₂.ne']
    exact div_pos (by linarith) hq_pos
  have hr_pos : 0 < fordRadius q₁ + fordRadius q₂ :=
    add_pos (fordRadius_pos hq₁.ne') (fordRadius_pos hq₂.ne')
  nlinarith [dist_nonneg (x := fordCenter p₁ q₁) (y := fordCenter p₂ q₂)]

/-- If `0 < q₁`, `0 < q₂`, and `1 < |p₁ * q₂ - p₂ * q₁|`, then the closed Ford horoballs
`closedFordHoroball p₁ q₁` and `closedFordHoroball p₂ q₂` are disjoint in `ℍ`. -/
theorem disjoint_closedFordHoroball_of_one_lt_abs {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hgt : 1 < |p₁ * q₂ - p₂ * q₁|) :
    Disjoint (closedFordHoroball p₁ q₁) (closedFordHoroball p₂ q₂) := by
  rw [Set.disjoint_left]
  intro τ h₁ h₂
  exact Set.disjoint_left.mp (disjoint_closedBall_fordCenter_of_one_lt_abs hq₁ hq₂ hgt)
    ((mem_closedFordHoroball_iff_mem_closedBall hq₁.ne').mp h₁)
    ((mem_closedFordHoroball_iff_mem_closedBall hq₂.ne').mp h₂)

/-- The upper-half-plane tangency point
`((p₁ * q₁ + p₂ * q₂ : ℤ) + Complex.I) / ((q₁ ^ 2 + q₂ ^ 2 : ℤ) : ℂ)` of two adjacent Farey
Ford circles with positive denominators `0 < q₁` and `0 < q₂`. -/
noncomputable def fordTangencyPoint (p₁ q₁ p₂ q₂ : ℤ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) : ℍ :=
  ⟨((p₁ * q₁ + p₂ * q₂ : ℤ) + Complex.I) / ((q₁ ^ 2 + q₂ ^ 2 : ℤ) : ℂ), by
    have hpos : (0 : ℝ) < ((q₁ ^ 2 + q₂ ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast add_pos (sq_pos_of_pos hq₁) (sq_pos_of_pos hq₂)
    have hne : ((q₁ ^ 2 + q₂ ^ 2 : ℤ) : ℂ) = (((q₁ ^ 2 + q₂ ^ 2 : ℤ) : ℝ) : ℂ) := by norm_cast
    rw [hne, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.intCast_im, Complex.I_im, zero_add]
    exact div_pos one_pos hpos⟩

/-- Explicit coercion formula for `ModularGroup.fordTangencyPoint`. -/
@[simp]
theorem coe_fordTangencyPoint (p₁ q₁ p₂ q₂ : ℤ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    ((fordTangencyPoint p₁ q₁ p₂ q₂ hq₁ hq₂ : ℍ) : ℂ) =
      ((p₁ * q₁ + p₂ * q₂ : ℤ) + Complex.I) / ((q₁ ^ 2 + q₂ ^ 2 : ℤ) : ℂ) := by
  rfl

private lemma dist_fordCenter_eq_add_fordRadius_of_abs_eq_one {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (habs : |p₁ * q₂ - p₂ * q₁| = 1) :
    dist (fordCenter p₁ q₁) (fordCenter p₂ q₂) = fordRadius q₁ + fordRadius q₂ := by
  have hsq : ((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) ^ 2 = 1 := by
    have h1 : (p₁ * q₂ - p₂ * q₁) ^ 2 = 1 := by
      rw [← sq_abs, habs, one_pow]
    exact_mod_cast h1
  have hdiff := dist_fordCenter_sq_sub_add_fordRadius_sq hq₁.ne' hq₂.ne' (p₁ := p₁) (p₂ := p₂)
  rw [hsq, sub_self, zero_div, sub_eq_zero] at hdiff
  have hr_pos : 0 ≤ fordRadius q₁ + fordRadius q₂ :=
    add_nonneg (fordRadius_pos hq₁.ne').le (fordRadius_pos hq₂.ne').le
  exact (sq_eq_sq₀ dist_nonneg hr_pos).mp hdiff

private lemma weighted_fordCenter_eq_fordTangencyPoint {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    ((fordRadius q₂ : ℂ) * fordCenter p₁ q₁ + (fordRadius q₁ : ℂ) * fordCenter p₂ q₂) /
        ((fordRadius q₁ + fordRadius q₂ : ℝ) : ℂ) =
      (fordTangencyPoint p₁ q₁ p₂ q₂ hq₁ hq₂ : ℂ) := by
  have hq₁C : (q₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq₁.ne'
  have hq₂C : (q₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq₂.ne'
  have hsumC : ((q₁ ^ 2 + q₂ ^ 2 : ℤ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℤ) < q₁ ^ 2 + q₂ ^ 2 := add_pos (sq_pos_of_pos hq₁) (sq_pos_of_pos hq₂)
    exact Int.cast_ne_zero.mpr hpos.ne'
  have hrC : ((fordRadius q₁ + fordRadius q₂ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (add_pos (fordRadius_pos hq₁.ne') (fordRadius_pos hq₂.ne')).ne'
  rw [coe_fordTangencyPoint, div_eq_div_iff hrC hsumC]
  simp only [fordCenter, fordRadius]
  push_cast
  field_simp [hq₁C, hq₂C]
  ring

private lemma fordTangencyPoint_mem_sphere_inter {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (habs : |p₁ * q₂ - p₂ * q₁| = 1) :
    (fordTangencyPoint p₁ q₁ p₂ q₂ hq₁ hq₂ : ℂ) ∈
      Metric.sphere (fordCenter p₁ q₁) (fordRadius q₁) ∩
        Metric.sphere (fordCenter p₂ q₂) (fordRadius q₂) := by
  have hdist := dist_fordCenter_eq_add_fordRadius_of_abs_eq_one hq₁ hq₂ habs
  have hr₁ : 0 < fordRadius q₁ := fordRadius_pos hq₁.ne'
  have hr₂ : 0 < fordRadius q₂ := fordRadius_pos hq₂.ne'
  have hr_sum : 0 < fordRadius q₁ + fordRadius q₂ := add_pos hr₁ hr₂
  have hrC : ((fordRadius q₁ + fordRadius q₂ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hr_sum.ne'
  rw [Set.mem_inter_iff, Metric.mem_sphere, Metric.mem_sphere,
    ← weighted_fordCenter_eq_fordTangencyPoint hq₁ hq₂]
  set c₁ := fordCenter p₁ q₁
  set c₂ := fordCenter p₂ q₂
  set r₁ := fordRadius q₁
  set r₂ := fordRadius q₂
  have hsub₁ : ((r₂ : ℂ) * c₁ + (r₁ : ℂ) * c₂) / ((r₁ + r₂ : ℝ) : ℂ) - c₁ =
      (r₁ : ℂ) * (c₂ - c₁) / ((r₁ + r₂ : ℝ) : ℂ) := by
    rw [sub_eq_iff_eq_add, div_add' _ _ _ hrC, div_eq_div_iff hrC hrC]
    push_cast
    ring
  have hsub₂ : ((r₂ : ℂ) * c₁ + (r₁ : ℂ) * c₂) / ((r₁ + r₂ : ℝ) : ℂ) - c₂ =
      (r₂ : ℂ) * (c₁ - c₂) / ((r₁ + r₂ : ℝ) : ℂ) := by
    rw [sub_eq_iff_eq_add, div_add' _ _ _ hrC, div_eq_div_iff hrC hrC]
    push_cast
    ring
  constructor
  · rw [dist_eq_norm, hsub₁, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr_sum.le, ← dist_eq_norm, dist_comm,
      hdist, mul_div_cancel_right₀ _ hr_sum.ne']
  · rw [dist_eq_norm, hsub₂, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr₂.le, Real.norm_of_nonneg hr_sum.le, ← dist_eq_norm, hdist,
      mul_div_cancel_right₀ _ hr_sum.ne']

private lemma eq_weighted_midpoint_of_mem_sphere_inter {c₁ c₂ z : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hc : dist c₁ c₂ = r₁ + r₂)
    (hz₁ : dist z c₁ = r₁) (hz₂ : dist z c₂ = r₂) :
    z = ((r₂ : ℂ) * c₁ + (r₁ : ℂ) * c₂) / ((r₁ + r₂ : ℝ) : ℂ) := by
  have hr_pos : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  have hrC_ne : ((r₁ + r₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  set u : ℂ := z - c₁
  set v : ℂ := c₂ - z
  have hu : Complex.normSq u = r₁ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, hz₁]
  have hv : Complex.normSq v = r₂ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, dist_comm, hz₂]
  have huv : Complex.normSq (u + v) = (r₁ + r₂) ^ 2 := by
    have hsum : u + v = c₂ - c₁ := by simp [u, v]
    rw [hsum, Complex.normSq_eq_norm_sq, ← dist_eq_norm, dist_comm, hc]
  have hzero : Complex.normSq ((r₂ : ℂ) * u - (r₁ : ℂ) * v) = 0 := by
    rw [Complex.normSq_apply] at hu hv huv ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at huv ⊢
    nlinarith
  have heq : (r₂ : ℂ) * (z - c₁) - (r₁ : ℂ) * (c₂ - z) = 0 :=
    Complex.normSq_eq_zero.mp hzero
  rw [eq_div_iff hrC_ne]
  push_cast
  linear_combination heq

private lemma cross_mul_ne_of_coprime_ne {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop₁ : IsCoprime p₁ q₁) (hcop₂ : IsCoprime p₂ q₂)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    p₁ * q₂ ≠ p₂ * q₁ := by
  intro heq
  apply hne
  have h1 : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_left ⟨p₂, by linear_combination heq⟩
  have h2 : q₂ ∣ q₁ := hcop₂.symm.dvd_of_dvd_mul_left ⟨p₁, by linear_combination -heq⟩
  have hq : q₁ = q₂ := Int.dvd_antisymm hq₁.le hq₂.le h1 h2
  subst hq
  have hp : p₁ = p₂ := mul_right_cancel₀ hq₁.ne' heq
  subst hp
  rfl

/-- Farey tangency characterization: for reduced fractions `p₁ / q₁` and `p₂ / q₂` with `0 < q₁`,
`0 < q₂`, `IsCoprime p₁ q₁`, `IsCoprime p₂ q₂`, and `(p₁, q₁) ≠ (p₂, q₂)`, the Euclidean Ford
circles meet if and only if `|p₁ * q₂ - p₂ * q₁| = 1`. -/
theorem nonempty_sphere_fordCenter_inter_iff {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop₁ : IsCoprime p₁ q₁) (hcop₂ : IsCoprime p₂ q₂)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    (Metric.sphere (fordCenter p₁ q₁) (fordRadius q₁) ∩
        Metric.sphere (fordCenter p₂ q₂) (fordRadius q₂)).Nonempty ↔
      |p₁ * q₂ - p₂ * q₁| = 1 := by
  constructor
  · rintro ⟨z, hz₁, hz₂⟩
    have hcross : p₁ * q₂ ≠ p₂ * q₁ := cross_mul_ne_of_coprime_ne hq₁ hq₂ hcop₁ hcop₂ hne
    have hge : 1 ≤ |p₁ * q₂ - p₂ * q₁| := Int.one_le_abs (sub_ne_zero.mpr hcross)
    by_contra hne_one
    have hgt : 1 < |p₁ * q₂ - p₂ * q₁| := lt_of_le_of_ne hge (Ne.symm hne_one)
    exact Set.disjoint_left.mp (disjoint_closedBall_fordCenter_of_one_lt_abs hq₁ hq₂ hgt)
      (Metric.sphere_subset_closedBall hz₁) (Metric.sphere_subset_closedBall hz₂)
  · intro habs
    exact ⟨(fordTangencyPoint p₁ q₁ p₂ q₂ hq₁ hq₂ : ℂ),
      fordTangencyPoint_mem_sphere_inter hq₁ hq₂ habs⟩

/-- When `0 < q₁`, `0 < q₂`, and `|p₁ * q₂ - p₂ * q₁| = 1`, the intersection of the two Euclidean
Ford circles is the singleton `{(fordTangencyPoint p₁ q₁ p₂ q₂ hq₁ hq₂ : ℂ)}`. -/
theorem sphere_fordCenter_inter_eq_singleton {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (habs : |p₁ * q₂ - p₂ * q₁| = 1) :
    Metric.sphere (fordCenter p₁ q₁) (fordRadius q₁) ∩
        Metric.sphere (fordCenter p₂ q₂) (fordRadius q₂) =
      {(fordTangencyPoint p₁ q₁ p₂ q₂ hq₁ hq₂ : ℂ)} := by
  ext z
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz₁, hz₂⟩
    rw [Metric.mem_sphere] at hz₁ hz₂
    have hmid := eq_weighted_midpoint_of_mem_sphere_inter
      (fordRadius_pos hq₁.ne') (fordRadius_pos hq₂.ne')
      (dist_fordCenter_eq_add_fordRadius_of_abs_eq_one hq₁ hq₂ habs) hz₁ hz₂
    exact hmid.trans (weighted_fordCenter_eq_fordTangencyPoint hq₁ hq₂)
  · rintro rfl
    exact fordTangencyPoint_mem_sphere_inter hq₁ hq₂ habs

/-- When `0 < q₁`, `0 < q₂`, and `|p₁ * q₂ - p₂ * q₁| = 1`, the intersection of the two Ford
horocycles in `ℍ` is the singleton `{fordTangencyPoint p₁ q₁ p₂ q₂ hq₁ hq₂}`. -/
theorem fordHorocycle_inter_eq_singleton {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (habs : |p₁ * q₂ - p₂ * q₁| = 1) :
    fordHorocycle p₁ q₁ ∩ fordHorocycle p₂ q₂ = {fordTangencyPoint p₁ q₁ p₂ q₂ hq₁ hq₂} := by
  ext τ
  rw [Set.mem_inter_iff, mem_fordHorocycle_iff_mem_sphere hq₁.ne',
    mem_fordHorocycle_iff_mem_sphere hq₂.ne', ← Set.mem_inter_iff,
    sphere_fordCenter_inter_eq_singleton hq₁ hq₂ habs, Set.mem_singleton_iff,
    Set.mem_singleton_iff, UpperHalfPlane.coe_inj]

/-! ### Farey Mediant Triple Tangency and Concrete Witnesses -/

/-- For positive denominators `0 < q₁` and `0 < q₂`, the Euclidean Ford radius
`fordRadius (q₁ + q₂)` at the mediant denominator `q₁ + q₂ > 0` is strictly positive. -/
theorem fordRadius_mediant_pos {q₁ q₂ : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    0 < fordRadius (q₁ + q₂) :=
  fordRadius_pos (add_pos hq₁ hq₂).ne'

/-- For Farey neighbors satisfying `|p₁ * q₂ - p₂ * q₁| = 1`, the mediant pair
`(p₁ + p₂, q₁ + q₂)` is coprime. -/
theorem isCoprime_mediant_of_abs_sub_eq_one {p₁ q₁ p₂ q₂ : ℤ}
    (habs : |p₁ * q₂ - p₂ * q₁| = 1) :
    IsCoprime (p₁ + p₂) (q₁ + q₂) := by
  rcases eq_or_eq_neg_of_abs_eq habs with h | h
  · exact ⟨q₂, -p₂, by linear_combination h⟩
  · exact ⟨-q₂, p₂, by linear_combination -h⟩

/-- For Farey neighbors with `0 < q₁`, `0 < q₂`, and `|p₁ * q₂ - p₂ * q₁| = 1`, the Euclidean Ford
circle at `(p₁, q₁)` meets the mediant Ford circle at `(p₁ + p₂, q₁ + q₂)` in the unique tangency
point `fordTangencyPoint p₁ q₁ (p₁ + p₂) (q₁ + q₂) hq₁ (add_pos hq₁ hq₂)`. -/
theorem sphere_fordCenter_inter_mediant_left {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (habs : |p₁ * q₂ - p₂ * q₁| = 1) :
    Metric.sphere (fordCenter p₁ q₁) (fordRadius q₁) ∩
        Metric.sphere (fordCenter (p₁ + p₂) (q₁ + q₂)) (fordRadius (q₁ + q₂)) =
      {(fordTangencyPoint p₁ q₁ (p₁ + p₂) (q₁ + q₂) hq₁ (add_pos hq₁ hq₂) : ℂ)} := by
  apply sphere_fordCenter_inter_eq_singleton hq₁ (add_pos hq₁ hq₂)
  have hid : p₁ * (q₁ + q₂) - (p₁ + p₂) * q₁ = p₁ * q₂ - p₂ * q₁ := by ring
  rw [hid, habs]

/-- For Farey neighbors with `0 < q₁`, `0 < q₂`, and `|p₁ * q₂ - p₂ * q₁| = 1`, the mediant
Euclidean Ford circle at `(p₁ + p₂, q₁ + q₂)` meets the Ford circle at `(p₂, q₂)` in the unique
tangency point `fordTangencyPoint (p₁ + p₂) (q₁ + q₂) p₂ q₂ (add_pos hq₁ hq₂) hq₂`. -/
theorem sphere_fordCenter_inter_mediant_right {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (habs : |p₁ * q₂ - p₂ * q₁| = 1) :
    Metric.sphere (fordCenter (p₁ + p₂) (q₁ + q₂)) (fordRadius (q₁ + q₂)) ∩
        Metric.sphere (fordCenter p₂ q₂) (fordRadius q₂) =
      {(fordTangencyPoint (p₁ + p₂) (q₁ + q₂) p₂ q₂ (add_pos hq₁ hq₂) hq₂ : ℂ)} := by
  apply sphere_fordCenter_inter_eq_singleton (add_pos hq₁ hq₂) hq₂
  have hid : (p₁ + p₂) * q₂ - p₂ * (q₁ + q₂) = p₁ * q₂ - p₂ * q₁ := by ring
  rw [hid, habs]

/-- Upper-half-plane horocycle form of left mediant tangency for Farey neighbors (`0 < q₁`,
`0 < q₂`, `|p₁ * q₂ - p₂ * q₁| = 1`). -/
theorem fordHorocycle_inter_mediant_left {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (habs : |p₁ * q₂ - p₂ * q₁| = 1) :
    fordHorocycle p₁ q₁ ∩ fordHorocycle (p₁ + p₂) (q₁ + q₂) =
      {fordTangencyPoint p₁ q₁ (p₁ + p₂) (q₁ + q₂) hq₁ (add_pos hq₁ hq₂)} := by
  apply fordHorocycle_inter_eq_singleton hq₁ (add_pos hq₁ hq₂)
  have hid : p₁ * (q₁ + q₂) - (p₁ + p₂) * q₁ = p₁ * q₂ - p₂ * q₁ := by ring
  rw [hid, habs]

/-- Upper-half-plane horocycle form of right mediant tangency for Farey neighbors (`0 < q₁`,
`0 < q₂`, `|p₁ * q₂ - p₂ * q₁| = 1`). -/
theorem fordHorocycle_inter_mediant_right {p₁ q₁ p₂ q₂ : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (habs : |p₁ * q₂ - p₂ * q₁| = 1) :
    fordHorocycle (p₁ + p₂) (q₁ + q₂) ∩ fordHorocycle p₂ q₂ =
      {fordTangencyPoint (p₁ + p₂) (q₁ + q₂) p₂ q₂ (add_pos hq₁ hq₂) hq₂} := by
  apply fordHorocycle_inter_eq_singleton (add_pos hq₁ hq₂) hq₂
  have hid : (p₁ + p₂) * q₂ - p₂ * (q₁ + q₂) = p₁ * q₂ - p₂ * q₁ := by ring
  rw [hid, habs]

/-- Concrete positive witness: the Farey-adjacent Ford circles at `0 / 1` and `1 / 1` meet at the
unique point `(1 + Complex.I) / 2`. -/
theorem sphere_fordCenter_zero_one_inter_one_one :
    Metric.sphere (fordCenter 0 1) (fordRadius 1) ∩
        Metric.sphere (fordCenter 1 1) (fordRadius 1) =
      {(1 + Complex.I) / 2} := by
  rw [sphere_fordCenter_inter_eq_singleton one_pos one_pos (by norm_num),
    coe_fordTangencyPoint]
  norm_num

/-- Concrete negative witness: the non-adjacent reduced fractions `0 / 1` and `2 / 1` have
disjoint closed Euclidean Ford disks. -/
theorem disjoint_closedBall_fordCenter_zero_one_two_one :
    Disjoint (Metric.closedBall (fordCenter 0 1) (fordRadius 1))
      (Metric.closedBall (fordCenter 2 1) (fordRadius 1)) :=
  disjoint_closedBall_fordCenter_of_one_lt_abs one_pos one_pos (by norm_num)

/-! ### $\mathrm{SL}_2(\mathbb{Z})$ Covariance of the Ford Horoball System -/

/-- For `γ : SL(2, ℤ)`, `p, q : ℤ`, and `τ : ℍ`, setting `(p', q') = (γ 0 0 * p + γ 0 1 * q,
γ 1 0 * p + γ 1 1 * q)` yields `q' * (γ • τ) - p' = (q * τ - p) / denom γ τ`. -/
theorem fordLinearForm_smul (γ : SL(2, ℤ)) (p q : ℤ) (τ : ℍ) :
    ((γ 1 0 * p + γ 1 1 * q : ℤ) : ℂ) * (γ • τ : ℍ) - (γ 0 0 * p + γ 0 1 * q : ℤ) =
      ((q : ℂ) * τ - p) / UpperHalfPlane.denom γ τ := by
  have hdet : (γ 0 0 : ℂ) * γ 1 1 - (γ 0 1 : ℂ) * γ 1 0 = 1 := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hden : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hden_eq : UpperHalfPlane.denom γ τ = (γ 1 0 : ℂ) * τ + γ 1 1 := by
    simp [ModularGroup.denom_apply]
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [← hden_eq]
  field_simp [hden]
  rw [hden_eq]
  push_cast
  linear_combination ((q : ℂ) * τ - p) * hdet

/-- Automorphy scaling of the Ford defining function under `γ : SL(2, ℤ)`:
`|q' (γ • τ) - p'|^2 - Im(γ • τ) = (|q τ - p|^2 - Im τ) / |denom γ τ|^2`. -/
theorem normSq_fordLinearForm_smul_sub_im (γ : SL(2, ℤ)) (p q : ℤ) (τ : ℍ) :
    Complex.normSq
        (((γ 1 0 * p + γ 1 1 * q : ℤ) : ℂ) * (γ • τ : ℍ) - (γ 0 0 * p + γ 0 1 * q : ℤ)) -
      (γ • τ).im =
      (Complex.normSq ((q : ℂ) * τ - p) - τ.im) /
        Complex.normSq (UpperHalfPlane.denom γ τ) := by
  rw [fordLinearForm_smul, map_div₀, ModularGroup.im_smul_eq_div_normSq, sub_div]

private lemma inv_linear_row_zero (γ : SL(2, ℤ)) (p q : ℤ) :
    γ⁻¹ 0 0 * (γ 0 0 * p + γ 0 1 * q) + γ⁻¹ 0 1 * (γ 1 0 * p + γ 1 1 * q) = p := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have h00 : γ⁻¹ 0 0 = γ 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have h01 : γ⁻¹ 0 1 = -γ 0 1 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rw [h00, h01]
  linear_combination p * hdet

private lemma inv_linear_row_one (γ : SL(2, ℤ)) (p q : ℤ) :
    γ⁻¹ 1 0 * (γ 0 0 * p + γ 0 1 * q) + γ⁻¹ 1 1 * (γ 1 0 * p + γ 1 1 * q) = q := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have h10 : γ⁻¹ 1 0 = -γ 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have h11 : γ⁻¹ 1 1 = γ 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rw [h10, h11]
  linear_combination q * hdet

private lemma inv_normSq_fordLinearForm_sub_im (γ : SL(2, ℤ)) (p q : ℤ) (τ : ℍ) :
    Complex.normSq ((q : ℂ) * (γ⁻¹ • τ : ℍ) - p) - (γ⁻¹ • τ).im =
      (Complex.normSq
          (((γ 1 0 * p + γ 1 1 * q : ℤ) : ℂ) * τ - (γ 0 0 * p + γ 0 1 * q : ℤ)) - τ.im) /
        Complex.normSq (UpperHalfPlane.denom (γ⁻¹ : SL(2, ℤ)) τ) := by
  have hrel := normSq_fordLinearForm_smul_sub_im γ⁻¹
    (γ 0 0 * p + γ 0 1 * q) (γ 1 0 * p + γ 1 1 * q) τ
  rwa [inv_linear_row_zero γ p q, inv_linear_row_one γ p q] at hrel

/-- Unconditional $\mathrm{SL}_2(\mathbb{Z})$ covariance of open Ford horoballs:
`γ • fordHoroball p q = fordHoroball (γ 0 0 * p + γ 0 1 * q) (γ 1 0 * p + γ 1 1 * q)`. -/
theorem smul_fordHoroball (γ : SL(2, ℤ)) (p q : ℤ) :
    γ • fordHoroball p q = fordHoroball (γ 0 0 * p + γ 0 1 * q) (γ 1 0 * p + γ 1 1 * q) := by
  ext τ
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_fordHoroball_iff, mem_fordHoroball_iff,
    ← sub_neg, ← sub_neg (b := τ.im), inv_normSq_fordLinearForm_sub_im, div_neg_iff]
  have hpos : 0 < Complex.normSq (UpperHalfPlane.denom (γ⁻¹ : SL(2, ℤ)) τ) :=
    UpperHalfPlane.normSq_denom_pos (γ⁻¹ : SL(2, ℤ)) τ.im_ne_zero
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩) <;> linarith
  · intro hneg
    exact Or.inr ⟨hneg, hpos⟩

/-- Unconditional $\mathrm{SL}_2(\mathbb{Z})$ covariance of closed Ford horoballs:
`γ • closedFordHoroball p q =
closedFordHoroball (γ 0 0 * p + γ 0 1 * q) (γ 1 0 * p + γ 1 1 * q)`. -/
theorem smul_closedFordHoroball (γ : SL(2, ℤ)) (p q : ℤ) :
    γ • closedFordHoroball p q =
      closedFordHoroball (γ 0 0 * p + γ 0 1 * q) (γ 1 0 * p + γ 1 1 * q) := by
  ext τ
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_closedFordHoroball_iff, mem_closedFordHoroball_iff,
    ← sub_nonpos, ← sub_nonpos (b := τ.im), inv_normSq_fordLinearForm_sub_im, div_nonpos_iff]
  have hpos : 0 < Complex.normSq (UpperHalfPlane.denom (γ⁻¹ : SL(2, ℤ)) τ) :=
    UpperHalfPlane.normSq_denom_pos (γ⁻¹ : SL(2, ℤ)) τ.im_ne_zero
  constructor
  · rintro (⟨_, hle⟩ | ⟨hle, _⟩) <;> linarith
  · intro hle
    exact Or.inr ⟨hle, hpos.le⟩

/-- Unconditional $\mathrm{SL}_2(\mathbb{Z})$ covariance of Ford horocycles:
`γ • fordHorocycle p q = fordHorocycle (γ 0 0 * p + γ 0 1 * q) (γ 1 0 * p + γ 1 1 * q)`. -/
theorem smul_fordHorocycle (γ : SL(2, ℤ)) (p q : ℤ) :
    γ • fordHorocycle p q =
      fordHorocycle (γ 0 0 * p + γ 0 1 * q) (γ 1 0 * p + γ 1 1 * q) := by
  ext τ
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_fordHorocycle_iff, mem_fordHorocycle_iff,
    ← sub_eq_zero, ← sub_eq_zero (b := τ.im), inv_normSq_fordLinearForm_sub_im,
    div_eq_zero_iff,
    or_iff_left (UpperHalfPlane.normSq_denom_ne_zero (γ⁻¹ : SL(2, ℤ)) τ.im_ne_zero)]

/-- Every $\mathrm{SL}_2(\mathbb{Z})$-translate of the height-`1` cusp horoball `inftyHoroball 1`
equals the open Ford horoball `fordHoroball (γ 0 0) (γ 1 0)`. -/
theorem smul_inftyHoroball_one (γ : SL(2, ℤ)) :
    γ • inftyHoroball 1 = fordHoroball (γ 0 0) (γ 1 0) := by
  rw [← fordHoroball_one_zero, smul_fordHoroball]
  simp

/-- When `γ 1 0 = 0`, `γ` stabilizes the height-`1` cusp horoball `inftyHoroball 1`. -/
theorem smul_inftyHoroball_one_of_c_eq_zero {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) :
    γ • inftyHoroball 1 = inftyHoroball 1 := by
  have had : γ 0 0 * γ 1 1 = 1 := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h
    exact h
  rw [smul_inftyHoroball_one, hc]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨ha, _⟩ | ⟨ha, _⟩
  · rw [ha, fordHoroball_one_zero]
  · rw [ha, fordHoroball_neg_one_zero]

/-- When `γ 1 0 ≠ 0`, the translated Ford horoball `fordHoroball (γ 0 0) (γ 1 0)` is disjoint from
`inftyHoroball 1`. -/
theorem disjoint_fordHoroball_inftyHoroball_one {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) :
    Disjoint (fordHoroball (γ 0 0) (γ 1 0)) (inftyHoroball 1) := by
  rw [Set.disjoint_left]
  intro τ hford hinf
  rw [mem_fordHoroball_iff] at hford
  rw [mem_inftyHoroball_iff] at hinf
  have hc_sq : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ (γ 1 0) ^ 2 := by
      have habs := Int.one_le_abs hc
      rw [← sq_abs]
      nlinarith [abs_nonneg (γ 1 0)]
    exact_mod_cast h1
  have him_sq : (γ 1 0 : ℝ) ^ 2 * τ.im ^ 2 ≤ Complex.normSq ((γ 1 0 : ℂ) * τ - γ 0 0) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      zero_mul, add_zero, sub_zero]
    nlinarith [sq_nonneg ((γ 1 0 : ℝ) * τ.re - γ 0 0)]
  have h1 : τ.im ^ 2 ≤ (γ 1 0 : ℝ) ^ 2 * τ.im ^ 2 := by nlinarith [sq_nonneg τ.im]
  nlinarith [τ.im_pos]

end ModularGroup

end
