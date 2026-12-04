module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import PaperLib.AlgebraicTopology.Disk.Interior
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
public import TauCeti.Topology.Homotopy.DeformationRetract

import Mathlib.Analysis.Convex.Contractible

/-!
# Punctured Closed-Ball Geometry, Quadratic Ray Retractions, and Disk Local Homology

This module develops the geometric and local-homological foundations for closed Euclidean balls and
`TopCat.disk n`:

1. **Convexity and contractibility of boundary-punctured closed balls**:
   - Strict Cauchy--Schwarz convexity
     `Topology.CWComplex.convex_closedBall_sdiff_singleton_of_mem_sphere` and contractibility
     `Topology.CWComplex.contractibleSpace_closedBall_sdiff_singleton_of_mem_sphere` of
     `closedBall (0 : E) 1 \ {y}` for any `y ∈ sphere (0 : E) 1` in a real inner product space `E`.
2. **Explicit quadratic ray strong deformation retractions**:
   - `Topology.CWComplex.puncturedClosedBallSphereRetraction` and
     `Topology.CWComplex.puncturedClosedBallSphereDeformationRetract` retracting
     `closedBall (0 : E) 1 \ {y}` onto `sphere (0 : E) 1 \ {y}` along rays from `y ∈ sphere 0 1`
     with scale `s(x) = 2(1 - ⟪y, x⟫) / ‖x - y‖² ≥ 1`.
   - `Topology.CWComplex.puncturedClosedBallInteriorRetraction` and
     `Topology.CWComplex.puncturedClosedBallInteriorDeformationRetract` retracting
     `closedBall (0 : E) 1 \ {y₀}` onto `sphere (0 : E) 1` along rays from `y₀ ∈ ball 0 1`
     with scale `s(x) = (-b + √(b² + a c)) / a ≥ 1`.
3. **Local singular homology of `TopCat.disk n`**:
   - Vanishing in every degree at boundary points
     (`Topology.CWComplex.isZero_singularHomology_disk_complSingleton_of_mem_boundary`).
   - Concentration in degree `n` (`≅ R`) at interior points
     (`Topology.CWComplex.singularHomologyDiskComplSingletonIsoOfMemBall`,
     `Topology.CWComplex.isZero_singularHomology_disk_complSingleton_of_mem_ball_of_ne`).

## Main declarations

- `Topology.CWComplex.convex_closedBall_sdiff_singleton_of_mem_sphere`
- `Topology.CWComplex.contractibleSpace_closedBall_sdiff_singleton_of_mem_sphere`
- `Topology.CWComplex.puncturedClosedBallSphereRetraction`
- `Topology.CWComplex.puncturedClosedBallSphereDeformationRetract`
- `Topology.CWComplex.puncturedClosedBallInteriorRetraction`
- `Topology.CWComplex.puncturedClosedBallInteriorDeformationRetract`
- `Topology.CWComplex.isZero_singularHomology_disk_complSingleton_of_mem_boundary`
- `Topology.CWComplex.singularHomologyDiskComplSingletonIsoOfMemBall`
- `Topology.CWComplex.isZero_singularHomology_disk_complSingleton_of_mem_ball_of_ne`
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology
open scoped RealInnerProductSpace unitInterval

universe w v u

namespace Topology.CWComplex

section PuncturedBallGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_lt_one_of_mem_closedBall_sdiff_sphere {x y : E}
    (hy : y ∈ sphere (0 : E) 1) (hx : x ∈ closedBall (0 : E) 1 \ {y}) :
    ⟪y, x⟫ < 1 := by
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx.1
  have hle : ⟪y, x⟫ ≤ 1 :=
    (real_inner_le_norm y x).trans (by rw [hy1, one_mul]; exact hx1)
  refine lt_of_le_of_ne hle fun heq ↦ hx.2 ?_
  have hsub : ‖x - y‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_comm, heq, hy1]
    nlinarith [norm_nonneg x]
  have hzero : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Removing a boundary point `y ∈ sphere 0 1` from the closed unit ball of a real inner product
space preserves convexity. -/
theorem convex_closedBall_sdiff_singleton_of_mem_sphere {y : E} (hy : y ∈ sphere (0 : E) 1) :
    Convex ℝ (closedBall (0 : E) 1 \ {y}) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine ⟨(convex_closedBall (0 : E) 1) hx₁.1 hx₂.1 ha hb hab, fun hsum ↦ ?_⟩
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy1, one_pow]
  have h₁ : ⟪y, x₁⟫ < 1 := inner_lt_one_of_mem_closedBall_sdiff_sphere hy hx₁
  have h₂ : ⟪y, x₂⟫ < 1 := inner_lt_one_of_mem_closedBall_sdiff_sphere hy hx₂
  have heq : a * ⟪y, x₁⟫ + b * ⟪y, x₂⟫ = 1 := by
    calc
      a * ⟪y, x₁⟫ + b * ⟪y, x₂⟫ = ⟪y, a • x₁ + b • x₂⟫ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = ⟪y, y⟫ := by rw [mem_singleton_iff.mp hsum]
      _ = 1 := hyy
  have ha1 : a * ⟪y, x₁⟫ ≤ a := by nlinarith
  have hb1 : b * ⟪y, x₂⟫ ≤ b := by nlinarith
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb_pos : b = 1 := by linarith
    subst hb_pos; linarith
  · have : a * ⟪y, x₁⟫ < a := mul_lt_of_lt_one_right ha_pos h₁
    linarith

/-- For any boundary point `y ∈ sphere 0 1` in a real inner product space, the punctured closed
unit ball `closedBall 0 1 \ {y}` is contractible. -/
theorem contractibleSpace_closedBall_sdiff_singleton_of_mem_sphere {y : E}
    (hy : y ∈ sphere (0 : E) 1) :
    ContractibleSpace ↥(closedBall (0 : E) 1 \ {y}) := by
  refine (convex_closedBall_sdiff_singleton_of_mem_sphere hy).contractibleSpace ⟨0, ?_⟩
  refine ⟨mem_closedBall_self zero_le_one, fun h0 ↦ ?_⟩
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  rw [← mem_singleton_iff.mp h0, norm_zero] at hy1
  exact zero_ne_one hy1

omit [InnerProductSpace ℝ E] in
private lemma sphere_sdiff_subset_closedBall_sdiff {y : E} :
    sphere (0 : E) 1 \ {y} ⊆ closedBall (0 : E) 1 \ {y} :=
  sdiff_le_sdiff_right sphere_subset_closedBall

private def puncturedSphereScale (y x : E) : ℝ :=
  2 * (1 - ⟪y, x⟫) / ‖x - y‖ ^ 2

private lemma two_mul_one_sub_inner_eq {x y : E} (hy : y ∈ sphere (0 : E) 1) :
    2 * (1 - ⟪y, x⟫) = ‖x - y‖ ^ 2 + (1 - ‖x‖ ^ 2) := by
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  rw [norm_sub_sq_real, real_inner_comm, hy1]
  ring

private lemma one_le_puncturedSphereScale {x y : E} (hy : y ∈ sphere (0 : E) 1)
    (hx : x ∈ closedBall (0 : E) 1 \ {y}) :
    1 ≤ puncturedSphereScale y x := by
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx.2))
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx.1
  rw [puncturedSphereScale, le_div_iff₀ hpos, one_mul, two_mul_one_sub_inner_eq hy]
  nlinarith [norm_nonneg x]

private lemma puncturedSphereScale_eq_one_of_mem_sphere {x y : E} (hy : y ∈ sphere (0 : E) 1)
    (hx : x ∈ sphere (0 : E) 1 \ {y}) :
    puncturedSphereScale y x = 1 := by
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx.2))
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx.1
  rw [puncturedSphereScale, two_mul_one_sub_inner_eq hy, hx1, one_pow, sub_self, add_zero,
    div_self hpos.ne']

private lemma puncturedSphereRay_mem {x y : E} (hy : y ∈ sphere (0 : E) 1)
    (hx : x ∈ closedBall (0 : E) 1 \ {y}) :
    y + puncturedSphereScale y x • (x - y) ∈ sphere (0 : E) 1 \ {y} := by
  set s := puncturedSphereScale y x
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr hx.2
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxy)
  have hs_mul : s * ‖x - y‖ ^ 2 = 2 * (1 - ⟪y, x⟫) := div_mul_cancel₀ _ hpos.ne'
  have hs1 : 1 ≤ s := one_le_puncturedSphereScale hy hx
  refine ⟨mem_sphere_zero_iff_norm.mpr ?_, fun h ↦ ?_⟩
  · have hsq : ‖y + s • (x - y)‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs1), mul_pow,
        real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hy1, one_pow]
      nlinarith
    nlinarith [norm_nonneg (y + s • (x - y))]
  · have h0 : s • (x - y) = 0 := by simpa using sub_eq_zero.mpr (mem_singleton_iff.mp h)
    exact hxy ((smul_eq_zero.mp h0).resolve_left (by linarith))

/-- Quadratic ray retraction `x ↦ y + (2(1 - ⟪y, x⟫) / ‖x - y‖²) • (x - y)` of
`closedBall (0 : E) 1 \ {y}` onto `sphere (0 : E) 1 \ {y}` for `y ∈ sphere (0 : E) 1`. -/
def puncturedClosedBallSphereRetraction {y : E} (hy : y ∈ sphere (0 : E) 1) :
    C(↥(closedBall (0 : E) 1 \ {y}), ↥(sphere (0 : E) 1 \ {y})) where
  toFun x := ⟨y + puncturedSphereScale y x.1 • (x.1 - y), puncturedSphereRay_mem hy x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hsub : Continuous fun x : ↥(closedBall (0 : E) 1 \ {y}) ↦ x.1 - y :=
      continuous_subtype_val.sub continuous_const
    have hnum : Continuous fun x : ↥(closedBall (0 : E) 1 \ {y}) ↦ 2 * (1 - ⟪y, x.1⟫) :=
      continuous_const.mul (continuous_const.sub
        (continuous_const.inner continuous_subtype_val))
    have hden : Continuous fun x : ↥(closedBall (0 : E) 1 \ {y}) ↦ ‖x.1 - y‖ ^ 2 :=
      hsub.norm.pow 2
    exact continuous_const.add ((hnum.div hden fun x ↦
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr x.2.2))).ne').smul hsub)

@[simp, grind =]
theorem coe_puncturedClosedBallSphereRetraction_apply {y : E} (hy : y ∈ sphere (0 : E) 1)
    (x : ↥(closedBall (0 : E) 1 \ {y})) :
    (puncturedClosedBallSphereRetraction hy x : E) =
      y + (2 * (1 - ⟪y, x.1⟫) / ‖x.1 - y‖ ^ 2) • (x.1 - y) := by
  rw [puncturedClosedBallSphereRetraction]
  rfl

@[simp]
theorem puncturedClosedBallSphereRetraction_inclusion {y : E} (hy : y ∈ sphere (0 : E) 1)
    (x : ↥(sphere (0 : E) 1 \ {y})) :
    puncturedClosedBallSphereRetraction hy
        (ContinuousMap.inclusion (sdiff_le_sdiff_right sphere_subset_closedBall) x) = x := by
  ext
  change y + puncturedSphereScale y x.1 • (x.1 - y) = x.1
  rw [puncturedSphereScale_eq_one_of_mem_sphere hy x.2, one_smul, add_sub_cancel]

/-- **Quadratic ray strong deformation retraction from a boundary puncture**: for
`y ∈ sphere (0 : E) 1`, the straight-line homotopy from `puncturedClosedBallSphereRetraction hy` to
the identity stays inside `closedBall (0 : E) 1 \ {y}` by convexity and fixes
`sphere (0 : E) 1 \ {y}` pointwise. -/
def puncturedClosedBallSphereDeformationRetract {y : E} (hy : y ∈ sphere (0 : E) 1) :
    ((ContinuousMap.inclusion (sdiff_le_sdiff_right sphere_subset_closedBall)).comp
      (puncturedClosedBallSphereRetraction hy)).HomotopyRel
      (ContinuousMap.id ↥(closedBall (0 : E) 1 \ {y}))
      {x : ↥(closedBall (0 : E) 1 \ {y}) | (x : E) ∈ sphere (0 : E) 1 \ {y}} where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (puncturedClosedBallSphereRetraction hy p.2 : E) +
      (p.1 : ℝ) • p.2.1,
    (convex_closedBall_sdiff_singleton_of_mem_sphere hy)
      (sphere_sdiff_subset_closedBall_sdiff (puncturedClosedBallSphereRetraction hy p.2).2)
      p.2.2 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have ht : Continuous fun p : I × ↥(closedBall (0 : E) 1 \ {y}) ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hr : Continuous fun p : I × ↥(closedBall (0 : E) 1 \ {y}) ↦
        (puncturedClosedBallSphereRetraction hy p.2 : E) :=
      continuous_subtype_val.comp ((puncturedClosedBallSphereRetraction hy).continuous.comp
        continuous_snd)
    exact ((continuous_const.sub ht).smul hr).add
      (ht.smul (continuous_subtype_val.comp continuous_snd))
  map_zero_left x := by ext; simp
  map_one_left x := by ext; simp
  prop' t x hx := by
    ext
    have hrx : (puncturedClosedBallSphereRetraction hy x : E) = x.1 :=
      congrArg Subtype.val (puncturedClosedBallSphereRetraction_inclusion hy ⟨x.1, hx⟩)
    change (1 - (t : ℝ)) • (puncturedClosedBallSphereRetraction hy x : E) + (t : ℝ) • x.1 =
      (puncturedClosedBallSphereRetraction hy x : E)
    rw [hrx, ← add_smul, sub_add_cancel, one_smul]

omit [InnerProductSpace ℝ E] in
private lemma sphere_subset_closedBall_sdiff_of_mem_ball {y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) 1) :
    sphere (0 : E) 1 ⊆ closedBall (0 : E) 1 \ {y₀} := fun z hz ↦
  ⟨sphere_subset_closedBall hz, fun hzy ↦ by
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hy1 : ‖y₀‖ < 1 := mem_ball_zero_iff.mp hy₀
    rw [mem_singleton_iff.mp hzy] at hz1
    linarith⟩

private def puncturedInteriorScale (y₀ x : E) : ℝ :=
  (-⟪y₀, x - y₀⟫ + √(⟪y₀, x - y₀⟫ ^ 2 + ‖x - y₀‖ ^ 2 * (1 - ‖y₀‖ ^ 2))) / ‖x - y₀‖ ^ 2

private lemma one_le_puncturedInteriorScale {x y₀ : E} (_hy₀ : y₀ ∈ ball (0 : E) 1)
    (hx : x ∈ closedBall (0 : E) 1 \ {y₀}) :
    1 ≤ puncturedInteriorScale y₀ x := by
  set a := ‖x - y₀‖ ^ 2
  set b := ⟪y₀, x - y₀⟫
  set c := 1 - ‖y₀‖ ^ 2
  have ha : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx.2))
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx.1
  have hquad : a + 2 * b - c ≤ 0 := by
    have hnorm : ‖y₀ + (x - y₀)‖ ^ 2 ≤ 1 := by
      rw [add_sub_cancel]
      nlinarith [norm_nonneg x]
    rw [norm_add_sq_real] at hnorm
    linarith
  have hsq : a + b ≤ √(b ^ 2 + a * c) := by
    by_cases hab : a + b ≤ 0
    · exact hab.trans (Real.sqrt_nonneg _)
    · have hab' : 0 ≤ a + b := le_of_not_ge hab
      rw [← Real.sqrt_sq hab']
      exact Real.sqrt_le_sqrt (by nlinarith)
  rw [puncturedInteriorScale, le_div_iff₀ ha, one_mul]
  change a ≤ -b + √(b ^ 2 + a * c)
  linarith

private lemma puncturedInteriorScale_eq_one_of_mem_sphere {x y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) 1)
    (hx : x ∈ sphere (0 : E) 1) :
    puncturedInteriorScale y₀ x = 1 := by
  have hx_sdiff : x ∈ closedBall (0 : E) 1 \ {y₀} :=
    sphere_subset_closedBall_sdiff_of_mem_ball hy₀ hx
  set a := ‖x - y₀‖ ^ 2
  set b := ⟪y₀, x - y₀⟫
  set c := 1 - ‖y₀‖ ^ 2
  have ha : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx_sdiff.2))
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hy1 : ‖y₀‖ < 1 := mem_ball_zero_iff.mp hy₀
  have hab_pos : 0 ≤ a + b := by
    have hab_eq : a + b = 1 - ⟪x, y₀⟫ := by
      have h1 : a = ‖x‖ ^ 2 - 2 * ⟪x, y₀⟫ + ‖y₀‖ ^ 2 := norm_sub_sq_real x y₀
      have h2 : b = ⟪x, y₀⟫ - ‖y₀‖ ^ 2 := by
        rw [show b = ⟪y₀, x - y₀⟫ from rfl, inner_sub_right, real_inner_comm y₀ x,
          real_inner_self_eq_norm_sq]
      rw [h1, h2, hx1, one_pow]
      ring
    have hcs : ⟪x, y₀⟫ ≤ 1 := (real_inner_le_norm x y₀).trans (by rw [hx1, one_mul]; exact hy1.le)
    linarith
  have hquad : a + 2 * b - c = 0 := by
    have hnorm : ‖y₀ + (x - y₀)‖ ^ 2 = 1 := by rw [add_sub_cancel, hx1, one_pow]
    rw [norm_add_sq_real] at hnorm
    linarith
  have hdisc : b ^ 2 + a * c = (a + b) ^ 2 := by nlinarith
  rw [puncturedInteriorScale]
  change (-b + √(b ^ 2 + a * c)) / a = 1
  rw [hdisc, Real.sqrt_sq hab_pos, neg_add_cancel_comm_assoc, div_self ha.ne']

private lemma puncturedInteriorRay_mem_sphere {x y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) 1)
    (hx : x ∈ closedBall (0 : E) 1 \ {y₀}) :
    y₀ + puncturedInteriorScale y₀ x • (x - y₀) ∈ sphere (0 : E) 1 := by
  set a := ‖x - y₀‖ ^ 2
  set b := ⟪y₀, x - y₀⟫
  set c := 1 - ‖y₀‖ ^ 2
  set s := puncturedInteriorScale y₀ x
  have ha : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx.2))
  have hc : 0 < c := by
    have hy1 : ‖y₀‖ < 1 := mem_ball_zero_iff.mp hy₀
    nlinarith [norm_nonneg y₀]
  have hs1 : 1 ≤ s := one_le_puncturedInteriorScale hy₀ hx
  have hdisc : 0 ≤ b ^ 2 + a * c := by positivity
  have hsa : s * a = -b + √(b ^ 2 + a * c) := div_mul_cancel₀ _ ha.ne'
  have hquad : a * s ^ 2 + 2 * b * s - c = 0 := by
    have hsq : (s * a + b) ^ 2 = b ^ 2 + a * c := by
      rw [hsa, neg_add_cancel_comm, Real.sq_sqrt hdisc]
    nlinarith
  rw [mem_sphere_zero_iff_norm]
  have hnorm_sq : ‖y₀ + s • (x - y₀)‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs1), mul_pow,
      real_inner_smul_right]
    nlinarith
  nlinarith [norm_nonneg (y₀ + s • (x - y₀))]

/-- Quadratic ray retraction of `closedBall (0 : E) 1 \ {y₀}` onto `sphere (0 : E) 1` for an
interior point `y₀ ∈ ball (0 : E) 1`. -/
def puncturedClosedBallInteriorRetraction {y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) 1) :
    C(↥(closedBall (0 : E) 1 \ {y₀}), sphere (0 : E) 1) where
  toFun x := ⟨y₀ + puncturedInteriorScale y₀ x.1 • (x.1 - y₀),
    puncturedInteriorRay_mem_sphere hy₀ x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hsub : Continuous fun x : ↥(closedBall (0 : E) 1 \ {y₀}) ↦ x.1 - y₀ :=
      continuous_subtype_val.sub continuous_const
    have ha : Continuous fun x : ↥(closedBall (0 : E) 1 \ {y₀}) ↦ ‖x.1 - y₀‖ ^ 2 :=
      hsub.norm.pow 2
    have hb : Continuous fun x : ↥(closedBall (0 : E) 1 \ {y₀}) ↦ ⟪y₀, x.1 - y₀⟫ :=
      continuous_const.inner hsub
    have hnum : Continuous fun x : ↥(closedBall (0 : E) 1 \ {y₀}) ↦
        -⟪y₀, x.1 - y₀⟫ + √(⟪y₀, x.1 - y₀⟫ ^ 2 + ‖x.1 - y₀‖ ^ 2 * (1 - ‖y₀‖ ^ 2)) :=
      hb.neg.add (Real.continuous_sqrt.comp ((hb.pow 2).add (ha.mul continuous_const)))
    exact continuous_const.add ((hnum.div ha fun x ↦
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr x.2.2))).ne').smul hsub)

@[simp, grind =]
theorem coe_puncturedClosedBallInteriorRetraction_apply {y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) 1)
    (x : ↥(closedBall (0 : E) 1 \ {y₀})) :
    (puncturedClosedBallInteriorRetraction hy₀ x : E) =
      y₀ + ((-⟪y₀, x.1 - y₀⟫ +
        √(⟪y₀, x.1 - y₀⟫ ^ 2 + ‖x.1 - y₀‖ ^ 2 * (1 - ‖y₀‖ ^ 2))) / ‖x.1 - y₀‖ ^ 2) •
        (x.1 - y₀) := by
  rw [puncturedClosedBallInteriorRetraction]
  rfl

@[simp]
theorem puncturedClosedBallInteriorRetraction_inclusion {y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) 1)
    (x : sphere (0 : E) 1) :
    puncturedClosedBallInteriorRetraction hy₀
        ⟨x.1, sphere_subset_closedBall x.2, fun hzy ↦ by
          have hz1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
          have hy1 : ‖y₀‖ < 1 := mem_ball_zero_iff.mp hy₀
          rw [mem_singleton_iff.mp hzy] at hz1
          linarith⟩ = x := by
  ext
  change y₀ + puncturedInteriorScale y₀ x.1 • (x.1 - y₀) = x.1
  rw [puncturedInteriorScale_eq_one_of_mem_sphere hy₀ x.2, one_smul, add_sub_cancel]

/-- **Quadratic ray strong deformation retraction from an interior puncture**: for
`y₀ ∈ ball (0 : E) 1`, `closedBall (0 : E) 1 \ {y₀}` strong deformation retracts onto
`sphere (0 : E) 1` along rays from `y₀`. -/
def puncturedClosedBallInteriorDeformationRetract {y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) 1) :
    ((ContinuousMap.inclusion (fun z (hz : z ∈ sphere (0 : E) 1) ↦
        (⟨sphere_subset_closedBall hz, fun hzy ↦ by
          have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
          have hy1 : ‖y₀‖ < 1 := mem_ball_zero_iff.mp hy₀
          rw [mem_singleton_iff.mp hzy] at hz1
          linarith⟩ : z ∈ closedBall (0 : E) 1 \ {y₀}))).comp
      (puncturedClosedBallInteriorRetraction hy₀)).HomotopyRel
      (ContinuousMap.id ↥(closedBall (0 : E) 1 \ {y₀}))
      {x : ↥(closedBall (0 : E) 1 \ {y₀}) | (x : E) ∈ sphere (0 : E) 1} where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (puncturedClosedBallInteriorRetraction hy₀ p.2 : E) +
      (p.1 : ℝ) • p.2.1, by
    refine ⟨(convex_closedBall (0 : E) 1)
      (sphere_subset_closedBall (puncturedClosedBallInteriorRetraction hy₀ p.2).2) p.2.2.1
      (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ)), fun hmem ↦ ?_⟩
    have hs1 : 1 ≤ puncturedInteriorScale y₀ p.2.1 := one_le_puncturedInteriorScale hy₀ p.2.2
    have hu_pos : 0 < (1 - (p.1 : ℝ)) * puncturedInteriorScale y₀ p.2.1 + (p.1 : ℝ) := by
      nlinarith [p.1.2.1, p.1.2.2]
    have hcalc : (1 - (p.1 : ℝ)) • (y₀ + puncturedInteriorScale y₀ p.2.1 • (p.2.1 - y₀)) +
        (p.1 : ℝ) • p.2.1 - y₀ =
        ((1 - (p.1 : ℝ)) * puncturedInteriorScale y₀ p.2.1 + (p.1 : ℝ)) • (p.2.1 - y₀) := by
      module
    have h0 : ((1 - (p.1 : ℝ)) * puncturedInteriorScale y₀ p.2.1 + (p.1 : ℝ)) •
        (p.2.1 - y₀) = 0 := by
      rw [← hcalc]
      exact sub_eq_zero.mpr (mem_singleton_iff.mp hmem)
    exact sub_ne_zero.mpr p.2.2.2 ((smul_eq_zero.mp h0).resolve_left hu_pos.ne')⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have ht : Continuous fun p : I × ↥(closedBall (0 : E) 1 \ {y₀}) ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hr : Continuous fun p : I × ↥(closedBall (0 : E) 1 \ {y₀}) ↦
        (puncturedClosedBallInteriorRetraction hy₀ p.2 : E) :=
      continuous_subtype_val.comp ((puncturedClosedBallInteriorRetraction hy₀).continuous.comp
        continuous_snd)
    exact ((continuous_const.sub ht).smul hr).add
      (ht.smul (continuous_subtype_val.comp continuous_snd))
  map_zero_left x := by
    ext
    change (1 - (0 : ℝ)) • (puncturedClosedBallInteriorRetraction hy₀ x : E) + (0 : ℝ) • x.1 =
      (puncturedClosedBallInteriorRetraction hy₀ x : E)
    simp only [sub_zero, one_smul, zero_smul, add_zero]
  map_one_left x := by
    ext
    change (1 - (1 : ℝ)) • (puncturedClosedBallInteriorRetraction hy₀ x : E) + (1 : ℝ) • x.1 = x.1
    simp only [sub_self, zero_smul, one_smul, zero_add]
  prop' t x hx := by
    ext
    have hrx : (puncturedClosedBallInteriorRetraction hy₀ x : E) = x.1 :=
      congrArg Subtype.val (puncturedClosedBallInteriorRetraction_inclusion hy₀ ⟨x.1, hx⟩)
    change (1 - (t : ℝ)) • (puncturedClosedBallInteriorRetraction hy₀ x : E) + (t : ℝ) • x.1 =
      (puncturedClosedBallInteriorRetraction hy₀ x : E)
    calc
      (1 - (t : ℝ)) • (puncturedClosedBallInteriorRetraction hy₀ x : E) + (t : ℝ) • x.1 =
          (1 - (t : ℝ)) • x.1 + (t : ℝ) • x.1 := by rw [hrx]
      _ = x.1 := by rw [← add_smul, sub_add_cancel, one_smul]
      _ = (puncturedClosedBallInteriorRetraction hy₀ x : E) := hrx.symm

end PuncturedBallGeometry

section DiskLocalHomology

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

private def diskPuncturedHomeomorph {n : ℕ} (y : TopCat.disk.{w} n) :
    ↥({y}ᶜ : Set (TopCat.disk.{w} n)) ≃ₜ
      ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y.down.1}) :=
  ((Homeomorph.ulift :
      ULift.{w} (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).subtype
      (p := fun z : TopCat.disk.{w} n ↦ z ≠ y)
      (q := fun u : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ u.1 ≠ y.down.1)
      fun _ ↦ ⟨fun h h' ↦ h (ULift.ext (Subtype.ext h')),
        fun h h' ↦ h (congrArg (fun w : TopCat.disk.{w} n ↦ w.down.1) h')⟩).trans
    { toFun := fun u ↦ ⟨u.1.1, u.1.2, u.2⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

/-- **Local homology at a boundary point of `TopCat.disk n`**: for
`y ∈ Set.range (TopCat.diskBoundaryInclusion n)`, the relative singular homology
`H_k(Dⁿ, Dⁿ \ {y}; R)` vanishes in every degree `k`. -/
theorem isZero_singularHomology_disk_complSingleton_of_mem_boundary {n : ℕ}
    {y : TopCat.disk.{w} n} (hy : y ∈ Set.range (TopCat.diskBoundaryInclusion.{w} n)) (k : ℕ) :
    IsZero ((TopPair.ofSubset ({y}ᶜ : Set (TopCat.disk.{w} n))).singularHomology R k) := by
  have hy_sph : y.down.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    mem_sphere_zero_iff_norm.mpr ((TauCeti.mem_range_diskBoundaryInclusion_iff y).mp hy)
  let hcontr_base : ContractibleSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y.down.1}) :=
    contractibleSpace_closedBall_sdiff_singleton_of_mem_sphere hy_sph
  let P := TopPair.ofSubset ({y}ᶜ : Set (TopCat.disk.{w} n))
  let hcontr_snd : ContractibleSpace P.snd :=
    (diskPuncturedHomeomorph y).contractibleSpace_iff.mpr hcontr_base
  let hpath_fst : PathConnectedSpace P.fst := TauCeti.TopCat.pathConnectedSpace_disk n
  let hcontr_fst : ContractibleSpace P.fst := TauCeti.TopCat.contractibleSpace_disk n
  cases k with
  | zero => exact TopPair.isZero_singularHomology_zero P R
  | succ m =>
    exact (TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace R P.snd m).of_iso
      (asIso (P.reducedSingularHomologyδ R m))

/-- Radial open chart on `TopCat.disk n` with source `Set.range (TopCat.ballInclusion n)` and
target `Set.univ` in `EuclideanSpace ℝ (ULift (Fin n))`. -/
private def diskInteriorChart (n : ℕ) :
    OpenPartialHomeomorph (TopCat.disk.{w} n) (EuclideanSpace ℝ (ULift.{w} (Fin n))) :=
  (TauCeti.isOpenEmbedding_ballInclusion_comp_ballHomeomorphEuclideanSpace_symm.{w}
    n).toOpenPartialHomeomorph.symm

private lemma mem_diskInteriorChart_source {n : ℕ} {y : TopCat.disk.{w} n}
    (hy : y ∈ Set.range (TopCat.ballInclusion.{w} n)) :
    y ∈ (diskInteriorChart.{w} n).source := by
  have hrange :
      Set.range (_root_.TopCat.ballInclusion.{w} n ∘
        (TauCeti.ballHomeomorphEuclideanSpace.{w} n).symm) =
        Set.range (_root_.TopCat.ballInclusion.{w} n) :=
    TauCeti.range_ballInclusion_comp_ballHomeomorphEuclideanSpace_symm n
  rw [diskInteriorChart, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, hrange]
  exact hy

/-- **Top-degree local homology at an interior point of `TopCat.disk n` (`1 ≤ n`)**: for
`y ∈ Set.range (TopCat.ballInclusion n)`, `H_n(Dⁿ, Dⁿ \ {y}; R) ≅ R`. -/
def singularHomologyDiskComplSingletonIsoOfMemBall {n : ℕ} (hn : 1 ≤ n)
    {y : TopCat.disk.{w} n} (hy : y ∈ Set.range (TopCat.ballInclusion.{w} n)) :
    (TopPair.ofSubset ({y}ᶜ : Set (TopCat.disk.{w} n))).singularHomology R n ≅ R :=
  (eqToIso (congrArg ((TopPair.ofSubset ({y}ᶜ : Set (TopCat.disk.{w} n))).singularHomology R)
      (Nat.sub_add_cancel hn).symm)) ≪≫
    TauCeti.singularHomologyComplSingletonIsoOfFinrankEq R (diskInteriorChart.{w} n)
      (mem_diskInteriorChart_source hy)
      ((TauCeti.finrank_euclideanSpace_ulift_fin.{w} n).trans (Nat.sub_add_cancel hn).symm)

/-- **Off-degree local homology vanishing at an interior point of `TopCat.disk n`**: for
`y ∈ Set.range (TopCat.ballInclusion n)` and `k ≠ n`, `H_k(Dⁿ, Dⁿ \ {y}; R) = 0`. -/
theorem isZero_singularHomology_disk_complSingleton_of_mem_ball_of_ne {n k : ℕ}
    {y : TopCat.disk.{w} n} (hy : y ∈ Set.range (TopCat.ballInclusion.{w} n)) (hk : k ≠ n) :
    IsZero ((TopPair.ofSubset ({y}ᶜ : Set (TopCat.disk.{w} n))).singularHomology R k) :=
  TauCeti.isZero_singularHomology_complSingleton_of_ne R (diskInteriorChart.{w} n)
    (mem_diskInteriorChart_source hy) (TauCeti.finrank_euclideanSpace_ulift_fin.{w} n) hk

end DiskLocalHomology

end Topology.CWComplex
