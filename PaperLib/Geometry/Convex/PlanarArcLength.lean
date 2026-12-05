module

public import PaperLib.Geometry.Convex.RecessionSemigroup
public import PaperLib.Geometry.Convex.MinkowskiDuality

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Planar Pointed Wedge Cones and Boundary Midpoints

This module establishes the planar unit frame `(unitDir t, unitNormal t)`, the closed pointed
wedge cone `wedgeCone θ ⊆ ℝ²` ($0 < \theta \le \pi / 2$), its one-sided polar and support-function
order characterization on `RecessionConvexSet (wedgeCone θ)`, and the boundary midpoint curve
`boundaryMidpoint θ A` along open-cone supporting faces together with its Minkowski additivity,
positive scaling homogeneity, translation covariance, second-coordinate monotonicity, one-sided
limits to supporting-face endpoints, and midpoint regularity. All declarations remain strictly
under standard Lean axioms.

## Main declarations

- `Convex.unitDir`, `Convex.unitNormal`, `Convex.wedgeCone`: planar unit direction
  $(\cos t, \sin t)$, counterclockwise orthogonal unit normal $(-\sin t, \cos t)$, and the closed
  pointed wedge cone `wedgeCone θ`.
- `Convex.mem_wedgeCone_iff`, `Convex.isClosed_wedgeCone`, `Convex.wedgeCone_pointed`,
  `Convex.supportFaceSet_wedgeCone_unitDir`, `Convex.mem_oneSidedPolar_wedgeCone_iff`,
  `Convex.le_iff_forall_sSup_unitDir`: coordinate and polar characterizations of `wedgeCone θ`,
  uniqueness of its open-angle supporting face `{0}`, and support-function order comparison on
  `RecessionConvexSet (wedgeCone θ)`.
- `Convex.boundaryMidpoint`: boundary midpoint curve $H_A(t)$ on
  `RecessionConvexSet (wedgeCone θ)` for $t \in (-\theta, \theta)$, together with
  `Convex.boundaryMidpoint_mem_supportFaceSet`, `Convex.inner_boundaryMidpoint_unitDir`,
  `Convex.boundaryMidpoint_zero`, `Convex.boundaryMidpoint_add`, `Convex.boundaryMidpoint_smul`,
  and `Convex.boundaryMidpoint_vadd`.
- `Convex.diam_supportFaceSet_unitDir`, `Convex.supportFaceSet_unitDir_eq_image_Icc`,
  `Convex.first_coord_sub_bounds_of_mem_supportFaceSet`,
  `Convex.monotoneOn_boundaryMidpoint_second`, `Convex.tendsto_boundaryMidpoint_nhdsGT`,
  `Convex.tendsto_boundaryMidpoint_nhdsLT`, `Convex.midpoint_reg_boundaryMidpoint_second`:
  supporting-face segment diameter and parametrization, coordinate difference bounds, second
  coordinate monotonicity, one-sided limits to supporting-face endpoints, and midpoint regularity.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise RealInnerProductSpace

namespace Convex

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Planar unit frame and pointed wedge cones -/

section WedgeCone

/-- Planar unit direction vector `!₂[Real.cos t, Real.sin t]` at angle `t`. -/
noncomputable def unitDir (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos t, Real.sin t]

/-- Definitional unfolding of `Convex.unitDir`. -/
theorem unitDir_def (t : ℝ) : unitDir t = !₂[Real.cos t, Real.sin t] := by rfl

@[simp, grind =] theorem unitDir_apply_zero (t : ℝ) : unitDir t 0 = Real.cos t := by rfl

@[simp, grind =] theorem unitDir_apply_one (t : ℝ) : unitDir t 1 = Real.sin t := by rfl

/-- Planar counterclockwise unit normal `!₂[-Real.sin t, Real.cos t]` at angle `t`. -/
noncomputable def unitNormal (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sin t, Real.cos t]

/-- Definitional unfolding of `Convex.unitNormal`. -/
theorem unitNormal_def (t : ℝ) : unitNormal t = !₂[-Real.sin t, Real.cos t] := by rfl

@[simp, grind =] theorem unitNormal_apply_zero (t : ℝ) : unitNormal t 0 = -Real.sin t := by rfl

@[simp, grind =] theorem unitNormal_apply_one (t : ℝ) : unitNormal t 1 = Real.cos t := by rfl

private lemma inner_fin2 (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]

@[simp] theorem inner_unitDir (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪x, unitDir t⟫ = x 0 * Real.cos t + x 1 * Real.sin t := by rw [inner_fin2]; rfl

@[simp] theorem inner_unitNormal (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪x, unitNormal t⟫ = -(x 0 * Real.sin t) + x 1 * Real.cos t := by
  rw [inner_fin2]; simp [unitNormal, mul_neg]

@[simp] theorem norm_unitDir (t : ℝ) : ‖unitDir t‖ = 1 := by
  have hsq : ‖unitDir t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitDir t)]

@[simp] theorem norm_unitNormal (t : ℝ) : ‖unitNormal t‖ = 1 := by
  have hsq : ‖unitNormal t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (unitNormal t)]

theorem inner_unitDir_unitNormal (s t : ℝ) :
    ⟪unitDir s, unitNormal t⟫ = Real.sin (s - t) := by
  rw [inner_unitNormal, unitDir_apply_zero, unitDir_apply_one, Real.sin_sub]; ring

theorem inner_unitNormal_unitDir (s t : ℝ) :
    ⟪unitNormal s, unitDir t⟫ = Real.sin (t - s) := by
  rw [inner_unitDir, unitNormal_apply_zero, unitNormal_apply_one, Real.sin_sub]; ring

theorem inner_unitNormal_unitNormal (s t : ℝ) :
    ⟪unitNormal s, unitNormal t⟫ = Real.cos (t - s) := by
  rw [inner_unitNormal, unitNormal_apply_zero, unitNormal_apply_one, Real.cos_sub]; ring

theorem inner_unitDir_unitDir (s t : ℝ) :
    ⟪unitDir s, unitDir t⟫ = Real.cos (t - s) := by
  rw [inner_unitDir, unitDir_apply_zero, unitDir_apply_one, Real.cos_sub]; ring

theorem eq_inner_unitDir_smul_add_inner_unitNormal_smul
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    x = ⟪x, unitDir t⟫ • unitDir t + ⟪x, unitNormal t⟫ • unitNormal t := by
  have h := Real.cos_sq_add_sin_sq t
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, inner_unitDir, unitDir_apply_zero, unitDir_apply_one, inner_unitNormal,
      unitNormal_apply_zero, unitNormal_apply_one]
  · calc x 0 = x 0 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by rw [h, mul_one]
      _ = _ := by ring
  · calc x 1 = x 1 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by rw [h, mul_one]
      _ = _ := by ring

theorem continuous_unitDir : Continuous unitDir := by
  have heq : unitDir = fun t ↦ Real.cos t • (!₂[1, 0] : E2) + Real.sin t • (!₂[0, 1] : E2) := by
    ext t i; fin_cases i <;> simp [unitDir]
  rw [heq]; exact (Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)

theorem continuous_unitNormal : Continuous unitNormal := by
  have heq : unitNormal =
      fun t ↦ (-Real.sin t) • (!₂[1, 0] : E2) + Real.cos t • (!₂[0, 1] : E2) := by
    ext t i; fin_cases i <;> simp [unitNormal]
  rw [heq]; exact (Real.continuous_sin.neg.smul continuous_const).add
    (Real.continuous_cos.smul continuous_const)

/-- The closed planar wedge cone with half-aperture `θ`, defined as the negative polar of
`unitDir '' Set.Icc (-θ) θ`. -/
def wedgeCone (θ : ℝ) : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | ∀ t ∈ Set.Icc (-θ) θ, ⟪x, unitDir t⟫ ≤ 0}
  zero_mem' t _ := by simp
  add_mem' {x y} hx hy t ht := by rw [inner_add_left]; exact add_nonpos (hx t ht) (hy t ht)
  smul_mem' c x hx t ht := by
    rw [← Nonneg.coe_smul, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos c.2 (hx t ht)

/-- Definitional carrier of `Convex.wedgeCone`. -/
theorem wedgeCone_def (θ : ℝ) :
    (wedgeCone θ : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | ∀ t ∈ Set.Icc (-θ) θ, ⟪x, unitDir t⟫ ≤ 0} := by rfl

@[simp, grind =] theorem mem_wedgeCone_iff_forall {θ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ wedgeCone θ ↔ ∀ t ∈ Set.Icc (-θ) θ, ⟪x, unitDir t⟫ ≤ 0 := by rfl

private lemma cos_nonneg_of_abs_le_pi_div_two {t : ℝ} (ht : |t| ≤ Real.pi / 2) : 0 ≤ Real.cos t :=
  Real.cos_nonneg_of_mem_Icc (abs_le.mp ht)

private lemma cos_pos_of_abs_lt_pi_div_two {t : ℝ} (ht : |t| < Real.pi / 2) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp ht)

private lemma cos_le_cos_of_abs_le {s t : ℝ} (hs : |s| ≤ t) (ht : t ≤ Real.pi) :
    Real.cos t ≤ Real.cos s := by
  rw [← Real.cos_abs s]
  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg s, hs.trans ht⟩
    ⟨(abs_nonneg s).trans hs, ht⟩ hs

private lemma abs_sin_eq_sin_abs_of_le_pi {s : ℝ} (hs : |s| ≤ Real.pi) :
    |Real.sin s| = Real.sin |s| := by
  have hn : 0 ≤ Real.sin |s| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg s) hs
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]; exact abs_of_nonneg (by rwa [abs_of_nonneg h] at hn)
  · rw [← abs_neg (Real.sin s), ← Real.sin_neg, abs_of_nonpos h]
    exact abs_of_nonneg (by rwa [abs_of_nonpos h] at hn)

private lemma abs_sin_le_sin_of_abs_le {s t : ℝ} (hs : |s| ≤ t) (ht : t ≤ Real.pi / 2) :
    |Real.sin s| ≤ Real.sin t := by
  rw [abs_sin_eq_sin_abs_of_le_pi ((hs.trans ht).trans (by linarith [Real.pi_pos]))]
  have h0 : -(Real.pi / 2) ≤ |s| := by linarith [Real.pi_pos, abs_nonneg s]
  exact Real.strictMonoOn_sin.monotoneOn ⟨h0, hs.trans ht⟩ ⟨h0.trans hs, ht⟩ hs

/-- Coordinate characterization of `wedgeCone θ` for `0 ≤ θ ≤ π / 2`:
`x ∈ wedgeCone θ ↔ x 0 ≤ 0 ∧ |x 1| * Real.sin θ ≤ -x 0 * Real.cos θ`. -/
theorem mem_wedgeCone_iff {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ wedgeCone θ ↔ x 0 ≤ 0 ∧ |x 1| * Real.sin θ ≤ -x 0 * Real.cos θ := by
  rw [mem_wedgeCone_iff_forall]; constructor
  · intro hx
    have hx0 : x 0 ≤ 0 := by simpa using hx 0 ⟨neg_nonpos.mpr hθ0, hθ0⟩
    have hp := hx θ ⟨neg_le_self hθ0, le_rfl⟩; have hn := hx (-θ) ⟨le_rfl, neg_le_self hθ0⟩
    simp only [inner_unitDir, Real.cos_neg, Real.sin_neg, mul_neg] at hp hn
    refine ⟨hx0, ?_⟩
    rcases le_total 0 (x 1) with h1 | h1 <;>
      [rw [abs_of_nonneg h1]; rw [abs_of_nonpos h1]] <;> linarith
  · rintro ⟨hx0, hx1⟩ t ht
    have hcos := cos_le_cos_of_abs_le (abs_le.mpr ht) (hθpi.trans (by linarith [Real.pi_pos]))
    have hsin := abs_sin_le_sin_of_abs_le (abs_le.mpr ht) hθpi
    have h1 := mul_le_mul_of_nonpos_left hcos hx0
    have h2 : x 1 * Real.sin t ≤ |x 1| * Real.sin θ :=
      (le_abs_self _).trans
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hsin (abs_nonneg _)))
    rw [inner_unitDir]; linarith

/-- `Convex.wedgeCone θ` is closed for every `θ : ℝ`. -/
theorem isClosed_wedgeCone (θ : ℝ) :
    IsClosed (wedgeCone θ : Set (EuclideanSpace ℝ (Fin 2))) := by
  have heq : (wedgeCone θ : Set E2) = ⋂ t ∈ Set.Icc (-θ) θ, {x : E2 | ⟪x, unitDir t⟫ ≤ 0} := by
    ext x; simp [mem_wedgeCone_iff_forall]
  rw [heq]; exact isClosed_biInter fun _ _ ↦
    isClosed_le ((continuous_id (X := E2)).inner (𝕜 := ℝ) continuous_const) continuous_const

instance instFactIsClosedWedgeCone (θ : ℝ) :
    Fact (IsClosed (wedgeCone θ : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨isClosed_wedgeCone θ⟩

/-- For `0 < θ ≤ π / 2`, `wedgeCone θ` is pointed (has trivial lineality space). -/
theorem wedgeCone_pointed {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    linealitySpace (wedgeCone θ : Set (EuclideanSpace ℝ (Fin 2))) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv
  rw [mem_linealitySpace, PointedCone.recessionCone_coe] at hv
  have hv1 := (mem_wedgeCone_iff hθ0.le hθpi).mp hv.1
  have hv2 := (mem_wedgeCone_iff hθ0.le hθpi).mp hv.2
  have hv0 : v 0 = 0 := by have : (-v) 0 = -v 0 := rfl; linarith [hv1.1, hv2.1]
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (lt_of_le_of_lt hθpi (half_lt_self Real.pi_pos))
  have hv1' : v 1 = 0 := abs_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_left (by simpa [hv0] using hv1.2) hsin) (abs_nonneg _))
  ext i; fin_cases i <;> [exact hv0; exact hv1']

/-- Every nonzero vector in `wedgeCone θ` has strictly negative inner product with `unitDir t`
for every `t ∈ Set.Ioo (-θ) θ` (when `0 < θ ≤ π / 2`). -/
theorem inner_unitDir_neg_of_mem_wedgeCone {θ t : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (ht : t ∈ Set.Ioo (-θ) θ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ wedgeCone θ)
    (hv0 : v ≠ 0) : ⟪v, unitDir t⟫ < 0 := by
  have hv' := (mem_wedgeCone_iff hθ0.le hθpi).mp hv
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (lt_of_le_of_lt hθpi (half_lt_self Real.pi_pos))
  have hv_x0 : v 0 < 0 := lt_of_le_of_ne hv'.1 fun heq ↦ hv0 <| by
    have hv1 : v 1 = 0 := abs_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_left (by simpa [heq] using hv'.2) hsin) (abs_nonneg _))
    ext i; fin_cases i <;> [exact heq; exact hv1]
  have htabs := abs_lt.mpr ht
  have hcos_lt : Real.cos θ < Real.cos t := by
    rw [← Real.cos_abs t]
    exact Real.strictAntiOn_cos
      ⟨abs_nonneg t, (htabs.le.trans hθpi).trans (by linarith [Real.pi_pos])⟩
      ⟨(abs_nonneg t).trans htabs.le, hθpi.trans (by linarith [Real.pi_pos])⟩ htabs
  have h1 := mul_lt_mul_of_neg_left hcos_lt hv_x0
  have h2 : v 1 * Real.sin t ≤ |v 1| * Real.sin θ := (le_abs_self _).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
      (abs_sin_le_sin_of_abs_le htabs.le hθpi) (abs_nonneg _)))
  rw [inner_unitDir]; linarith [hv'.2]

private lemma exists_pos_inner_unitDir_le_neg_mul_norm {θ t : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (ht : t ∈ Set.Ioo (-θ) θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ wedgeCone θ, ⟪v, unitDir t⟫ ≤ -c * ‖v‖ := by
  let S : Set E2 := (wedgeCone θ : Set E2) ∩ Metric.sphere (0 : E2) 1
  have hS_ne : S.Nonempty := ⟨-(EuclideanSpace.single (0 : Fin 2) 1), by
    have hc := cos_nonneg_of_abs_le_pi_div_two (by rw [abs_of_nonneg hθ0.le]; exact hθpi)
    exact ⟨(mem_wedgeCone_iff hθ0.le hθpi).mpr (by simp [hc]), by simp⟩⟩
  have hScpt : IsCompact S := IsCompact.of_isClosed_subset (isCompact_sphere (0 : E2) 1)
    ((isClosed_wedgeCone θ).inter (isCompact_sphere (0 : E2) 1).isClosed)
    Set.inter_subset_right
  have hcont : Continuous (fun x : E2 ↦ ⟪x, unitDir t⟫) :=
    (continuous_id (X := E2)).inner (𝕜 := ℝ) continuous_const
  obtain ⟨v₀, hv₀, hv₀_max⟩ := hScpt.exists_isMaxOn hS_ne hcont.continuousOn
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by have := hv₀.2; simp [h] at this
  refine ⟨-⟪v₀, unitDir t⟫,
    neg_pos.mpr (inner_unitDir_neg_of_mem_wedgeCone hθ0 hθpi ht hv₀.1 hv₀_ne),
    fun v hv ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv_ne
  · simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hle : ⟪‖v‖⁻¹ • v, unitDir t⟫ ≤ ⟪v₀, unitDir t⟫ := hv₀_max
      ⟨(wedgeCone θ).smul_mem (inv_nonneg.mpr hnv.le) hv, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos hnv, inv_mul_cancel₀ hnv.ne']⟩
    rw [real_inner_smul_left] at hle
    have hle' := mul_le_mul_of_nonneg_left hle hnv.le
    rw [← mul_assoc, mul_inv_cancel₀ hnv.ne', one_mul] at hle'; linarith

/-- For `t ∈ Set.Ioo (-θ) θ` and `0 < θ ≤ π / 2`, `unitDir t` exposes `{0}` on `wedgeCone θ`. -/
theorem supportFaceSet_wedgeCone_unitDir {θ t : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (ht : t ∈ Set.Ioo (-θ) θ) :
    supportFaceSet (wedgeCone θ : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t) = {0} := by
  ext v; rw [mem_supportFaceSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hv, hmax⟩ ↦ by_contra fun hv0 ↦ ?_, ?_⟩
  · have h0 := hmax 0 (wedgeCone θ).zero_mem
    have hneg := inner_unitDir_neg_of_mem_wedgeCone hθ0 hθpi ht hv hv0
    rw [inner_zero_left] at h0; linarith
  · rintro rfl; exact ⟨(wedgeCone θ).zero_mem, fun y hy ↦ by
      rw [inner_zero_left]; exact (mem_wedgeCone_iff_forall.mp hy) t ⟨ht.1.le, ht.2.le⟩⟩

/-- Polar characterization of `wedgeCone θ`: for `0 < θ ≤ π / 2`,
`u ∈ oneSidedPolar (wedgeCone θ : Set _)` iff `u = r • unitDir t` for some `r ≥ 0` and
`t ∈ Set.Icc (-θ) θ`. -/
theorem mem_oneSidedPolar_wedgeCone_iff {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ InnerProductSpace.oneSidedPolar (wedgeCone θ : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ r : ℝ, 0 ≤ r ∧ ∃ t ∈ Set.Icc (-θ) θ, u = r • unitDir t := by
  let C : Set E2 := {w | ∃ r : ℝ, 0 ≤ r ∧ ∃ t ∈ Set.Icc (-θ) θ, w = r • unitDir t}
  let D : Set E2 := {w | 0 ≤ w 0 ∧ |w 1| * Real.cos θ ≤ w 0 * Real.sin θ}
  have hCD : C = D := by
    ext w; constructor
    · rintro ⟨r, hr, t, ht, rfl⟩; have htabs := abs_le.mpr ht
      refine ⟨mul_nonneg hr (cos_nonneg_of_abs_le_pi_div_two (htabs.trans hθpi)), ?_⟩
      simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one,
        abs_mul, abs_of_nonneg hr]
      have hdiff : 0 ≤ Real.sin (θ - |t|) := Real.sin_nonneg_of_nonneg_of_le_pi
        (sub_nonneg.mpr htabs) (by linarith [abs_nonneg t, hθpi, Real.pi_pos])
      rw [Real.sin_sub, Real.cos_abs,
        ← abs_sin_eq_sin_abs_of_le_pi (htabs.trans (hθpi.trans (by linarith [Real.pi_pos])))]
          at hdiff; nlinarith
    · rintro ⟨hw0, hw1⟩; rcases eq_or_ne w 0 with rfl | hw_ne
      · exact ⟨0, le_rfl, 0, ⟨neg_nonpos.mpr hθ0.le, hθ0.le⟩, by simp⟩
      · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        let v0 := w 0 / ‖w‖; let v1 := w 1 / ‖w‖
        have hv_sq : v0 ^ 2 + v1 ^ 2 = 1 := by
          have hnorm : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
          dsimp [v0, v1]; field_simp [hnw.ne']; linarith
        have hv1_le : |v1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg v0]
        let t := Real.arcsin v1; have ht_pi := Real.arcsin_mem_Icc v1
        have hsin_t : Real.sin t = v1 := Real.sin_arcsin (abs_le.mp hv1_le).1 (abs_le.mp hv1_le).2
        have hcos_t : Real.cos t = v0 := by
          rw [Real.cos_arcsin, show 1 - v1 ^ 2 = v0 ^ 2 by linarith,
            Real.sqrt_sq (div_nonneg hw0 hnw.le)]
        have hw_eq : w = ‖w‖ • unitDir t := by
          ext i; fin_cases i <;> simp [unitDir, hcos_t, hsin_t, v0, v1, mul_div_cancel₀ _ hnw.ne']
        have htabs_le : |t| ≤ Real.pi / 2 := abs_le.mpr ht_pi
        have hdiff_sin : 0 ≤ Real.sin (θ - |t|) := by
          rw [Real.sin_sub, Real.cos_abs,
            ← abs_sin_eq_sin_abs_of_le_pi (htabs_le.trans (by linarith [Real.pi_pos])),
            hcos_t, hsin_t]
          have hdiv : |v1| * Real.cos θ ≤ v0 * Real.sin θ := by
            dsimp [v0, v1]; rwa [abs_div, abs_of_pos hnw, div_mul_eq_mul_div,
              div_mul_eq_mul_div, div_le_div_iff_of_pos_right hnw]
          linarith
        have hθ_sub : 0 ≤ θ - |t| := by
          by_contra hlt; push Not at hlt
          have hs := Real.sin_neg_of_neg_of_neg_pi_lt hlt
            (by linarith [hθ0, htabs_le, Real.pi_pos])
          linarith
        exact ⟨‖w‖, hnw.le, t, abs_le.mp (by linarith), hw_eq⟩
  have hC_closed : IsClosed C := by
    rw [hCD]
    exact (isClosed_le continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).inter
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.abs.mul
        continuous_const)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.mul continuous_const))
  have hC_conv : Convex ℝ C := by
    rw [hCD]; rintro x hx y hy a b ha hb _
    simp only [D, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    have hcos_nn := cos_nonneg_of_abs_le_pi_div_two (by rw [abs_of_nonneg hθ0.le]; exact hθpi)
    refine ⟨by nlinarith [hx.1, hy.1], ?_⟩
    calc |a * x 1 + b * y 1| * Real.cos θ
        ≤ (|a * x 1| + |b * y 1|) * Real.cos θ :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) hcos_nn
      _ = a * (|x 1| * Real.cos θ) + b * (|y 1| * Real.cos θ) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
      _ ≤ (a * x 0 + b * y 0) * Real.sin θ := by nlinarith [hx.2, hy.2]
  have hwedge_polar : (wedgeCone θ : Set E2) = InnerProductSpace.oneSidedPolar C := by
    ext x; rw [SetLike.mem_coe, mem_wedgeCone_iff_forall]
    have hcone : ∀ v ∈ C, ∀ s : ℝ, 0 < s → s • v ∈ C := by
      rintro _ ⟨r, hr, t, ht, rfl⟩ s hs
      exact ⟨s * r, mul_nonneg hs.le hr, t, ht, by rw [smul_smul]⟩
    rw [mem_oneSidedPolar_cone_iff hcone]
    exact ⟨fun hx w ⟨r, hr, t, ht, hw⟩ ↦ by
        rw [hw, real_inner_smul_left, real_inner_comm]
        exact mul_nonpos_of_nonneg_of_nonpos hr (hx t ht),
      fun hx t ht ↦ by
        have h := hx (unitDir t) ⟨1, zero_le_one, t, ht, (one_smul ℝ _).symm⟩
        rwa [real_inner_comm] at h⟩
  have hbip := InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
    hC_closed hC_conv ⟨0, le_rfl, 0, ⟨neg_nonpos.mpr hθ0.le, hθ0.le⟩, by simp⟩
  exact Set.ext_iff.mp (hwedge_polar ▸ hbip) u

/-- Order comparison on `RecessionConvexSet (wedgeCone θ)` is determined by the support functions
along `unitDir t` for `t ∈ Set.Ioo (-θ) θ`. -/
theorem le_iff_forall_sSup_unitDir {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A B : RecessionConvexSet (wedgeCone θ)) :
    A ≤ B ↔ ∀ t ∈ Set.Ioo (-θ) θ,
      sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (A : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (B : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hBdd (K : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
      BddAbove ((fun x ↦ ⟪x, unitDir t⟫) '' (K : Set E2)) := by
    obtain ⟨x₀, hx₀⟩ := (supportFaceSet_nonempty_and_recessionCone_eq_linealitySpace
      K.nonempty K.convex K.isClosed K.recessionCone_eq
      (by rw [wedgeCone_pointed hθ0 hθpi]; exact supportFaceSet_wedgeCone_unitDir hθ0 hθpi ht)).1
    exact ⟨⟪x₀, unitDir t⟫, by rintro _ ⟨y, hy, rfl⟩; exact hx₀.2 y hy⟩
  constructor
  · intro hAB t ht; exact csSup_le (A.nonempty.image _)
      (by rintro _ ⟨a, ha, rfl⟩; exact le_csSup (hBdd B ht) ⟨a, hAB ha, rfl⟩)
  · intro hsup x₀ hx₀; by_contra hx₀B
    obtain ⟨f, u, hfB, hfx₀⟩ := geometric_hahn_banach_closed_point B.convex B.isClosed hx₀B
    let v : E2 := (InnerProductSpace.toDual ℝ E2).symm f
    have hv (z : E2) : ⟪z, v⟫ = f z := by
      rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
    have hv_pol : v ∈ InnerProductSpace.oneSidedPolar (wedgeCone θ : Set E2) := by
      rw [mem_oneSidedPolar_pointedCone_iff]; intro w hw; by_contra hpos; push Not at hpos
      obtain ⟨b₀, hb₀⟩ := B.nonempty
      have hwB : w ∈ Set.recessionCone ℝ (B : Set E2) := by rw [B.recessionCone_eq]; exact hw
      have hlt := hfB (b₀ + max 0 ((u - f b₀ + 1) / ⟪w, v⟫) • w)
        (Set.mem_recessionCone.mp hwB b₀ hb₀ _ (le_max_left 0 _))
      rw [map_add, map_smul, smul_eq_mul, ← hv w] at hlt
      linarith [(div_le_iff₀ hpos).mp (le_max_right (0 : ℝ) ((u - f b₀ + 1) / ⟪w, v⟫))]
    have hB0_bdd := hBdd B ⟨neg_lt_zero.mpr hθ0, hθ0⟩
    set M := sSup ((fun z ↦ ⟪z, unitDir 0⟫) '' (B : Set E2))
    set ε := (f x₀ - u) / (2 * (|M| + |⟪x₀, unitDir 0⟫| + 1))
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hfx₀) (by positivity)
    let g : E2 := v + ε • unitDir 0
    have hg_neg : ∀ w ∈ wedgeCone θ, w ≠ 0 → ⟪w, g⟫ < 0 := fun w hw hw0 ↦ by
      rw [inner_add_right, real_inner_smul_right]
      have h1 := (mem_oneSidedPolar_pointedCone_iff (wedgeCone θ)).mp hv_pol w hw
      have h2 := inner_unitDir_neg_of_mem_wedgeCone hθ0 hθpi ⟨neg_lt_zero.mpr hθ0, hθ0⟩ hw hw0
      nlinarith
    have hg_pol : g ∈ InnerProductSpace.oneSidedPolar (wedgeCone θ : Set E2) := by
      rw [mem_oneSidedPolar_pointedCone_iff]; intro w hw
      rcases eq_or_ne w 0 with rfl | hw0 <;> [simp; exact (hg_neg w hw hw0).le]
    obtain ⟨r, hr, t, ht, hg_eq⟩ := (mem_oneSidedPolar_wedgeCone_iff hθ0 hθpi).mp hg_pol
    have hcos_nn := cos_nonneg_of_abs_le_pi_div_two (by rw [abs_of_nonneg hθ0.le]; exact hθpi)
    have hsin_nn :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (hθpi.trans (by linarith [Real.pi_pos]))
    have hr_pos : 0 < r := lt_of_le_of_ne hr fun h0 ↦ by
      have hg0 : g = 0 := by rw [hg_eq, ← h0, zero_smul]
      have hne := hg_neg (-(EuclideanSpace.single (0 : Fin 2) 1))
        ((mem_wedgeCone_iff hθ0.le hθpi).mpr (by simp [hcos_nn])) (by simp)
      rw [hg0, inner_zero_right] at hne; exact lt_irrefl 0 hne
    have ht_open : t ∈ Set.Ioo (-θ) θ := by
      refine ⟨lt_of_le_of_ne ht.1 fun heq ↦ ?_, lt_of_le_of_ne ht.2 fun heq ↦ ?_⟩
      · let w : E2 := !₂[-Real.sin θ, -Real.cos θ]
        have hw0 : w ≠ 0 := fun h ↦ by
          have h0 := congrArg (fun z : E2 ↦ z 0) h; have h1 := congrArg (fun z : E2 ↦ z 1) h
          simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
          nlinarith [Real.sin_sq_add_cos_sq θ]
        have hlt := hg_neg w ((mem_wedgeCone_iff hθ0.le hθpi).mpr ⟨neg_nonpos.mpr hsin_nn, by
          simp [w, abs_of_nonneg hcos_nn, mul_comm]⟩) hw0
        rw [hg_eq, real_inner_smul_right, ← heq, inner_unitDir] at hlt
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_neg,
          Real.sin_neg] at hlt
        nlinarith
      · have hlt := hg_neg (unitNormal θ)
          ((mem_wedgeCone_iff hθ0.le hθpi).mpr ⟨neg_nonpos.mpr hsin_nn, by
            simp [abs_of_nonneg hcos_nn, mul_comm]⟩)
          (fun h ↦ by have := norm_unitNormal θ; simp [h] at this)
        rw [hg_eq, real_inner_smul_right, heq, inner_unitNormal_unitDir, sub_self,
          Real.sin_zero, mul_zero] at hlt; exact lt_irrefl 0 hlt
    have hε_bound : ε * (|M| + |⟪x₀, unitDir 0⟫|) < (f x₀ - u) / 2 := by
      dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [sub_pos.mpr hfx₀]
    have hB_le : ∀ b ∈ B, ⟪b, g⟫ ≤ (u + f x₀) / 2 := fun b hb ↦ by
      have h1 : ⟪b, unitDir 0⟫ ≤ |M| + |⟪x₀, unitDir 0⟫| :=
        ((le_csSup hB0_bdd ⟨b, hb, rfl⟩).trans (le_abs_self M)).trans
          (le_add_of_nonneg_right (abs_nonneg _))
      calc ⟪b, g⟫ = f b + ε * ⟪b, unitDir 0⟫ := by rw [inner_add_right, real_inner_smul_right, hv]
        _ ≤ u + ε * (|M| + |⟪x₀, unitDir 0⟫|) :=
            add_le_add (hfB b hb).le (mul_le_mul_of_nonneg_left h1 hε_pos.le)
        _ ≤ (u + f x₀) / 2 := by linarith
    have hx₀_gt : (u + f x₀) / 2 < ⟪x₀, g⟫ := by
      have h1 : -(|M| + |⟪x₀, unitDir 0⟫|) ≤ ⟪x₀, unitDir 0⟫ := by
        linarith [neg_abs_le ⟪x₀, unitDir 0⟫, abs_nonneg M]
      calc (u + f x₀) / 2 < f x₀ - ε * (|M| + |⟪x₀, unitDir 0⟫|) := by linarith
        _ ≤ f x₀ + ε * ⟪x₀, unitDir 0⟫ := by linarith [mul_le_mul_of_nonneg_left h1 hε_pos.le]
        _ = ⟪x₀, g⟫ := by rw [inner_add_right, real_inner_smul_right, hv]
    have hsupB_le : sSup ((fun z ↦ ⟪z, unitDir t⟫) '' (B : Set E2)) ≤ ((u + f x₀) / 2) / r :=
      csSup_le (B.nonempty.image _) fun _ ⟨b, hb, h⟩ ↦ by
        rw [← h, le_div_iff₀ hr_pos, mul_comm, ← real_inner_smul_right, ← hg_eq]; exact hB_le b hb
    have hlt_r : ((u + f x₀) / 2) / r < ⟪x₀, unitDir t⟫ := by
      rw [div_lt_iff₀ hr_pos, mul_comm, ← real_inner_smul_right, ← hg_eq]; exact hx₀_gt
    linarith [hsup t ht_open, le_csSup (hBdd A ht_open) ⟨x₀, hx₀, rfl⟩]

end WedgeCone

/-! ### 2. Boundary midpoint function and support-face calculus -/

section BoundaryMidpoint

/-- The boundary midpoint $H_A(t)$ of `A : RecessionConvexSet (wedgeCone θ)` in direction
`unitDir t`, defined as the midpoint of `supportFaceSet (A : Set _) (unitDir t)`. -/
noncomputable def boundaryMidpoint (θ : ℝ) (A : RecessionConvexSet (wedgeCone θ)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ((sInf ((fun x ↦ ⟪x, unitNormal t⟫) ''
      supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t)) +
    sSup ((fun x ↦ ⟪x, unitNormal t⟫) ''
      supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t))) / 2) • unitNormal t +
  (sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (A : Set (EuclideanSpace ℝ (Fin 2))))) • unitDir t

/-- Definitional unfolding of `Convex.boundaryMidpoint`. -/
theorem boundaryMidpoint_def (θ : ℝ) (A : RecessionConvexSet (wedgeCone θ)) (t : ℝ) :
    boundaryMidpoint θ A t =
      ((sInf ((fun x ↦ ⟪x, unitNormal t⟫) ''
          supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t)) +
        sSup ((fun x ↦ ⟪x, unitNormal t⟫) ''
          supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t))) / 2) •
          unitNormal t +
      (sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (A : Set (EuclideanSpace ℝ (Fin 2))))) • unitDir t := by
  rfl

section SupportFaceProps

private lemma supportFaceSet_unitDir_props {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    (supportFaceSet (A : Set E2) (unitDir t)).Nonempty ∧
      IsCompact (supportFaceSet (A : Set E2) (unitDir t)) ∧
      BddAbove ((fun x ↦ ⟪x, unitDir t⟫) '' (A : Set E2)) := by
  have hu : supportFaceSet (wedgeCone θ : Set E2) (unitDir t) =
      (linealitySpace (wedgeCone θ : Set E2) : Set E2) := by
    rw [wedgeCone_pointed hθ0 hθpi]; exact supportFaceSet_wedgeCone_unitDir hθ0 hθpi ht
  obtain ⟨hne, _, F₀, -, _, hF₀cpt, hFA⟩ :=
    supportFaceSet_nonempty_and_recessionCone_eq_linealitySpace
      A.nonempty A.convex A.isClosed A.recessionCone_eq hu
  have hFA_eq : supportFaceSet (A : Set E2) (unitDir t) = F₀ := by
    rw [hFA, wedgeCone_pointed hθ0 hθpi]; ext z; simp
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨⟨x₀, hx₀⟩, hFA_eq ▸ hF₀cpt, ⟨⟪x₀, unitDir t⟫, fun _ ⟨_, hy, h⟩ ↦ h ▸ hx₀.2 _ hy⟩⟩

/-- For `t ∈ Set.Ioo (-θ) θ`, `supportFaceSet (A : Set _) (unitDir t)` is nonempty. -/
theorem supportFaceSet_unitDir_nonempty {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    (supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t)).Nonempty :=
  (supportFaceSet_unitDir_props hθ0 hθpi A ht).1

/-- For `t ∈ Set.Ioo (-θ) θ`, `supportFaceSet (A : Set _) (unitDir t)` is compact. -/
theorem isCompact_supportFaceSet_unitDir {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    IsCompact (supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t)) :=
  (supportFaceSet_unitDir_props hθ0 hθpi A ht).2.1

/-- For `t ∈ Set.Ioo (-θ) θ`, `x ↦ ⟪x, unitDir t⟫` is bounded above on `A`. -/
theorem bddAbove_inner_unitDir {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    BddAbove ((fun x ↦ ⟪x, unitDir t⟫) '' (A : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (supportFaceSet_unitDir_props hθ0 hθpi A ht).2.2

/-- Exact value of `⟪x, unitDir t⟫` on `supportFaceSet (A : Set _) (unitDir t)`. -/
theorem inner_unitDir_eq_sSup_of_mem_supportFaceSet {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t)) :
    ⟪x, unitDir t⟫ = sSup ((fun y ↦ ⟪y, unitDir t⟫) '' (A : Set (EuclideanSpace ℝ (Fin 2)))) :=
  le_antisymm (le_csSup (bddAbove_inner_unitDir hθ0 hθpi A ht) ⟨x, hx.1, rfl⟩)
    (csSup_le (A.nonempty.image _) (fun _ ⟨_, hy, h⟩ ↦ h ▸ hx.2 _ hy))

private lemma normal_image_props {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    let F := supportFaceSet (A : Set E2) (unitDir t)
    let N := (fun x ↦ ⟪x, unitNormal t⟫) '' F
    N.Nonempty ∧ IsCompact N ∧ BddAbove N ∧ BddBelow N ∧ sInf N ∈ N ∧ sSup N ∈ N := by
  intro F N
  have hNne := (supportFaceSet_unitDir_nonempty hθ0 hθpi A ht).image (fun x ↦ ⟪x, unitNormal t⟫)
  have hcont : Continuous (fun x : E2 ↦ ⟪x, unitNormal t⟫) :=
    (continuous_id (X := E2)).inner (𝕜 := ℝ) continuous_const
  have hNcpt := (isCompact_supportFaceSet_unitDir hθ0 hθpi A ht).image hcont
  exact ⟨hNne, hNcpt, hNcpt.bddAbove, hNcpt.bddBelow,
    hNcpt.isClosed.csInf_mem hNne hNcpt.bddBelow, hNcpt.isClosed.csSup_mem hNne hNcpt.bddAbove⟩

private noncomputable def faceMinPoint (θ : ℝ) (A : RecessionConvexSet (wedgeCone θ))
    (t : ℝ) : E2 :=
  (sInf ((fun x ↦ ⟪x, unitNormal t⟫) ''
      supportFaceSet (A : Set E2) (unitDir t))) • unitNormal t +
    (sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (A : Set E2))) • unitDir t

private noncomputable def faceMaxPoint (θ : ℝ) (A : RecessionConvexSet (wedgeCone θ))
    (t : ℝ) : E2 :=
  (sSup ((fun x ↦ ⟪x, unitNormal t⟫) ''
      supportFaceSet (A : Set E2) (unitDir t))) • unitNormal t +
    (sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (A : Set E2))) • unitDir t

private lemma faceMinPoint_mem {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    faceMinPoint θ A t ∈ supportFaceSet (A : Set E2) (unitDir t) := by
  obtain ⟨x, hx, hxeq⟩ := (normal_image_props hθ0 hθpi A ht).2.2.2.2.1
  have hu := inner_unitDir_eq_sSup_of_mem_supportFaceSet hθ0 hθpi A ht hx
  have hx' : faceMinPoint θ A t = x := by
    dsimp [faceMinPoint]
    rw [← hu, ← hxeq, add_comm, ← eq_inner_unitDir_smul_add_inner_unitNormal_smul]
  exact hx' ▸ hx

private lemma faceMaxPoint_mem {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    faceMaxPoint θ A t ∈ supportFaceSet (A : Set E2) (unitDir t) := by
  obtain ⟨x, hx, hxeq⟩ := (normal_image_props hθ0 hθpi A ht).2.2.2.2.2
  have hu := inner_unitDir_eq_sSup_of_mem_supportFaceSet hθ0 hθpi A ht hx
  have hx' : faceMaxPoint θ A t = x := by
    dsimp [faceMaxPoint]
    rw [← hu, ← hxeq, add_comm, ← eq_inner_unitDir_smul_add_inner_unitNormal_smul]
  exact hx' ▸ hx

/-- For `t ∈ Set.Ioo (-θ) θ`, `boundaryMidpoint θ A t` lies in `supportFaceSet A (unitDir t)`. -/
theorem boundaryMidpoint_mem_supportFaceSet {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    boundaryMidpoint θ A t ∈ supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t) := by
  have hmid : boundaryMidpoint θ A t =
      (1 / 2 : ℝ) • faceMinPoint θ A t + (1 / 2 : ℝ) • faceMaxPoint θ A t := by
    dsimp [boundaryMidpoint, faceMinPoint, faceMaxPoint]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hmid]; exact (convex_supportFaceSet A.convex (unitDir t))
    (faceMinPoint_mem hθ0 hθpi A ht) (faceMaxPoint_mem hθ0 hθpi A ht)
    (by norm_num) (by norm_num) (by norm_num)

/-- Support-function evaluation via `boundaryMidpoint`:
`⟪boundaryMidpoint θ A t, unitDir t⟫ = sSup ((fun x ↦ ⟪x, unitDir t⟫) '' A)`. -/
theorem inner_boundaryMidpoint_unitDir {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    ⟪boundaryMidpoint θ A t, unitDir t⟫ =
      sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (A : Set (EuclideanSpace ℝ (Fin 2)))) :=
  inner_unitDir_eq_sSup_of_mem_supportFaceSet hθ0 hθpi A ht
    (boundaryMidpoint_mem_supportFaceSet hθ0 hθpi A ht)

/-- Algebraic identity: `boundaryMidpoint θ 0 t = 0` for `t ∈ Set.Ioo (-θ) θ`. -/
theorem boundaryMidpoint_zero {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    boundaryMidpoint θ (0 : RecessionConvexSet (wedgeCone θ)) t = 0 := by
  have hface :
      supportFaceSet ((0 : RecessionConvexSet (wedgeCone θ)) : Set E2) (unitDir t) = {0} := by
    rw [RecessionConvexSet.coe_zero]; exact supportFaceSet_wedgeCone_unitDir hθ0 hθpi ht
  have hsup0 : sSup ((fun x ↦ ⟪x, unitDir t⟫) ''
      ((0 : RecessionConvexSet (wedgeCone θ)) : Set E2)) = 0 := by
    rw [RecessionConvexSet.coe_zero]
    exact le_antisymm (csSup_le ((wedgeCone θ).nonempty.image _)
      (fun _ ⟨_, hv, h⟩ ↦ h ▸ (mem_wedgeCone_iff_forall.mp hv) t ⟨ht.1.le, ht.2.le⟩))
      (le_csSup (bddAbove_inner_unitDir hθ0 hθpi 0 ht) ⟨0, (wedgeCone θ).zero_mem, by simp⟩)
  rw [boundaryMidpoint_def, hface, Set.image_singleton, inner_zero_left, hsup0]; simp

private lemma inner_image_add {S T : Set E2} (w : E2) :
    (fun x ↦ ⟪x, w⟫) '' (S + T) = (fun x ↦ ⟪x, w⟫) '' S + (fun x ↦ ⟪x, w⟫) '' T := by
  ext r; simp only [Set.mem_image, Set.mem_add]
  exact ⟨fun ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩ ↦
      ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (h ▸ inner_add_left a b w).symm⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ ↦
      ⟨a + b, ⟨a, ha, b, hb, rfl⟩, h ▸ inner_add_left a b w⟩⟩

private lemma inner_image_smul {S : Set E2} (c : ℝ) (w : E2) :
    (fun x ↦ ⟪x, w⟫) '' (c • S) = c • ((fun x ↦ ⟪x, w⟫) '' S) := by
  ext r; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, (h ▸ real_inner_smul_left x w c).symm⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨c • x, ⟨x, hx, rfl⟩, h ▸ real_inner_smul_left x w c⟩⟩

private lemma inner_image_vadd {S : Set E2} (v w : E2) :
    (fun x ↦ ⟪x, w⟫) '' (v +ᵥ S) = ⟪v, w⟫ +ᵥ ((fun x ↦ ⟪x, w⟫) '' S) := by
  ext r; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, (h ▸ inner_add_left v x w).symm⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨v + x, ⟨x, hx, rfl⟩, h ▸ inner_add_left v x w⟩⟩

private lemma sSup_add_real {S T : Set ℝ} (hSne : S.Nonempty) (hSbdd : BddAbove S)
    (hTne : T.Nonempty) (hTbdd : BddAbove T) : sSup (S + T) = sSup S + sSup T := by
  have hbd : BddAbove (S + T) := ⟨sSup S + sSup T, fun _ ⟨a, ha, b, hb, h⟩ ↦
    h ▸ add_le_add (le_csSup hSbdd ha) (le_csSup hTbdd hb)⟩
  refine le_antisymm (csSup_le (hSne.add hTne) fun _ ⟨a, ha, b, hb, h⟩ ↦
    h ▸ add_le_add (le_csSup hSbdd ha) (le_csSup hTbdd hb)) ?_
  have h1 : ∀ a ∈ S, sSup T ≤ sSup (S + T) - a := fun a ha ↦
    csSup_le hTne fun b hb ↦ le_sub_iff_add_le'.mpr (le_csSup hbd ⟨a, ha, b, hb, rfl⟩)
  have h2 : sSup S ≤ sSup (S + T) - sSup T :=
    csSup_le hSne fun a ha ↦ le_sub_iff_add_le.mpr (by linarith [h1 a ha])
  linarith

private lemma sInf_add_real {S T : Set ℝ} (hSne : S.Nonempty) (hSbdd : BddBelow S)
    (hTne : T.Nonempty) (hTbdd : BddBelow T) : sInf (S + T) = sInf S + sInf T := by
  have hbd : BddBelow (S + T) := ⟨sInf S + sInf T, fun _ ⟨a, ha, b, hb, h⟩ ↦
    h ▸ add_le_add (csInf_le hSbdd ha) (csInf_le hTbdd hb)⟩
  refine le_antisymm ?_ (le_csInf (hSne.add hTne) fun _ ⟨a, ha, b, hb, h⟩ ↦
    h ▸ add_le_add (csInf_le hSbdd ha) (csInf_le hTbdd hb))
  have h1 : ∀ a ∈ S, sInf (S + T) - a ≤ sInf T := fun a ha ↦
    le_csInf hTne fun b hb ↦ sub_le_iff_le_add'.mpr (csInf_le hbd ⟨a, ha, b, hb, rfl⟩)
  have h2 : sInf (S + T) - sInf T ≤ sInf S :=
    le_csInf hSne fun a ha ↦ sub_le_iff_le_add.mpr (by linarith [h1 a ha])
  linarith

private lemma sSup_smul_nonneg {S : Set ℝ} (hSne : S.Nonempty) (hSbdd : BddAbove S)
    {c : ℝ} (hc : 0 < c) : sSup (c • S) = c * sSup S := by
  have hbd : BddAbove (c • S) :=
    ⟨c * sSup S, fun _ ⟨_, hy, h⟩ ↦ h ▸ mul_le_mul_of_nonneg_left (le_csSup hSbdd hy) hc.le⟩
  refine le_antisymm (csSup_le hSne.smul_set
    fun _ ⟨_, hy, h⟩ ↦ h ▸ mul_le_mul_of_nonneg_left (le_csSup hSbdd hy) hc.le) ?_
  rw [← le_inv_mul_iff₀ hc]
  exact csSup_le hSne fun y hy ↦ (le_inv_mul_iff₀ hc).mpr (le_csSup hbd ⟨y, hy, rfl⟩)

private lemma sInf_smul_nonneg {S : Set ℝ} (hSne : S.Nonempty) (hSbdd : BddBelow S)
    {c : ℝ} (hc : 0 < c) : sInf (c • S) = c * sInf S := by
  have hbd : BddBelow (c • S) :=
    ⟨c * sInf S, fun _ ⟨_, hy, h⟩ ↦ h ▸ mul_le_mul_of_nonneg_left (csInf_le hSbdd hy) hc.le⟩
  refine le_antisymm ?_ (le_csInf hSne.smul_set
    fun _ ⟨_, hy, h⟩ ↦ h ▸ mul_le_mul_of_nonneg_left (csInf_le hSbdd hy) hc.le)
  rw [← inv_mul_le_iff₀ hc]
  exact le_csInf hSne fun y hy ↦ (inv_mul_le_iff₀ hc).mpr (csInf_le hbd ⟨y, hy, rfl⟩)

private lemma sSup_vadd_real {S : Set ℝ} (hSne : S.Nonempty) (hSbdd : BddAbove S) (a : ℝ) :
    sSup (a +ᵥ S) = a + sSup S := by
  have hbd : BddAbove (a +ᵥ S) :=
    ⟨a + sSup S, fun _ ⟨_, hy, h⟩ ↦ h ▸ add_le_add_right (le_csSup hSbdd hy) a⟩
  refine le_antisymm (csSup_le hSne.vadd_set
    fun _ ⟨_, hy, h⟩ ↦ h ▸ add_le_add_right (le_csSup hSbdd hy) a) ?_
  linarith [csSup_le hSne fun y hy ↦ le_sub_iff_add_le'.mpr (le_csSup hbd ⟨y, hy, rfl⟩)]

private lemma sInf_vadd_real {S : Set ℝ} (hSne : S.Nonempty) (hSbdd : BddBelow S) (a : ℝ) :
    sInf (a +ᵥ S) = a + sInf S := by
  have hbd : BddBelow (a +ᵥ S) :=
    ⟨a + sInf S, fun _ ⟨_, hy, h⟩ ↦ h ▸ add_le_add_right (csInf_le hSbdd hy) a⟩
  refine le_antisymm ?_ (le_csInf hSne.vadd_set
    fun _ ⟨_, hy, h⟩ ↦ h ▸ add_le_add_right (csInf_le hSbdd hy) a)
  linarith [le_csInf hSne fun y hy ↦ sub_le_iff_le_add'.mpr (csInf_le hbd ⟨y, hy, rfl⟩)]

/-- Minkowski additivity of `boundaryMidpoint` on `Set.Ioo (-θ) θ`. -/
theorem boundaryMidpoint_add {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A B : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    boundaryMidpoint θ (A + B) t = boundaryMidpoint θ A t + boundaryMidpoint θ B t := by
  have hface := supportFaceSet_add_of_nonempty (supportFaceSet_unitDir_nonempty hθ0 hθpi A ht)
    (supportFaceSet_unitDir_nonempty hθ0 hθpi B ht)
  have hNA := normal_image_props hθ0 hθpi A ht
  have hNB := normal_image_props hθ0 hθpi B ht
  dsimp [boundaryMidpoint]
  rw [hface, inner_image_add, inner_image_add,
    sSup_add_real hNA.1 hNA.2.2.1 hNB.1 hNB.2.2.1,
    sInf_add_real hNA.1 hNA.2.2.2.1 hNB.1 hNB.2.2.2.1,
    sSup_add_real (A.nonempty.image _) (bddAbove_inner_unitDir hθ0 hθpi A ht)
      (B.nonempty.image _) (bddAbove_inner_unitDir hθ0 hθpi B ht)]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Nonnegative scaling homogeneity of `boundaryMidpoint` on `Set.Ioo (-θ) θ`. -/
theorem boundaryMidpoint_smul {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (c : ℝ≥0) (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    boundaryMidpoint θ (c • A) t = (c : ℝ) • boundaryMidpoint θ A t := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul ℝ≥0 A, boundaryMidpoint_zero hθ0 hθpi ht]; simp
  · have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
    have hface := supportFaceSet_smul_pos (A : Set E2) (unitDir t) hc_pos
    have hNA := normal_image_props hθ0 hθpi A ht
    dsimp [boundaryMidpoint]
    rw [RecessionConvexSet.coe_smul_of_pos (pos_iff_ne_zero.mpr hc), hface,
      inner_image_smul, inner_image_smul,
      sInf_smul_nonneg hNA.1 hNA.2.2.2.1 hc_pos, sSup_smul_nonneg hNA.1 hNA.2.2.1 hc_pos,
      sSup_smul_nonneg (A.nonempty.image _) (bddAbove_inner_unitDir hθ0 hθpi A ht) hc_pos]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Translation covariance of `boundaryMidpoint`: if `(B : Set _) = v +ᵥ (A : Set _)`, then
`boundaryMidpoint θ B t = v + boundaryMidpoint θ A t` for `t ∈ Set.Ioo (-θ) θ`. -/
theorem boundaryMidpoint_vadd {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A B : RecessionConvexSet (wedgeCone θ)) (v : EuclideanSpace ℝ (Fin 2))
    (hB : (B : Set (EuclideanSpace ℝ (Fin 2))) = v +ᵥ (A : Set (EuclideanSpace ℝ (Fin 2))))
    {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    boundaryMidpoint θ B t = v + boundaryMidpoint θ A t := by
  have hface := supportFaceSet_vadd (A : Set E2) v (unitDir t)
  have hNA := normal_image_props hθ0 hθpi A ht
  dsimp [boundaryMidpoint]
  rw [hB, hface, inner_image_vadd, inner_image_vadd,
    sInf_vadd_real hNA.1 hNA.2.2.2.1 _, sSup_vadd_real hNA.1 hNA.2.2.1 _,
    sSup_vadd_real (A.nonempty.image _) (bddAbove_inner_unitDir hθ0 hθpi A ht) _]
  conv_rhs => rw [eq_inner_unitDir_smul_add_inner_unitNormal_smul v t]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Segment parametrization of `supportFaceSet A (unitDir t)` along `unitNormal t` for
`t ∈ Set.Ioo (-θ) θ`. -/
theorem supportFaceSet_unitDir_eq_image_Icc {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t) =
      (fun r : ℝ ↦ r • unitNormal t +
        (sSup ((fun y ↦ ⟪y, unitDir t⟫) '' (A : Set (EuclideanSpace ℝ (Fin 2))))) • unitDir t) ''
      Set.Icc (sInf ((fun x ↦ ⟪x, unitNormal t⟫) ''
          supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t)))
        (sSup ((fun x ↦ ⟪x, unitNormal t⟫) ''
          supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t))) := by
  have hN := normal_image_props hθ0 hθpi A ht
  ext x; constructor
  · intro hx
    refine ⟨⟪x, unitNormal t⟫,
      ⟨csInf_le hN.2.2.2.1 ⟨x, hx, rfl⟩, le_csSup hN.2.2.1 ⟨x, hx, rfl⟩⟩, ?_⟩
    dsimp only
    rw [← inner_unitDir_eq_sSup_of_mem_supportFaceSet hθ0 hθpi A ht hx, add_comm,
      ← eq_inner_unitDir_smul_add_inner_unitNormal_smul]
  · rintro ⟨r, ⟨hr_lo, hr_hi⟩, rfl⟩
    dsimp only
    let a := sInf ((fun y ↦ ⟪y, unitNormal t⟫) '' supportFaceSet (A : Set E2) (unitDir t))
    let b := sSup ((fun y ↦ ⟪y, unitNormal t⟫) '' supportFaceSet (A : Set E2) (unitDir t))
    rcases eq_or_lt_of_le (hr_lo.trans hr_hi) with hab | hab
    · have hra : r = a := by
        change a ≤ r at hr_lo; change r ≤ b at hr_hi; change a = b at hab; linarith
      rw [hra]; exact faceMinPoint_mem hθ0 hθpi A ht
    · have hba : 0 < b - a := sub_pos.mpr hab
      let w : ℝ := (r - a) / (b - a)
      have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr hr_lo) hba.le
      have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr ((div_le_one hba).mpr (sub_le_sub_right hr_hi a))
      have hw_lin : (1 - w) * a + w * b = r := by
        dsimp [w]; have hne : b - a ≠ 0 := hba.ne'; field_simp [hne]; ring
      have hconv := (convex_supportFaceSet A.convex (unitDir t))
        (faceMinPoint_mem hθ0 hθpi A ht) (faceMaxPoint_mem hθ0 hθpi A ht) hw1 hw0 (by ring)
      have heq : (1 - w) • faceMinPoint θ A t + w • faceMaxPoint θ A t =
          r • unitNormal t +
            (sSup ((fun y ↦ ⟪y, unitDir t⟫) '' (A : Set E2))) • unitDir t := by
        change (1 - w) • (a • unitNormal t + _ • unitDir t) +
            w • (b • unitNormal t + _ • unitDir t) = _
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc (1 - w) * (a * unitNormal t i +
              sSup ((fun y ↦ ⟪y, unitDir t⟫) '' (A : Set E2)) * unitDir t i) +
            w * (b * unitNormal t i +
              sSup ((fun y ↦ ⟪y, unitDir t⟫) '' (A : Set E2)) * unitDir t i)
            = ((1 - w) * a + w * b) * unitNormal t i +
                sSup ((fun y ↦ ⟪y, unitDir t⟫) '' (A : Set E2)) * unitDir t i := by ring
          _ = r * unitNormal t i +
                sSup ((fun y ↦ ⟪y, unitDir t⟫) '' (A : Set E2)) * unitDir t i := by rw [hw_lin]
      exact heq ▸ hconv

/-- Diameter of the supporting face `supportFaceSet A (unitDir t)` for `t ∈ Set.Ioo (-θ) θ`. -/
theorem diam_supportFaceSet_unitDir {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Metric.diam (supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t)) =
      sSup ((fun x ↦ ⟪x, unitNormal t⟫) ''
          supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t)) -
        sInf ((fun x ↦ ⟪x, unitNormal t⟫) ''
          supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t)) := by
  have hN := normal_image_props hθ0 hθpi A ht
  have hFbdd : Bornology.IsBounded (supportFaceSet (A : Set E2) (unitDir t)) :=
    (isCompact_supportFaceSet_unitDir hθ0 hθpi A ht).isBounded
  obtain ⟨r₀, hr₀⟩ := hN.1
  have hsub_nn : 0 ≤ sSup ((fun x ↦ ⟪x, unitNormal t⟫) ''
      supportFaceSet (A : Set E2) (unitDir t)) -
      sInf ((fun x ↦ ⟪x, unitNormal t⟫) '' supportFaceSet (A : Set E2) (unitDir t)) :=
    sub_nonneg.mpr ((csInf_le hN.2.2.2.1 hr₀).trans (le_csSup hN.2.2.1 hr₀))
  refine le_antisymm (Metric.diam_le_of_forall_dist_le hsub_nn fun x hx y hy ↦ ?_) ?_
  · have hxy : x - y = (⟪x, unitNormal t⟫ - ⟪y, unitNormal t⟫) • unitNormal t := by
      conv_lhs => rw [eq_inner_unitDir_smul_add_inner_unitNormal_smul x t,
        eq_inner_unitDir_smul_add_inner_unitNormal_smul y t,
        inner_unitDir_eq_sSup_of_mem_supportFaceSet hθ0 hθpi A ht hx,
        inner_unitDir_eq_sSup_of_mem_supportFaceSet hθ0 hθpi A ht hy]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hx_lo := csInf_le hN.2.2.2.1 ⟨x, hx, rfl⟩
    have hx_hi := le_csSup hN.2.2.1 ⟨x, hx, rfl⟩
    have hy_lo := csInf_le hN.2.2.2.1 ⟨y, hy, rfl⟩
    have hy_hi := le_csSup hN.2.2.1 ⟨y, hy, rfl⟩
    rw [dist_eq_norm, hxy, norm_smul, norm_unitNormal, mul_one, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hdist := Metric.dist_le_diam_of_mem hFbdd
      (faceMaxPoint_mem hθ0 hθpi A ht) (faceMinPoint_mem hθ0 hθpi A ht)
    have hdiff : faceMaxPoint θ A t - faceMinPoint θ A t =
        (sSup ((fun x ↦ ⟪x, unitNormal t⟫) '' supportFaceSet (A : Set E2) (unitDir t)) -
          sInf ((fun x ↦ ⟪x, unitNormal t⟫) '' supportFaceSet (A : Set E2) (unitDir t))) •
          unitNormal t := by
      dsimp [faceMaxPoint, faceMinPoint]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rwa [dist_eq_norm, hdiff, norm_smul, norm_unitNormal, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hsub_nn] at hdist

private lemma inner_sub_supportFaceSet_le_and_ge {θ : ℝ}
    (A : RecessionConvexSet (wedgeCone θ)) {t₁ t₂ : ℝ} {x₁ x₂ : E2}
    (hx₁ : x₁ ∈ supportFaceSet (A : Set E2) (unitDir t₁))
    (hx₂ : x₂ ∈ supportFaceSet (A : Set E2) (unitDir t₂)) :
    ⟪x₂ - x₁, unitDir t₁⟫ ≤ 0 ∧ 0 ≤ ⟪x₂ - x₁, unitDir t₂⟫ := by
  rw [inner_sub_left, inner_sub_left]
  exact ⟨sub_nonpos.mpr (hx₁.2 x₂ hx₂.1), sub_nonneg.mpr (hx₂.2 x₁ hx₁.1)⟩

/-- Tangent bounds on first-coordinate increments along supporting faces for
`t₁, t₂ ∈ Set.Ioo (-θ) θ`. -/
theorem first_coord_sub_bounds_of_mem_supportFaceSet {θ : ℝ} (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo (-θ) θ)
    (ht₂ : t₂ ∈ Set.Ioo (-θ) θ) {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : x₁ ∈ supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t₁))
    (hx₂ : x₂ ∈ supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t₂)) :
    -Real.tan t₂ * (x₂ 1 - x₁ 1) ≤ x₂ 0 - x₁ 0 ∧
      x₂ 0 - x₁ 0 ≤ -Real.tan t₁ * (x₂ 1 - x₁ 1) := by
  obtain ⟨hle, hge⟩ := inner_sub_supportFaceSet_le_and_ge A hx₁ hx₂
  have hcos₁ := cos_pos_of_abs_lt_pi_div_two (lt_of_lt_of_le (abs_lt.mpr ht₁) hθpi)
  have hcos₂ := cos_pos_of_abs_lt_pi_div_two (lt_of_lt_of_le (abs_lt.mpr ht₂) hθpi)
  simp only [inner_unitDir, PiLp.sub_apply] at hle hge
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, ← neg_div, ← neg_div,
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hcos₂, le_div_iff₀ hcos₁]
  exact ⟨by linarith, by linarith⟩

private lemma second_coord_le_of_mem_supportFaceSet {θ : ℝ}
    (hθpi : θ ≤ Real.pi / 2) (A : RecessionConvexSet (wedgeCone θ))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo (-θ) θ) (ht₂ : t₂ ∈ Set.Ioo (-θ) θ) (ht : t₁ < t₂)
    {x₁ x₂ : E2} (hx₁ : x₁ ∈ supportFaceSet (A : Set E2) (unitDir t₁))
    (hx₂ : x₂ ∈ supportFaceSet (A : Set E2) (unitDir t₂)) :
    x₁ 1 ≤ x₂ 1 := by
  obtain ⟨hle, hge⟩ := inner_sub_supportFaceSet_le_and_ge A hx₁ hx₂
  have hcos₁ := cos_pos_of_abs_lt_pi_div_two (lt_of_lt_of_le (abs_lt.mpr ht₁) hθpi)
  have hcos₂ := cos_pos_of_abs_lt_pi_div_two (lt_of_lt_of_le (abs_lt.mpr ht₂) hθpi)
  have hsin : 0 < Real.sin (t₂ - t₁) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht) (by linarith [ht₁.1, ht₂.2, hθpi])
  have hid : (x₂ 1 - x₁ 1) * Real.sin (t₂ - t₁) =
      Real.cos t₁ * ⟪x₂ - x₁, unitDir t₂⟫ - Real.cos t₂ * ⟪x₂ - x₁, unitDir t₁⟫ := by
    simp only [inner_unitDir, PiLp.sub_apply, Real.sin_sub]; ring
  have hnonneg : 0 ≤ (x₂ 1 - x₁ 1) * Real.sin (t₂ - t₁) := by
    rw [hid]; linarith [mul_nonneg hcos₁.le hge, mul_nonpos_of_nonneg_of_nonpos hcos₂.le hle]
  linarith [nonneg_of_mul_nonneg_left hnonneg hsin]

/-- Monotonicity of `t ↦ ⟪boundaryMidpoint θ A t, !₂[0, 1]⟫` on `Set.Ioo (-θ) θ`. -/
theorem monotoneOn_boundaryMidpoint_second {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) :
    MonotoneOn (fun t ↦ ⟪boundaryMidpoint θ A t, !₂[0, 1]⟫) (Set.Ioo (-θ) θ) := by
  intro t₁ ht₁ t₂ ht₂ hle; rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · simpa [inner_fin2] using second_coord_le_of_mem_supportFaceSet hθpi A ht₁ ht₂ hlt
      (boundaryMidpoint_mem_supportFaceSet hθ0 hθpi A ht₁)
      (boundaryMidpoint_mem_supportFaceSet hθ0 hθpi A ht₂)

private lemma bdd_supportFaceSet_on_Icc {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {a b : ℝ} (ha : a ∈ Set.Ioo (-θ) θ)
    (hb : b ∈ Set.Ioo (-θ) θ) :
    ∃ R : ℝ, ∀ s ∈ Set.Icc a b, ∀ x ∈ supportFaceSet (A : Set E2) (unitDir s), ‖x‖ ≤ R := by
  let a' := (-θ + a) / 2; let b' := (b + θ) / 2
  have ha' : a' ∈ Set.Ioo (-θ) θ :=
    ⟨by dsimp [a']; linarith [ha.1], by dsimp [a']; linarith [ha.1, ha.2]⟩
  have hb' : b' ∈ Set.Ioo (-θ) θ :=
    ⟨by dsimp [b']; linarith [hb.1, hb.2], by dsimp [b']; linarith [hb.2]⟩
  obtain ⟨xa', hxa'⟩ := supportFaceSet_unitDir_nonempty hθ0 hθpi A ha'
  obtain ⟨xb', hxb'⟩ := supportFaceSet_unitDir_nonempty hθ0 hθpi A hb'
  obtain ⟨x0, hx0⟩ := supportFaceSet_unitDir_nonempty hθ0 hθpi A ⟨neg_lt_zero.mpr hθ0, hθ0⟩
  set c_cos := min (Real.cos a) (Real.cos b)
  have hc_cos : 0 < c_cos := lt_min
    (cos_pos_of_abs_lt_pi_div_two (lt_of_lt_of_le (abs_lt.mpr ha) hθpi))
    (cos_pos_of_abs_lt_pi_div_two (lt_of_lt_of_le (abs_lt.mpr hb) hθpi))
  set M₁ := max |xa' 1| |xb' 1|
  set h₀ := sSup ((fun y ↦ ⟪y, unitDir 0⟫) '' (A : Set E2))
  set L₀ := (-(‖x0‖ + M₁)) / c_cos
  refine ⟨|L₀| + |h₀| + M₁ + 1, fun s hs x hx ↦ ?_⟩
  have hs_oo : s ∈ Set.Ioo (-θ) θ := ⟨ha.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
  have hx1_lo := second_coord_le_of_mem_supportFaceSet hθpi A ha' hs_oo
    (by dsimp [a']; linarith [ha.1, hs.1]) hxa' hx
  have hx1_hi := second_coord_le_of_mem_supportFaceSet hθpi A hs_oo hb'
    (by dsimp [b']; linarith [hb.2, hs.2]) hx hxb'
  have hx1_abs : |x 1| ≤ M₁ := abs_le.mpr
    ⟨by linarith [neg_abs_le (xa' 1), le_max_left |xa' 1| |xb' 1|],
     by linarith [le_abs_self (xb' 1), le_max_right |xa' 1| |xb' 1|]⟩
  have hx0_hi : x 0 ≤ h₀ := by
    dsimp [h₀]; simpa [inner_unitDir] using
      le_csSup (bddAbove_inner_unitDir hθ0 hθpi A ⟨neg_lt_zero.mpr hθ0, hθ0⟩) ⟨x, hx.1, rfl⟩
  have hcos_s : c_cos ≤ Real.cos s := by
    have hsm : |s| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hs.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hs.2]⟩
    have hle := cos_le_cos_of_abs_le hsm ((max_le
      (lt_of_lt_of_le (abs_lt.mpr ha) hθpi).le (lt_of_lt_of_le (abs_lt.mpr hb) hθpi).le).trans
      (by linarith [Real.pi_pos]))
    by_cases hab_abs : |a| ≤ |b|
    · rw [max_eq_right hab_abs, Real.cos_abs] at hle; exact (min_le_right _ _).trans hle
    · rw [max_eq_left (le_of_not_ge hab_abs), Real.cos_abs] at hle
      exact (min_le_left _ _).trans hle
  have hcs : -(‖x0‖) ≤ ⟪x0, unitDir s⟫ := by
    have h1 := abs_real_inner_le_norm x0 (unitDir s); rw [norm_unitDir, mul_one] at h1
    linarith [neg_abs_le ⟪x0, unitDir s⟫]
  have hinner_x0 : ⟪x0, unitDir s⟫ ≤ ⟪x, unitDir s⟫ := hx.2 x0 hx0.1
  simp only [inner_unitDir] at hcs hinner_x0
  have h1 : x 1 * Real.sin s ≤ M₁ := (le_abs_self _).trans ((abs_mul _ _).trans_le
    ((mul_le_mul hx1_abs (Real.abs_sin_le_one s) (abs_nonneg _)
      (by linarith [abs_nonneg (xa' 1), le_max_left |xa' 1| |xb' 1|])).trans_eq (mul_one M₁)))
  have hx0_lo : L₀ ≤ x 0 := by
    dsimp [L₀]; rw [div_le_iff₀ hc_cos]
    rcases le_total 0 (x 0) with hx0_nn | hx0_np
    · exact le_trans
        (by linarith [norm_nonneg x0, abs_nonneg (xa' 1), le_max_left |xa' 1| |xb' 1|])
        (mul_nonneg hx0_nn hc_cos.le)
    · exact (by linarith : -(‖x0‖ + M₁) ≤ x 0 * Real.cos s).trans
        (mul_le_mul_of_nonpos_left hcos_s hx0_np)
  have hx0_abs : |x 0| ≤ |L₀| + |h₀| := abs_le.mpr
    ⟨by linarith [neg_abs_le L₀, abs_nonneg h₀], by linarith [le_abs_self h₀, abs_nonneg L₀]⟩
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hsq0 : x 0 ^ 2 ≤ (|L₀| + |h₀|) ^ 2 := by nlinarith [abs_le.mp hx0_abs]
  have hsq1 : x 1 ^ 2 ≤ M₁ ^ 2 := by nlinarith [abs_le.mp hx1_abs]
  nlinarith [norm_nonneg x, abs_nonneg L₀, abs_nonneg h₀,
    le_max_left |xa' 1| |xb' 1|, abs_nonneg (xa' 1)]

private lemma inner_sub_unitDir_decomp (v : E2) (s t : ℝ) :
    ⟪v, unitDir s⟫ =
      ⟪v, unitDir t⟫ * Real.cos (s - t) + ⟪v, unitNormal t⟫ * Real.sin (s - t) := by
  conv_lhs => rw [eq_inner_unitDir_smul_add_inner_unitNormal_smul v t]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_unitDir_unitDir, inner_unitNormal_unitDir]

private lemma tendsto_face_subseq {θ t : ℝ} (A : RecessionConvexSet (wedgeCone θ))
    {s : ℕ → ℝ} {x : ℕ → E2} {R : ℝ} (hs_tend : Tendsto s atTop (𝓝 t))
    (hx_face : ∀ k, x k ∈ supportFaceSet (A : Set E2) (unitDir (s k)))
    (hx_ball : ∀ k, x k ∈ Metric.closedBall (0 : E2) R) :
    ∃ xstar ∈ supportFaceSet (A : Set E2) (unitDir t), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xstar) := by
  obtain ⟨xstar, -, φ, hφmono, hφtend⟩ := (isCompact_closedBall (0 : E2) R).isSeqCompact hx_ball
  refine ⟨xstar, ⟨A.isClosed.mem_of_tendsto hφtend
    (Eventually.of_forall fun k ↦ (hx_face (φ k)).1), fun y hy ↦ ?_⟩, φ, hφmono, hφtend⟩
  have hst := hs_tend.comp hφmono.tendsto_atTop
  exact le_of_tendsto_of_tendsto
    ((continuous_const.inner (𝕜 := ℝ) continuous_unitDir).continuousAt.tendsto.comp hst)
    (hφtend.inner (𝕜 := ℝ) (continuous_unitDir.continuousAt.tendsto.comp hst))
    (Eventually.of_forall fun k ↦ (hx_face (φ k)).2 y hy)

private lemma tendsto_supportFaceSet_selector {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    (∀ ε > 0, ∃ δ > 0, t + δ < θ ∧
      ∀ s ∈ Set.Ioo t (t + δ), ∀ x ∈ supportFaceSet (A : Set E2) (unitDir s),
        ‖x - faceMaxPoint θ A t‖ < ε) ∧
    (∀ ε > 0, ∃ δ > 0, -θ < t - δ ∧
      ∀ s ∈ Set.Ioo (t - δ) t, ∀ x ∈ supportFaceSet (A : Set E2) (unitDir s),
        ‖x - faceMinPoint θ A t‖ < ε) := by
  have hN := normal_image_props hθ0 hθpi A ht
  have hcont_n : Continuous (fun x : E2 ↦ ⟪x, unitNormal t⟫) :=
    (continuous_id (X := E2)).inner (𝕜 := ℝ) continuous_const
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · set δ₀ := min ((θ - t) / 2) (Real.pi / 4)
    have hδ₀_pos : 0 < δ₀ := lt_min (by linarith [ht.2]) (by positivity)
    have htδ₀ : t + δ₀ ∈ Set.Ioo (-θ) θ :=
      ⟨by linarith [ht.1, hδ₀_pos], by linarith [min_le_left ((θ - t) / 2) (Real.pi / 4), ht.2]⟩
    obtain ⟨R, hR⟩ := bdd_supportFaceSet_on_Icc hθ0 hθpi A ht htδ₀
    by_contra hno; push Not at hno
    have hex : ∀ k : ℕ, ∃ s ∈ Set.Ioo t (t + δ₀ / ((k : ℝ) + 1)),
        ∃ x ∈ supportFaceSet (A : Set E2) (unitDir s), ε ≤ ‖x - faceMaxPoint θ A t‖ := fun k ↦
      hno (δ₀ / ((k : ℝ) + 1)) (div_pos hδ₀_pos (by positivity))
        (by linarith [htδ₀.2, div_le_self hδ₀_pos.le (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)])
    choose s hs_mem x hx_face hx_dist using hex
    have hs_tend : Tendsto s atTop (𝓝 t) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := t)).add (tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)))
      (fun k ↦ (hs_mem k).1.le) (fun k ↦ (hs_mem k).2.le)
    have hx_ball : ∀ k, x k ∈ Metric.closedBall (0 : E2) R := fun k ↦ by
      have hdiv : δ₀ / ((k : ℝ) + 1) ≤ δ₀ := div_le_self hδ₀_pos.le (by linarith)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR (s k) ⟨(hs_mem k).1.le, (hs_mem k).2.le.trans (by linarith)⟩ (x k) (hx_face k)
    obtain ⟨xstar, hxstar_face, φ, _, hφtend⟩ := tendsto_face_subseq A hs_tend hx_face hx_ball
    have hge_sup : ⟪faceMaxPoint θ A t, unitNormal t⟫ ≤ ⟪xstar, unitNormal t⟫ := by
      refine ge_of_tendsto (hcont_n.continuousAt.tendsto.comp hφtend)
        (Eventually.of_forall fun k ↦ ?_)
      obtain ⟨hle, _⟩ := inner_sub_supportFaceSet_le_and_ge A
        (faceMaxPoint_mem hθ0 hθpi A ht) (hx_face (φ k))
      have hdp : 0 < s (φ k) - t := sub_pos.mpr (hs_mem (φ k)).1
      have hdl : s (φ k) - t ≤ Real.pi / 4 := by
        linarith [(hs_mem (φ k)).2, min_le_right ((θ - t) / 2) (Real.pi / 4),
          div_le_self hδ₀_pos.le (by linarith : (1 : ℝ) ≤ (φ k : ℝ) + 1)]
      have hsp := Real.sin_pos_of_pos_of_lt_pi hdp
        (lt_of_le_of_lt hdl (by linarith [Real.pi_pos]))
      have hcn := Real.cos_nonneg_of_mem_Icc (x := s (φ k) - t)
        ⟨by linarith [hdp, Real.pi_pos], by linarith [hdl, Real.pi_pos]⟩
      have hid := inner_sub_unitDir_decomp (x (φ k) - faceMaxPoint θ A t) (s (φ k)) t
      have hnn := nonneg_of_mul_nonneg_left
        (by linarith [mul_nonpos_of_nonpos_of_nonneg hle hcn] :
          0 ≤ ⟪x (φ k) - faceMaxPoint θ A t, unitNormal t⟫ * Real.sin (s (φ k) - t)) hsp
      change _ ≤ ⟪x (φ k), unitNormal t⟫; rw [inner_sub_left] at hnn; linarith
    have hxstar_eq : xstar = faceMaxPoint θ A t := by
      have hfm : ⟪faceMaxPoint θ A t, unitNormal t⟫ =
          sSup ((fun y ↦ ⟪y, unitNormal t⟫) '' supportFaceSet (A : Set E2) (unitDir t)) := by
        dsimp [faceMaxPoint]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_unitNormal_unitNormal, inner_unitDir_unitNormal, sub_self, Real.cos_zero,
          Real.sin_zero, mul_one, mul_zero, add_zero]
      have heq : ⟪xstar, unitNormal t⟫ =
          sSup ((fun y ↦ ⟪y, unitNormal t⟫) '' supportFaceSet (A : Set E2) (unitDir t)) :=
        le_antisymm (le_csSup hN.2.2.1 ⟨xstar, hxstar_face, rfl⟩) (hfm ▸ hge_sup)
      rw [eq_inner_unitDir_smul_add_inner_unitNormal_smul xstar t,
        inner_unitDir_eq_sSup_of_mem_supportFaceSet hθ0 hθpi A ht hxstar_face, heq, add_comm]; rfl
    have hlim : Tendsto (fun k ↦ ‖x (φ k) - faceMaxPoint θ A t‖) atTop (𝓝 0) := by
      simpa [← hxstar_eq, sub_self] using (hφtend.sub (tendsto_const_nhds (x := xstar))).norm
    linarith [ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hx_dist (φ k))]
  · set δ₀ := min ((t - (-θ)) / 2) (Real.pi / 4)
    have hδ₀_pos : 0 < δ₀ := lt_min (by linarith [ht.1]) (by positivity)
    have htδ₀ : t - δ₀ ∈ Set.Ioo (-θ) θ :=
      ⟨by linarith [min_le_left ((t - (-θ)) / 2) (Real.pi / 4), ht.1],
        by linarith [ht.2, hδ₀_pos]⟩
    obtain ⟨R, hR⟩ := bdd_supportFaceSet_on_Icc hθ0 hθpi A htδ₀ ht
    by_contra hno; push Not at hno
    have hex : ∀ k : ℕ, ∃ s ∈ Set.Ioo (t - δ₀ / ((k : ℝ) + 1)) t,
        ∃ x ∈ supportFaceSet (A : Set E2) (unitDir s), ε ≤ ‖x - faceMinPoint θ A t‖ := fun k ↦
      hno (δ₀ / ((k : ℝ) + 1)) (div_pos hδ₀_pos (by positivity))
        (by linarith [htδ₀.1, div_le_self hδ₀_pos.le (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)])
    choose s hs_mem x hx_face hx_dist using hex
    have hs_tend : Tendsto s atTop (𝓝 t) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := t)).sub (tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)))
      tendsto_const_nhds (fun k ↦ (hs_mem k).1.le) (fun k ↦ (hs_mem k).2.le)
    have hx_ball : ∀ k, x k ∈ Metric.closedBall (0 : E2) R := fun k ↦ by
      have hdiv : δ₀ / ((k : ℝ) + 1) ≤ δ₀ := div_le_self hδ₀_pos.le (by linarith)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR (s k) ⟨by linarith [(hs_mem k).1], (hs_mem k).2.le⟩ (x k) (hx_face k)
    obtain ⟨xstar, hxstar_face, φ, _, hφtend⟩ := tendsto_face_subseq A hs_tend hx_face hx_ball
    have hle_inf : ⟪xstar, unitNormal t⟫ ≤ ⟪faceMinPoint θ A t, unitNormal t⟫ := by
      refine le_of_tendsto (hcont_n.continuousAt.tendsto.comp hφtend)
        (Eventually.of_forall fun k ↦ ?_)
      obtain ⟨_, hge⟩ := inner_sub_supportFaceSet_le_and_ge A
        (hx_face (φ k)) (faceMinPoint_mem hθ0 hθpi A ht)
      have hdp : 0 < t - s (φ k) := sub_pos.mpr (hs_mem (φ k)).2
      have hdl : t - s (φ k) ≤ Real.pi / 4 := by
        linarith [(hs_mem (φ k)).1, min_le_right ((t - (-θ)) / 2) (Real.pi / 4),
          div_le_self hδ₀_pos.le (by linarith : (1 : ℝ) ≤ (φ k : ℝ) + 1)]
      have hsp := Real.sin_pos_of_pos_of_lt_pi hdp
        (lt_of_le_of_lt hdl (by linarith [Real.pi_pos]))
      have hcn := Real.cos_nonneg_of_mem_Icc (x := t - s (φ k))
        ⟨by linarith [hdp, Real.pi_pos], by linarith [hdl, Real.pi_pos]⟩
      have hid := inner_sub_unitDir_decomp (faceMinPoint θ A t - x (φ k)) (s (φ k)) t
      rw [show s (φ k) - t = -(t - s (φ k)) by ring, Real.cos_neg, Real.sin_neg] at hid
      have hnn := nonneg_of_mul_nonneg_left
        (by linarith [mul_nonneg hcn hge] :
          0 ≤ ⟪faceMinPoint θ A t - x (φ k), unitNormal t⟫ * Real.sin (t - s (φ k))) hsp
      change ⟪x (φ k), unitNormal t⟫ ≤ _; rw [inner_sub_left] at hnn; linarith
    have hxstar_eq : xstar = faceMinPoint θ A t := by
      have hfm : ⟪faceMinPoint θ A t, unitNormal t⟫ =
          sInf ((fun y ↦ ⟪y, unitNormal t⟫) '' supportFaceSet (A : Set E2) (unitDir t)) := by
        dsimp [faceMinPoint]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_unitNormal_unitNormal, inner_unitDir_unitNormal, sub_self, Real.cos_zero,
          Real.sin_zero, mul_one, mul_zero, add_zero]
      have heq : ⟪xstar, unitNormal t⟫ =
          sInf ((fun y ↦ ⟪y, unitNormal t⟫) '' supportFaceSet (A : Set E2) (unitDir t)) :=
        le_antisymm (hfm ▸ hle_inf) (csInf_le hN.2.2.2.1 ⟨xstar, hxstar_face, rfl⟩)
      rw [eq_inner_unitDir_smul_add_inner_unitNormal_smul xstar t,
        inner_unitDir_eq_sSup_of_mem_supportFaceSet hθ0 hθpi A ht hxstar_face, heq, add_comm]; rfl
    have hlim : Tendsto (fun k ↦ ‖x (φ k) - faceMinPoint θ A t‖) atTop (𝓝 0) := by
      simpa [← hxstar_eq, sub_self] using (hφtend.sub (tendsto_const_nhds (x := xstar))).norm
    linarith [ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hx_dist (φ k))]

/-- Right-hand limit of `boundaryMidpoint θ A` at `t ∈ Set.Ioo (-θ) θ` equals the positive
endpoint of the supporting face `supportFaceSet A (unitDir t)`. -/
theorem tendsto_boundaryMidpoint_nhdsGT {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto (boundaryMidpoint θ A) (𝓝[>] t)
      (𝓝 ((sSup ((fun x ↦ ⟪x, unitNormal t⟫) ''
          supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t))) • unitNormal t +
        (sSup ((fun x ↦ ⟪x, unitDir t⟫) ''
          (A : Set (EuclideanSpace ℝ (Fin 2))))) • unitDir t)) := by
  change Tendsto (boundaryMidpoint θ A) (𝓝[>] t) (𝓝 (faceMaxPoint θ A t))
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, htδ, hspec⟩ := (tendsto_supportFaceSet_selector hθ0 hθpi A ht).1 ε hε
  refine ⟨δ, hδ, fun {s} hs hdist ↦ ?_⟩
  have hs_lt : s < t + δ := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs)] at hdist; linarith
  simpa [dist_eq_norm] using hspec s ⟨hs, hs_lt⟩ (boundaryMidpoint θ A s)
    (boundaryMidpoint_mem_supportFaceSet hθ0 hθpi A ⟨ht.1.trans hs, hs_lt.trans htδ⟩)

/-- Left-hand limit of `boundaryMidpoint θ A` at `t ∈ Set.Ioo (-θ) θ` equals the negative
endpoint of the supporting face `supportFaceSet A (unitDir t)`. -/
theorem tendsto_boundaryMidpoint_nhdsLT {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto (boundaryMidpoint θ A) (𝓝[<] t)
      (𝓝 ((sInf ((fun x ↦ ⟪x, unitNormal t⟫) ''
          supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t))) • unitNormal t +
        (sSup ((fun x ↦ ⟪x, unitDir t⟫) ''
          (A : Set (EuclideanSpace ℝ (Fin 2))))) • unitDir t)) := by
  change Tendsto (boundaryMidpoint θ A) (𝓝[<] t) (𝓝 (faceMinPoint θ A t))
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, htδ, hspec⟩ := (tendsto_supportFaceSet_selector hθ0 hθpi A ht).2 ε hε
  refine ⟨δ, hδ, fun {s} hs hdist ↦ ?_⟩
  have hs_gt : t - δ < s := by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs)] at hdist; linarith
  simpa [dist_eq_norm] using hspec s ⟨hs_gt, hs⟩ (boundaryMidpoint θ A s)
    (boundaryMidpoint_mem_supportFaceSet hθ0 hθpi A ⟨htδ.trans hs_gt, hs.trans ht.2⟩)

private lemma sInf_image_Ioo_eq_of_tendsto {g : ℝ → ℝ} {a b t L : ℝ} (ht : t ∈ Set.Ioo a b)
    (hg : MonotoneOn g (Set.Ioo a b)) (hlim : Tendsto g (𝓝[>] t) (𝓝 L)) :
    sInf (g '' Set.Ioo t b) = L := by
  have hne : (g '' Set.Ioo t b).Nonempty :=
    ⟨g ((t + b) / 2), (t + b) / 2, ⟨by linarith [ht.2], by linarith [ht.2]⟩, rfl⟩
  have hle_s {s : ℝ} (hs : s ∈ Set.Ioo t b) : L ≤ g s := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT hs.1] with u hu
    exact hg ⟨ht.1.trans hu.1, hu.2.trans hs.2⟩ ⟨ht.1.trans hs.1, hs.2⟩ hu.2.le)
  have hbdd : BddBelow (g '' Set.Ioo t b) := ⟨L, by rintro _ ⟨s, hs, rfl⟩; exact hle_s hs⟩
  refine le_antisymm ?_ (le_csInf hne fun _ ⟨_, hs, h⟩ ↦ h ▸ hle_s hs)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, hu⟩ :=
    (((tendsto_order.1 hlim).2 (L + ε) (by linarith)).and (Ioo_mem_nhdsGT ht.2)).exists
  exact (csInf_le hbdd ⟨u, hu.2, rfl⟩).trans hu.1.le

private lemma sSup_image_Ioo_eq_of_tendsto {g : ℝ → ℝ} {a b t L : ℝ} (ht : t ∈ Set.Ioo a b)
    (hg : MonotoneOn g (Set.Ioo a b)) (hlim : Tendsto g (𝓝[<] t) (𝓝 L)) :
    sSup (g '' Set.Ioo a t) = L := by
  have hne : (g '' Set.Ioo a t).Nonempty :=
    ⟨g ((a + t) / 2), (a + t) / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩, rfl⟩
  have hge_s {s : ℝ} (hs : s ∈ Set.Ioo a t) : g s ≤ L := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT hs.2] with u hu
    exact hg ⟨hs.1, hs.2.trans ht.2⟩ ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ hu.1.le)
  have hbdd : BddAbove (g '' Set.Ioo a t) := ⟨L, by rintro _ ⟨s, hs, rfl⟩; exact hge_s hs⟩
  refine le_antisymm (csSup_le hne fun _ ⟨_, hs, h⟩ ↦ h ▸ hge_s hs) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, hu⟩ :=
    (((tendsto_order.1 hlim).1 (L - ε) (by linarith)).and (Ioo_mem_nhdsLT ht.1)).exists
  linarith [le_csSup hbdd ⟨u, hu.2, rfl⟩, hu.1]

/-- Midpoint regularity of the second coordinate `t ↦ ⟪boundaryMidpoint θ A t, !₂[0, 1]⟫` on
`Set.Ioo (-θ) θ`. -/
theorem midpoint_reg_boundaryMidpoint_second {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    let y : ℝ → ℝ := fun s ↦ ⟪boundaryMidpoint θ A s, !₂[0, 1]⟫
    y t = (sInf (y '' Set.Ioo t θ) + sSup (y '' Set.Ioo (-θ) t)) / 2 := by
  intro y
  have hmono := monotoneOn_boundaryMidpoint_second hθ0 hθpi A
  have hcont : Continuous (fun x : E2 ↦ ⟪x, !₂[0, 1]⟫) :=
    (continuous_id (X := E2)).inner (𝕜 := ℝ) continuous_const
  have hgt := hcont.continuousAt.tendsto.comp (tendsto_boundaryMidpoint_nhdsGT hθ0 hθpi A ht)
  have hlt := hcont.continuousAt.tendsto.comp (tendsto_boundaryMidpoint_nhdsLT hθ0 hθpi A ht)
  rw [sInf_image_Ioo_eq_of_tendsto ht hmono hgt, sSup_image_Ioo_eq_of_tendsto ht hmono hlt]
  have hmid : boundaryMidpoint θ A t =
      (1 / 2 : ℝ) • faceMinPoint θ A t + (1 / 2 : ℝ) • faceMaxPoint θ A t := by
    dsimp [boundaryMidpoint, faceMinPoint, faceMaxPoint]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  dsimp only [y]; rw [hmid, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  dsimp only [faceMinPoint, faceMaxPoint]; ring

end SupportFaceProps

end BoundaryMidpoint

end Convex
