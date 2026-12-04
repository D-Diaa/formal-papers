module

public import PaperLib.AlgebraicTopology.Operad.Configuration
public import Mathlib.Geometry.Manifold.ChartedSpace

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.Homeomorph.Extend

/-!
# Compactly Supported Normed Cutoff Translations and Ambient Point Motions on Manifolds

Piecewise-affine radial cutoff profiles and compactly supported translations on real normed spaces,
Banach contraction self-homeomorphisms and parametric inverse continuity on complete real normed
spaces, chart-transported local ambient point-motion families on Hausdorff boundaryless topological
manifolds, and simultaneous multi-point ambient motions over open neighborhoods in ordered
configuration spaces.

## Main declarations

- `PaperLib.Topology.radialCutoffProfile`,
  `PaperLib.Topology.lipschitzWith_radialCutoffProfile`,
  `PaperLib.Topology.cutoffTranslation`, `PaperLib.Topology.continuous_cutoffTranslation`,
  `PaperLib.Topology.lipschitzWith_radialCutoffProfile_smul`: piecewise-affine radial cutoff
  profile `max 0 (min 1 (2 - 2 * s / r))`, `(2 / r)`-Lipschitz regularity, and radial cutoff
  translations on real normed spaces.
- `PaperLib.Topology.cutoffTranslationHomeomorph`,
  `PaperLib.Topology.mapsTo_cutoffTranslationHomeomorph_ball`,
  `PaperLib.Topology.mapsTo_cutoffTranslationHomeomorph_closedBall`,
  `PaperLib.Topology.norm_cutoffTranslationHomeomorph_symm_sub_le`,
  `PaperLib.Topology.continuous_cutoffTranslationHomeomorph_eval`,
  `PaperLib.Topology.continuous_cutoffTranslationHomeomorph_symm_eval`: bi-Lipschitz Banach
  self-homeomorphisms for small displacements `‖v‖ < r / 2` and joint forward/inverse continuity
  over `Metric.ball 0 (r / 4) × E`.
- `PaperLib.Topology.normedPointMotionHomeomorph`,
  `PaperLib.Topology.normedPointMotionHomeomorph_refl`,
  `PaperLib.Topology.normedPointMotionHomeomorph_self`,
  `PaperLib.Topology.continuous_normedPointMotionHomeomorph_eval`,
  `PaperLib.Topology.continuous_normedPointMotionHomeomorph_symm_eval`: continuous local
  self-homeomorphism family moving a center `c : E` to every `z ∈ Metric.ball c (r / 4)` while
  fixing the exterior of `Metric.ball c r`.
- `PaperLib.Topology.exists_local_pointMotion_homeomorph`,
  `PaperLib.Topology.OrderedConfigurationSpace.exists_local_configMotion_homeomorph`:
  chart-transported single-point and simultaneous finite multi-point ambient motion families on
  Hausdorff boundaryless topological manifolds.

## Source correspondence

- Definition (`\label{def:config-normed-cutoff-translation}`):
  `PaperLib.Topology.radialCutoffProfile`, `PaperLib.Topology.radialCutoffProfile_def`,
  `PaperLib.Topology.radialCutoffProfile_nonneg`, `PaperLib.Topology.radialCutoffProfile_le_one`,
  `PaperLib.Topology.radialCutoffProfile_of_le_half`, `PaperLib.Topology.radialCutoffProfile_zero`,
  `PaperLib.Topology.radialCutoffProfile_of_le`,
  `PaperLib.Topology.lipschitzWith_radialCutoffProfile`,
  `PaperLib.Topology.continuous_radialCutoffProfile`, `PaperLib.Topology.cutoffTranslation`,
  `PaperLib.Topology.cutoffTranslation_def`, `PaperLib.Topology.cutoffTranslation_zero`,
  `PaperLib.Topology.cutoffTranslation_of_norm_sub_le_half`,
  `PaperLib.Topology.cutoffTranslation_self`,
  `PaperLib.Topology.cutoffTranslation_of_le_norm_sub`
- Lemma (`\label{lem:config-normed-cutoff-homeomorph}`):
  `PaperLib.Topology.norm_cutoffTranslation_sub_cutoffTranslation_le`,
  `PaperLib.Topology.continuous_cutoffTranslation`,
  `PaperLib.Topology.lipschitzWith_radialCutoffProfile_smul`,
  `PaperLib.Topology.le_norm_cutoffTranslation_sub`,
  `PaperLib.Topology.norm_cutoffTranslation_sub_le`,
  `PaperLib.Topology.norm_lt_half_of_mem_quarter_ball`,
  `PaperLib.Topology.norm_sub_lt_half_of_mem_quarter_ball`,
  `PaperLib.Topology.cutoffTranslationHomeomorph`,
  `PaperLib.Topology.cutoffTranslationHomeomorph_apply`,
  `PaperLib.Topology.cutoffTranslationHomeomorph_zero`,
  `PaperLib.Topology.cutoffTranslationHomeomorph_self`,
  `PaperLib.Topology.cutoffTranslationHomeomorph_of_le_norm_sub`,
  `PaperLib.Topology.cutoffTranslationHomeomorph_symm_of_le_norm_sub`,
  `PaperLib.Topology.mapsTo_cutoffTranslationHomeomorph_ball`,
  `PaperLib.Topology.mapsTo_cutoffTranslationHomeomorph_closedBall`,
  `PaperLib.Topology.norm_cutoffTranslationHomeomorph_symm_sub_le`,
  `PaperLib.Topology.continuous_cutoffTranslationHomeomorph_eval`,
  `PaperLib.Topology.continuous_cutoffTranslationHomeomorph_symm_eval`,
  `PaperLib.Topology.normedPointMotionHomeomorph`,
  `PaperLib.Topology.normedPointMotionHomeomorph_def`,
  `PaperLib.Topology.normedPointMotionHomeomorph_apply`,
  `PaperLib.Topology.normedPointMotionHomeomorph_refl`,
  `PaperLib.Topology.normedPointMotionHomeomorph_self`,
  `PaperLib.Topology.normedPointMotionHomeomorph_of_notMem_ball`,
  `PaperLib.Topology.normedPointMotionHomeomorph_symm_of_notMem_ball`,
  `PaperLib.Topology.mapsTo_normedPointMotionHomeomorph_ball`,
  `PaperLib.Topology.mapsTo_normedPointMotionHomeomorph_closedBall`,
  `PaperLib.Topology.continuous_normedPointMotionHomeomorph_eval`,
  `PaperLib.Topology.continuous_normedPointMotionHomeomorph_symm_eval`
- Theorem (`\label{thm:config-manifold-point-motion}`):
  `PaperLib.Topology.exists_local_pointMotion_homeomorph`,
  `PaperLib.Topology.OrderedConfigurationSpace.exists_local_configMotion_homeomorph`
-/

public section

noncomputable section

open Function Set Metric
open scoped NNReal

namespace PaperLib.Topology

open _root_.Topology

section RadialCutoff

/-- Piecewise-affine radial cutoff profile `max 0 (min 1 (2 - 2 * s / r))`, equal to `1` on
`(-∞, r / 2]` and `0` on `[r, ∞)` for `r > 0`. -/
def radialCutoffProfile (r s : ℝ) : ℝ :=
  max 0 (min 1 (2 - 2 * s / r))

lemma radialCutoffProfile_def (r s : ℝ) :
    radialCutoffProfile r s = max 0 (min 1 (2 - 2 * s / r)) := by
  rfl

/-- `radialCutoffProfile` takes values in `[0, ∞)`. -/
lemma radialCutoffProfile_nonneg (r s : ℝ) : 0 ≤ radialCutoffProfile r s :=
  le_max_left 0 _

/-- `radialCutoffProfile` is bounded above by `1`. -/
lemma radialCutoffProfile_le_one (r s : ℝ) : radialCutoffProfile r s ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

/-- For `r > 0` and `s ≤ r / 2`, the radial cutoff profile equals `1`. -/
lemma radialCutoffProfile_of_le_half {r s : ℝ} (hr : 0 < r) (hs : s ≤ r / 2) :
    radialCutoffProfile r s = 1 := by
  have h1 : 1 ≤ 2 - 2 * s / r := by
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hr]
    linarith
  simp [radialCutoffProfile, min_eq_left h1]

/-- At `s = 0` for `r > 0`, the radial cutoff profile equals `1`. -/
@[simp, grind =]
lemma radialCutoffProfile_zero {r : ℝ} (hr : 0 < r) : radialCutoffProfile r 0 = 1 :=
  radialCutoffProfile_of_le_half hr (by positivity)

/-- For `r > 0` and `r ≤ s`, the radial cutoff profile vanishes. -/
lemma radialCutoffProfile_of_le {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) :
    radialCutoffProfile r s = 0 := by
  have h0 : 2 - 2 * s / r ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hr]
    linarith
  exact max_eq_left ((min_le_right 1 _).trans h0)

/-- For `r > 0`, `radialCutoffProfile r` is `(2 / r)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_radialCutoffProfile {r : ℝ} (hr : 0 < r) :
    LipschitzWith (Real.toNNReal (2 / r)) (radialCutoffProfile r) := by
  have hlin : LipschitzWith (Real.toNNReal (2 / r)) (fun s : ℝ ↦ 2 - 2 * s / r) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    have hsub : (2 - 2 * x / r) - (2 - 2 * y / r) = -(2 / r) * (x - y) := by ring
    rw [hsub, abs_mul, abs_neg, abs_of_pos (by positivity)]
  exact (hlin.const_min 1).const_max 0

/-- Continuity of `(s : ℝ) ↦ radialCutoffProfile r s` for every `r : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_radialCutoffProfile (r : ℝ) : Continuous (radialCutoffProfile r) := by
  unfold radialCutoffProfile
  fun_prop

end RadialCutoff

section CutoffTranslation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial cutoff translation on a real normed space `E` centered at `c` with cutoff radius `r` and
displacement vector `v`, sending `x ↦ x + radialCutoffProfile r ‖x - c‖ • v`. -/
def cutoffTranslation (c : E) (r : ℝ) (v x : E) : E :=
  x + radialCutoffProfile r ‖x - c‖ • v

lemma cutoffTranslation_def (c : E) (r : ℝ) (v x : E) :
    cutoffTranslation c r v x = x + radialCutoffProfile r ‖x - c‖ • v := by
  rfl

@[simp, grind =]
lemma cutoffTranslation_zero (c : E) (r : ℝ) (x : E) :
    cutoffTranslation c r 0 x = x := by
  simp [cutoffTranslation]

/-- Inside the inner closed ball `‖x - c‖ ≤ r / 2` (`r > 0`), `cutoffTranslation c r v` acts as
pure translation by `v`. -/
lemma cutoffTranslation_of_norm_sub_le_half {c : E} {r : ℝ} (hr : 0 < r) (v : E) {x : E}
    (hx : ‖x - c‖ ≤ r / 2) :
    cutoffTranslation c r v x = x + v := by
  rw [cutoffTranslation, radialCutoffProfile_of_le_half hr hx, one_smul]

@[simp, grind =]
lemma cutoffTranslation_self (c : E) {r : ℝ} (hr : 0 < r) (v : E) :
    cutoffTranslation c r v c = c + v :=
  cutoffTranslation_of_norm_sub_le_half hr v (by rw [sub_self, norm_zero]; positivity)

/-- Outside the open ball `Metric.ball c r` (`r ≤ ‖x - c‖`, `r > 0`), `cutoffTranslation c r v`
fixes `x`. -/
lemma cutoffTranslation_of_le_norm_sub {c : E} {r : ℝ} (hr : 0 < r) (v : E) {x : E}
    (hx : r ≤ ‖x - c‖) :
    cutoffTranslation c r v x = x := by
  rw [cutoffTranslation, radialCutoffProfile_of_le hr hx, zero_smul, add_zero]

/-- Pointwise bound on the difference of `cutoffTranslation` at the same point `x` for two
displacement vectors `v₁, v₂`. -/
lemma norm_cutoffTranslation_sub_cutoffTranslation_le (c : E) (r : ℝ) (v₁ v₂ x : E) :
    ‖cutoffTranslation c r v₁ x - cutoffTranslation c r v₂ x‖ ≤ ‖v₁ - v₂‖ := by
  have hsub : cutoffTranslation c r v₁ x - cutoffTranslation c r v₂ x =
      radialCutoffProfile r ‖x - c‖ • (v₁ - v₂) := by
    simp only [cutoffTranslation, smul_sub]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (radialCutoffProfile_nonneg r ‖x - c‖)]
  exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoffProfile_le_one r ‖x - c‖)

/-- Joint continuity of `(v, x) ↦ cutoffTranslation c r v x` on `E × E`. -/
theorem continuous_cutoffTranslation (c : E) (r : ℝ) :
    Continuous (fun p : E × E ↦ cutoffTranslation c r p.1 p.2) :=
  continuous_snd.add
    (((continuous_radialCutoffProfile r).comp (continuous_snd.sub continuous_const).norm).smul
      continuous_fst)

/-- The radial cutoff perturbation `x ↦ radialCutoffProfile r ‖x - c‖ • v` is
`(2 * ‖v‖ / r)`-Lipschitz on `E` for `r > 0`. -/
theorem lipschitzWith_radialCutoffProfile_smul (c : E) {r : ℝ} (hr : 0 < r) (v : E) :
    LipschitzWith (Real.toNNReal (2 * ‖v‖ / r))
      (fun x : E ↦ radialCutoffProfile r ‖x - c‖ • v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hprof := (lipschitzWith_radialCutoffProfile hr).dist_le_mul ‖x - c‖ ‖y - c‖
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq] at hprof
  have hnorm : |‖x - c‖ - ‖y - c‖| ≤ dist x y := by
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - c) (y - c)
  calc
    |radialCutoffProfile r ‖x - c‖ - radialCutoffProfile r ‖y - c‖| * ‖v‖
      ≤ (2 / r * |‖x - c‖ - ‖y - c‖|) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hprof (norm_nonneg v)
    _ ≤ (2 / r * dist x y) * ‖v‖ := by gcongr
    _ = 2 * ‖v‖ / r * dist x y := by ring

/-- Upper Lipschitz bound for `cutoffTranslation c r v` on `E`. -/
theorem norm_cutoffTranslation_sub_le (c : E) {r : ℝ} (hr : 0 < r) (v x y : E) :
    ‖cutoffTranslation c r v x - cutoffTranslation c r v y‖ ≤ (1 + 2 * ‖v‖ / r) * ‖x - y‖ := by
  have hsub : cutoffTranslation c r v x - cutoffTranslation c r v y =
      (x - y) + (radialCutoffProfile r ‖x - c‖ • v - radialCutoffProfile r ‖y - c‖ • v) := by
    simp only [cutoffTranslation]
    abel
  have hlip := (lipschitzWith_radialCutoffProfile_smul c hr v).dist_le_mul x y
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm] at hlip
  calc
    ‖cutoffTranslation c r v x - cutoffTranslation c r v y‖
      ≤ ‖x - y‖ + ‖radialCutoffProfile r ‖x - c‖ • v - radialCutoffProfile r ‖y - c‖ • v‖ := by
        rw [hsub]
        exact norm_add_le _ _
    _ ≤ ‖x - y‖ + 2 * ‖v‖ / r * ‖x - y‖ := by gcongr
    _ = (1 + 2 * ‖v‖ / r) * ‖x - y‖ := by ring

/-- Lower anti-Lipschitz bound for `cutoffTranslation c r v` on `E`. -/
theorem le_norm_cutoffTranslation_sub (c : E) {r : ℝ} (hr : 0 < r) (v x y : E) :
    (1 - 2 * ‖v‖ / r) * ‖x - y‖ ≤ ‖cutoffTranslation c r v x - cutoffTranslation c r v y‖ := by
  have hsub : x - y = (cutoffTranslation c r v x - cutoffTranslation c r v y) -
      (radialCutoffProfile r ‖x - c‖ • v - radialCutoffProfile r ‖y - c‖ • v) := by
    simp only [cutoffTranslation]
    abel
  have hlip := (lipschitzWith_radialCutoffProfile_smul c hr v).dist_le_mul x y
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm] at hlip
  have htri : ‖x - y‖ ≤ ‖cutoffTranslation c r v x - cutoffTranslation c r v y‖ +
      ‖radialCutoffProfile r ‖x - c‖ • v - radialCutoffProfile r ‖y - c‖ • v‖ := by
    conv_lhs => rw [hsub]
    exact norm_sub_le _ _
  linarith

private lemma approximatesLinearOn_cutoffTranslation (c : E) {r : ℝ} (hr : 0 < r) (v : E) :
    ApproximatesLinearOn (cutoffTranslation c r v)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      univ (Real.toNNReal (2 * ‖v‖ / r)) := by
  rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
  convert (lipschitzWith_radialCutoffProfile_smul c hr v).lipschitzOnWith (s := univ) using 1
  ext x
  simp [cutoffTranslation]

private lemma cutoffTranslation_lt_inv_norm {r : ℝ} (hr : 0 < r) {v : E} (hv : ‖v‖ < r / 2) :
    Subsingleton E ∨ Real.toNNReal (2 * ‖v‖ / r) <
      ‖(((ContinuousLinearEquiv.refl ℝ E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Or.inl hE
  · right
    have hlt : 2 * ‖v‖ / r < 1 := by
      rw [div_lt_one hr]
      linarith
    simpa [Real.toNNReal_lt_one] using hlt

end CutoffTranslation

section NormedBallBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- Any displacement vector in the quarter-radius ball `Metric.ball 0 (r / 4)` (`r > 0`) satisfies
`‖v‖ < r / 2`. -/
lemma norm_lt_half_of_mem_quarter_ball {r : ℝ} (hr : 0 < r) {v : E}
    (hv : v ∈ ball (0 : E) (r / 4)) : ‖v‖ < r / 2 := by
  have hv' : ‖v‖ < r / 4 := by simpa [mem_ball_zero_iff] using hv
  linarith

/-- Translating a point `z ∈ Metric.ball c (r / 4)` (`r > 0`) by `-c` lands in
`Metric.ball 0 (r / 4)` and has norm strictly below `r / 2`. -/
lemma norm_sub_lt_half_of_mem_quarter_ball {c : E} {r : ℝ} (hr : 0 < r) {z : E}
    (hz : z ∈ ball c (r / 4)) : ‖z - c‖ < r / 2 :=
  norm_lt_half_of_mem_quarter_ball hr (mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp hz))

end NormedBallBounds

section BanachHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a complete real normed space `E`, for `r > 0` and `‖v‖ < r / 2`, the radial cutoff
translation `cutoffTranslation c r v` is a global self-homeomorphism `E ≃ₜ E`. -/
def cutoffTranslationHomeomorph (c : E) {r : ℝ} (hr : 0 < r) {v : E} (hv : ‖v‖ < r / 2) :
    E ≃ₜ E :=
  (approximatesLinearOn_cutoffTranslation c hr v).toHomeomorph (cutoffTranslation c r v)
    (cutoffTranslation_lt_inv_norm hr hv)

@[simp, grind =]
lemma cutoffTranslationHomeomorph_apply (c : E) {r : ℝ} (hr : 0 < r) {v : E} (hv : ‖v‖ < r / 2)
    (x : E) :
    cutoffTranslationHomeomorph c hr hv x = cutoffTranslation c r v x := by
  rfl

@[simp, grind =]
lemma cutoffTranslationHomeomorph_zero (c : E) {r : ℝ} (hr : 0 < r) :
    cutoffTranslationHomeomorph c hr (show ‖(0 : E)‖ < r / 2 by simp [half_pos hr]) =
      Homeomorph.refl E := by
  ext x
  simp

/-- `cutoffTranslationHomeomorph c hr hv` translates the center `c` to `c + v`. -/
@[grind =]
lemma cutoffTranslationHomeomorph_self (c : E) {r : ℝ} (hr : 0 < r) {v : E} (hv : ‖v‖ < r / 2) :
    cutoffTranslationHomeomorph c hr hv c = c + v :=
  cutoffTranslation_self c hr v

/-- `cutoffTranslationHomeomorph` fixes every point `x` with `r ≤ ‖x - c‖`. -/
lemma cutoffTranslationHomeomorph_of_le_norm_sub (c : E) {r : ℝ} (hr : 0 < r) {v : E}
    (hv : ‖v‖ < r / 2) {x : E} (hx : r ≤ ‖x - c‖) :
    cutoffTranslationHomeomorph c hr hv x = x :=
  cutoffTranslation_of_le_norm_sub hr v hx

/-- The inverse of `cutoffTranslationHomeomorph` also fixes every point `x` with `r ≤ ‖x - c‖`. -/
lemma cutoffTranslationHomeomorph_symm_of_le_norm_sub (c : E) {r : ℝ} (hr : 0 < r) {v : E}
    (hv : ‖v‖ < r / 2) {x : E} (hx : r ≤ ‖x - c‖) :
    (cutoffTranslationHomeomorph c hr hv).symm x = x := by
  rw [Homeomorph.symm_apply_eq, cutoffTranslationHomeomorph_of_le_norm_sub c hr hv hx]

/-- `cutoffTranslationHomeomorph c hr hv` maps `Metric.ball c r` into itself. -/
theorem mapsTo_cutoffTranslationHomeomorph_ball (c : E) {r : ℝ} (hr : 0 < r) {v : E}
    (hv : ‖v‖ < r / 2) :
    MapsTo (cutoffTranslationHomeomorph c hr hv) (ball c r) (ball c r) := by
  intro x hx
  by_contra hnot
  have hge : r ≤ ‖cutoffTranslationHomeomorph c hr hv x - c‖ := by
    simpa [mem_ball, dist_eq_norm] using hnot
  have hfix := cutoffTranslationHomeomorph_symm_of_le_norm_sub c hr hv hge
  rw [Homeomorph.symm_apply_apply] at hfix
  exact hnot (hfix ▸ hx)

/-- `cutoffTranslationHomeomorph c hr hv` maps `Metric.closedBall c r` into itself. -/
theorem mapsTo_cutoffTranslationHomeomorph_closedBall (c : E) {r : ℝ} (hr : 0 < r) {v : E}
    (hv : ‖v‖ < r / 2) :
    MapsTo (cutoffTranslationHomeomorph c hr hv) (closedBall c r) (closedBall c r) := by
  intro x hx
  rcases lt_or_eq_of_le (mem_closedBall.mp hx) with hlt | heq
  · exact ball_subset_closedBall (mapsTo_cutoffTranslationHomeomorph_ball c hr hv hlt)
  · rw [cutoffTranslationHomeomorph_of_le_norm_sub c hr hv (by simpa [dist_eq_norm] using heq.ge)]
    exact hx

/-- Quantitative Lipschitz estimate for the inverse of `cutoffTranslationHomeomorph` jointly in the
parameter `v ∈ Metric.ball 0 (r / 4)` and target point `y ∈ E`. -/
theorem norm_cutoffTranslationHomeomorph_symm_sub_le (c : E) {r : ℝ} (hr : 0 < r)
    {v v₀ : E} (hv : ‖v‖ < r / 4) (hv₀ : ‖v₀‖ < r / 4) (y y₀ : E) :
    ‖(cutoffTranslationHomeomorph c hr (by linarith : ‖v‖ < r / 2)).symm y -
        (cutoffTranslationHomeomorph c hr (by linarith : ‖v₀‖ < r / 2)).symm y₀‖ ≤
      2 * ‖y - y₀‖ + 2 * ‖v₀ - v‖ := by
  set hv' : ‖v‖ < r / 2 := by linarith
  set hv₀' : ‖v₀‖ < r / 2 := by linarith
  set x := (cutoffTranslationHomeomorph c hr hv').symm y
  set x₀ := (cutoffTranslationHomeomorph c hr hv₀').symm y₀
  have hx_eq : cutoffTranslation c r v x = y :=
    (cutoffTranslationHomeomorph c hr hv').apply_symm_apply y
  have hx₀_eq : cutoffTranslation c r v₀ x₀ = y₀ :=
    (cutoffTranslationHomeomorph c hr hv₀').apply_symm_apply y₀
  have hK : 2 * ‖v‖ / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr]
    linarith
  have hlow : (1 / 2 : ℝ) * ‖x - x₀‖ ≤ ‖cutoffTranslation c r v x - cutoffTranslation c r v x₀‖ :=
    calc
      (1 / 2 : ℝ) * ‖x - x₀‖ ≤ (1 - 2 * ‖v‖ / r) * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ ‖cutoffTranslation c r v x - cutoffTranslation c r v x₀‖ :=
        le_norm_cutoffTranslation_sub c hr v x x₀
  have hupp : ‖cutoffTranslation c r v x - cutoffTranslation c r v x₀‖ ≤ ‖y - y₀‖ + ‖v₀ - v‖ := by
    calc
      ‖cutoffTranslation c r v x - cutoffTranslation c r v x₀‖
        = ‖(y - y₀) + (cutoffTranslation c r v₀ x₀ - cutoffTranslation c r v x₀)‖ := by
          rw [hx_eq, ← hx₀_eq]
          congr 1
          abel
      _ ≤ ‖y - y₀‖ + ‖cutoffTranslation c r v₀ x₀ - cutoffTranslation c r v x₀‖ :=
        norm_add_le _ _
      _ ≤ ‖y - y₀‖ + ‖v₀ - v‖ := by
        gcongr
        exact norm_cutoffTranslation_sub_cutoffTranslation_le c r v₀ v x₀
  linarith

/-- Forward evaluation `(v, x) ↦ cutoffTranslationHomeomorph c hr ... x` is jointly continuous on
`Metric.ball 0 (r / 4) × E`. -/
theorem continuous_cutoffTranslationHomeomorph_eval (c : E) {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : ↥(ball (0 : E) (r / 4)) × E ↦
      cutoffTranslationHomeomorph c hr (norm_lt_half_of_mem_quarter_ball hr p.1.2) p.2) :=
  (continuous_cutoffTranslation c r).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- Inverse evaluation `(v, y) ↦ (cutoffTranslationHomeomorph c hr ...).symm y` is jointly
continuous on `Metric.ball 0 (r / 4) × E`. -/
theorem continuous_cutoffTranslationHomeomorph_symm_eval (c : E) {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : ↥(ball (0 : E) (r / 4)) × E ↦
      (cutoffTranslationHomeomorph c hr (norm_lt_half_of_mem_quarter_ball hr p.1.2)).symm p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨⟨v₀, hv₀⟩, y₀⟩ ε hε
  have hv₀' : ‖v₀‖ < r / 4 := by simpa [mem_ball_zero_iff] using hv₀
  refine ⟨ε / 5, by positivity, ?_⟩
  rintro ⟨⟨v, hv⟩, y⟩ hdist
  have hv' : ‖v‖ < r / 4 := by simpa [mem_ball_zero_iff] using hv
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hdv : ‖v₀ - v‖ < ε / 5 := by
    simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hdist.1
  have hdy : ‖y - y₀‖ < ε / 5 := by simpa [dist_eq_norm] using hdist.2
  have hest := norm_cutoffTranslationHomeomorph_symm_sub_le c hr hv' hv₀' y y₀
  set a := (cutoffTranslationHomeomorph c hr (norm_lt_half_of_mem_quarter_ball hr hv)).symm y
  set a₀ := (cutoffTranslationHomeomorph c hr (norm_lt_half_of_mem_quarter_ball hr hv₀)).symm y₀
  change dist a a₀ < ε
  rw [dist_eq_norm]
  have hsum : 2 * ‖y - y₀‖ + 2 * ‖v₀ - v‖ < ε := by linarith
  exact hest.trans_lt hsum

/-- Local ambient point-motion family on a complete real normed space `E` around `c` of support
radius `r > 0`, indexed by `z ∈ Metric.ball c (r / 4)` and sending `c ↦ z` while fixing
`E \ Metric.ball c r`. -/
def normedPointMotionHomeomorph (c : E) {r : ℝ} (hr : 0 < r) (z : ↥(ball c (r / 4))) : E ≃ₜ E :=
  cutoffTranslationHomeomorph c hr (norm_sub_lt_half_of_mem_quarter_ball hr z.2)

lemma normedPointMotionHomeomorph_def (c : E) {r : ℝ} (hr : 0 < r) (z : ↥(ball c (r / 4))) :
    normedPointMotionHomeomorph c hr z =
      cutoffTranslationHomeomorph c hr (norm_sub_lt_half_of_mem_quarter_ball hr z.2) := by
  rfl

@[simp, grind =]
lemma normedPointMotionHomeomorph_apply (c : E) {r : ℝ} (hr : 0 < r) (z : ↥(ball c (r / 4)))
    (x : E) :
    normedPointMotionHomeomorph c hr z x = cutoffTranslation c r (z.1 - c) x := by
  rfl

@[simp, grind =]
theorem normedPointMotionHomeomorph_refl (c : E) {r : ℝ} (hr : 0 < r) :
    normedPointMotionHomeomorph c hr ⟨c, mem_ball_self (by positivity)⟩ = Homeomorph.refl E := by
  ext x
  simp

/-- `normedPointMotionHomeomorph c hr z` carries the center `c` to `z.1`. -/
@[grind =]
theorem normedPointMotionHomeomorph_self (c : E) {r : ℝ} (hr : 0 < r) (z : ↥(ball c (r / 4))) :
    normedPointMotionHomeomorph c hr z c = z.1 := by
  simp [hr]

/-- `normedPointMotionHomeomorph c hr z` fixes every point outside `Metric.ball c r`. -/
theorem normedPointMotionHomeomorph_of_notMem_ball (c : E) {r : ℝ} (hr : 0 < r)
    (z : ↥(ball c (r / 4))) {x : E} (hx : x ∉ ball c r) :
    normedPointMotionHomeomorph c hr z x = x :=
  cutoffTranslation_of_le_norm_sub hr (z.1 - c) (by simpa [mem_ball, dist_eq_norm] using hx)

/-- `(normedPointMotionHomeomorph c hr z).symm` fixes every point outside `Metric.ball c r`. -/
theorem normedPointMotionHomeomorph_symm_of_notMem_ball (c : E) {r : ℝ} (hr : 0 < r)
    (z : ↥(ball c (r / 4))) {x : E} (hx : x ∉ ball c r) :
    (normedPointMotionHomeomorph c hr z).symm x = x :=
  cutoffTranslationHomeomorph_symm_of_le_norm_sub c hr _
    (by simpa [mem_ball, dist_eq_norm] using hx)

/-- `normedPointMotionHomeomorph c hr z` maps `Metric.ball c r` into itself. -/
theorem mapsTo_normedPointMotionHomeomorph_ball (c : E) {r : ℝ} (hr : 0 < r)
    (z : ↥(ball c (r / 4))) :
    MapsTo (normedPointMotionHomeomorph c hr z) (ball c r) (ball c r) :=
  mapsTo_cutoffTranslationHomeomorph_ball c hr _

/-- `normedPointMotionHomeomorph c hr z` maps `Metric.closedBall c r` into itself. -/
theorem mapsTo_normedPointMotionHomeomorph_closedBall (c : E) {r : ℝ} (hr : 0 < r)
    (z : ↥(ball c (r / 4))) :
    MapsTo (normedPointMotionHomeomorph c hr z) (closedBall c r) (closedBall c r) :=
  mapsTo_cutoffTranslationHomeomorph_closedBall c hr _

/-- Joint continuity of forward evaluation `(z, x) ↦ normedPointMotionHomeomorph c hr z x` on
`Metric.ball c (r / 4) × E`. -/
theorem continuous_normedPointMotionHomeomorph_eval (c : E) {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : ↥(ball c (r / 4)) × E ↦ normedPointMotionHomeomorph c hr p.1 p.2) :=
  (continuous_cutoffTranslation c r).comp
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).prodMk continuous_snd)

/-- Joint continuity of inverse evaluation `(z, y) ↦ (normedPointMotionHomeomorph c hr z).symm y`
on `Metric.ball c (r / 4) × E`. -/
theorem continuous_normedPointMotionHomeomorph_symm_eval (c : E) {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : ↥(ball c (r / 4)) × E ↦
      (normedPointMotionHomeomorph c hr p.1).symm p.2) := by
  let shift : ↥(ball c (r / 4)) → ↥(ball (0 : E) (r / 4)) :=
    fun z ↦ ⟨z.1 - c, mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp z.2)⟩
  have hshift : Continuous shift :=
    (continuous_subtype_val.sub continuous_const).subtype_mk fun z ↦
      mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp z.2)
  have hcont := (continuous_cutoffTranslationHomeomorph_symm_eval c hr).comp
    ((hshift.comp continuous_fst).prodMk continuous_snd)
  exact hcont.congr fun p ↦ by
    simp only [Function.comp_apply, normedPointMotionHomeomorph_def]

end BanachHomeomorph

section ManifoldPointMotion

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]

include E in
/-- Local ambient point motion on a Hausdorff boundaryless topological manifold `M` modeled on a
finite-dimensional real normed space `E`: for every `x₀ : M` and open neighborhood `V ∋ x₀`, there
exist an open neighborhood `U ⊆ V` of `x₀`, a compact set `K ⊆ V`, and a family of
self-homeomorphisms `Φ : ↥U → (M ≃ₜ M)` with jointly continuous forward and inverse evaluation on
`↥U × M`, satisfying `Φ ⟨x₀, hx₀U⟩ = Homeomorph.refl M`, `Φ z x₀ = z.1`, and fixing `M \ K`. -/
theorem exists_local_pointMotion_homeomorph (x₀ : M) {V : Set M} (hV : IsOpen V) (hx₀V : x₀ ∈ V) :
    ∃ (U : Set M), IsOpen U ∧ ∃ (hx₀U : x₀ ∈ U), U ⊆ V ∧
      ∃ (K : Set M), IsCompact K ∧ K ⊆ V ∧
      ∃ Φ : ↥U → (M ≃ₜ M),
        Continuous (fun q : ↥U × M ↦ Φ q.1 q.2) ∧
        Continuous (fun q : ↥U × M ↦ (Φ q.1).symm q.2) ∧
        Φ ⟨x₀, hx₀U⟩ = Homeomorph.refl M ∧
        (∀ z : ↥U, Φ z x₀ = z.1) ∧
        (∀ (z : ↥U) (y : M), y ∉ K → Φ z y = y ∧ (Φ z).symm y = y) := by
  let e := chartAt E x₀
  let c : E := e x₀
  have hx₀_src : x₀ ∈ e.source := mem_chart_source E x₀
  have hc_mem : c ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨e.map_source hx₀_src, by simpa [c, e.left_inv hx₀_src] using hx₀V⟩
  obtain ⟨r, hr, hcb⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((e.isOpen_inter_preimage_symm hV).mem_nhds hc_mem)
  have hcb_tgt : closedBall c r ⊆ e.target := fun w hw ↦ (hcb hw).1
  have hcb_V : closedBall c r ⊆ e.symm ⁻¹' V := fun w hw ↦ (hcb hw).2
  have hb_cb : ball c (r / 4) ⊆ closedBall c r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hb_tgt : ball c (r / 4) ⊆ e.target := hb_cb.trans hcb_tgt
  let U : Set M := e.symm '' ball c (r / 4)
  let K : Set M := e.symm '' closedBall c r
  have hU : IsOpen U := e.isOpen_image_symm_of_subset_target isOpen_ball hb_tgt
  have hc_ball : c ∈ ball c (r / 4) := mem_ball_self (by positivity)
  have hx₀U : x₀ ∈ U := ⟨c, hc_ball, e.left_inv hx₀_src⟩
  have hKV : K ⊆ V := by
    rintro _ ⟨w, hw, rfl⟩
    exact hcb_V hw
  have hUV : U ⊆ V := (image_mono hb_cb).trans hKV
  have hK : IsCompact K :=
    (isCompact_closedBall c r).image_of_continuousOn (e.continuousOn_symm.mono hcb_tgt)
  have hK_closed : IsClosed K := hK.isClosed
  -- Open embedding `j : ↥e.target → M` via `e.symm`.
  let j : ↥e.target → M := fun y ↦ e.symm y.1
  have hj : IsOpenEmbedding j := by
    have heq : j = (Subtype.val : e.source → M) ∘ e.toHomeomorphSourceTarget.symm := by
      ext y; rfl
    rw [heq]
    exact e.open_source.isOpenEmbedding_subtypeVal.comp
      e.toHomeomorphSourceTarget.symm.isOpenEmbedding
  have hrange_j : range j = e.source := by
    ext y
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩
      exact e.map_target hw
    · intro hy
      exact ⟨⟨e y, e.map_source hy⟩, e.left_inv hy⟩
  have hjK : (range j)ᶜ ⊆ Kᶜ := compl_subset_compl.mpr <| by
    rw [hrange_j]
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (hcb_tgt hw)
  -- Coordinate map `coord : ↥U → ↥(ball c (r / 4))`.
  have hU_src : U ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (hb_tgt hw)
  have hz_mem : ∀ z : ↥U, e z.1 ∈ ball c (r / 4) := by
    rintro ⟨_, w, hw, rfl⟩
    rwa [e.right_inv (hb_tgt hw)]
  let coord : ↥U → ↥(ball c (r / 4)) := fun z ↦ ⟨e z.1, hz_mem z⟩
  have hcoord_cont : Continuous coord :=
    (e.continuousOn.comp_continuous continuous_subtype_val fun z ↦ hU_src z.2).subtype_mk hz_mem
  -- Both `normedPointMotionHomeomorph` and its inverse preserve `e.target`.
  have hfwd_tgt : ∀ (z : ↥U) (y : ↥e.target),
      normedPointMotionHomeomorph c hr (coord z) y.1 ∈ e.target := by
    intro z y
    by_cases hyb : y.1 ∈ ball c r
    · exact hcb_tgt (ball_subset_closedBall
        (mapsTo_normedPointMotionHomeomorph_ball c hr (coord z) hyb))
    · rw [normedPointMotionHomeomorph_of_notMem_ball c hr (coord z) hyb]
      exact y.2
  have hinv_tgt : ∀ (z : ↥U) (y : ↥e.target),
      (normedPointMotionHomeomorph c hr (coord z)).symm y.1 ∈ e.target := by
    intro z y
    by_cases hyb : y.1 ∈ ball c r
    · have hmem : (normedPointMotionHomeomorph c hr (coord z)).symm y.1 ∈ ball c r := by
        by_contra hnot
        have hfix := normedPointMotionHomeomorph_of_notMem_ball c hr (coord z) hnot
        rw [Homeomorph.apply_symm_apply] at hfix
        exact hnot (hfix ▸ hyb)
      exact hcb_tgt (ball_subset_closedBall hmem)
    · rw [normedPointMotionHomeomorph_symm_of_notMem_ball c hr (coord z) hyb]
      exact y.2
  let Gfwd : C(↥U × ↥e.target, ↥e.target) :=
    ⟨fun q ↦ ⟨normedPointMotionHomeomorph c hr (coord q.1) q.2.1, hfwd_tgt q.1 q.2⟩,
      ((continuous_normedPointMotionHomeomorph_eval c hr).comp
        ((hcoord_cont.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let Ginv : C(↥U × ↥e.target, ↥e.target) :=
    ⟨fun q ↦ ⟨(normedPointMotionHomeomorph c hr (coord q.1)).symm q.2.1, hinv_tgt q.1 q.2⟩,
      ((continuous_normedPointMotionHomeomorph_symm_eval c hr).comp
        ((hcoord_cont.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hGfwd_fix : ∀ (z : ↥U) (y : ↥e.target), j y ∈ Kᶜ → Gfwd (z, y) = y := by
    intro z y hyK
    have hyb : y.1 ∉ ball c r := fun hb ↦ hyK ⟨y.1, ball_subset_closedBall hb, rfl⟩
    exact Subtype.ext (normedPointMotionHomeomorph_of_notMem_ball c hr (coord z) hyb)
  have hGinv_fix : ∀ (z : ↥U) (y : ↥e.target), j y ∈ Kᶜ → Ginv (z, y) = y := by
    intro z y hyK
    have hyb : y.1 ∉ ball c r := fun hb ↦ hyK ⟨y.1, ball_subset_closedBall hb, rfl⟩
    exact Subtype.ext (normedPointMotionHomeomorph_symm_of_notMem_ball c hr (coord z) hyb)
  obtain ⟨Ffwd, hFfwd_j, hFfwd_compl⟩ :=
    hj.exists_continuousMap_extend_id hK_closed.isOpen_compl hjK Gfwd hGfwd_fix
  obtain ⟨Finv, hFinv_j, hFinv_compl⟩ :=
    hj.exists_continuousMap_extend_id hK_closed.isOpen_compl hjK Ginv hGinv_fix
  have hleft : ∀ (z : ↥U) (y : M), Finv (z, Ffwd (z, y)) = y := by
    intro z y
    by_cases hy : y ∈ range j
    · obtain ⟨w, rfl⟩ := hy
      rw [hFfwd_j, hFinv_j]
      change j ⟨(normedPointMotionHomeomorph c hr (coord z)).symm
        (normedPointMotionHomeomorph c hr (coord z) w.1), _⟩ = j w
      congr 1
      exact Subtype.ext ((normedPointMotionHomeomorph c hr (coord z)).symm_apply_apply w.1)
    · have hyK : y ∈ Kᶜ := hjK hy
      rw [hFfwd_compl z y hyK, hFinv_compl z y hyK]
  have hright : ∀ (z : ↥U) (y : M), Ffwd (z, Finv (z, y)) = y := by
    intro z y
    by_cases hy : y ∈ range j
    · obtain ⟨w, rfl⟩ := hy
      rw [hFinv_j, hFfwd_j]
      change j ⟨normedPointMotionHomeomorph c hr (coord z)
        ((normedPointMotionHomeomorph c hr (coord z)).symm w.1), _⟩ = j w
      congr 1
      exact Subtype.ext ((normedPointMotionHomeomorph c hr (coord z)).apply_symm_apply w.1)
    · have hyK : y ∈ Kᶜ := hjK hy
      rw [hFinv_compl z y hyK, hFfwd_compl z y hyK]
  let Φ : ↥U → (M ≃ₜ M) := fun z ↦
    { toFun := fun y ↦ Ffwd (z, y)
      invFun := fun y ↦ Finv (z, y)
      left_inv := hleft z
      right_inv := hright z
      continuous_toFun := Ffwd.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := Finv.continuous.comp (continuous_const.prodMk continuous_id) }
  refine ⟨U, hU, hx₀U, hUV, K, hK, hKV, Φ, Ffwd.continuous, Finv.continuous, ?_, ?_, ?_⟩
  · ext y
    have hcoord0 : coord ⟨x₀, hx₀U⟩ = ⟨c, hc_ball⟩ := rfl
    by_cases hy : y ∈ range j
    · obtain ⟨w, rfl⟩ := hy
      change Ffwd (⟨x₀, hx₀U⟩, j w) = j w
      rw [hFfwd_j]
      change e.symm (normedPointMotionHomeomorph c hr (coord ⟨x₀, hx₀U⟩) w.1) = e.symm w.1
      rw [hcoord0, normedPointMotionHomeomorph_refl]
      rfl
    · exact hFfwd_compl ⟨x₀, hx₀U⟩ y (hjK hy)
  · intro z
    have hx₀_eq : x₀ = j ⟨c, e.map_source hx₀_src⟩ := (e.left_inv hx₀_src).symm
    change Ffwd (z, x₀) = z.1
    rw [hx₀_eq, hFfwd_j]
    change e.symm (normedPointMotionHomeomorph c hr (coord z) c) = z.1
    rw [normedPointMotionHomeomorph_self]
    exact e.left_inv (hU_src z.2)
  · intro z y hyK
    exact ⟨hFfwd_compl z y hyK, hFinv_compl z y hyK⟩

end ManifoldPointMotion

namespace OrderedConfigurationSpace

section MultiPointMotion

variable {M : Type*} [TopologicalSpace M] {I : Type*}

private def composeMotionList :
    List I → ∀ (U : I → Set M), (∀ i, ↥(U i) → (M ≃ₜ M)) → (∀ i, ↥(U i)) → (M ≃ₜ M)
  | [], _, _, _ => Homeomorph.refl M
  | i :: l, U, Φ, f => (composeMotionList l U Φ f).trans (Φ i (f i))

private lemma composeMotionList_eval_continuous
    (l : List I) (U : I → Set M) (Φ : ∀ i, ↥(U i) → (M ≃ₜ M))
    (hcont : ∀ i, Continuous (fun q : ↥(U i) × M ↦ Φ i q.1 q.2)) :
    Continuous (fun q : (∀ i, ↥(U i)) × M ↦ composeMotionList l U Φ q.1 q.2) := by
  induction l with
  | nil => exact continuous_snd
  | cons i l ih =>
    change Continuous (fun q : (∀ i, ↥(U i)) × M ↦
      Φ i (q.1 i) (composeMotionList l U Φ q.1 q.2))
    exact (hcont i).comp (((continuous_apply i).comp continuous_fst).prodMk ih)

private lemma composeMotionList_symm_eval_continuous
    (l : List I) (U : I → Set M) (Φ : ∀ i, ↥(U i) → (M ≃ₜ M))
    (hsymm : ∀ i, Continuous (fun q : ↥(U i) × M ↦ (Φ i q.1).symm q.2)) :
    Continuous (fun q : (∀ i, ↥(U i)) × M ↦ (composeMotionList l U Φ q.1).symm q.2) := by
  induction l with
  | nil => exact continuous_snd
  | cons i l ih =>
    change Continuous (fun q : (∀ i, ↥(U i)) × M ↦
      (composeMotionList l U Φ q.1).symm ((Φ i (q.1 i)).symm q.2))
    exact ih.comp (continuous_fst.prodMk
      ((hsymm i).comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)))

private lemma composeMotionList_base
    (l : List I) (U : I → Set M) (Φ : ∀ i, ↥(U i) → (M ≃ₜ M))
    (f₀ : ∀ i, ↥(U i)) (hid : ∀ i, Φ i (f₀ i) = Homeomorph.refl M) :
    composeMotionList l U Φ f₀ = Homeomorph.refl M := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (composeMotionList l U Φ f₀).trans (Φ i (f₀ i)) = Homeomorph.refl M
    rw [ih, hid i]
    rfl

private lemma composeMotionList_fix_outside
    (l : List I) (U : I → Set M) (K : I → Set M) (Φ : ∀ i, ↥(U i) → (M ≃ₜ M))
    (hfix : ∀ i (z : ↥(U i)) (y : M), y ∉ K i → Φ i z y = y)
    (f : ∀ i, ↥(U i)) {y : M} (hy : ∀ j ∈ l, y ∉ K j) :
    composeMotionList l U Φ f y = y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change Φ i (f i) (composeMotionList l U Φ f y) = y
    rw [ih (fun j hj ↦ hy j (List.mem_cons_of_mem i hj))]
    exact hfix i (f i) y (hy i List.mem_cons_self)

private lemma composeMotionList_apply_point
    (l : List I) (hl : l.Nodup) (U : I → Set M) (K : I → Set M)
    (Φ : ∀ i, ↥(U i) → (M ≃ₜ M))
    (hdisj : Pairwise (Disjoint on K))
    (hUK : ∀ i, U i ⊆ K i)
    (hfix : ∀ i (z : ↥(U i)) (y : M), y ∉ K i → Φ i z y = y)
    (f₀ f : ∀ i, ↥(U i))
    (hmove : ∀ i (z : ↥(U i)), Φ i z (f₀ i).1 = z.1)
    {i : I} (hi : i ∈ l) :
    composeMotionList l U Φ f (f₀ i).1 = (f i).1 := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨hj_notin, hl_nodup⟩ := List.nodup_cons.mp hl
    change Φ j (f j) (composeMotionList l U Φ f (f₀ i).1) = (f i).1
    rcases List.mem_cons.mp hi with rfl | hi_l
    · have hout : ∀ k ∈ l, (f₀ i).1 ∉ K k := by
        intro k hk hmem
        have hik : i ≠ k := fun h ↦ hj_notin (h ▸ hk)
        exact Set.disjoint_left.mp (hdisj hik) (hUK i (f₀ i).2) hmem
      rw [composeMotionList_fix_outside l U K Φ hfix f hout, hmove i (f i)]
    · have hij : i ≠ j := fun h ↦ hj_notin (h ▸ hi_l)
      rw [ih hl_nodup hi_l]
      have hout : (f i).1 ∉ K j :=
        fun hmem ↦ Set.disjoint_left.mp (hdisj hij) (hUK i (f i).2) hmem
      exact hfix j (f j) (f i).1 hout

end MultiPointMotion

section ManifoldConfigMotion

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] {I : Type*} [Finite I]

include E in
/-- Simultaneous multi-point ambient motion on a Hausdorff boundaryless topological manifold `M`
modeled on a finite-dimensional real normed space `E`: for any finite index set `I` and reference
configuration `p₀ : OrderedConfigurationSpace M I`, there exist pairwise disjoint open
neighborhoods `U i ∋ p₀ i`, the open product neighborhood `W = {p | ∀ i, p i ∈ U i}` of `p₀`, a
compact support `K : Set M`, and a family `Ψ : ↥W → (M ≃ₜ M)` with jointly continuous forward and
inverse evaluation satisfying `Ψ ⟨p₀, hp₀W⟩ = Homeomorph.refl M`, `Ψ p (p₀ i) = p.1 i` for all
`i : I`, and fixing `M \ K`. -/
theorem exists_local_configMotion_homeomorph (p₀ : OrderedConfigurationSpace M I) :
    ∃ (U : I → Set M), (∀ i, IsOpen (U i)) ∧ (∀ i, p₀ i ∈ U i) ∧ Pairwise (Disjoint on U) ∧
      ∃ (W : Set (OrderedConfigurationSpace M I)) (hp₀W : p₀ ∈ W),
        W = {p | ∀ i, p i ∈ U i} ∧ IsOpen W ∧
        ∃ (K : Set M), IsCompact K ∧
        ∃ Ψ : ↥W → (M ≃ₜ M),
          Continuous (fun q : ↥W × M ↦ Ψ q.1 q.2) ∧
          Continuous (fun q : ↥W × M ↦ (Ψ q.1).symm q.2) ∧
          Ψ ⟨p₀, hp₀W⟩ = Homeomorph.refl M ∧
          (∀ (p : ↥W) (i : I), Ψ p (p₀ i) = p.1 i) ∧
          (∀ (p : ↥W) (y : M), y ∉ K → Ψ p y = y) := by
  classical
  have _ : Fintype I := Fintype.ofFinite I
  obtain ⟨V, hVopen, -, hp₀V, hVdisj⟩ :=
    TauCeti.exists_pairwise_disjoint_isOpen_subset_chartAt_source (H := E) p₀.injective
  have hsingle (i : I) := exists_local_pointMotion_homeomorph (E := E) (p₀ i) (hVopen i) (hp₀V i)
  choose U hUopen hp₀U hUV Kᵢ hKᵢ hKᵢV Φ hΦcont hΦsymm hΦid hΦmove hΦfix using hsingle
  have hUdisj : Pairwise (Disjoint on U) :=
    fun i j hij ↦ (hVdisj hij).mono (hUV i) (hUV j)
  let W : Set (OrderedConfigurationSpace M I) := {p | ∀ i, p i ∈ U i}
  have hp₀W : p₀ ∈ W := hp₀U
  have hWopen : IsOpen W := by
    have heq : W = ⋂ i, (fun p : OrderedConfigurationSpace M I ↦ p i) ⁻¹' U i := by
      ext p; simp [W]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      (hUopen i).preimage (OrderedConfigurationSpace.continuous_eval i)
  let K : Set M := ⋃ i, Kᵢ i
  have hK : IsCompact K := isCompact_iUnion hKᵢ
  -- Enumerate `I` without duplicates via `(Finset.univ : Finset I).toList`.
  let l : List I := (Finset.univ : Finset I).toList
  have hl_nodup : l.Nodup := Finset.nodup_toList _
  have hl_mem : ∀ i : I, i ∈ l := fun i ↦ Finset.mem_toList.mpr (Finset.mem_univ i)
  have hpW_mem : ∀ (p : ↥W) (i : I), p.1 i ∈ U i := fun p i ↦ p.2 i
  let toTuple : ↥W → ∀ i, ↥(U i) := fun p i ↦ ⟨p.1 i, hpW_mem p i⟩
  have htoTuple_cont : Continuous toTuple :=
    continuous_pi fun i ↦
      ((OrderedConfigurationSpace.continuous_eval i).comp
        continuous_subtype_val).subtype_mk fun p ↦ hpW_mem p i
  let Ψ : ↥W → (M ≃ₜ M) := fun p ↦ composeMotionList l U Φ (toTuple p)
  refine ⟨U, hUopen, hp₀U, hUdisj, W, hp₀W, rfl, hWopen, K, hK, Ψ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (composeMotionList_eval_continuous l U Φ hΦcont).comp
      ((htoTuple_cont.comp continuous_fst).prodMk continuous_snd)
  · exact (composeMotionList_symm_eval_continuous l U Φ hΦsymm).comp
      ((htoTuple_cont.comp continuous_fst).prodMk continuous_snd)
  · exact composeMotionList_base l U Φ (toTuple ⟨p₀, hp₀W⟩) hΦid
  · intro p i
    have hfixV : ∀ j (z : ↥(U j)) (y : M), y ∉ V j → Φ j z y = y :=
      fun j z y hyV ↦ (hΦfix j z y (fun hyK ↦ hyV (hKᵢV j hyK))).1
    exact composeMotionList_apply_point l hl_nodup U V Φ hVdisj hUV hfixV
      (toTuple ⟨p₀, hp₀W⟩) (toTuple p) hΦmove (hl_mem i)
  · intro p y hyK
    refine composeMotionList_fix_outside l U Kᵢ Φ (fun j z w hw ↦ (hΦfix j z w hw).1)
      (toTuple p) fun j _ hj ↦ hyK (mem_iUnion.mpr ⟨j, hj⟩)

end ManifoldConfigMotion

end OrderedConfigurationSpace

section EuclideanWitnesses

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` evaluating `cutoffTranslation` at the origin
with cutoff radius `4` and displacement `e₀`: inner-ball points translate by `e₀`, the annular
midpoint `3 • e₀` interpolates by `(1 / 2) • e₀`, and exterior points `5 • e₀` remain fixed. -/
private theorem cutoffTranslation_euclideanPlane_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    cutoffTranslation 0 4 e₀ e₀ = (2 : ℝ) • e₀ ∧
      cutoffTranslation 0 4 e₀ ((3 : ℝ) • e₀) = (7 / 2 : ℝ) • e₀ ∧
      cutoffTranslation 0 4 e₀ ((5 : ℝ) • e₀) = (5 : ℝ) • e₀ := by
  intro e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨?_, ?_, ?_⟩
  · rw [cutoffTranslation_of_norm_sub_le_half (by norm_num) e₀
      (by rw [sub_zero, he₀]; norm_num), two_smul]
  · have hnorm : ‖(3 : ℝ) • e₀ - 0‖ = 3 := by
      rw [sub_zero, norm_smul, he₀, Real.norm_eq_abs]
      norm_num
    have hprof : radialCutoffProfile 4 3 = 1 / 2 := by
      rw [radialCutoffProfile_def]
      norm_num
    rw [cutoffTranslation_def, hnorm, hprof, ← add_smul]
    norm_num
  · refine cutoffTranslation_of_le_norm_sub (by norm_num) e₀ ?_
    rw [sub_zero, norm_smul, he₀, Real.norm_eq_abs]
    norm_num

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` evaluating `normedPointMotionHomeomorph` around
`0` with radius `4` and target `z = (1 / 2) • e₀ ∈ Metric.ball 0 1`: the origin moves to `z`, the
annular point `3 • e₀` moves nontrivially to `(13 / 4) • e₀`, and the exterior point `5 • e₀` is
fixed by both the homeomorphism and its inverse. -/
private theorem normedPointMotionHomeomorph_euclideanPlane_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let hr : (0 : ℝ) < 4 := by norm_num
    let z : ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) (4 / 4)) :=
      ⟨(1 / 2 : ℝ) • e₀, by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
        simp [e₀]
        norm_num⟩
    normedPointMotionHomeomorph 0 hr z 0 = (1 / 2 : ℝ) • e₀ ∧
      normedPointMotionHomeomorph 0 hr z ((3 : ℝ) • e₀) = (13 / 4 : ℝ) • e₀ ∧
      normedPointMotionHomeomorph 0 hr z ((5 : ℝ) • e₀) = (5 : ℝ) • e₀ ∧
      (normedPointMotionHomeomorph 0 hr z).symm ((5 : ℝ) • e₀) = (5 : ℝ) • e₀ := by
  intro e₀ hr z
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have h5 : (5 : ℝ) • e₀ ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) 4 := by
    rw [mem_ball_zero_iff, norm_smul, he₀, Real.norm_eq_abs]
    norm_num
  refine ⟨normedPointMotionHomeomorph_self 0 hr z, ?_,
    normedPointMotionHomeomorph_of_notMem_ball 0 hr z h5,
    normedPointMotionHomeomorph_symm_of_notMem_ball 0 hr z h5⟩
  change cutoffTranslation 0 4 ((1 / 2 : ℝ) • e₀ - 0) ((3 : ℝ) • e₀) = (13 / 4 : ℝ) • e₀
  have hnorm : ‖(3 : ℝ) • e₀‖ = 3 := by
    rw [norm_smul, he₀, Real.norm_eq_abs]
    norm_num
  have hprof : radialCutoffProfile 4 3 = 1 / 2 := by
    rw [radialCutoffProfile_def]
    norm_num
  rw [cutoffTranslation_def, sub_zero, sub_zero, hnorm, hprof, smul_smul, ← add_smul]
  norm_num

end EuclideanWitnesses

end PaperLib.Topology
