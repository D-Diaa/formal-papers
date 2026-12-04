module

public import PaperLib.Geometry.Complex.CaratheodoryMetric
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Complex.Conformal.NormalFamilies

/-!
# The Earle–Hamilton Fixed-Point Theorem on Complex Banach Balls

Builds on `Complex.caratheodoryReiffenOn` (`PaperLib.Geometry.Complex.CaratheodoryMetric`) to
prove norm comparison and 1D-slice Cauchy derivative estimates on `Metric.ball (0 : E) 1`, local
Lipschitz regularity and joint continuity of `caratheodoryReiffenOn (Metric.ball (0 : E) 1)`, the
Earle–Hamilton shrinkage inequality, fixed-point existence/uniqueness, orbit convergence, and
positive/sharpness witnesses on `ℂ` and `CStarMatrix (Fin 2) (Fin 2) ℂ`.

## Main declarations

- `Complex.norm_fderiv_le_div_one_sub_norm`, `Complex.norm_le_caratheodoryReiffenOn_ball`,
  `Complex.caratheodoryReiffenOn_ball_le_div`.
- `Complex.norm_fderiv_sub_fderiv_apply_le`, `Complex.norm_fderiv_sub_fderiv_le`,
  `Complex.continuousOn_fderiv_ball`, `Complex.abs_caratheodoryReiffenOn_ball_sub_le`,
  `Complex.continuousOn_caratheodoryReiffenOn_ball`,
  `Complex.continuousOn_caratheodoryReiffenOn_ball_comp`,
  `Complex.intervalIntegrable_caratheodoryReiffenOn_ball`.
- `Complex.caratheodoryReiffenOn_ball_fderiv_le_of_mapsTo_closedBall`,
  `Complex.fixedPt_mem_closedBall`, `Complex.norm_iterate_succ_zero_sub_le`,
  `Complex.existsUnique_fixedPt_ball_of_differentiableOn`, `Complex.tendsto_iterate_fixedPt_ball`,
  `Complex.existsUnique_fixedPt_closedBall_subset_ball`.
- `Complex.existsUnique_fixedPt_quadratic_complex`, `Complex.existsUnique_fixedPt_cstarMatrix`,
  `Complex.not_existsUnique_fixedPt_id_ball`, `Complex.not_exists_fixedPt_mobius_ball`.
-/

public section

namespace Complex

open Complex Metric Set Filter Topology
open scoped Topology

section BallEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma slice_mem_ball {x v : E} {r : ℝ} (hr0 : r < (1 - ‖x‖) / ‖v‖) (hv : v ≠ 0)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) r) : x + w • v ∈ ball (0 : E) 1 := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [mem_ball_zero_iff]
  have hle : ‖x + w • v‖ ≤ ‖x‖ + r * ‖v‖ := (norm_add_le _ _).trans <| by
    rw [norm_smul]; gcongr; exact mem_closedBall_zero_iff.mp hw
  linarith [mul_lt_mul_of_pos_right hr0 hvpos, div_mul_cancel₀ (1 - ‖x‖) hvpos.ne']

private lemma hasDerivAt_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : E → G} {x v : E} (hF : DifferentiableAt ℂ F x) :
    HasDerivAt (fun w : ℂ ↦ F (x + w • v)) (fderiv ℂ F x v) 0 := by
  simpa only [Function.comp_def, zero_smul, add_zero] using
    (by simpa using hF.hasFDerivAt : HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • v)).comp_hasDerivAt
      (0 : ℂ) (by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x)

/-- 1D-slice Cauchy derivative estimate on `Metric.ball (0 : E) 1`: if `F : E → G` is complex
differentiable on `Metric.ball (0 : E) 1` with `‖F y‖ ≤ M` there, then
`‖fderiv ℂ F x v‖ ≤ M * ‖v‖ / (1 - ‖x‖)` for every `x ∈ Metric.ball (0 : E) 1` and `v : E`. -/
theorem norm_fderiv_le_div_one_sub_norm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : E → G} {M : ℝ} (hF : DifferentiableOn ℂ F (ball (0 : E) 1))
    (hM : ∀ y ∈ ball (0 : E) 1, ‖F y‖ ≤ M) {x : E} (hx : x ∈ ball (0 : E) 1) (v : E) :
    ‖fderiv ℂ F x v‖ ≤ M * ‖v‖ / (1 - ‖x‖) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set r₀ : ℝ := (1 - ‖x‖) / ‖v‖
  have hr₀ : 0 < r₀ := div_pos (sub_pos.mpr (mem_ball_zero_iff.mp hx)) hvpos
  have hslice_deriv : deriv (fun w : ℂ ↦ F (x + w • v)) 0 = fderiv ℂ F x v :=
    (hasDerivAt_slice (hF.differentiableAt (isOpen_ball.mem_nhds hx))).deriv
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ F (x + w • v)) (ball 0 r₀) := fun w hw ↦
    ((hF.differentiableAt (isOpen_ball.mem_nhds (slice_mem_ball (mem_ball_zero_iff.mp hw) hv
      (mem_closedBall_zero_iff.mpr le_rfl)))).comp w
      ((differentiableAt_id.smul_const v).const_add x)).differentiableWithinAt
  have hev : ∀ᶠ r in 𝓝[<] r₀, ‖fderiv ℂ F x v‖ ≤ M / r := by
    filter_upwards [Ioo_mem_nhdsLT hr₀] with r ⟨hr, hrr₀⟩
    simpa only [hslice_deriv] using TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le hdiff hr
      (closedBall_subset_ball hrr₀) fun w hw ↦ hM _ (slice_mem_ball hrr₀ hv hw)
  exact (ge_of_tendsto ((tendsto_const_nhds.div tendsto_id hr₀.ne').mono_left nhdsWithin_le_nhds)
    hev).trans_eq (div_div_eq_mul_div M (1 - ‖x‖) ‖v‖)

private lemma norm_fderiv_le_caratheodoryReiffenOn_ball {g : E → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : E) 1))
    (hmaps : MapsTo g (ball (0 : E) 1) (ball (0 : ℂ) 1))
    {x : E} (hx : x ∈ ball (0 : E) 1) (v : E) :
    ‖fderiv ℂ g x v‖ ≤ caratheodoryReiffenOn (ball (0 : E) 1) x v := by
  have hgx : ‖g x‖ < 1 := mem_ball_zero_iff.mp (hmaps hx)
  have hpos : 0 < 1 - ‖g x‖ ^ 2 := by nlinarith [norm_nonneg (g x)]
  have hle1 : 1 - ‖g x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (g x)]
  exact ((le_div_iff₀ hpos).mpr (mul_le_of_le_one_right (norm_nonneg _) hle1)).trans
    (norm_fderiv_div_one_sub_norm_sq_le_caratheodoryReiffenOn isOpen_ball hx v hg hmaps)

/-- Hahn–Banach lower bound for `Complex.caratheodoryReiffenOn` on `Metric.ball (0 : E) 1`:
`‖v‖ ≤ caratheodoryReiffenOn (Metric.ball (0 : E) 1) x v` for `x ∈ Metric.ball (0 : E) 1`. -/
theorem norm_le_caratheodoryReiffenOn_ball {x : E} (hx : x ∈ ball (0 : E) 1) (v : E) :
    ‖v‖ ≤ caratheodoryReiffenOn (ball (0 : E) 1) x v := by
  obtain ⟨ℓ, hℓ1, hℓv⟩ := exists_dual_vector'' ℂ v
  have hℓ_maps : MapsTo ℓ (ball (0 : E) 1) (ball (0 : ℂ) 1) := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy ⊢
    exact ((ℓ.le_opNorm y).trans (mul_le_mul_of_nonneg_right hℓ1 (norm_nonneg y))).trans_lt
      ((one_mul ‖y‖).symm ▸ hy)
  have hf : fderiv ℂ (fun y : E ↦ ℓ y) x = ℓ := ℓ.hasFDerivAt.fderiv
  simpa [hf, hℓv] using
    norm_fderiv_le_caratheodoryReiffenOn_ball ℓ.differentiable.differentiableOn hℓ_maps hx v

/-- Upper bound for `Complex.caratheodoryReiffenOn` on `Metric.ball (0 : E) 1`:
`caratheodoryReiffenOn (Metric.ball (0 : E) 1) x v ≤ ‖v‖ / (1 - ‖x‖)`. -/
theorem caratheodoryReiffenOn_ball_le_div {x : E} (hx : x ∈ ball (0 : E) 1) (v : E) :
    caratheodoryReiffenOn (ball (0 : E) 1) x v ≤ ‖v‖ / (1 - ‖x‖) :=
  caratheodoryReiffenOn_le fun _ hg hmaps _ ↦ by
    simpa using norm_fderiv_le_div_one_sub_norm hg
      (fun y hy ↦ (mem_ball_zero_iff.mp (hmaps hy)).le) hx v

end BallEstimates

section CauchyLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
private lemma ball_sub_closedBall_mid {x₀ : E} (hx₀ : x₀ ∈ ball (0 : E) 1) :
    (1 + ‖x₀‖) / 2 < 1 ∧ x₀ ∈ closedBall (0 : E) ((1 + ‖x₀‖) / 2) ∧
      ball x₀ ((1 - ‖x₀‖) / 2) ⊆ closedBall (0 : E) ((1 + ‖x₀‖) / 2) := by
  have hx₀1 : ‖x₀‖ < 1 := mem_ball_zero_iff.mp hx₀
  refine ⟨by linarith, by rw [mem_closedBall_zero_iff]; linarith, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, ← sub_add_cancel x x₀]
  exact (norm_add_le _ _).trans (by linarith [mem_ball_iff_norm.mp hx])

/-- Uniform local Lipschitz estimate for Fréchet derivatives of bounded holomorphic maps on
`Metric.ball (0 : E) 1` evaluated at a fixed direction `v`, proved via the 1D Cauchy circle
integral on `w ↦ F (x + w • v)` and the mean value inequality on `closedBall 0 ((1 + R) / 2)`. -/
theorem norm_fderiv_sub_fderiv_apply_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] {F : E → G} {R M : ℝ} (hF : DifferentiableOn ℂ F (ball (0 : E) 1))
    (hM : ∀ y ∈ ball (0 : E) 1, ‖F y‖ ≤ M) (hR : R < 1) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ closedBall (0 : E) R) (hx₂ : x₂ ∈ closedBall (0 : E) R) (v : E) :
    ‖fderiv ℂ F x₂ v - fderiv ℂ F x₁ v‖ ≤ 4 * M / (1 - R) ^ 2 * ‖x₂ - x₁‖ * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1R : 0 < 1 - R := sub_pos.mpr hR
  set R₁ : ℝ := (1 + R) / 2
  set δ : ℝ := (1 - R) / (2 * ‖v‖)
  have hδ : 0 < δ := div_pos h1R (mul_pos two_pos hvpos)
  have hslice_mem : ∀ x ∈ closedBall (0 : E) R, ∀ w ∈ closedBall (0 : ℂ) δ,
      x + w • v ∈ closedBall (0 : E) R₁ := fun x hx w hw ↦ by
    rw [mem_closedBall_zero_iff] at hx hw ⊢
    calc
      ‖x + w • v‖ ≤ ‖x‖ + ‖w‖ * ‖v‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul])
      _ ≤ R + δ * ‖v‖ := by gcongr
      _ = R₁ := by dsimp only [δ, R₁]; field_simp [hvpos.ne']; ring
  have hR₁_ball : closedBall (0 : E) R₁ ⊆ ball (0 : E) 1 :=
    closedBall_subset_ball (by dsimp only [R₁]; linarith)
  have hcauchy : ∀ x ∈ closedBall (0 : E) R, fderiv ℂ F x v =
      (2 * ↑Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, δ), (1 / z ^ 2) • F (x + z • v) := fun x hx ↦ by
    have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ F (x + w • v)) (closedBall 0 δ) := fun w hw ↦
      ((hF.differentiableAt (isOpen_ball.mem_nhds (hR₁_ball (hslice_mem x hx w hw)))).comp w
        ((differentiableAt_id.smul_const v).const_add x)).differentiableWithinAt
    have hcif := hdiff.deriv_eq_smul_circleIntegral hδ
    rw [(hasDerivAt_slice (hF.differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball hR hx)))).deriv] at hcif
    have h2pi : (2 * ↑Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hcif' : (∮ z in C(0, δ), (1 / z ^ 2) • F (x + z • v)) =
        (2 * ↑Real.pi * I : ℂ) • fderiv ℂ F x v := by simpa only [sub_zero] using hcif
    rw [hcif', smul_smul, inv_mul_cancel₀ h2pi, one_smul]
  have hci : ∀ x ∈ closedBall (0 : E) R,
      CircleIntegrable (fun z : ℂ ↦ (1 / z ^ 2) • F (x + z • v)) 0 δ := fun x hx ↦
    ContinuousOn.circleIntegrable hδ.le <|
      (continuousOn_const.div (continuous_id.pow 2).continuousOn
        fun z hz ↦ pow_ne_zero 2 (ne_of_mem_sphere hz hδ.ne')).smul <|
      hF.continuousOn.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun z hz ↦ hR₁_ball (hslice_mem x hx z (sphere_subset_closedBall hz))
  have hF_deriv_bound : ∀ y ∈ closedBall (0 : E) R₁, ‖fderiv ℂ F y‖ ≤ 2 * M / (1 - R) :=
    fun y hy ↦ by
      have hM0 : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0 (mem_ball_self one_pos))
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      have h1y : (1 - R) / 2 ≤ 1 - ‖y‖ := by
        have hyR : ‖y‖ ≤ R₁ := mem_closedBall_zero_iff.mp hy; dsimp only [R₁] at hyR; linarith
      calc
        ‖fderiv ℂ F y u‖ ≤ M * ‖u‖ / (1 - ‖y‖) :=
          norm_fderiv_le_div_one_sub_norm hF hM (hR₁_ball hy) u
        _ ≤ M * ‖u‖ / ((1 - R) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (div_pos h1R two_pos) h1y
        _ = 2 * M / (1 - R) * ‖u‖ := by field_simp [h1R.ne']
  have hsub_bound : ∀ z ∈ sphere (0 : ℂ) δ,
      ‖(1 / z ^ 2) • (F (x₂ + z • v) - F (x₁ + z • v))‖ ≤
        (1 / δ ^ 2) * (2 * M / (1 - R) * ‖x₂ - x₁‖) := fun z hz ↦ by
    have hmv : ‖F (x₂ + z • v) - F (x₁ + z • v)‖ ≤ 2 * M / (1 - R) * ‖x₂ - x₁‖ := by
      simpa only [add_sub_add_right_eq_sub] using
        (convex_closedBall (0 : E) R₁).norm_image_sub_le_of_norm_fderiv_le
          (fun y hy ↦ hF.differentiableAt (isOpen_ball.mem_nhds (hR₁_ball hy))) hF_deriv_bound
          (hslice_mem x₁ hx₁ z (sphere_subset_closedBall hz))
          (hslice_mem x₂ hx₂ z (sphere_subset_closedBall hz))
    rw [norm_smul, norm_div, norm_one, norm_pow, mem_sphere_zero_iff_norm.mp hz]
    exact mul_le_mul_of_nonneg_left hmv (by positivity)
  rw [hcauchy x₂ hx₂, hcauchy x₁ hx₁, ← smul_sub,
    ← circleIntegral.integral_sub (hci x₂ hx₂) (hci x₁ hx₁),
    circleIntegral.integral_congr hδ.le fun z _ ↦ (smul_sub _ _ _).symm]
  exact (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hδ.le
    hsub_bound).trans_eq <| by dsimp only [δ]; field_simp [h1R.ne', hvpos.ne']; ring

/-- Operator-norm Lipschitz estimate for `fderiv ℂ F` on `closedBall (0 : E) R` (`R < 1`) when
`F : E → G` is holomorphic and bounded by `M` on `Metric.ball (0 : E) 1`. -/
theorem norm_fderiv_sub_fderiv_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] {F : E → G} {R M : ℝ} (hF : DifferentiableOn ℂ F (ball (0 : E) 1))
    (hM : ∀ y ∈ ball (0 : E) 1, ‖F y‖ ≤ M) (hR : R < 1) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ closedBall (0 : E) R) (hx₂ : x₂ ∈ closedBall (0 : E) R) :
    ‖fderiv ℂ F x₂ - fderiv ℂ F x₁‖ ≤ 4 * M / (1 - R) ^ 2 * ‖x₂ - x₁‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0 (mem_ball_self one_pos))
  have h1R : 0 < 1 - R := sub_pos.mpr hR
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simpa only [FunLike.coe_sub, Pi.sub_apply] using
    norm_fderiv_sub_fderiv_apply_le hF hM hR hx₁ hx₂ v

/-- If `F : E → G` is complex differentiable and bounded on `Metric.ball (0 : E) 1`, then
`x ↦ fderiv ℂ F x` is continuous on `Metric.ball (0 : E) 1`. -/
theorem continuousOn_fderiv_ball {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] {F : E → G} {M : ℝ} (hF : DifferentiableOn ℂ F (ball (0 : E) 1))
    (hM : ∀ y ∈ ball (0 : E) 1, ‖F y‖ ≤ M) : ContinuousOn (fderiv ℂ F) (ball (0 : E) 1) := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨hR1, hx₀R, hsub⟩ := ball_sub_closedBall_mid hx₀
  set R : ℝ := (1 + ‖x₀‖) / 2; set C : ℝ := 4 * M / (1 - R) ^ 2
  have hδ : 0 < (1 - ‖x₀‖) / 2 := by linarith [mem_ball_zero_iff.mp hx₀]
  have hM0 : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0 (mem_ball_self one_pos))
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨min ((1 - ‖x₀‖) / 2) (ε / (C + 1)), lt_min hδ (by positivity), fun {x} hx ↦ ?_⟩
  have hdist : dist (fderiv ℂ F x) (fderiv ℂ F x₀) ≤ C * dist x x₀ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_fderiv_sub_fderiv_le hF hM hR1 hx₀R (hsub (lt_of_lt_of_le hx (min_le_left _ _)))
  exact hdist.trans_lt <| (mul_le_mul_of_nonneg_left (lt_of_lt_of_le hx (min_le_right _ _)).le
    hC0).trans_lt <| (mul_lt_mul_of_pos_right (lt_add_one C) (div_pos hε (by positivity))).trans_eq
    (mul_div_cancel₀ _ (by positivity))

/-- Uniform local Lipschitz continuity of `caratheodoryReiffenOn (Metric.ball (0 : E) 1) x v` in
the base point `x`: for `R < 1`, `x₁, x₂ ∈ closedBall (0 : E) R`, and `v : E`,
`|γ(x₂; v) - γ(x₁; v)| ≤ 4 / (1 - R) ^ 2 * ‖x₂ - x₁‖ * ‖v‖`. -/
theorem abs_caratheodoryReiffenOn_ball_sub_le {R : ℝ} (hR : R < 1) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ closedBall (0 : E) R) (hx₂ : x₂ ∈ closedBall (0 : E) R) (v : E) :
    |caratheodoryReiffenOn (ball (0 : E) 1) x₂ v -
        caratheodoryReiffenOn (ball (0 : E) 1) x₁ v| ≤
      4 / (1 - R) ^ 2 * ‖x₂ - x₁‖ * ‖v‖ := by
  have hsub : ∀ a b : E, a ∈ closedBall (0 : E) R → b ∈ closedBall (0 : E) R →
      caratheodoryReiffenOn (ball (0 : E) 1) b v - caratheodoryReiffenOn (ball (0 : E) 1) a v ≤
        4 / (1 - R) ^ 2 * ‖b - a‖ * ‖v‖ := fun a b ha hb ↦ by
    rw [sub_le_iff_le_add']
    refine caratheodoryReiffenOn_le fun g hg hmaps _ ↦ ?_
    have hdiff := norm_fderiv_sub_fderiv_apply_le hg
      (fun y hy ↦ (mem_ball_zero_iff.mp (hmaps hy)).le) hR ha hb v
    have hga := norm_fderiv_le_caratheodoryReiffenOn_ball hg hmaps (closedBall_subset_ball hR ha) v
    have htri := norm_le_norm_add_norm_sub' (fderiv ℂ g b v) (fderiv ℂ g a v)
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hsub x₁ x₂ hx₁ hx₂, by simpa only [norm_sub_rev x₁ x₂] using hsub x₂ x₁ hx₂ hx₁⟩

/-- Joint continuity of `(x, v) ↦ caratheodoryReiffenOn (Metric.ball (0 : E) 1) x v` on
`Metric.ball (0 : E) 1 ×ˢ Set.univ`. -/
theorem continuousOn_caratheodoryReiffenOn_ball :
    ContinuousOn (fun p : E × E ↦ caratheodoryReiffenOn (ball (0 : E) 1) p.1 p.2)
      (ball (0 : E) 1 ×ˢ univ) := by
  rintro ⟨x₀, v₀⟩ hp₀
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨hR1, hx₀R, hball_sub⟩ := ball_sub_closedBall_mid hp₀.1
  set R : ℝ := (1 + ‖x₀‖) / 2
  set K : ℝ := 1 / (1 - R) + 4 / (1 - R) ^ 2 * ‖v₀‖ + 1
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have hδ : 0 < (1 - ‖x₀‖) / 2 := by linarith [mem_ball_zero_iff.mp hp₀.1]
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨min ((1 - ‖x₀‖) / 2) (ε / K), lt_min hδ (div_pos hε hK), fun {p} hp ↦ ?_⟩
  rcases p with ⟨x, v⟩
  have hxv_lt : max (dist x x₀) (dist v v₀) < min ((1 - ‖x₀‖) / 2) (ε / K) := by
    simpa [Prod.dist_eq] using hp
  have hxR : x ∈ closedBall (0 : E) R :=
    hball_sub (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hxv_lt) (min_le_left _ _))
  have hx_ball : x ∈ ball (0 : E) 1 := closedBall_subset_ball hR1 hxR
  have hstep1 : |caratheodoryReiffenOn (ball (0 : E) 1) x v -
      caratheodoryReiffenOn (ball (0 : E) 1) x v₀| ≤ ‖v - v₀‖ / (1 - R) := by
    have h12 : caratheodoryReiffenOn (ball (0 : E) 1) x v -
        caratheodoryReiffenOn (ball (0 : E) 1) x v₀ ≤
        caratheodoryReiffenOn (ball (0 : E) 1) x (v - v₀) := by
      have := caratheodoryReiffenOn_add_le isOpen_ball hx_ball v₀ (v - v₀)
      rw [add_sub_cancel] at this; linarith
    have h21 : caratheodoryReiffenOn (ball (0 : E) 1) x v₀ -
        caratheodoryReiffenOn (ball (0 : E) 1) x v ≤
        caratheodoryReiffenOn (ball (0 : E) 1) x (v - v₀) := by
      have hneg : caratheodoryReiffenOn (ball (0 : E) 1) x (-(v - v₀)) =
          caratheodoryReiffenOn (ball (0 : E) 1) x (v - v₀) := by
        simpa using caratheodoryReiffenOn_smul isOpen_ball hx_ball (-1) (v - v₀)
      have := caratheodoryReiffenOn_add_le isOpen_ball hx_ball v (-(v - v₀))
      rw [← sub_eq_add_neg, sub_sub_cancel] at this; linarith
    have h1x : 1 - R ≤ 1 - ‖x‖ := by linarith [mem_closedBall_zero_iff.mp hxR]
    have hdiv := (caratheodoryReiffenOn_ball_le_div hx_ball (v - v₀)).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) h1R h1x)
    exact abs_sub_le_iff.mpr ⟨h12.trans hdiv, h21.trans hdiv⟩
  have hmax : max ‖x - x₀‖ ‖v - v₀‖ < ε / K := by
    rw [← dist_eq_norm x, ← dist_eq_norm v]; exact lt_of_lt_of_le hxv_lt (min_le_right _ _)
  rw [Real.dist_eq]
  refine (abs_sub_le (caratheodoryReiffenOn (ball (0 : E) 1) x v)
    (caratheodoryReiffenOn (ball (0 : E) 1) x v₀)
    (caratheodoryReiffenOn (ball (0 : E) 1) x₀ v₀)).trans_lt ?_
  have hbound : |caratheodoryReiffenOn (ball (0 : E) 1) x v -
        caratheodoryReiffenOn (ball (0 : E) 1) x v₀| +
      |caratheodoryReiffenOn (ball (0 : E) 1) x v₀ -
        caratheodoryReiffenOn (ball (0 : E) 1) x₀ v₀| ≤ K * max ‖x - x₀‖ ‖v - v₀‖ := by
    have h1 := add_le_add hstep1 (abs_caratheodoryReiffenOn_ball_sub_le hR1 hx₀R hxR v₀)
    dsimp only at h1
    have h2 : ‖v - v₀‖ / (1 - R) + 4 / (1 - R) ^ 2 * ‖x - x₀‖ * ‖v₀‖ ≤
        (1 / (1 - R) + 4 / (1 - R) ^ 2 * ‖v₀‖) * max ‖x - x₀‖ ‖v - v₀‖ :=
      (add_le_add (div_le_div_of_nonneg_right (le_max_right ‖x - x₀‖ ‖v - v₀‖) h1R.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ‖x - x₀‖ ‖v - v₀‖)
          (by positivity)) (norm_nonneg v₀))).trans_eq (by ring)
    have h3 : (1 / (1 - R) + 4 / (1 - R) ^ 2 * ‖v₀‖) * max ‖x - x₀‖ ‖v - v₀‖ ≤
        K * max ‖x - x₀‖ ‖v - v₀‖ := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith)
      (le_max_iff.mpr (Or.inl (norm_nonneg _)))
    exact h1.trans (h2.trans h3)
  exact hbound.trans_lt ((mul_lt_mul_of_pos_left hmax hK).trans_eq (mul_div_cancel₀ _ hK.ne'))

/-- Composition of `caratheodoryReiffenOn (Metric.ball (0 : E) 1)` with continuous curves
`γ, v : ℝ → E` where `γ` stays inside `Metric.ball (0 : E) 1` is continuous on `s`. -/
theorem continuousOn_caratheodoryReiffenOn_ball_comp {γ v : ℝ → E} {s : Set ℝ}
    (hγ : ContinuousOn γ s) (hv : ContinuousOn v s) (hs : ∀ t ∈ s, γ t ∈ ball (0 : E) 1) :
    ContinuousOn (fun t ↦ caratheodoryReiffenOn (ball (0 : E) 1) (γ t) (v t)) s :=
  continuousOn_caratheodoryReiffenOn_ball.comp (hγ.prodMk hv) fun t ht ↦ ⟨hs t ht, trivial⟩

/-- Interval integrability of `t ↦ caratheodoryReiffenOn (Metric.ball (0 : E) 1) (γ t) (v t)` on
`[a, b]` (`a ≤ b`) when `γ` and `v` are continuous on `[a, b]` and `γ` maps `[a, b]` into
`Metric.ball (0 : E) 1`. -/
theorem intervalIntegrable_caratheodoryReiffenOn_ball {γ v : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hs : ∀ t ∈ Icc a b, γ t ∈ ball (0 : E) 1) :
    IntervalIntegrable (fun t ↦ caratheodoryReiffenOn (ball (0 : E) 1) (γ t) (v t))
      MeasureTheory.volume a b :=
  (continuousOn_caratheodoryReiffenOn_ball_comp hγ hv hs).intervalIntegrable_of_Icc hab

end CauchyLipschitz

section EarleHamiltonShrinkage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Earle–Hamilton shrinkage inequality**: if `f : E → E` is complex differentiable on
`Metric.ball (0 : E) 1` and maps `Metric.ball (0 : E) 1` into `Metric.closedBall (0 : E) r` for
some `r < 1`, then `f` strictly contracts `caratheodoryReiffenOn (Metric.ball (0 : E) 1)` by the
factor `3 / (4 - r) < 1`. -/
theorem caratheodoryReiffenOn_ball_fderiv_le_of_mapsTo_closedBall {f : E → E} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : E) 1)) (hr : r < 1)
    (hmaps : ∀ y ∈ ball (0 : E) 1, f y ∈ closedBall (0 : E) r)
    {x : E} (hx : x ∈ ball (0 : E) 1) (v : E) :
    caratheodoryReiffenOn (ball (0 : E) 1) (f x) (fderiv ℂ f x v) ≤
      (3 / (4 - r)) * caratheodoryReiffenOn (ball (0 : E) 1) x v := by
  have hr0 : 0 ≤ r :=
    (norm_nonneg (f 0)).trans (mem_closedBall_zero_iff.mp (hmaps 0 (mem_ball_self one_pos)))
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have h4r : 0 < 4 - r := by linarith
  set δ : ℝ := (1 - r) / 3
  have hδ : 0 < δ := div_pos h1r (by norm_num)
  have h1δ : 0 < 1 + δ := by linarith
  set ftilde : E → E := fun y ↦ ((1 + δ : ℝ) : ℂ) • f y - (δ : ℂ) • f x
  have hftilde_x : ftilde x = f x := by
    dsimp only [ftilde]; rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]; simp
  have hftilde_ball : MapsTo ftilde (ball (0 : E) 1) (ball (0 : E) 1) := fun y hy ↦ by
    rw [mem_ball_zero_iff]
    have hfy := mem_closedBall_zero_iff.mp (hmaps y hy)
    have hfx := mem_closedBall_zero_iff.mp (hmaps x hx)
    have hnorm : ‖ftilde y‖ ≤ (1 + δ) * r + δ * r := (norm_sub_le _ _).trans <| by
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1δ, abs_of_pos hδ]
      gcongr
    have hgap : 1 - ((1 + δ) * r + δ * r) = (1 - r) * (3 - 2 * r) / 3 := by dsimp only [δ]; ring
    have h32r : 0 < 3 - 2 * r := by linarith
    linarith [show 0 < (1 - r) * (3 - 2 * r) / 3 by positivity]
  have hftilde_diff : DifferentiableOn ℂ ftilde (ball (0 : E) 1) :=
    (hf.const_smul ((1 + δ : ℝ) : ℂ)).sub_const _
  have hftilde_fderiv : fderiv ℂ ftilde x = ((1 + δ : ℝ) : ℂ) • fderiv ℂ f x :=
    (((hf.differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt.const_smul
      ((1 + δ : ℝ) : ℂ)).sub_const _).fderiv
  have hfx_ball : f x ∈ ball (0 : E) 1 := closedBall_subset_ball hr (hmaps x hx)
  refine caratheodoryReiffenOn_le fun g hg hg_maps hgfx ↦ ?_
  have hcomp_at : HasFDerivAt (g ∘ ftilde)
      ((fderiv ℂ g (f x)).comp (((1 + δ : ℝ) : ℂ) • fderiv ℂ f x)) x := by
    have hg_at : HasFDerivAt g (fderiv ℂ g (f x)) (ftilde x) := by
      rw [hftilde_x]; exact (hg.differentiableAt (isOpen_ball.mem_nhds hfx_ball)).hasFDerivAt
    have hft_at : HasFDerivAt ftilde (((1 + δ : ℝ) : ℂ) • fderiv ℂ f x) x := by
      rw [← hftilde_fderiv]
      exact (hftilde_diff.differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt
    exact hg_at.comp x hft_at
  have hcomp_val : fderiv ℂ (g ∘ ftilde) x v =
      ((1 + δ : ℝ) : ℂ) • fderiv ℂ g (f x) (fderiv ℂ f x v) := by
    rw [hcomp_at.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.map_smul]
  have hnorm_comp : (1 + δ) * ‖fderiv ℂ g (f x) (fderiv ℂ f x v)‖ ≤
      caratheodoryReiffenOn (ball (0 : E) 1) x v := by
    have hle := le_caratheodoryReiffenOn isOpen_ball hx v
      (hg.comp hftilde_diff hftilde_ball) (hg_maps.comp hftilde_ball)
      (by rw [Function.comp_apply, hftilde_x, hgfx])
    rwa [hcomp_val, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1δ] at hle
  exact (mul_le_mul_of_nonneg_left hnorm_comp (by positivity)).trans_eq' <| by
    rw [show 1 + δ = (4 - r) / 3 by dsimp only [δ]; ring]; field_simp [h4r.ne']

end EarleHamiltonShrinkage

section FixedPointTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
/-- Every fixed point of `f` in `Metric.ball (0 : E) 1` automatically lies in
`Metric.closedBall (0 : E) r` when `f` maps `Metric.ball (0 : E) 1` into
`Metric.closedBall (0 : E) r`. -/
theorem fixedPt_mem_closedBall {f : E → E} {r : ℝ}
    (hmaps : ∀ y ∈ ball (0 : E) 1, f y ∈ closedBall (0 : E) r)
    {x : E} (hx : x ∈ ball (0 : E) 1) (hfx : f x = x) :
    x ∈ closedBall (0 : E) r := by
  rw [← hfx]; exact hmaps x hx

variable [CompleteSpace E]

private lemma iterate_curve_bounds {f : E → E} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : E) 1)) (hr : r < 1)
    (hmaps : ∀ y ∈ ball (0 : E) 1, f y ∈ closedBall (0 : E) r)
    {γ v : ℝ → E} (hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : E) 1)
    (hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (v t) t)
    (hv_cont : ContinuousOn v (Icc (0 : ℝ) 1)) (n : ℕ) :
    (∀ t ∈ Icc (0 : ℝ) 1, f^[n] (γ t) ∈ ball (0 : E) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ f^[n] (γ s)) (deriv (fun s ↦ f^[n] (γ s)) t) t) ∧
    ContinuousOn (deriv (fun s ↦ f^[n] (γ s))) (Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      caratheodoryReiffenOn (ball (0 : E) 1) (f^[n] (γ t)) (deriv (fun s ↦ f^[n] (γ s)) t) ≤
        (3 / (4 - r)) ^ n * caratheodoryReiffenOn (ball (0 : E) 1) (γ t) (v t)) := by
  have hfderiv_cont : ContinuousOn (fderiv ℂ f) (ball (0 : E) 1) :=
    continuousOn_fderiv_ball hf fun y hy ↦ mem_closedBall_zero_iff.mp (hmaps y hy)
  induction n with
  | zero =>
    refine ⟨hγ_mem, fun t ht ↦ by
      simpa only [Function.iterate_zero_apply, (hγ_deriv t ht).deriv] using hγ_deriv t ht,
      hv_cont.congr fun t ht ↦ (hγ_deriv t ht).deriv, fun t ht ↦ ?_⟩
    simp only [Function.iterate_zero_apply, pow_zero, one_mul, (hγ_deriv t ht).deriv, le_rfl]
  | succ n ih =>
    rcases ih with ⟨ih_mem, ih_deriv, ih_cont, ih_shrink⟩
    have hmem' : ∀ t ∈ Icc (0 : ℝ) 1, f^[n + 1] (γ t) ∈ ball (0 : E) 1 := fun t ht ↦ by
      rw [Function.iterate_succ_apply']; exact closedBall_subset_ball hr (hmaps _ (ih_mem t ht))
    have hderiv_at : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ f^[n + 1] (γ s))
        (fderiv ℂ f (f^[n] (γ t)) (deriv (fun s ↦ f^[n] (γ s)) t)) t := fun t ht ↦
      ((((hf.differentiableAt (isOpen_ball.mem_nhds (ih_mem t ht))).hasFDerivAt.restrictScalars
        ℝ).comp_hasDerivAt t (ih_deriv t ht)).congr_deriv rfl).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ Function.iterate_succ_apply' f n (γ s))
    have hderiv_eq : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun s ↦ f^[n + 1] (γ s)) t =
        fderiv ℂ f (f^[n] (γ t)) (deriv (fun s ↦ f^[n] (γ s)) t) := fun t ht ↦
      (hderiv_at t ht).deriv
    refine ⟨hmem', fun t ht ↦ by rw [hderiv_eq t ht]; exact hderiv_at t ht,
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hfderiv_cont.comp (fun t ht ↦ (ih_deriv t ht).continuousAt.continuousWithinAt)
          ih_mem).prodMk ih_cont)).congr hderiv_eq, fun t ht ↦ ?_⟩
    rw [Function.iterate_succ_apply', hderiv_eq t ht, pow_succ', mul_assoc]
    have h4r : 0 < 4 - r := by linarith
    exact (caratheodoryReiffenOn_ball_fderiv_le_of_mapsTo_closedBall
      hf hr hmaps (ih_mem t ht) _).trans
      (mul_le_mul_of_nonneg_left (ih_shrink t ht) (by positivity))

private lemma norm_iterate_sub_iterate_segment_le {f : E → E} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : E) 1)) (hr : r < 1)
    (hmaps : ∀ y ∈ ball (0 : E) 1, f y ∈ closedBall (0 : E) r)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ ball (0 : E) 1) (hx₂ : x₂ ∈ ball (0 : E) 1) (n : ℕ) :
    ‖f^[n] x₂ - f^[n] x₁‖ ≤ (3 / (4 - r)) ^ n *
      ∫ t in (0 : ℝ)..1,
        caratheodoryReiffenOn (ball (0 : E) 1) (((1 - t : ℝ) : ℂ) • x₁ + (t : ℂ) • x₂)
          (x₂ - x₁) := by
  set γ : ℝ → E := fun t ↦ ((1 - t : ℝ) : ℂ) • x₁ + (t : ℂ) • x₂
  set R₀ : ℝ := max ‖x₁‖ ‖x₂‖
  have hR₀1 : R₀ < 1 := max_lt (mem_ball_zero_iff.mp hx₁) (mem_ball_zero_iff.mp hx₂)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : E) 1 := fun t ⟨ht0, ht1⟩ ↦ by
    rw [mem_ball_zero_iff]; dsimp only [γ]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hle : ‖((1 - t : ℝ) : ℂ) • x₁ + (t : ℂ) • x₂‖ ≤ (1 - t) * ‖x₁‖ + t * ‖x₂‖ :=
      (norm_add_le _ _).trans_eq <| by
        simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1t,
          abs_of_nonneg ht0]
    have hl := le_max_left ‖x₁‖ ‖x₂‖; have hr' := le_max_right ‖x₁‖ ‖x₂‖
    exact hle.trans_lt <| (add_le_add (mul_le_mul_of_nonneg_left hl h1t)
      (mul_le_mul_of_nonneg_left hr' ht0)).trans_lt (by linarith)
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (x₂ - x₁) t := fun t _ ↦ by
    have h2c : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h1c : HasDerivAt (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) (-1 : ℂ) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).ofReal_comp
    refine ((h1c.smul_const x₁).add (h2c.smul_const x₂)).congr_deriv ?_
    simp [sub_eq_add_neg, add_comm]
  obtain ⟨hmem_n, hderiv_n, hcont_n, hshrink_n⟩ :=
    iterate_curve_bounds hf hr hmaps hγ_mem hγ_deriv continuousOn_const n
  have hint_deriv : IntervalIntegrable (deriv (fun s ↦ f^[n] (γ s))) MeasureTheory.volume 0 1 :=
    hcont_n.intervalIntegrable_of_Icc zero_le_one
  have hint_car := intervalIntegrable_caratheodoryReiffenOn_ball zero_le_one
    (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
    (continuousOn_const (c := x₂ - x₁)) hγ_mem
  have hftc : f^[n] x₂ - f^[n] x₁ = ∫ t in (0 : ℝ)..1, deriv (fun s ↦ f^[n] (γ s)) t := by
    rw [← show γ 1 = x₂ by simp [γ], ← show γ 0 = x₁ by simp [γ]]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv_n t ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ ht)) hint_deriv).symm
  rw [hftc]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one
      (hcont_n.norm.intervalIntegrable_of_Icc zero_le_one) (hint_car.const_mul _)
      fun t ht ↦ (norm_le_caratheodoryReiffenOn_ball (hmem_n t ht) _).trans
        (hshrink_n t ht)).trans_eq (intervalIntegral.integral_const_mul _ _)

/-- Geometric decay of successive differences of iterates from `0`: if `f : E → E` is complex
differentiable on `Metric.ball (0 : E) 1` and maps `Metric.ball (0 : E) 1` into
`Metric.closedBall (0 : E) r` (`r < 1`), then
`‖f^[n + 1] 0 - f^[n] 0‖ ≤ (3 / (4 - r)) ^ n * (‖f 0‖ / (1 - r))`. -/
theorem norm_iterate_succ_zero_sub_le {f : E → E} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : E) 1)) (hr : r < 1)
    (hmaps : ∀ y ∈ ball (0 : E) 1, f y ∈ closedBall (0 : E) r) (n : ℕ) :
    ‖f^[n + 1] 0 - f^[n] 0‖ ≤ (3 / (4 - r)) ^ n * (‖f 0‖ / (1 - r)) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hf0_r : ‖f 0‖ ≤ r := mem_closedBall_zero_iff.mp (hmaps 0 (mem_ball_self one_pos))
  have hr0 : 0 ≤ r := (norm_nonneg (f 0)).trans hf0_r
  have h4r : 0 < 4 - r := by linarith
  have hseg := norm_iterate_sub_iterate_segment_le hf hr hmaps (mem_ball_self one_pos)
    (closedBall_subset_ball hr (hmaps 0 (mem_ball_self one_pos))) n
  simp only [smul_zero, zero_add, sub_zero, ← Function.iterate_succ_apply f n 0] at hseg
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) • f 0 ∈ ball (0 : E) 1 := fun t ⟨ht0, ht1⟩ ↦ by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact ((mul_le_mul ht1 hf0_r (norm_nonneg _) zero_le_one).trans_eq (one_mul r)).trans_lt hr
  have hint_car := intervalIntegrable_caratheodoryReiffenOn_ball zero_le_one
    (Complex.ofRealCLM.continuous.smul continuous_const).continuousOn
    (continuousOn_const (c := f 0)) hmem
  have hint_le : ∫ t in (0 : ℝ)..1,
      caratheodoryReiffenOn (ball (0 : E) 1) ((t : ℂ) • f 0) (f 0) ≤ ‖f 0‖ / (1 - r) := by
    simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one hint_car
      (intervalIntegrable_const (c := ‖f 0‖ / (1 - r))) fun t ht ↦ by
        have hnorm_t : ‖(t : ℂ) • f 0‖ ≤ r := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact (mul_le_mul ht.2 hf0_r (norm_nonneg _) zero_le_one).trans_eq (one_mul r)
        have h1γ : 1 - r ≤ 1 - ‖(t : ℂ) • f 0‖ := by linarith
        exact (caratheodoryReiffenOn_ball_le_div (hmem t ht) (f 0)).trans (by gcongr)
  exact hseg.trans (mul_le_mul_of_nonneg_left hint_le (pow_nonneg (by positivity) n))

private lemma shrink_ratio_lt {r : ℝ} (hr : r < 1) :
    0 ≤ (3 / (4 - r) : ℝ) ∧ (3 / (4 - r) : ℝ) < 1 :=
  ⟨div_nonneg (by norm_num) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- **Earle–Hamilton fixed-point theorem**: if `E` is a complex Banach space and `f : E → E` is
complex differentiable on `Metric.ball (0 : E) 1` and maps `Metric.ball (0 : E) 1` into
`Metric.closedBall (0 : E) r` for some `r < 1`, then `f` has a unique fixed point in
`Metric.ball (0 : E) 1`. -/
theorem existsUnique_fixedPt_ball_of_differentiableOn {f : E → E} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : E) 1)) (hr : r < 1)
    (hmaps : ∀ y ∈ ball (0 : E) 1, f y ∈ closedBall (0 : E) r) :
    ∃! x : E, x ∈ ball (0 : E) 1 ∧ f x = x := by
  have hr0 : 0 ≤ r :=
    (norm_nonneg (f 0)).trans (mem_closedBall_zero_iff.mp (hmaps 0 (mem_ball_self one_pos)))
  obtain ⟨hθ0, hθ1⟩ := shrink_ratio_lt hr
  have hcauchy : CauchySeq (fun n : ℕ ↦ f^[n] 0) :=
    cauchySeq_of_le_geometric (3 / (4 - r)) (‖f 0‖ / (1 - r)) hθ1 fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev, mul_comm]; exact norm_iterate_succ_zero_sub_le hf hr hmaps n
  obtain ⟨x0, hx0⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hmem_iter : ∀ n : ℕ, f^[n] 0 ∈ closedBall (0 : E) r := fun n ↦ by
    induction n with
    | zero => simpa using hr0
    | succ n hn => rw [Function.iterate_succ_apply']; exact hmaps _ (closedBall_subset_ball hr hn)
  have hx0_ball : x0 ∈ ball (0 : E) 1 := closedBall_subset_ball hr
    (isClosed_closedBall.mem_of_tendsto hx0 (Eventually.of_forall hmem_iter))
  have hfx0 : f x0 = x0 := by
    have h1 := ((hf.differentiableAt (isOpen_ball.mem_nhds hx0_ball)).continuousAt).tendsto.comp hx0
    simp only [Function.comp_def, ← Function.iterate_succ_apply' f] at h1
    exact tendsto_nhds_unique h1 ((tendsto_add_atTop_iff_nat 1).mpr hx0)
  refine ⟨x0, ⟨hx0_ball, hfx0⟩, fun y ⟨hy_ball, hfy⟩ ↦ ?_⟩
  set C : ℝ := ∫ t in (0 : ℝ)..1,
    caratheodoryReiffenOn (ball (0 : E) 1) (((1 - t : ℝ) : ℂ) • x0 + (t : ℂ) • y) (y - x0)
  have hle_n : ∀ n : ℕ, ‖y - x0‖ ≤ (3 / (4 - r)) ^ n * C := fun n ↦ by
    have hseg := norm_iterate_sub_iterate_segment_le hf hr hmaps hx0_ball hy_ball n
    rwa [Function.IsFixedPt.iterate hfy n, Function.IsFixedPt.iterate hfx0 n] at hseg
  have htend : Tendsto (fun n : ℕ ↦ (3 / (4 - r)) ^ n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const C
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_n))

/-- Orbit convergence in the Earle–Hamilton theorem: under the hypotheses of
`Complex.existsUnique_fixedPt_ball_of_differentiableOn`, the iterates `f^[n] x₀` converge to the
unique fixed point `xstar` for every initial point `x₀ ∈ Metric.ball (0 : E) 1`. -/
theorem tendsto_iterate_fixedPt_ball {f : E → E} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : E) 1)) (hr : r < 1)
    (hmaps : ∀ y ∈ ball (0 : E) 1, f y ∈ closedBall (0 : E) r)
    {xstar x₀ : E} (hxstar : xstar ∈ ball (0 : E) 1) (hfxstar : f xstar = xstar)
    (hx₀ : x₀ ∈ ball (0 : E) 1) :
    Tendsto (fun n : ℕ ↦ f^[n] x₀) atTop (𝓝 xstar) := by
  obtain ⟨hθ0, hθ1⟩ := shrink_ratio_lt hr
  set C : ℝ := ∫ t in (0 : ℝ)..1,
    caratheodoryReiffenOn (ball (0 : E) 1) (((1 - t : ℝ) : ℂ) • xstar + (t : ℂ) • x₀) (x₀ - xstar)
  have htend : Tendsto (fun n : ℕ ↦ (3 / (4 - r)) ^ n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend
  have hseg := norm_iterate_sub_iterate_segment_le hf hr hmaps hxstar hx₀ n
  rwa [Function.IsFixedPt.iterate hfxstar n] at hseg

/-- **Scaled-ball Earle–Hamilton fixed-point theorem**: if `E` is a complex Banach space, `0 < R`,
`r < R`, and `f : E → E` is complex differentiable on `Metric.ball c R` mapping `Metric.ball c R`
into `Metric.closedBall c r`, then `f` has a unique fixed point in `Metric.ball c R`. -/
theorem existsUnique_fixedPt_closedBall_subset_ball {f : E → E} {c : E} {R r : ℝ}
    (hR : 0 < R) (hr : r < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hmaps : ∀ y ∈ ball c R, f y ∈ closedBall c r) :
    ∃! x : E, x ∈ ball c R ∧ f x = x := by
  set T : E → E := fun z ↦ c + (R : ℂ) • z
  set S : E → E := fun y ↦ ((R⁻¹ : ℝ) : ℂ) • (y - c)
  have hST : ∀ z : E, S (T z) = z := fun z ↦ by
    dsimp only [S, T]; rw [add_sub_cancel_left, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hR.ne', Complex.ofReal_one, one_smul]
  have hTS : ∀ y : E, T (S y) = y := fun y ↦ by
    dsimp only [S, T]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne',
      Complex.ofReal_one, one_smul, add_sub_cancel]
  have hT_mem : ∀ {z : E}, z ∈ ball (0 : E) 1 → T z ∈ ball c R := fun {z} hz ↦ by
    rw [mem_ball_iff_norm, show T z - c = (R : ℂ) • z by simp [T], norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    simpa [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR
  have hS_mem : ∀ {y : E}, y ∈ ball c R → S y ∈ ball (0 : E) 1 := fun {y} hy ↦ by
    rw [mem_ball_zero_iff, show ‖S y‖ = R⁻¹ * ‖y - c‖ by
      simp [S, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]]
    exact (inv_mul_lt_one₀ hR).mpr (mem_ball_iff_norm.mp hy)
  set g : E → E := fun z ↦ S (f (T z))
  have hg_diff : DifferentiableOn ℂ g (ball (0 : E) 1) :=
    ((differentiable_id.sub_const c).const_smul _).comp_differentiableOn
      (hf.comp ((differentiable_const c).add (differentiable_id.const_smul _)).differentiableOn
        fun _ hz ↦ hT_mem hz)
  have hg_maps : ∀ z ∈ ball (0 : E) 1, g z ∈ closedBall (0 : E) (r / R) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, show ‖g z‖ = ‖f (T z) - c‖ / R by
      simp [g, S, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, inv_mul_eq_div]]
    exact div_le_div_of_nonneg_right (mem_closedBall_iff_norm.mp (hmaps _ (hT_mem hz))) hR.le
  obtain ⟨z0, ⟨hz0_ball, hgz0⟩, hz0_uniq⟩ :=
    existsUnique_fixedPt_ball_of_differentiableOn hg_diff ((div_lt_one hR).mpr hr) hg_maps
  have hfix_equiv : ∀ z : E, g z = z ↔ f (T z) = T z := fun z ↦
    ⟨fun h ↦ by simpa only [g, hTS] using congrArg T h, fun h ↦ by dsimp only [g]; rw [h, hST]⟩
  refine ⟨T z0, ⟨hT_mem hz0_ball, (hfix_equiv z0).mp hgz0⟩, fun x ⟨hx_ball, hfx⟩ ↦ ?_⟩
  simpa only [hTS] using
    congrArg T (hz0_uniq (S x) ⟨hS_mem hx_ball, (hfix_equiv (S x)).mpr (by rwa [hTS])⟩)

end FixedPointTheorem

section Witnesses

open scoped ComplexOrder

/-- Positive witness on `ℂ`: the quadratic map `z ↦ (1 / 4 : ℂ) * z ^ 2 + (1 / 4 : ℂ)` maps
`Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) (1 / 2)` and admits a unique fixed point in
`Metric.ball (0 : ℂ) 1`. -/
theorem existsUnique_fixedPt_quadratic_complex :
    ∃! z : ℂ, z ∈ ball (0 : ℂ) 1 ∧ (1 / 4 : ℂ) * z ^ 2 + (1 / 4 : ℂ) = z := by
  refine existsUnique_fixedPt_ball_of_differentiableOn
    (((differentiable_id.pow 2).const_mul (1 / 4 : ℂ)).add_const (1 / 4 : ℂ)).differentiableOn
    (r := 1 / 2) (by norm_num) fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]; have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
  nlinarith [norm_nonneg z]

/-- Positive non-commutative Banach-algebra witness on `CStarMatrix (Fin 2) (Fin 2) ℂ`: letting
`U` be the `2 × 2` unitary swap matrix, `M ↦ (1 / 3 : ℂ) • (M * M) + (1 / 4 : ℂ) • U` maps
`Metric.ball 0 1` into `Metric.closedBall 0 (7 / 12)` and admits a unique fixed point in
`Metric.ball 0 1`. -/
theorem existsUnique_fixedPt_cstarMatrix :
    let U : CStarMatrix (Fin 2) (Fin 2) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0)
    ∃! M : CStarMatrix (Fin 2) (Fin 2) ℂ,
      M ∈ ball (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) 1 ∧
        (1 / 3 : ℂ) • (M * M) + (1 / 4 : ℂ) • U = M := by
  intro U
  have hU_unitary : star U * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two]
  have hU_norm : ‖U‖ = 1 := by
    have hsq : ‖U‖ * ‖U‖ = 1 := by rw [← CStarRing.norm_star_mul_self, hU_unitary, norm_one]
    nlinarith [norm_nonneg U]
  refine existsUnique_fixedPt_ball_of_differentiableOn
    (((differentiable_id.mul differentiable_id).const_smul (1 / 3 : ℂ)).add_const
      ((1 / 4 : ℂ) • U)).differentiableOn (r := 7 / 12) (by norm_num) fun M hM ↦ ?_
  rw [mem_closedBall_zero_iff]; have hM1 : ‖M‖ < 1 := mem_ball_zero_iff.mp hM
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num,
    show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num, hU_norm]
  nlinarith [norm_nonneg M, norm_mul_le M M]

/-- Sharpness negative witness (non-uniqueness at `r = 1`): on any nontrivial complex normed
space `E`, `id : E → E` is complex differentiable on `Metric.ball (0 : E) 1` and maps
`Metric.ball (0 : E) 1` into `Metric.closedBall (0 : E) 1`, yet fails to have a unique fixed
point in `Metric.ball (0 : E) 1`. -/
theorem not_existsUnique_fixedPt_id_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] :
    DifferentiableOn ℂ (id : E → E) (ball (0 : E) 1) ∧
      (∀ y ∈ ball (0 : E) 1, (id y : E) ∈ closedBall (0 : E) 1) ∧
      ¬ (∃! x : E, x ∈ ball (0 : E) 1 ∧ id x = x) := by
  refine ⟨differentiableOn_id, fun _ hy ↦ ball_subset_closedBall hy, fun ⟨_, _, hx_uniq⟩ ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  set w : E := ((1 / (2 * ‖e‖) : ℝ) : ℂ) • e
  have hw_norm : ‖w‖ = 1 / 2 := by
    have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he
    dsimp only [w]; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp [hepos.ne']
  have hw0 : w = 0 := (hx_uniq w ⟨by rw [mem_ball_zero_iff, hw_norm]; norm_num, rfl⟩).trans
    (hx_uniq 0 ⟨mem_ball_self one_pos, rfl⟩).symm
  rw [hw0, norm_zero] at hw_norm; norm_num at hw_norm

/-- Sharpness negative witness (non-existence at `r = 1`): the disk automorphism
`m z = (z + 1 / 2) / (1 + 1 / 2 * z)` is complex differentiable on `Metric.ball (0 : ℂ) 1` and
maps `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`, yet has no fixed point at all
in `Metric.ball (0 : ℂ) 1`. -/
theorem not_exists_fixedPt_mobius_ball :
    let m : ℂ → ℂ := fun z ↦ (z + (1 / 2 : ℂ)) / (1 + (1 / 2 : ℂ) * z)
    DifferentiableOn ℂ m (ball (0 : ℂ) 1) ∧
      (∀ y ∈ ball (0 : ℂ) 1, m y ∈ closedBall (0 : ℂ) 1) ∧
      ¬ (∃ z : ℂ, z ∈ ball (0 : ℂ) 1 ∧ m z = z) := by
  intro m
  have hden : ∀ z ∈ ball (0 : ℂ) 1, (1 : ℂ) + (1 / 2 : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm : ‖(1 : ℂ)‖ = ‖-((1 / 2 : ℂ) * z)‖ := congrArg norm (by linear_combination h0)
    rw [norm_one, norm_neg, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hnorm; linarith
  refine ⟨fun z hz ↦ ((differentiableAt_id.add_const (1 / 2 : ℂ)).div
    ((differentiableAt_id.const_mul (1 / 2 : ℂ)).const_add (1 : ℂ))
    (hden z hz)).differentiableWithinAt, fun y hy ↦ ?_, fun ⟨z, hz, hfz⟩ ↦ ?_⟩
  · rw [mem_closedBall_zero_iff]
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have hdiff : 0 ≤ ‖1 + (1 / 2 : ℂ) * y‖ ^ 2 - ‖y + (1 / 2 : ℂ)‖ ^ 2 := by
      have hsq : normSq y < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg y]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]; rw [Complex.normSq_apply] at hsq
      simp only [add_re, one_re, mul_re, div_ofNat_re, one_im, div_ofNat_im, add_im, mul_im,
        zero_div, zero_add]; nlinarith
    have hle : ‖y + (1 / 2 : ℂ)‖ ≤ ‖1 + (1 / 2 : ℂ) * y‖ := by
      nlinarith [norm_nonneg (y + (1 / 2 : ℂ)), norm_nonneg (1 + (1 / 2 : ℂ) * y)]
    dsimp only [m]; rw [norm_div, div_le_one (norm_pos_iff.mpr (hden y hy))]; exact hle
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    dsimp only [m] at hfz; rw [div_eq_iff (hden z hz)] at hfz
    have hzn : ‖z‖ ^ 2 = 1 := by
      rw [← norm_pow, show z ^ 2 = 1 by linear_combination -2 * hfz, norm_one]
    nlinarith [norm_nonneg z]

end Witnesses

end Complex

end
