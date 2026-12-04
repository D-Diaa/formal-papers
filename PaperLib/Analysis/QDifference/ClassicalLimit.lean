module

public import PaperLib.Analysis.QDifference.HeunODE
public import PaperLib.Analysis.QDifference.Quadratic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Classical $q = 1 + \varepsilon \to 1$ Differential Limits for Quadratic $q$-Difference Equations

Reusable theory of second-order Taylor expansions of $g((1 + \varepsilon) x)$ and
$g(x / (1 + \varepsilon))$ around $\varepsilon = 0$ over `[RCLike 𝕜]` (`ℝ` and `ℂ`), the limit
ordinary differential equation as $q = 1 + \varepsilon \to 1$, and boundary-coefficient
vanishings characterizing degenerations to confluent, biconfluent, and doubly confluent Heun
differential equations.

## Main declarations

* `QCalculus.taylor_second_order_isLittleO`,
  `QCalculus.taylor_second_order_isBigO_of_contDiffAt`.
* `QCalculus.qShift_mul_taylor_isLittleO`, `QCalculus.qShift_mul_taylor_isBigO_of_contDiffAt`,
  `QCalculus.qShift_div_taylor_isLittleO`, `QCalculus.qShift_div_taylor_isBigO_of_contDiffAt`.
* `QCalculus.tendsto_coeffs_of_scaled_qShift_limits`,
  `QCalculus.tendsto_scaled_qShift_residual`,
  `QCalculus.isLimitHeunODESolOn_of_eventually_qShiftEq`,
  `QCalculus.isLimitHeunODESolOn_of_eventually_isQuadQShiftEqOn`.
* `QCalculus.eq_zero_of_tendsto_half_sum_of_pos_eq_zero`,
  `QCalculus.eq_zero_of_tendsto_half_sum_of_neg_eq_zero`,
  `QCalculus.eq_zero_of_tendsto_diff_div_of_zero`.
* `QCalculus.tendsto_scaled_qShift_exp_witness`,
  `QCalculus.not_isLimitHeunODESolOn_mismatch_witness`.
-/

@[expose] public section

namespace QCalculus

open Filter Metric Asymptotics
open scoped Topology ContDiff

/-! ### Second-Order Taylor Expansions for Multiplicative $q = 1 + \varepsilon$ Shifts -/

section TaylorExpansions

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Second-order Taylor expansion with $o(h^2)$ remainder over `ℝ` or `ℂ`: if `g` is
differentiable on a neighborhood of `x` and `deriv g` is differentiable at `x`, then
$g(x + h) = g(x) + h g'(x) + \frac{1}{2} h^2 g''(x) + o(h^2)$ as $h \to 0$. -/
theorem taylor_second_order_isLittleO {g : 𝕜 → 𝕜} {x : 𝕜}
    (hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y) (hg2 : DifferentiableAt 𝕜 (deriv g) x) :
    (fun h ↦ g (x + h) - (g x + h * deriv g x + h ^ 2 / 2 * deriv (deriv g) x)) =o[𝓝 0]
      (fun h ↦ h ^ 2) := by
  let R : 𝕜 → 𝕜 := fun y ↦
    g y - (g x + (y - x) * deriv g x + (y - x) ^ 2 / 2 * deriv (deriv g) x)
  let R' : 𝕜 → 𝕜 := fun y ↦ deriv g y - deriv g x - (y - x) * deriv (deriv g) x
  have hdiff_poly : ∀ y : 𝕜, HasDerivAt
      (fun z ↦ g x + (z - x) * deriv g x + (z - x) ^ 2 / 2 * deriv (deriv g) x)
      (deriv g x + (y - x) * deriv (deriv g) x) y := fun y ↦ by
    have hz : HasDerivAt (fun z ↦ z - x) 1 y := (hasDerivAt_id y).sub_const x
    have hlin : HasDerivAt (fun z ↦ g x + (z - x) * deriv g x) (deriv g x) y := by
      simpa using ((hz.mul_const (deriv g x)).const_add (g x))
    have hsq : HasDerivAt (fun z ↦ (z - x) ^ 2 / 2 * deriv (deriv g) x)
        ((y - x) * deriv (deriv g) x) y := by
      have hp := ((hz.pow 2).div_const (2 : 𝕜)).mul_const (deriv (deriv g) x)
      refine hp.congr_deriv ?_
      simp only [Nat.cast_ofNat, mul_one]
      ring
    exact hlin.add hsq
  have hR_deriv : ∀ᶠ y in 𝓝 x, HasDerivAt R (R' y) y := by
    filter_upwards [hg1] with y hy
    have hsub := hy.hasDerivAt.sub (hdiff_poly y)
    refine hsub.congr_deriv ?_
    dsimp [R']; ring
  have hR'_o : R' =o[𝓝 x] (fun y ↦ y - x) := by
    have hd2 := hg2.hasDerivAt
    rw [hasDerivAt_iff_isLittleO] at hd2
    exact hd2
  rw [isLittleO_iff] at hR'_o ⊢
  intro c hc
  rcases Metric.mem_nhds_iff.mp (hR_deriv.and (hR'_o hc)) with ⟨r, hr0, hr⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr0, fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hball_sub : closedBall x ‖h‖ ⊆ ball x r :=
    closedBall_subset_ball hh
  have hmem_xh : x + h ∈ closedBall x ‖h‖ :=
    mem_closedBall_iff_norm.mpr (by rw [add_sub_cancel_left])
  have hmvt := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := R) (f' := R') (C := c * ‖h‖)
    (fun y hy ↦ (hr (hball_sub hy)).1.hasDerivWithinAt)
    (fun y hy ↦ by
      have hy_bnd := (hr (hball_sub hy)).2
      have hdist : ‖y - x‖ ≤ ‖h‖ := mem_closedBall_iff_norm.mp hy
      exact hy_bnd.trans (mul_le_mul_of_nonneg_left hdist hc.le))
    (mem_closedBall_self (norm_nonneg h))
    hmem_xh
  have hRx : R x = 0 := by simp [R]
  have hnorm_h : ‖(x + h) - x‖ = ‖h‖ := by simp
  rw [hRx, sub_zero, hnorm_h] at hmvt
  have hR_eq : R (x + h) =
      g (x + h) - (g x + h * deriv g x + h ^ 2 / 2 * deriv (deriv g) x) := by
    simp [R]
  rw [← hR_eq]
  calc
    ‖R (x + h)‖ ≤ c * ‖h‖ * ‖h‖ := hmvt
    _ = c * ‖h ^ 2‖ := by rw [norm_pow]; ring

/-- Second-order Taylor expansion with $O(h^3)$ remainder for $C^3$ functions over `ℝ` or `ℂ`:
if `ContDiffAt 𝕜 3 g x`, then
$g(x + h) = g(x) + h g'(x) + \frac{1}{2} h^2 g''(x) + O(h^3)$ as $h \to 0$. -/
theorem taylor_second_order_isBigO_of_contDiffAt {g : 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 3 g x) :
    (fun h ↦ g (x + h) - (g x + h * deriv g x + h ^ 2 / 2 * deriv (deriv g) x)) =O[𝓝 0]
      (fun h ↦ h ^ 3) := by
  obtain ⟨u, huo, hxu, hgu⟩ := hg.contDiffOn' (le_refl (3 : ℕ∞ω)) (by simp)
  rcases Metric.isOpen_iff.mp huo x hxu with ⟨r₀, hr₀_pos, hr₀_sub⟩
  have hgu' : ContDiffOn 𝕜 3 g (ball x r₀) :=
    hgu.mono fun z hz ↦ ⟨Or.inr (Set.mem_univ z), hr₀_sub hz⟩
  have hg1_cd : ContDiffOn 𝕜 (2 : ℕ) (deriv g) (ball x r₀) :=
    hgu'.deriv_of_isOpen isOpen_ball (by norm_num)
  have hg2_cd : ContDiffOn 𝕜 (1 : ℕ) (deriv (deriv g)) (ball x r₀) :=
    hg1_cd.deriv_of_isOpen isOpen_ball (by norm_num)
  have hg3_cd : ContDiffOn 𝕜 (0 : ℕ) (deriv (deriv (deriv g))) (ball x r₀) :=
    hg2_cd.deriv_of_isOpen isOpen_ball (by norm_num)
  have hg3_cont : ContinuousOn (deriv (deriv (deriv g))) (closedBall x (r₀ / 2)) :=
    hg3_cd.continuousOn.mono (closedBall_subset_ball (by linarith))
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (r₀ / 2)).exists_bound_of_continuousOn hg3_cont
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM x (mem_closedBall_self (by linarith)))
  have hdiff0 : ∀ z ∈ ball x r₀, DifferentiableAt 𝕜 g z := fun z hz ↦
    (hgu'.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hdiff1 : ∀ z ∈ ball x r₀, DifferentiableAt 𝕜 (deriv g) z := fun z hz ↦
    (hg1_cd.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hdiff2 : ∀ z ∈ ball x r₀, DifferentiableAt 𝕜 (deriv (deriv g)) z := fun z hz ↦
    (hg2_cd.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  let R : 𝕜 → 𝕜 := fun y ↦
    g y - (g x + (y - x) * deriv g x + (y - x) ^ 2 / 2 * deriv (deriv g) x)
  let R' : 𝕜 → 𝕜 := fun y ↦ deriv g y - deriv g x - (y - x) * deriv (deriv g) x
  have hR_deriv : ∀ y ∈ ball x r₀, HasDerivAt R (R' y) y := fun y hy ↦ by
    have hlin : HasDerivAt (fun z ↦ g x + (z - x) * deriv g x) (deriv g x) y := by
      simpa using (((hasDerivAt_id y).sub_const x).mul_const (deriv g x)).const_add (g x)
    have hsq : HasDerivAt (fun z ↦ (z - x) ^ 2 / 2 * deriv (deriv g) x)
        ((y - x) * deriv (deriv g) x) y := by
      refine (((((hasDerivAt_id y).sub_const x).pow 2).div_const 2).mul_const
        (deriv (deriv g) x)).congr_deriv ?_
      simp only [Nat.cast_ofNat, mul_one, id_eq]; ring
    exact ((hdiff0 y hy).hasDerivAt.sub (hlin.add hsq)).congr_deriv (by dsimp [R']; ring)
  have hR'_deriv : ∀ y ∈ ball x r₀, HasDerivAt R' (deriv (deriv g) y - deriv (deriv g) x) y :=
    fun y hy ↦ by
      have hlin : HasDerivAt (fun z ↦ deriv g x + (z - x) * deriv (deriv g) x)
          (deriv (deriv g) x) y := by
        simpa using
          (((hasDerivAt_id y).sub_const x).mul_const (deriv (deriv g) x)).const_add (deriv g x)
      have hsub : R' = fun z ↦ deriv g z - (deriv g x + (z - x) * deriv (deriv g) x) := by
        ext z; dsimp [R']; ring
      rw [hsub]
      exact (hdiff1 y hy).hasDerivAt.sub hlin
  have hR'_bnd : ∀ y ∈ closedBall x (r₀ / 2), ‖R' y‖ ≤ M * ‖y - x‖ ^ 2 := fun y hy ↦ by
    have hsub : closedBall x ‖y - x‖ ⊆ closedBall x (r₀ / 2) :=
      closedBall_subset_closedBall (mem_closedBall_iff_norm.mp hy)
    have hsub_ball : closedBall x ‖y - x‖ ⊆ ball x r₀ :=
      hsub.trans (closedBall_subset_ball (by linarith))
    have hg2_bnd : ∀ z ∈ closedBall x ‖y - x‖, ‖deriv (deriv g) z - deriv (deriv g) x‖ ≤
        M * ‖y - x‖ := fun z hz ↦ by
      have hsubz : closedBall x ‖z - x‖ ⊆ closedBall x (r₀ / 2) :=
        closedBall_subset_closedBall ((mem_closedBall_iff_norm.mp hz).trans
          (mem_closedBall_iff_norm.mp hy))
      have hmvt2 := (convex_closedBall x ‖z - x‖).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := deriv (deriv g)) (f' := deriv (deriv (deriv g))) (C := M)
        (fun w hw ↦
          (hdiff2 w (closedBall_subset_ball (by linarith) (hsubz hw))).hasDerivAt.hasDerivWithinAt)
        (fun w hw ↦ hM w (hsubz hw))
        (mem_closedBall_self (norm_nonneg _))
        (mem_closedBall_iff_norm.mpr (le_refl _))
      have hle : ‖z - x‖ ≤ ‖y - x‖ := mem_closedBall_iff_norm.mp hz
      exact hmvt2.trans (mul_le_mul_of_nonneg_left hle hM0)
    have hmvt1 := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := R') (f' := fun z ↦ deriv (deriv g) z - deriv (deriv g) x) (C := M * ‖y - x‖)
      (fun z hz ↦ (hR'_deriv z (hsub_ball hz)).hasDerivWithinAt)
      hg2_bnd
      (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.mpr (le_refl _))
    have hR'x : R' x = 0 := by simp [R']
    rw [hR'x, sub_zero] at hmvt1
    simpa [sq, mul_assoc] using hmvt1
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨r₀ / 2, by positivity, fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hsub : closedBall x ‖h‖ ⊆ closedBall x (r₀ / 2) := closedBall_subset_closedBall hh.le
  have hsub_ball : closedBall x ‖h‖ ⊆ ball x r₀ :=
    hsub.trans (closedBall_subset_ball (by linarith))
  have hmvt := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := R) (f' := R') (C := M * ‖h‖ ^ 2)
    (fun y hy ↦ (hR_deriv y (hsub_ball hy)).hasDerivWithinAt)
    (fun y hy ↦ by
      have hle : ‖y - x‖ ≤ ‖h‖ := mem_closedBall_iff_norm.mp hy
      exact (hR'_bnd y (hsub hy)).trans (mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [norm_nonneg (y - x), norm_nonneg h]) hle) hM0))
    (mem_closedBall_self (norm_nonneg h))
    (mem_closedBall_iff_norm.mpr (by rw [add_sub_cancel_left]))
  have hRx : R x = 0 := by simp [R]
  have hR_eq : R (x + h) =
      g (x + h) - (g x + h * deriv g x + h ^ 2 / 2 * deriv (deriv g) x) := by
    simp [R]
  rw [hRx, sub_zero, show ‖(x + h) - x‖ = ‖h‖ by simp] at hmvt
  rw [← hR_eq]
  calc
    ‖R (x + h)‖ ≤ M * ‖h‖ ^ 2 * ‖h‖ := hmvt
    _ = M * ‖h ^ 3‖ := by rw [norm_pow]; ring

/-- Multiplicative forward shift Taylor expansion at $q = 1 + \varepsilon$:
$g((1 + \varepsilon) x) = g(x) + \varepsilon x g'(x) + \frac{\varepsilon^2 x^2}{2} g''(x) +
o(\varepsilon^2)$. -/
theorem qShift_mul_taylor_isLittleO {g : 𝕜 → 𝕜} (x : 𝕜)
    (hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y) (hg2 : DifferentiableAt 𝕜 (deriv g) x) :
    (fun ε : 𝕜 ↦ g ((1 + ε) * x) -
        (g x + ε * x * deriv g x + ε ^ 2 * x ^ 2 / 2 * deriv (deriv g) x)) =o[𝓝 0]
      (fun ε ↦ ε ^ 2) := by
  have hmap : Tendsto (fun ε : 𝕜 ↦ ε * x) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : 𝕜 ↦ ε * x) 0 := continuousAt_id.mul_const x
    simpa only [zero_mul] using hcont.tendsto
  have hcomp := (taylor_second_order_isLittleO hg1 hg2).comp_tendsto hmap
  have hrew : (fun ε : 𝕜 ↦ g ((1 + ε) * x) -
      (g x + ε * x * deriv g x + ε ^ 2 * x ^ 2 / 2 * deriv (deriv g) x)) =
      (fun h ↦ g (x + h) - (g x + h * deriv g x + h ^ 2 / 2 * deriv (deriv g) x)) ∘
        (fun ε : 𝕜 ↦ ε * x) := by
    ext ε; dsimp only [Function.comp_apply]; ring_nf
  rw [hrew]
  refine hcomp.trans_isBigO ?_
  refine Asymptotics.IsBigO.of_bound (‖x‖ ^ 2) (Eventually.of_forall fun ε ↦ ?_)
  rw [Function.comp_apply, norm_pow, norm_mul, mul_pow, mul_comm (‖ε‖ ^ 2), norm_pow]

/-- Multiplicative forward shift Taylor expansion with $O(\varepsilon^3)$ remainder when `g` is
$C^3$ at `x`. -/
theorem qShift_mul_taylor_isBigO_of_contDiffAt {g : 𝕜 → 𝕜} (x : 𝕜)
    (hg : ContDiffAt 𝕜 3 g x) :
    (fun ε : 𝕜 ↦ g ((1 + ε) * x) -
        (g x + ε * x * deriv g x + ε ^ 2 * x ^ 2 / 2 * deriv (deriv g) x)) =O[𝓝 0]
      (fun ε ↦ ε ^ 3) := by
  have hmap : Tendsto (fun ε : 𝕜 ↦ ε * x) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : 𝕜 ↦ ε * x) 0 := continuousAt_id.mul_const x
    simpa only [zero_mul] using hcont.tendsto
  have hcomp := (taylor_second_order_isBigO_of_contDiffAt hg).comp_tendsto hmap
  have hrew : (fun ε : 𝕜 ↦ g ((1 + ε) * x) -
      (g x + ε * x * deriv g x + ε ^ 2 * x ^ 2 / 2 * deriv (deriv g) x)) =
      (fun h ↦ g (x + h) - (g x + h * deriv g x + h ^ 2 / 2 * deriv (deriv g) x)) ∘
        (fun ε : 𝕜 ↦ ε * x) := by
    ext ε; dsimp only [Function.comp_apply]; ring_nf
  rw [hrew]
  refine hcomp.trans ?_
  refine Asymptotics.IsBigO.of_bound (‖x‖ ^ 3) (Eventually.of_forall fun ε ↦ ?_)
  rw [Function.comp_apply, norm_pow, norm_mul, mul_pow, mul_comm (‖ε‖ ^ 3), norm_pow]

private lemma inv_shift_step_isBigO (x : 𝕜) :
    (fun ε : 𝕜 ↦ x / (1 + ε) - x) =O[𝓝 0] (fun ε ↦ ε) := by
  have h1 : ∀ᶠ ε in 𝓝 (0 : 𝕜), (1 : ℝ) / 2 ≤ ‖(1 : 𝕜) + ε‖ := by
    have hcont : Tendsto (fun ε : 𝕜 ↦ ‖(1 : 𝕜) + ε‖) (𝓝 0) (𝓝 ‖(1 : 𝕜) + 0‖) :=
      (continuousAt_const.add continuousAt_id).norm.tendsto
    exact (hcont.eventually (lt_mem_nhds (by simp; norm_num))).mono fun _ h ↦ h.le
  refine Asymptotics.IsBigO.of_bound (2 * ‖x‖) ?_
  filter_upwards [h1] with ε hε
  have hne : 1 + ε ≠ 0 := fun h ↦ by
    have : ‖1 + ε‖ = 0 := by simp [h]
    linarith
  have hrew : x / (1 + ε) - x = (-ε * x) / (1 + ε) := by
    field_simp [hne]; ring
  rw [hrew, norm_div, norm_mul, norm_neg, div_le_iff₀ (by linarith)]
  calc
    ‖ε‖ * ‖x‖ ≤ 2 * ‖x‖ * ‖ε‖ * ((1 / 2 : ℝ)) := by ring_nf; rfl
    _ ≤ 2 * ‖x‖ * ‖ε‖ * ‖1 + ε‖ := by gcongr

private lemma inv_shift_diff_cubic_isBigO (x : 𝕜) :
    (fun ε : 𝕜 ↦ (x / (1 + ε) - x) - (-ε + ε ^ 2) * x) =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  have h1 : ∀ᶠ ε in 𝓝 (0 : 𝕜), (1 : ℝ) / 2 ≤ ‖(1 : 𝕜) + ε‖ := by
    have hcont : Tendsto (fun ε : 𝕜 ↦ ‖(1 : 𝕜) + ε‖) (𝓝 0) (𝓝 ‖(1 : 𝕜) + 0‖) :=
      (continuousAt_const.add continuousAt_id).norm.tendsto
    exact (hcont.eventually (lt_mem_nhds (by simp; norm_num))).mono fun _ h ↦ h.le
  refine Asymptotics.IsBigO.of_bound (2 * ‖x‖) ?_
  filter_upwards [h1] with ε hε
  have hne : 1 + ε ≠ 0 := fun h ↦ by
    have : ‖1 + ε‖ = 0 := by simp [h]
    linarith
  have hrew : (x / (1 + ε) - x) - (-ε + ε ^ 2) * x = (-ε ^ 3 * x) / (1 + ε) := by
    field_simp [hne]; ring
  rw [hrew, norm_div, norm_mul, norm_neg, div_le_iff₀ (by linarith)]
  calc
    ‖ε ^ 3‖ * ‖x‖ ≤ 2 * ‖x‖ * ‖ε ^ 3‖ * ((1 / 2 : ℝ)) := by ring_nf; rfl
    _ ≤ 2 * ‖x‖ * ‖ε ^ 3‖ * ‖1 + ε‖ := by gcongr

private lemma inv_shift_sq_cubic_isBigO (x : 𝕜) :
    (fun ε : 𝕜 ↦ (x / (1 + ε) - x) ^ 2 / 2 - ε ^ 2 * x ^ 2 / 2) =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  have h1 : ∀ᶠ ε in 𝓝 (0 : 𝕜), (1 : ℝ) / 2 ≤ ‖(1 : 𝕜) + ε‖ ∧ ‖ε‖ ≤ 1 := by
    have hcont : Tendsto (fun ε : 𝕜 ↦ ‖(1 : 𝕜) + ε‖) (𝓝 0) (𝓝 ‖(1 : 𝕜) + 0‖) :=
      (continuousAt_const.add continuousAt_id).norm.tendsto
    have he1 : ∀ᶠ ε in 𝓝 (0 : 𝕜), (1 : ℝ) / 2 ≤ ‖(1 : 𝕜) + ε‖ :=
      (hcont.eventually (lt_mem_nhds (by simp; norm_num))).mono fun _ h ↦ h.le
    have he2 : ∀ᶠ ε in 𝓝 (0 : 𝕜), ‖ε‖ ≤ 1 :=
      Filter.Eventually.mono (Metric.ball_mem_nhds (0 : 𝕜) zero_lt_one)
        fun _ h ↦ (mem_ball_zero_iff.mp h).le
    exact he1.and he2
  refine Asymptotics.IsBigO.of_bound (6 * ‖x‖ ^ 2) ?_
  filter_upwards [h1] with ε ⟨hε, hε1⟩
  have hne : 1 + ε ≠ 0 := fun h ↦ by
    have : ‖1 + ε‖ = 0 := by simp [h]
    linarith
  have hrew : (x / (1 + ε) - x) ^ 2 / 2 - ε ^ 2 * x ^ 2 / 2 =
      (-(2 + ε) * x ^ 2 * ε ^ 3) / (2 * (1 + ε) ^ 2) := by
    field_simp [hne]; ring
  have hnum : ‖-(2 + ε)‖ ≤ 3 := by
    calc
      ‖-(2 + ε)‖ = ‖(2 : 𝕜) + ε‖ := norm_neg _
      _ ≤ ‖(2 : 𝕜)‖ + ‖ε‖ := norm_add_le _ _
      _ ≤ 2 + 1 := by simp [hε1]
      _ = 3 := by norm_num
  have hden : (1 / 2 : ℝ) ≤ ‖2 * (1 + ε) ^ 2‖ := by
    rw [norm_mul, norm_pow, RCLike.norm_ofNat]
    nlinarith [sq_nonneg ‖1 + ε‖]
  rw [hrew, norm_div, norm_mul, norm_mul, norm_pow, div_le_iff₀ (by linarith)]
  calc
    ‖-(2 + ε)‖ * ‖x‖ ^ 2 * ‖ε ^ 3‖ ≤ 3 * ‖x‖ ^ 2 * ‖ε ^ 3‖ := by gcongr
    _ = 6 * ‖x‖ ^ 2 * ‖ε ^ 3‖ * (1 / 2) := by ring
    _ ≤ 6 * ‖x‖ ^ 2 * ‖ε ^ 3‖ * ‖2 * (1 + ε) ^ 2‖ := by gcongr

/-- Multiplicative inverse shift Taylor expansion at $q = 1 + \varepsilon$:
$g(x / (1 + \varepsilon)) = g(x) + (-\varepsilon + \varepsilon^2) x g'(x) +
\frac{\varepsilon^2 x^2}{2} g''(x) + o(\varepsilon^2)$. -/
theorem qShift_div_taylor_isLittleO {g : 𝕜 → 𝕜} (x : 𝕜)
    (hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y) (hg2 : DifferentiableAt 𝕜 (deriv g) x) :
    (fun ε : 𝕜 ↦ g (x / (1 + ε)) -
        (g x + (-ε + ε ^ 2) * x * deriv g x + ε ^ 2 * x ^ 2 / 2 * deriv (deriv g) x)) =o[𝓝 0]
      (fun ε ↦ ε ^ 2) := by
  have hmap : Tendsto (fun ε : 𝕜 ↦ x / (1 + ε) - x) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : 𝕜 ↦ x / (1 + ε) - x) 0 :=
      ((continuousAt_const : ContinuousAt (fun _ : 𝕜 ↦ x) 0).div
        ((continuousAt_const : ContinuousAt (fun _ : 𝕜 ↦ (1 : 𝕜)) 0).add continuousAt_id)
        (by norm_num)).sub (continuousAt_const : ContinuousAt (fun _ : 𝕜 ↦ x) 0)
    simpa only [add_zero, div_one, sub_self] using hcont.tendsto
  have hcomp := (taylor_second_order_isLittleO hg1 hg2).comp_tendsto hmap
  have hsq_bigO : (fun ε : 𝕜 ↦ (x / (1 + ε) - x) ^ 2) =O[𝓝 0] (fun ε ↦ ε ^ 2) :=
    (inv_shift_step_isBigO x).pow 2
  have hmain : (fun ε : 𝕜 ↦ g (x / (1 + ε)) - (g x + (x / (1 + ε) - x) * deriv g x +
      (x / (1 + ε) - x) ^ 2 / 2 * deriv (deriv g) x)) =o[𝓝 0] (fun ε ↦ ε ^ 2) := by
    have heq : (fun ε : 𝕜 ↦ g (x / (1 + ε)) - (g x + (x / (1 + ε) - x) * deriv g x +
        (x / (1 + ε) - x) ^ 2 / 2 * deriv (deriv g) x)) =
        (fun h ↦ g (x + h) - (g x + h * deriv g x + h ^ 2 / 2 * deriv (deriv g) x)) ∘
          (fun ε : 𝕜 ↦ x / (1 + ε) - x) := by
      ext ε; simp
    rw [heq]
    exact hcomp.trans_isBigO hsq_bigO
  have hcub_o : (fun ε : 𝕜 ↦ ε ^ 3) =o[𝓝 0] (fun ε ↦ ε ^ 2) := by
    refine isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) hc] with ε hε
    rw [mem_ball_zero_iff] at hε
    rw [norm_pow, norm_pow, show ‖ε‖ ^ 3 = ‖ε‖ * ‖ε‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hε.le (by positivity)
  have hd1 : (fun ε : 𝕜 ↦ ((x / (1 + ε) - x) - (-ε + ε ^ 2) * x) * deriv g x) =o[𝓝 0]
      (fun ε ↦ ε ^ 2) :=
    (((inv_shift_diff_cubic_isBigO x).const_mul_left (deriv g x)).congr_left fun ε ↦
      mul_comm _ _).trans_isLittleO hcub_o
  have hd2 : (fun ε : 𝕜 ↦ ((x / (1 + ε) - x) ^ 2 / 2 - ε ^ 2 * x ^ 2 / 2) *
      deriv (deriv g) x) =o[𝓝 0] (fun ε ↦ ε ^ 2) :=
    (((inv_shift_sq_cubic_isBigO x).const_mul_left (deriv (deriv g) x)).congr_left fun ε ↦
      mul_comm _ _).trans_isLittleO hcub_o
  have hcomb := (hmain.add hd1).add hd2
  refine hcomb.congr_left fun ε ↦ ?_
  ring

/-- Multiplicative inverse shift Taylor expansion with $O(\varepsilon^3)$ remainder when `g` is
$C^3$ at `x`. -/
theorem qShift_div_taylor_isBigO_of_contDiffAt {g : 𝕜 → 𝕜} (x : 𝕜)
    (hg : ContDiffAt 𝕜 3 g x) :
    (fun ε : 𝕜 ↦ g (x / (1 + ε)) -
        (g x + (-ε + ε ^ 2) * x * deriv g x + ε ^ 2 * x ^ 2 / 2 * deriv (deriv g) x)) =O[𝓝 0]
      (fun ε ↦ ε ^ 3) := by
  have hmap : Tendsto (fun ε : 𝕜 ↦ x / (1 + ε) - x) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : 𝕜 ↦ x / (1 + ε) - x) 0 :=
      ((continuousAt_const : ContinuousAt (fun _ : 𝕜 ↦ x) 0).div
        ((continuousAt_const : ContinuousAt (fun _ : 𝕜 ↦ (1 : 𝕜)) 0).add continuousAt_id)
        (by norm_num)).sub (continuousAt_const : ContinuousAt (fun _ : 𝕜 ↦ x) 0)
    simpa only [add_zero, div_one, sub_self] using hcont.tendsto
  have hcomp := (taylor_second_order_isBigO_of_contDiffAt hg).comp_tendsto hmap
  have hcub_bigO : (fun ε : 𝕜 ↦ (x / (1 + ε) - x) ^ 3) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
    (inv_shift_step_isBigO x).pow 3
  have hmain : (fun ε : 𝕜 ↦ g (x / (1 + ε)) - (g x + (x / (1 + ε) - x) * deriv g x +
      (x / (1 + ε) - x) ^ 2 / 2 * deriv (deriv g) x)) =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
    have heq : (fun ε : 𝕜 ↦ g (x / (1 + ε)) - (g x + (x / (1 + ε) - x) * deriv g x +
        (x / (1 + ε) - x) ^ 2 / 2 * deriv (deriv g) x)) =
        (fun h ↦ g (x + h) - (g x + h * deriv g x + h ^ 2 / 2 * deriv (deriv g) x)) ∘
          (fun ε : 𝕜 ↦ x / (1 + ε) - x) := by
      ext ε; simp
    rw [heq]
    exact hcomp.trans hcub_bigO
  have hd1 : (fun ε : 𝕜 ↦ ((x / (1 + ε) - x) - (-ε + ε ^ 2) * x) * deriv g x) =O[𝓝 0]
      (fun ε ↦ ε ^ 3) :=
    ((inv_shift_diff_cubic_isBigO x).const_mul_left (deriv g x)).congr_left fun ε ↦ mul_comm _ _
  have hd2 : (fun ε : 𝕜 ↦ ((x / (1 + ε) - x) ^ 2 / 2 - ε ^ 2 * x ^ 2 / 2) *
      deriv (deriv g) x) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
    ((inv_shift_sq_cubic_isBigO x).const_mul_left (deriv (deriv g) x)).congr_left fun ε ↦
      mul_comm _ _
  exact ((hmain.add hd1).add hd2).congr_left fun ε ↦ by ring

end TaylorExpansions

/-! ### Classical Differential Limit and Boundary Coefficient Vanishings -/

section DifferentialLimit

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Coefficient limits deduced from the three normalized $\varepsilon$-quotient limits:
`aₚ → b`, `aₘ → b`, and `a₀ → -2 * b` as `ε → 0` along `𝓝[≠] 0`. -/
theorem tendsto_coeffs_of_scaled_qShift_limits {aₘ aₚ a₀ : 𝕜 → 𝕜} {b₀ b₁ b : 𝕜}
    (h0 : Tendsto (fun ε ↦ (aₘ ε + aₚ ε + a₀ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₀))
    (h1 : Tendsto (fun ε ↦ (aₚ ε - aₘ ε) / ε) (𝓝[≠] 0) (𝓝 b₁))
    (h2 : Tendsto (fun ε ↦ (aₚ ε + aₘ ε) / 2) (𝓝[≠] 0) (𝓝 b)) :
    Tendsto aₚ (𝓝[≠] 0) (𝓝 b) ∧ Tendsto aₘ (𝓝[≠] 0) (𝓝 b) ∧
      Tendsto a₀ (𝓝[≠] 0) (𝓝 (-2 * b)) := by
  have heps : Tendsto (fun ε : 𝕜 ↦ ε) (𝓝[≠] 0) (𝓝 0) :=
    continuous_id.continuousWithinAt
  have hdiff : Tendsto (fun ε ↦ aₚ ε - aₘ ε) (𝓝[≠] 0) (𝓝 0) := by
    have hm := heps.mul h1
    rw [zero_mul] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [mul_div_cancel₀ _ hε]
  have hsum : Tendsto (fun ε ↦ aₚ ε + aₘ ε) (𝓝[≠] 0) (𝓝 (2 * b)) := by
    have hm := (tendsto_const_nhds (x := (2 : 𝕜))).mul h2
    refine hm.congr fun ε ↦ by ring
  have hap : Tendsto aₚ (𝓝[≠] 0) (𝓝 b) := by
    have ha := (hsum.add hdiff).div_const 2
    rw [add_zero, show (2 * b) / 2 = b by ring] at ha
    exact ha.congr fun ε ↦ by ring
  have ham : Tendsto aₘ (𝓝[≠] 0) (𝓝 b) := by
    have ha := (hsum.sub hdiff).div_const 2
    rw [sub_zero, show (2 * b) / 2 = b by ring] at ha
    exact ha.congr fun ε ↦ by ring
  have htot : Tendsto (fun ε ↦ aₘ ε + aₚ ε + a₀ ε) (𝓝[≠] 0) (𝓝 0) := by
    have hm := (heps.pow 2).mul h0
    rw [zero_pow two_ne_zero, zero_mul] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hε)]
  have ha0 : Tendsto a₀ (𝓝[≠] 0) (𝓝 (-2 * b)) := by
    have hs := htot.sub (ham.add hap)
    rw [show (0 : 𝕜) - (b + b) = -2 * b by ring] at hs
    exact hs.congr fun ε ↦ by ring
  exact ⟨hap, ham, ha0⟩

/-- Convergence of the $\varepsilon^{-2}$-scaled quadratic $q$-difference residual at
$q = 1 + \varepsilon$ to the limit ODE expression
$$x^2 (b_2 x^2 + b_1 x + b_0) g''(x) +
x \bigl((b_{2,1} + b_2) x^2 + (b_{1,1} + b_1) x + (b_{0,1} + b_0)\bigr) g'(x) +
(b_{2,0} x^2 + b_{1,0} x + b_{0,0}) g(x).$$ -/
theorem tendsto_scaled_qShift_residual
    {aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀ : 𝕜 → 𝕜}
    {b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : 𝕜}
    (hm2_0 : Tendsto (fun ε ↦ (aₘ₂ ε + aₚ₂ ε + a₀₂ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₂₀))
    (hm1_0 : Tendsto (fun ε ↦ (aₘ₁ ε + aₚ₁ ε + a₀₁ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₁₀))
    (hm0_0 : Tendsto (fun ε ↦ (aₘ₀ ε + aₚ₀ ε + a₀₀ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₀₀))
    (hm2_1 : Tendsto (fun ε ↦ (aₚ₂ ε - aₘ₂ ε) / ε) (𝓝[≠] 0) (𝓝 b₂₁))
    (hm1_1 : Tendsto (fun ε ↦ (aₚ₁ ε - aₘ₁ ε) / ε) (𝓝[≠] 0) (𝓝 b₁₁))
    (hm0_1 : Tendsto (fun ε ↦ (aₚ₀ ε - aₘ₀ ε) / ε) (𝓝[≠] 0) (𝓝 b₀₁))
    (hm2_2 : Tendsto (fun ε ↦ (aₚ₂ ε + aₘ₂ ε) / 2) (𝓝[≠] 0) (𝓝 b₂))
    (hm1_2 : Tendsto (fun ε ↦ (aₚ₁ ε + aₘ₁ ε) / 2) (𝓝[≠] 0) (𝓝 b₁))
    (hm0_2 : Tendsto (fun ε ↦ (aₚ₀ ε + aₘ₀ ε) / 2) (𝓝[≠] 0) (𝓝 b₀))
    {g : 𝕜 → 𝕜} {x : 𝕜}
    (hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y) (hg2 : DifferentiableAt 𝕜 (deriv g) x) :
    Tendsto
      (fun ε : 𝕜 ↦
        ((aₘ₂ ε * x ^ 2 + aₘ₁ ε * x + aₘ₀ ε) * g (x / (1 + ε)) +
          (aₚ₂ ε * x ^ 2 + aₚ₁ ε * x + aₚ₀ ε) * g ((1 + ε) * x) +
          (a₀₂ ε * x ^ 2 + a₀₁ ε * x + a₀₀ ε) * g x) / ε ^ 2)
      (𝓝[≠] 0)
      (𝓝 (x ^ 2 * (b₂ * x ^ 2 + b₁ * x + b₀) * deriv (deriv g) x +
          x * ((b₂₁ + b₂) * x ^ 2 + (b₁₁ + b₁) * x + (b₀₁ + b₀)) * deriv g x +
          (b₂₀ * x ^ 2 + b₁₀ * x + b₀₀) * g x)) := by
  obtain ⟨hp2, hm2, _⟩ := tendsto_coeffs_of_scaled_qShift_limits hm2_0 hm2_1 hm2_2
  obtain ⟨hp1, hm1, _⟩ := tendsto_coeffs_of_scaled_qShift_limits hm1_0 hm1_1 hm1_2
  obtain ⟨hp0, hm0, _⟩ := tendsto_coeffs_of_scaled_qShift_limits hm0_0 hm0_1 hm0_2
  let rPos : 𝕜 → 𝕜 := fun ε ↦
    g ((1 + ε) * x) - (g x + ε * x * deriv g x + ε ^ 2 * x ^ 2 / 2 * deriv (deriv g) x)
  let rNeg : 𝕜 → 𝕜 := fun ε ↦
    g (x / (1 + ε)) - (g x + (-ε + ε ^ 2) * x * deriv g x + ε ^ 2 * x ^ 2 / 2 * deriv (deriv g) x)
  have hrPos : Tendsto (fun ε ↦ rPos ε / ε ^ 2) (𝓝[≠] 0) (𝓝 0) :=
    ((qShift_mul_taylor_isLittleO x hg1 hg2).tendsto_div_nhds_zero).mono_left nhdsWithin_le_nhds
  have hrNeg : Tendsto (fun ε ↦ rNeg ε / ε ^ 2) (𝓝[≠] 0) (𝓝 0) :=
    ((qShift_div_taylor_isLittleO x hg1 hg2).tendsto_div_nhds_zero).mono_left nhdsWithin_le_nhds
  have hPpos : Tendsto (fun ε ↦ aₚ₂ ε * x ^ 2 + aₚ₁ ε * x + aₚ₀ ε) (𝓝[≠] 0)
      (𝓝 (b₂ * x ^ 2 + b₁ * x + b₀)) :=
    ((hp2.mul tendsto_const_nhds).add (hp1.mul tendsto_const_nhds)).add hp0
  have hPneg : Tendsto (fun ε ↦ aₘ₂ ε * x ^ 2 + aₘ₁ ε * x + aₘ₀ ε) (𝓝[≠] 0)
      (𝓝 (b₂ * x ^ 2 + b₁ * x + b₀)) :=
    ((hm2.mul tendsto_const_nhds).add (hm1.mul tendsto_const_nhds)).add hm0
  have hcoef2 : Tendsto
      (fun ε ↦ x ^ 2 * ((aₚ₂ ε + aₘ₂ ε) / 2 * x ^ 2 + (aₚ₁ ε + aₘ₁ ε) / 2 * x +
        (aₚ₀ ε + aₘ₀ ε) / 2) * deriv (deriv g) x)
      (𝓝[≠] 0) (𝓝 (x ^ 2 * (b₂ * x ^ 2 + b₁ * x + b₀) * deriv (deriv g) x)) :=
    (tendsto_const_nhds.mul (((hm2_2.mul tendsto_const_nhds).add
      (hm1_2.mul tendsto_const_nhds)).add hm0_2)).mul tendsto_const_nhds
  have hcoef1 : Tendsto
      (fun ε ↦ x * (((aₚ₂ ε - aₘ₂ ε) / ε + aₘ₂ ε) * x ^ 2 +
        ((aₚ₁ ε - aₘ₁ ε) / ε + aₘ₁ ε) * x + ((aₚ₀ ε - aₘ₀ ε) / ε + aₘ₀ ε)) * deriv g x)
      (𝓝[≠] 0) (𝓝 (x * ((b₂₁ + b₂) * x ^ 2 + (b₁₁ + b₁) * x + (b₀₁ + b₀)) * deriv g x)) :=
    (tendsto_const_nhds.mul ((((hm2_1.add hm2).mul tendsto_const_nhds).add
      ((hm1_1.add hm1).mul tendsto_const_nhds)).add (hm0_1.add hm0))).mul tendsto_const_nhds
  have hcoef0 : Tendsto
      (fun ε ↦ ((aₘ₂ ε + aₚ₂ ε + a₀₂ ε) / ε ^ 2 * x ^ 2 +
        (aₘ₁ ε + aₚ₁ ε + a₀₁ ε) / ε ^ 2 * x +
        (aₘ₀ ε + aₚ₀ ε + a₀₀ ε) / ε ^ 2) * g x)
      (𝓝[≠] 0) (𝓝 ((b₂₀ * x ^ 2 + b₁₀ * x + b₀₀) * g x)) :=
    (((hm2_0.mul tendsto_const_nhds).add (hm1_0.mul tendsto_const_nhds)).add hm0_0).mul
      tendsto_const_nhds
  have hrem : Tendsto
      (fun ε ↦ (aₘ₂ ε * x ^ 2 + aₘ₁ ε * x + aₘ₀ ε) * (rNeg ε / ε ^ 2) +
        (aₚ₂ ε * x ^ 2 + aₚ₁ ε * x + aₚ₀ ε) * (rPos ε / ε ^ 2))
      (𝓝[≠] 0) (𝓝 0) := by
    have h0 := (hPneg.mul hrNeg).add (hPpos.mul hrPos)
    simpa only [mul_zero, add_zero] using h0
  have hsum := ((hcoef2.add hcoef1).add hcoef0).add hrem
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := hε
  have hgpos : g ((1 + ε) * x) =
      g x + ε * x * deriv g x + ε ^ 2 * x ^ 2 / 2 * deriv (deriv g) x + rPos ε := by
    dsimp [rPos]; ring
  have hgneg : g (x / (1 + ε)) =
      g x + (-ε + ε ^ 2) * x * deriv g x + ε ^ 2 * x ^ 2 / 2 * deriv (deriv g) x + rNeg ε := by
    dsimp [rNeg]; ring
  rw [hgpos, hgneg]
  field_simp [hε0]
  ring

/-- Limit ODE theorem on $\mathbb{C}$: if `g` is twice differentiable on `S` and solves the
$q$-difference equation at $q = 1 + \varepsilon$ for $\varepsilon$ near $0$ (`ε ≠ 0`), then `g`
solves `ODE.IsLimitHeunODESolOn`. -/
theorem isLimitHeunODESolOn_of_eventually_qShiftEq
    {aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀ : ℂ → ℂ}
    {b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ}
    (hm2_0 : Tendsto (fun ε ↦ (aₘ₂ ε + aₚ₂ ε + a₀₂ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₂₀))
    (hm1_0 : Tendsto (fun ε ↦ (aₘ₁ ε + aₚ₁ ε + a₀₁ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₁₀))
    (hm0_0 : Tendsto (fun ε ↦ (aₘ₀ ε + aₚ₀ ε + a₀₀ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₀₀))
    (hm2_1 : Tendsto (fun ε ↦ (aₚ₂ ε - aₘ₂ ε) / ε) (𝓝[≠] 0) (𝓝 b₂₁))
    (hm1_1 : Tendsto (fun ε ↦ (aₚ₁ ε - aₘ₁ ε) / ε) (𝓝[≠] 0) (𝓝 b₁₁))
    (hm0_1 : Tendsto (fun ε ↦ (aₚ₀ ε - aₘ₀ ε) / ε) (𝓝[≠] 0) (𝓝 b₀₁))
    (hm2_2 : Tendsto (fun ε ↦ (aₚ₂ ε + aₘ₂ ε) / 2) (𝓝[≠] 0) (𝓝 b₂))
    (hm1_2 : Tendsto (fun ε ↦ (aₚ₁ ε + aₘ₁ ε) / 2) (𝓝[≠] 0) (𝓝 b₁))
    (hm0_2 : Tendsto (fun ε ↦ (aₚ₀ ε + aₘ₀ ε) / 2) (𝓝[≠] 0) (𝓝 b₀))
    {g : ℂ → ℂ} {S : Set ℂ}
    (hg_diff : ∀ x ∈ S, (∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y) ∧ DifferentiableAt ℂ (deriv g) x)
    (heq : ∀ x ∈ S, ∀ᶠ ε in 𝓝[≠] 0,
      (aₘ₂ ε * x ^ 2 + aₘ₁ ε * x + aₘ₀ ε) * g (x / (1 + ε)) +
        (aₚ₂ ε * x ^ 2 + aₚ₁ ε * x + aₚ₀ ε) * g ((1 + ε) * x) +
        (a₀₂ ε * x ^ 2 + a₀₁ ε * x + a₀₀ ε) * g x = 0) :
    ODE.IsLimitHeunODESolOn b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ g S := fun x hx ↦ by
  obtain ⟨hg1, hg2⟩ := hg_diff x hx
  have hg1x : DifferentiableAt ℂ g x := hg1.self_of_nhds
  refine ⟨hg1x, hg2, ?_⟩
  have hres := tendsto_scaled_qShift_residual
    hm2_0 hm1_0 hm0_0 hm2_1 hm1_1 hm0_1 hm2_2 hm1_2 hm0_2 hg1 hg2
  have hzero : Tendsto (fun ε : ℂ ↦
      ((aₘ₂ ε * x ^ 2 + aₘ₁ ε * x + aₘ₀ ε) * g (x / (1 + ε)) +
        (aₚ₂ ε * x ^ 2 + aₚ₁ ε * x + aₚ₀ ε) * g ((1 + ε) * x) +
        (a₀₂ ε * x ^ 2 + a₀₁ ε * x + a₀₀ ε) * g x) / ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [heq x hx] with ε hε
    simp [hε]
  exact tendsto_nhds_unique hres hzero

/-- `IsQuadQShiftEqOn` specialization of the $q = 1 + \varepsilon \to 1$ limit ODE theorem. -/
theorem isLimitHeunODESolOn_of_eventually_isQuadQShiftEqOn
    {aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀ : ℂ → ℂ}
    {b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ}
    (hm2_0 : Tendsto (fun ε ↦ (aₘ₂ ε + aₚ₂ ε + a₀₂ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₂₀))
    (hm1_0 : Tendsto (fun ε ↦ (aₘ₁ ε + aₚ₁ ε + a₀₁ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₁₀))
    (hm0_0 : Tendsto (fun ε ↦ (aₘ₀ ε + aₚ₀ ε + a₀₀ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₀₀))
    (hm2_1 : Tendsto (fun ε ↦ (aₚ₂ ε - aₘ₂ ε) / ε) (𝓝[≠] 0) (𝓝 b₂₁))
    (hm1_1 : Tendsto (fun ε ↦ (aₚ₁ ε - aₘ₁ ε) / ε) (𝓝[≠] 0) (𝓝 b₁₁))
    (hm0_1 : Tendsto (fun ε ↦ (aₚ₀ ε - aₘ₀ ε) / ε) (𝓝[≠] 0) (𝓝 b₀₁))
    (hm2_2 : Tendsto (fun ε ↦ (aₚ₂ ε + aₘ₂ ε) / 2) (𝓝[≠] 0) (𝓝 b₂))
    (hm1_2 : Tendsto (fun ε ↦ (aₚ₁ ε + aₘ₁ ε) / 2) (𝓝[≠] 0) (𝓝 b₁))
    (hm0_2 : Tendsto (fun ε ↦ (aₚ₀ ε + aₘ₀ ε) / 2) (𝓝[≠] 0) (𝓝 b₀))
    {g : ℂ → ℂ} {S : Set ℂ}
    (hg_diff : ∀ x ∈ S, (∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y) ∧ DifferentiableAt ℂ (deriv g) x)
    (heq : ∀ᶠ ε in 𝓝[≠] 0, IsQuadQShiftEqOn (aₚ₂ ε) (aₚ₁ ε) (aₚ₀ ε)
      (-(a₀₂ ε)) (-(a₀₁ ε)) (-(a₀₀ ε)) (aₘ₂ ε) (aₘ₁ ε) (aₘ₀ ε) (1 + ε) g S) :
    ODE.IsLimitHeunODESolOn b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ g S :=
  isLimitHeunODESolOn_of_eventually_qShiftEq
    hm2_0 hm1_0 hm0_0 hm2_1 hm1_1 hm0_1 hm2_2 hm1_2 hm0_2 hg_diff fun x hx ↦ by
    filter_upwards [heq] with ε hε
    have hpt := (isQuadQShiftEqOn_iff ..).mp hε x hx
    linear_combination hpt

/-- Boundary vanishing: if `aₚ` vanishes near `ε = 0`, then its limit `b` vanishes. -/
theorem eq_zero_of_tendsto_half_sum_of_pos_eq_zero {aₘ aₚ a₀ : 𝕜 → 𝕜} {b₀ b₁ b : 𝕜}
    (h0 : Tendsto (fun ε ↦ (aₘ ε + aₚ ε + a₀ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₀))
    (h1 : Tendsto (fun ε ↦ (aₚ ε - aₘ ε) / ε) (𝓝[≠] 0) (𝓝 b₁))
    (h2 : Tendsto (fun ε ↦ (aₚ ε + aₘ ε) / 2) (𝓝[≠] 0) (𝓝 b))
    (hap0 : ∀ᶠ ε in 𝓝[≠] 0, aₚ ε = 0) : b = 0 := by
  have hp := (tendsto_coeffs_of_scaled_qShift_limits h0 h1 h2).1
  have hz : Tendsto aₚ (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hap0.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique hp hz

/-- Boundary vanishing: if `aₘ` vanishes near `ε = 0`, then its limit `b` vanishes. -/
theorem eq_zero_of_tendsto_half_sum_of_neg_eq_zero {aₘ aₚ a₀ : 𝕜 → 𝕜} {b₀ b₁ b : 𝕜}
    (h0 : Tendsto (fun ε ↦ (aₘ ε + aₚ ε + a₀ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₀))
    (h1 : Tendsto (fun ε ↦ (aₚ ε - aₘ ε) / ε) (𝓝[≠] 0) (𝓝 b₁))
    (h2 : Tendsto (fun ε ↦ (aₚ ε + aₘ ε) / 2) (𝓝[≠] 0) (𝓝 b))
    (ham0 : ∀ᶠ ε in 𝓝[≠] 0, aₘ ε = 0) : b = 0 := by
  have hm := (tendsto_coeffs_of_scaled_qShift_limits h0 h1 h2).2.1
  have hz : Tendsto aₘ (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (ham0.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique hm hz

/-- Boundary vanishing for ramified/reduced degenerations: if `a₀ = 0` and either `aₚ = 0` or
`aₘ = 0` near `ε = 0`, then both `b = 0` and `b₁ = 0`. -/
theorem eq_zero_of_tendsto_diff_div_of_zero {aₘ aₚ a₀ : 𝕜 → 𝕜} {b₀ b₁ b : 𝕜}
    (h0 : Tendsto (fun ε ↦ (aₘ ε + aₚ ε + a₀ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₀))
    (h1 : Tendsto (fun ε ↦ (aₚ ε - aₘ ε) / ε) (𝓝[≠] 0) (𝓝 b₁))
    (h2 : Tendsto (fun ε ↦ (aₚ ε + aₘ ε) / 2) (𝓝[≠] 0) (𝓝 b))
    (hpn0 : ∀ᶠ ε in 𝓝[≠] 0, aₚ ε = 0 ∨ aₘ ε = 0)
    (ha0 : ∀ᶠ ε in 𝓝[≠] 0, a₀ ε = 0) : b = 0 ∧ b₁ = 0 := by
  have hb : b = 0 := by
    have ⟨hp, hm, _⟩ := tendsto_coeffs_of_scaled_qShift_limits h0 h1 h2
    have hprod : Tendsto (fun ε ↦ aₚ ε * aₘ ε) (𝓝[≠] 0) (𝓝 (b * b)) := hp.mul hm
    have hz : Tendsto (fun ε ↦ aₚ ε * aₘ ε) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpn0] with ε h
      rcases h with h | h <;> simp [h]
    have hsq : b * b = 0 := tendsto_nhds_unique hprod hz
    exact mul_self_eq_zero.mp hsq
  have hb1 : b₁ = 0 := by
    have hsq : Tendsto (fun ε ↦ ((aₚ ε - aₘ ε) / ε) ^ 2) (𝓝[≠] 0) (𝓝 (b₁ ^ 2)) := h1.pow 2
    have heps : Tendsto (fun ε : 𝕜 ↦ ε ^ 2 * ((aₘ ε + aₚ ε + a₀ ε) / ε ^ 2) ^ 2)
        (𝓝[≠] 0) (𝓝 (0 ^ 2 * b₀ ^ 2)) :=
      ((continuous_id : Continuous fun ε : 𝕜 ↦ ε).continuousWithinAt.tendsto.pow 2).mul
        (h0.pow 2)
    rw [zero_pow two_ne_zero, zero_mul] at heps
    have hagree : Tendsto (fun ε ↦ ((aₚ ε - aₘ ε) / ε) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      refine heps.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hpn0, ha0] with ε hε hp hm0
      have hε0 : ε ≠ 0 := hε
      rcases hp with h | h <;> · simp only [h, hm0]; field_simp [hε0]; ring
    exact sq_eq_zero_iff.mp (tendsto_nhds_unique hsq hagree)
  exact ⟨hb, hb1⟩

end DifferentialLimit

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: constant-step limit at `g = Complex.exp`, `x = 1` with `aₘ = aₚ = 1`
and `a₀ = -2 - 2 * ε ^ 2` gives residual limit `exp ''(1) + exp '(1) - 2 * exp(1) = 0`. -/
theorem tendsto_scaled_qShift_exp_witness :
    Tendsto
      (fun ε : ℂ ↦
        (1 * Complex.exp ((1 : ℂ) / (1 + ε)) + 1 * Complex.exp ((1 + ε) * 1) +
          (-2 - 2 * ε ^ 2) * Complex.exp 1) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  have h1 : Differentiable ℂ Complex.exp := Complex.differentiable_exp
  have hd : deriv Complex.exp = Complex.exp := Complex.deriv_exp
  have hres := tendsto_scaled_qShift_residual
    (aₘ₂ := fun _ ↦ 0) (aₘ₁ := fun _ ↦ 0) (aₘ₀ := fun _ ↦ (1 : ℂ))
    (aₚ₂ := fun _ ↦ 0) (aₚ₁ := fun _ ↦ 0) (aₚ₀ := fun _ ↦ (1 : ℂ))
    (a₀₂ := fun _ ↦ 0) (a₀₁ := fun _ ↦ 0) (a₀₀ := fun ε ↦ -2 - 2 * ε ^ 2)
    (b₂ := 0) (b₁ := 0) (b₀ := 1) (b₂₁ := 0) (b₁₁ := 0) (b₀₁ := 0)
    (b₂₀ := 0) (b₁₀ := 0) (b₀₀ := -2)
    (by simp) (by simp)
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := hε
      field_simp [hε0]; ring))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num)
    (g := Complex.exp) (x := (1 : ℂ))
    (Eventually.of_forall fun y ↦ h1 y) (by rw [hd]; exact h1 1)
  have h0 : (1 : ℂ) ^ 2 * (0 * 1 ^ 2 + 0 * 1 + 1) * deriv (deriv Complex.exp) 1 +
      1 * ((0 + 0) * 1 ^ 2 + (0 + 0) * 1 + (0 + 1)) * deriv Complex.exp 1 +
      (0 * 1 ^ 2 + 0 * 1 + -2) * Complex.exp 1 = 0 := by
    simp only [hd]; ring
  rw [h0] at hres
  simpa using hres

/-- Sharpness witness: `exp` fails the mismatched limit ODE with `b₀₀ = 1` instead of `-1`. -/
theorem not_isLimitHeunODESolOn_mismatch_witness :
    ¬ ODE.IsLimitHeunODESolOn 0 0 1 0 0 0 0 0 1 Complex.exp {1} := by
  intro h
  obtain ⟨_, _, heq⟩ := h 1 rfl
  have hd : deriv Complex.exp = Complex.exp := Complex.deriv_exp
  simp only [hd] at heq
  have h3 : (3 : ℂ) * Complex.exp 1 = 0 := by linear_combination heq
  exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero 1) h3

end Witnesses

end QCalculus
