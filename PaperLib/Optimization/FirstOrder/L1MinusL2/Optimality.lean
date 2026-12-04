/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.L1MinusL2.Basic

/-!
# Weighted $\ell_1 - \alpha \ell_2$ Proximal Operator: Optimality and Dual Bounds

Global optimality, uniqueness and tie-multiplicity structure, and dual residual bounds for
Lou and Yan's three-regime closed-form proximal operator `Optimization.l1SubL2Prox` of the
weighted $\ell_1 - \alpha \ell_2$ penalty on `EuclideanSpace ℝ ι` over a finite index type `ι`.

## Main declarations

- Case 1 ($\beta < \|x\|_\infty$): `Optimization.softThreshold_ne_zero_of_beta_lt`,
  `Optimization.norm_softThreshold_pos_of_beta_lt`, `Optimization.l1SubL2ProxObj_sub_of_beta_lt`,
  `Optimization.isMinOn_l1SubL2ProxObj_of_beta_lt`,
  `Optimization.eq_l1SubL2Prox_of_isMinOn_of_beta_lt`.
- Case 2 ($(1 - \alpha)\beta < \|x\|_\infty \le \beta$):
  `Optimization.l1SubL2ProxObj_sub_of_between`, `Optimization.isMinOn_l1SubL2ProxObj_of_between`,
  `Optimization.eq_l1SubL2ProxAt_of_isMinOn_of_between_lt`,
  `Optimization.mem_l1SubL2ProxSet_iff_of_between_eq`.
- Case 3 ($\|x\|_\infty \le (1 - \alpha)\beta$):
  `Optimization.l1SubL2ProxObj_sub_zero_of_le`, `Optimization.isMinOn_l1SubL2ProxObj_of_le`,
  `Optimization.eq_zero_of_isMinOn_of_le`.
- Unified optimality, soft-thresholding limit, dual residual bounds, and `Fin 2` witnesses:
  `Optimization.isMinOn_l1SubL2ProxObj`, `Optimization.l1SubL2Prox_mem_l1SubL2ProxSet`,
  `Optimization.nonempty_l1SubL2ProxSet`, `Optimization.l1SubL2Prox_zero_weight`,
  `Optimization.pi_norm_sub_div_le_of_mem_l1SubL2ProxSet`,
  `Optimization.norm_sub_div_le_of_mem_l1SubL2ProxSet`,
  `Optimization.exists_l1SubL2Prox_three_regimes_fin2`,
  `Optimization.exists_l1SubL2Prox_tie_multiplicity_fin2`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Optimization

section Helpers

private lemma sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private lemma abs_sign_of_ne_zero {r : ℝ} (hr : r ≠ 0) : |Real.sign r| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero r hr with h | h <;> simp [h]

private lemma sign_mul_abs (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private lemma nonempty_of_pi_norm_pos {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} (hx : 0 < ‖WithLp.ofLp x‖) : Nonempty ι := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hx0 : WithLp.ofLp x = 0 := Subsingleton.elim _ _
  rw [hx0, norm_zero] at hx
  exact lt_irrefl 0 hx

private lemma inner_le_pi_norm_mul_l1Norm {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ ≤ ‖WithLp.ofLp x‖ * EuclideanSpace.l1Norm y := by
  rw [PiLp.inner_apply, EuclideanSpace.l1Norm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc y j * x j ≤ |x j| * |y j| := by rw [mul_comm, ← abs_mul]; exact le_abs_self _
    _ ≤ ‖WithLp.ofLp x‖ * |y j| :=
      mul_le_mul_of_nonneg_right (EuclideanSpace.abs_apply_le_pi_norm x j) (abs_nonneg _)

private lemma l1SubL2ProxObj_sub_zero_eq {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) (α β : ℝ) (y : EuclideanSpace ℝ ι) :
    l1SubL2ProxObj x α β y - l1SubL2ProxObj x α β 0 =
      EuclideanSpace.l1Norm y - α * ‖y‖ + (‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) / (2 * β) := by
  rw [l1SubL2ProxObj_def, l1SubL2ProxObj_zero, l1SubL2_def, norm_sub_sq_real]
  ring

end Helpers

section CaseOne

variable {ι : Type*} [Fintype ι]

/-- In the active regime $\beta < \|x\|_\infty$ ($\beta \ge 0$), coordinatewise soft thresholding
$S_\beta(x)$ is nonzero. -/
theorem softThreshold_ne_zero_of_beta_lt {x : EuclideanSpace ℝ ι} {β : ℝ}
    (hβ : 0 ≤ β) (h : β < ‖WithLp.ofLp x‖) :
    EuclideanSpace.softThreshold β x ≠ 0 := by
  have hne : Nonempty ι := nonempty_of_pi_norm_pos (lt_of_le_of_lt hβ h)
  obtain ⟨i, hi⟩ := EuclideanSpace.exists_abs_eq_pi_norm x
  intro h0
  have hi_le : |x i| ≤ β := (EuclideanSpace.softThreshold_eq_zero_iff hβ x).mp h0 i
  linarith

/-- In the active regime $\beta < \|x\|_\infty$ ($\beta \ge 0$), the Euclidean norm
$\|S_\beta(x)\|_2$ is strictly positive. -/
theorem norm_softThreshold_pos_of_beta_lt {x : EuclideanSpace ℝ ι} {β : ℝ}
    (hβ : 0 ≤ β) (h : β < ‖WithLp.ofLp x‖) :
    0 < ‖EuclideanSpace.softThreshold β x‖ :=
  norm_pos_iff.mpr (softThreshold_ne_zero_of_beta_lt hβ h)

private lemma sub_softThreshold_mul_le {β : ℝ} (hβ : 0 ≤ β) (r t : ℝ) :
    (r - Real.softThreshold β r) * t ≤ β * |t| := by
  calc (r - Real.softThreshold β r) * t
      ≤ |(r - Real.softThreshold β r) * t| := le_abs_self _
    _ = |Real.softThreshold β r - r| * |t| := by rw [abs_mul, abs_sub_comm]
    _ ≤ β * |t| :=
      mul_le_mul_of_nonneg_right (Real.abs_softThreshold_sub_self_le hβ r) (abs_nonneg _)

private lemma sub_softThreshold_mul_self {β : ℝ} (hβ : 0 ≤ β) (r : ℝ) :
    (r - Real.softThreshold β r) * Real.softThreshold β r = β * |Real.softThreshold β r| := by
  rcases le_or_gt |r| β with habs | habs
  · rw [Real.softThreshold_of_abs_le habs]; simp
  · rcases lt_abs.mp habs with hr | hr
    · rw [Real.softThreshold_of_ge hβ hr.le, abs_of_nonneg (by linarith)]; ring
    · rw [Real.softThreshold_of_le_neg hβ (by linarith), abs_of_nonpos (by linarith)]; ring

private lemma inner_sub_softThreshold_le {x : EuclideanSpace ℝ ι} {β : ℝ}
    (hβ : 0 ≤ β) (y : EuclideanSpace ℝ ι) :
    ⟪x - EuclideanSpace.softThreshold β x, y⟫_ℝ ≤ β * EuclideanSpace.l1Norm y := by
  rw [PiLp.inner_apply, EuclideanSpace.l1Norm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa [mul_comm, EuclideanSpace.softThreshold_apply] using
    sub_softThreshold_mul_le hβ (x j) (y j)

private lemma inner_sub_softThreshold_self {x : EuclideanSpace ℝ ι} {β : ℝ} (hβ : 0 ≤ β) :
    ⟪x - EuclideanSpace.softThreshold β x, EuclideanSpace.softThreshold β x⟫_ℝ =
      β * EuclideanSpace.l1Norm (EuclideanSpace.softThreshold β x) := by
  rw [PiLp.inner_apply, EuclideanSpace.l1Norm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa [mul_comm, EuclideanSpace.softThreshold_apply] using
    sub_softThreshold_mul_self hβ (x j)

/-- Exact optimality gap identity in Case 1 ($\beta < \|x\|_\infty$, $\alpha \ge 0$, $\beta > 0$):
writing $\xi = S_\beta(x)$,
$J_{x,\alpha,\beta}(y) - J_{x,\alpha,\beta}(\mathrm{prox}_{\alpha,\beta}(x))$ splits into three
nonnegative terms from soft-thresholding subgradient duality, Cauchy–Schwarz, and completing the
square in $\|y\|_2$. -/
theorem l1SubL2ProxObj_sub_of_beta_lt [DecidableEq ι]
    {x : EuclideanSpace ℝ ι} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (h : β < ‖WithLp.ofLp x‖) (y : EuclideanSpace ℝ ι) :
    let ξ := EuclideanSpace.softThreshold β x
    l1SubL2ProxObj x α β y - l1SubL2ProxObj x α β (l1SubL2Prox x α β) =
      (EuclideanSpace.l1Norm y - ⟪x - ξ, y⟫_ℝ / β) +
        (‖ξ‖ * ‖y‖ - ⟪ξ, y⟫_ℝ) / β +
        (‖y‖ - (‖ξ‖ + α * β)) ^ 2 / (2 * β) := by
  intro ξ
  have hxi_pos : 0 < ‖ξ‖ := norm_softThreshold_pos_of_beta_lt hβ.le h
  set c : ℝ := (‖ξ‖ + α * β) / ‖ξ‖
  have hc_nonneg : 0 ≤ c := by positivity
  have hprox : l1SubL2Prox x α β = c • ξ := l1SubL2Prox_of_beta_lt hβ.le h
  have hinner_split : ⟪x, y⟫_ℝ = ⟪x - ξ, y⟫_ℝ + ⟪ξ, y⟫_ℝ := by
    rw [← inner_add_left, sub_add_cancel]
  have hstar_l1 : EuclideanSpace.l1Norm (c • ξ) = c * EuclideanSpace.l1Norm ξ := by
    rw [EuclideanSpace.l1Norm_smul, abs_of_nonneg hc_nonneg]
  have hstar_norm : ‖c • ξ‖ = ‖ξ‖ + α * β := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
    dsimp only [c]
    field_simp [hxi_pos.ne']
  have hstar_inner : ⟪x, c • ξ⟫_ℝ =
      c * β * EuclideanSpace.l1Norm ξ + ‖ξ‖ * (‖ξ‖ + α * β) := by
    rw [show x = (x - ξ) + ξ from (sub_add_cancel x ξ).symm, inner_add_left,
      real_inner_smul_right, real_inner_smul_right, inner_sub_softThreshold_self hβ.le,
      real_inner_self_eq_norm_sq]
    dsimp only [c]
    field_simp [hxi_pos.ne']
    ring
  have hy_sub := l1SubL2ProxObj_sub_zero_eq x α β y
  have hs_sub := l1SubL2ProxObj_sub_zero_eq x α β (c • ξ)
  rw [hinner_split] at hy_sub
  rw [hstar_l1, hstar_norm, hstar_inner] at hs_sub
  rw [hprox, show l1SubL2ProxObj x α β y - l1SubL2ProxObj x α β (c • ξ) =
    (l1SubL2ProxObj x α β y - l1SubL2ProxObj x α β 0) -
      (l1SubL2ProxObj x α β (c • ξ) - l1SubL2ProxObj x α β 0) by ring, hy_sub, hs_sub]
  field_simp [hβ.ne', hxi_pos.ne']
  ring

/-- Global optimality of `Optimization.l1SubL2Prox x α β` in Case 1
($\beta < \|x\|_\infty$, $\alpha \ge 0$, $\beta > 0$). -/
theorem isMinOn_l1SubL2ProxObj_of_beta_lt [DecidableEq ι]
    {x : EuclideanSpace ℝ ι} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (h : β < ‖WithLp.ofLp x‖) :
    IsMinOn (l1SubL2ProxObj x α β) Set.univ (l1SubL2Prox x α β) := by
  rw [isMinOn_univ_iff]
  intro y
  set ξ := EuclideanSpace.softThreshold β x
  have h1 : 0 ≤ EuclideanSpace.l1Norm y - ⟪x - ξ, y⟫_ℝ / β := by
    have hle : ⟪x - ξ, y⟫_ℝ / β ≤ EuclideanSpace.l1Norm y :=
      (div_le_iff₀ hβ).mpr (by simpa [mul_comm] using inner_sub_softThreshold_le hβ.le y)
    linarith
  have h2 : 0 ≤ (‖ξ‖ * ‖y‖ - ⟪ξ, y⟫_ℝ) / β :=
    div_nonneg (sub_nonneg.mpr (real_inner_le_norm ξ y)) hβ.le
  have h3 : 0 ≤ (‖y‖ - (‖ξ‖ + α * β)) ^ 2 / (2 * β) := by positivity
  have hdiff := l1SubL2ProxObj_sub_of_beta_lt hα hβ h y
  dsimp only [ξ] at *
  linarith

/-- Uniqueness of the global minimizer in Case 1 ($\beta < \|x\|_\infty$, $\alpha \ge 0$,
$\beta > 0$): every global minimizer equals `Optimization.l1SubL2Prox x α β`. -/
theorem eq_l1SubL2Prox_of_isMinOn_of_beta_lt [DecidableEq ι]
    {x : EuclideanSpace ℝ ι} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (h : β < ‖WithLp.ofLp x‖) {y : EuclideanSpace ℝ ι}
    (hy : IsMinOn (l1SubL2ProxObj x α β) Set.univ y) :
    y = l1SubL2Prox x α β := by
  set ξ := EuclideanSpace.softThreshold β x
  have hxi_pos : 0 < ‖ξ‖ := norm_softThreshold_pos_of_beta_lt hβ.le h
  have h1 : 0 ≤ EuclideanSpace.l1Norm y - ⟪x - ξ, y⟫_ℝ / β := by
    have hle : ⟪x - ξ, y⟫_ℝ / β ≤ EuclideanSpace.l1Norm y :=
      (div_le_iff₀ hβ).mpr (by simpa [mul_comm] using inner_sub_softThreshold_le hβ.le y)
    linarith
  have h2 : 0 ≤ (‖ξ‖ * ‖y‖ - ⟪ξ, y⟫_ℝ) / β :=
    div_nonneg (sub_nonneg.mpr (real_inner_le_norm ξ y)) hβ.le
  have h3 : 0 ≤ (‖y‖ - (‖ξ‖ + α * β)) ^ 2 / (2 * β) := by positivity
  have hle_min : l1SubL2ProxObj x α β y ≤ l1SubL2ProxObj x α β (l1SubL2Prox x α β) :=
    hy (Set.mem_univ _)
  have hdiff := l1SubL2ProxObj_sub_of_beta_lt hα hβ h y
  dsimp only [ξ] at *
  have hterm3 : (‖y‖ - (‖EuclideanSpace.softThreshold β x‖ + α * β)) ^ 2 / (2 * β) = 0 := by
    linarith
  have hterm2 : (‖EuclideanSpace.softThreshold β x‖ * ‖y‖ -
      ⟪EuclideanSpace.softThreshold β x, y⟫_ℝ) / β = 0 := by
    linarith
  have hnorm_y : ‖y‖ = ‖EuclideanSpace.softThreshold β x‖ + α * β := by
    have hsq : (‖y‖ - (‖EuclideanSpace.softThreshold β x‖ + α * β)) ^ 2 = 0 := by
      by_contra hne
      have hpos :
          0 < (‖y‖ - (‖EuclideanSpace.softThreshold β x‖ + α * β)) ^ 2 / (2 * β) :=
        div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)) (by positivity)
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hinner_y : ⟪EuclideanSpace.softThreshold β x, y⟫_ℝ =
      ‖EuclideanSpace.softThreshold β x‖ * (‖EuclideanSpace.softThreshold β x‖ + α * β) := by
    have hsub :
        ‖EuclideanSpace.softThreshold β x‖ * ‖y‖ -
          ⟪EuclideanSpace.softThreshold β x, y⟫_ℝ = 0 := by
      by_contra hne
      exact (div_ne_zero hne hβ.ne') hterm2
    rw [hnorm_y] at hsub
    linarith
  set c : ℝ := (‖ξ‖ + α * β) / ‖ξ‖
  have hc_nonneg : 0 ≤ c := by positivity
  have hdiff_sq : ‖y - c • ξ‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc_nonneg, real_inner_comm, hnorm_y, hinner_y]
    dsimp only [c, ξ]
    field_simp [hxi_pos.ne']
    ring
  rw [l1SubL2Prox_of_beta_lt hβ.le h]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

end CaseOne

section CaseTwo

variable {ι : Type*} [Fintype ι]

/-- Exact optimality gap identity in Case 2 ($(1 - \alpha)\beta < \|x\|_\infty \le \beta$,
$\alpha \le 1$, $\beta > 0$): for any coordinate $i$ attaining $\|x\|_\infty$, letting
$M = \|x\|_\infty$ and $r = M - (1 - \alpha)\beta$, $J_{x,\alpha,\beta}(y) -
J_{x,\alpha,\beta}(\mathrm{proxAt}_{\alpha,\beta}(x, i))$ decomposes into three nonnegative
terms. -/
theorem l1SubL2ProxObj_sub_of_between [DecidableEq ι]
    {x : EuclideanSpace ℝ ι} {α β : ℝ} (hα : α ≤ 1) (hβ : 0 < β)
    (h1 : (1 - α) * β < ‖WithLp.ofLp x‖) (h2 : ‖WithLp.ofLp x‖ ≤ β)
    {i : ι} (hi : IsArgmaxAbsIdx x i) (y : EuclideanSpace ℝ ι) :
    let M := ‖WithLp.ofLp x‖
    let r := M - (1 - α) * β
    l1SubL2ProxObj x α β y - l1SubL2ProxObj x α β (l1SubL2ProxAt x α β i) =
      (M * EuclideanSpace.l1Norm y - ⟪x, y⟫_ℝ) / β +
        (1 - M / β) * (EuclideanSpace.l1Norm y - ‖y‖) +
        (‖y‖ - r) ^ 2 / (2 * β) := by
  intro M r
  have hr_pos : 0 < r := sub_pos.mpr h1
  have hM_eq : |x i| = M := isArgmaxAbsIdx_iff_abs_eq_pi_norm.mp hi
  have hM_pos : 0 < M := lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hα) hβ.le) h1
  have hxi_ne : x i ≠ 0 := abs_pos.mp (by linarith)
  have hcoord_eq : |x i| + (α - 1) * β = r := by dsimp only [r]; linarith
  set xStar : EuclideanSpace ℝ ι := (r * Real.sign (x i)) • EuclideanSpace.single i (1 : ℝ)
  have hprox : l1SubL2ProxAt x α β i = xStar := by
    rw [l1SubL2ProxAt_of_between i h1 h2, hcoord_eq]
  have hxStar_l1 : EuclideanSpace.l1Norm xStar = r := by
    rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_single, abs_one, mul_one, abs_mul,
      abs_of_pos hr_pos, abs_sign_of_ne_zero hxi_ne, mul_one]
  have hxStar_norm : ‖xStar‖ = r := by
    rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
      abs_mul, abs_of_pos hr_pos, abs_sign_of_ne_zero hxi_ne, mul_one]
  have hxStar_inner : ⟪x, xStar⟫_ℝ = M * r := by
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply, star_trivial, one_mul]
    rw [mul_assoc, sign_mul_self, hM_eq, mul_comm]
  have hy_sub := l1SubL2ProxObj_sub_zero_eq x α β y
  have hs_sub := l1SubL2ProxObj_sub_zero_eq x α β xStar
  rw [hxStar_l1, hxStar_norm, hxStar_inner] at hs_sub
  rw [hprox, show l1SubL2ProxObj x α β y - l1SubL2ProxObj x α β xStar =
    (l1SubL2ProxObj x α β y - l1SubL2ProxObj x α β 0) -
      (l1SubL2ProxObj x α β xStar - l1SubL2ProxObj x α β 0) by ring, hy_sub, hs_sub]
  dsimp only [r]
  field_simp [hβ.ne']
  ring

/-- Global optimality of `Optimization.l1SubL2ProxAt x α β i` in Case 2
($(1 - \alpha)\beta < \|x\|_\infty \le \beta$, $\alpha \le 1$, $\beta > 0$) for every coordinate $i$
attaining $\|x\|_\infty$. -/
theorem isMinOn_l1SubL2ProxObj_of_between [DecidableEq ι]
    {x : EuclideanSpace ℝ ι} {α β : ℝ} (hα : α ≤ 1) (hβ : 0 < β)
    (h1 : (1 - α) * β < ‖WithLp.ofLp x‖) (h2 : ‖WithLp.ofLp x‖ ≤ β)
    {i : ι} (hi : IsArgmaxAbsIdx x i) :
    IsMinOn (l1SubL2ProxObj x α β) Set.univ (l1SubL2ProxAt x α β i) := by
  rw [isMinOn_univ_iff]
  intro y
  set M := ‖WithLp.ofLp x‖
  set r := M - (1 - α) * β
  have ht1 : 0 ≤ (M * EuclideanSpace.l1Norm y - ⟪x, y⟫_ℝ) / β :=
    div_nonneg (sub_nonneg.mpr (inner_le_pi_norm_mul_l1Norm x y)) hβ.le
  have ht2 : 0 ≤ (1 - M / β) * (EuclideanSpace.l1Norm y - ‖y‖) :=
    mul_nonneg (sub_nonneg.mpr ((div_le_one hβ).mpr h2))
      (sub_nonneg.mpr (EuclideanSpace.norm_le_l1Norm y))
  have ht3 : 0 ≤ (‖y‖ - r) ^ 2 / (2 * β) := by positivity
  have hdiff := l1SubL2ProxObj_sub_of_between hα hβ h1 h2 hi y
  dsimp only [M, r] at *
  linarith

/-- Structure of global minimizers in the strict interior of Case 2
($(1 - \alpha)\beta < \|x\|_\infty < \beta$, $\alpha \le 1$, $\beta > 0$): every global minimizer
is a 1-sparse vector `Optimization.l1SubL2ProxAt x α β i` for some $i$ attaining $\|x\|_\infty$. -/
theorem eq_l1SubL2ProxAt_of_isMinOn_of_between_lt [DecidableEq ι]
    {x : EuclideanSpace ℝ ι} {α β : ℝ} (hα : α ≤ 1) (hβ : 0 < β)
    (h1 : (1 - α) * β < ‖WithLp.ofLp x‖) (h2 : ‖WithLp.ofLp x‖ < β)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ l1SubL2ProxSet x α β) :
    ∃ i : ι, IsArgmaxAbsIdx x i ∧ y = l1SubL2ProxAt x α β i := by
  classical
  set M := ‖WithLp.ofLp x‖
  set r := M - (1 - α) * β
  have hr_pos : 0 < r := sub_pos.mpr h1
  have hM_pos : 0 < M := lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hα) hβ.le) h1
  have hne : Nonempty ι := nonempty_of_pi_norm_pos hM_pos
  set i₀ : ι := argmaxAbsIdx x
  have hi₀ : IsArgmaxAbsIdx x i₀ := isArgmaxAbsIdx_argmaxAbsIdx x
  have ht1 : 0 ≤ (M * EuclideanSpace.l1Norm y - ⟪x, y⟫_ℝ) / β :=
    div_nonneg (sub_nonneg.mpr (inner_le_pi_norm_mul_l1Norm x y)) hβ.le
  have ht2 : 0 ≤ (1 - M / β) * (EuclideanSpace.l1Norm y - ‖y‖) :=
    mul_nonneg (sub_nonneg.mpr ((div_le_one hβ).mpr h2.le))
      (sub_nonneg.mpr (EuclideanSpace.norm_le_l1Norm y))
  have ht3 : 0 ≤ (‖y‖ - r) ^ 2 / (2 * β) := by positivity
  have hle_min : l1SubL2ProxObj x α β y ≤ l1SubL2ProxObj x α β (l1SubL2ProxAt x α β i₀) :=
    (mem_l1SubL2ProxSet_iff.mp hy) (Set.mem_univ _)
  have hdiff := l1SubL2ProxObj_sub_of_between hα hβ h1 h2.le hi₀ y
  dsimp only [M, r] at *
  have hterm3 : (‖y‖ - (‖WithLp.ofLp x‖ - (1 - α) * β)) ^ 2 / (2 * β) = 0 := by linarith
  have hterm2 : (1 - ‖WithLp.ofLp x‖ / β) * (EuclideanSpace.l1Norm y - ‖y‖) = 0 := by linarith
  have hterm1 : (‖WithLp.ofLp x‖ * EuclideanSpace.l1Norm y - ⟪x, y⟫_ℝ) / β = 0 := by linarith
  have hnorm_y : ‖y‖ = r := by
    have hsq : (‖y‖ - r) ^ 2 = 0 := by
      by_contra hne_sq
      have hpos : 0 < (‖y‖ - r) ^ 2 / (2 * β) :=
        div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne_sq)) (by positivity)
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hl1_eq : EuclideanSpace.l1Norm y = ‖y‖ := by
    have hpos_coeff : 0 < 1 - M / β := sub_pos.mpr ((div_lt_one hβ).mpr h2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hterm2).resolve_left hpos_coeff.ne')
  have hl0_le : EuclideanSpace.l0Norm y ≤ 1 :=
    (l1Norm_eq_norm_iff_l0Norm_le_one y).mp hl1_eq
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_y; linarith
  have hl0_eq : EuclideanSpace.l0Norm y = 1 :=
    le_antisymm hl0_le (EuclideanSpace.l0Norm_pos_of_ne_zero hy_ne)
  rw [EuclideanSpace.l0Norm_def] at hl0_eq
  obtain ⟨i, hi_supp⟩ := Finset.card_eq_one.mp hl0_eq
  have hy_single : y = EuclideanSpace.single i (y i) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · have hj_not : j ∉ Finset.univ.filter (fun k : ι ↦ y k ≠ 0) := by
        rw [hi_supp]; exact Finset.notMem_singleton.mpr hji
      have hyj0 : y j = 0 := by
        by_contra hyj
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj⟩)
      simp [hji, hyj0]
  have hyi_abs : |y i| = r := by
    have h1_single : EuclideanSpace.l1Norm y = |y i| := by
      rw [hy_single, EuclideanSpace.l1Norm_single, PiLp.single_eq_same]
    linarith
  have hinner_eq : ⟪x, y⟫_ℝ = M * r := by
    have hsub : M * EuclideanSpace.l1Norm y - ⟪x, y⟫_ℝ = 0 := by
      by_contra hne_in
      exact (div_ne_zero hne_in hβ.ne') hterm1
    rw [hl1_eq, hnorm_y] at hsub
    linarith
  have hxy_prod : x i * y i = M * r := by
    have hinner_single : ⟪x, y⟫_ℝ = x i * y i := by
      rw [hy_single, EuclideanSpace.inner_single_right]
      simp [mul_comm]
    linarith
  have hxi_abs : |x i| = M := by
    refine le_antisymm (EuclideanSpace.abs_apply_le_pi_norm x i) ?_
    have hle_mul : M * r ≤ |x i| * r := by
      calc M * r = x i * y i := hxy_prod.symm
        _ ≤ |x i * y i| := le_abs_self _
        _ = |x i| * |y i| := abs_mul _ _
        _ = |x i| * r := by rw [hyi_abs]
    exact le_of_mul_le_mul_right hle_mul hr_pos
  have hi : IsArgmaxAbsIdx x i := isArgmaxAbsIdx_iff_abs_eq_pi_norm.mpr hxi_abs
  have hxi_ne : x i ≠ 0 := abs_pos.mp (by linarith)
  have hyi_eq : y i = (|x i| + (α - 1) * β) * Real.sign (x i) := by
    have hr_eq : |x i| + (α - 1) * β = r := by dsimp only [r]; linarith
    rw [hr_eq]
    have hmul : x i * y i = x i * (r * Real.sign (x i)) := by
      calc x i * y i = M * r := hxy_prod
        _ = |x i| * r := by rw [hxi_abs]
        _ = (Real.sign (x i) * x i) * r := by rw [sign_mul_self]
        _ = x i * (r * Real.sign (x i)) := by ring
    exact mul_left_cancel₀ hxi_ne hmul
  refine ⟨i, hi, ?_⟩
  rw [l1SubL2ProxAt_of_between i h1 h2.le, ← hyi_eq]
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · rw [hy_single]; simp [hji]

/-- Exact characterization of the global minimizer set on the upper boundary
$\|x\|_\infty = \beta$ ($\alpha \ge 0$, $\beta > 0$): $y$ minimizes $J_{x,\alpha,\beta}$ if and
only if $y$ agrees in sign with $x$, vanishes outside $\{j : |x_j| = \beta\}$, and has Euclidean
norm $\|y\|_2 = \alpha \beta$. -/
theorem mem_l1SubL2ProxSet_iff_of_between_eq
    {x : EuclideanSpace ℝ ι} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (h : ‖WithLp.ofLp x‖ = β) (y : EuclideanSpace ℝ ι) :
    y ∈ l1SubL2ProxSet x α β ↔
      (∀ j : ι, |x j| * |y j| = x j * y j ∧ (y j ≠ 0 → |x j| = β)) ∧ ‖y‖ = α * β := by
  classical
  have hM_pos : 0 < ‖WithLp.ofLp x‖ := by linarith
  have hne : Nonempty ι := nonempty_of_pi_norm_pos hM_pos
  set i₀ : ι := argmaxAbsIdx x
  have hxi₀_abs : |x i₀| = β := by rw [abs_argmaxAbsIdx_eq_pi_norm, h]
  have hxi₀_ne : x i₀ ≠ 0 := abs_pos.mp (by linarith)
  set y₀ : EuclideanSpace ℝ ι := (α * Real.sign (x i₀)) • EuclideanSpace.single i₀ β
  have hy₀_l1 : EuclideanSpace.l1Norm y₀ = α * β := by
    rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_single, abs_mul, abs_of_nonneg hα,
      abs_sign_of_ne_zero hxi₀_ne, mul_one, abs_of_pos hβ]
  have hy₀_norm : ‖y₀‖ = α * β := by
    rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hα, abs_sign_of_ne_zero hxi₀_ne, mul_one, abs_of_pos hβ]
  have hy₀_inner : ⟪x, y₀⟫_ℝ = α * β ^ 2 := by
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply, star_trivial]
    calc α * Real.sign (x i₀) * (β * x i₀)
        = α * β * (Real.sign (x i₀) * x i₀) := by ring
      _ = α * β * |x i₀| := by rw [sign_mul_self]
      _ = α * β ^ 2 := by rw [hxi₀_abs]; ring
  have hgap_eq : ∀ z : EuclideanSpace ℝ ι,
      l1SubL2ProxObj x α β z - l1SubL2ProxObj x α β 0 + (α * β) ^ 2 / (2 * β) =
        (β * EuclideanSpace.l1Norm z - ⟪x, z⟫_ℝ) / β +
          (‖z‖ - α * β) ^ 2 / (2 * β) := fun z ↦ by
    rw [l1SubL2ProxObj_sub_zero_eq]
    field_simp [hβ.ne']
    ring
  have hy₀_gap :
      l1SubL2ProxObj x α β y₀ - l1SubL2ProxObj x α β 0 + (α * β) ^ 2 / (2 * β) = 0 := by
    rw [hgap_eq y₀, hy₀_l1, hy₀_norm, hy₀_inner]
    field_simp [hβ.ne']
    ring
  have hy₀_min : IsMinOn (l1SubL2ProxObj x α β) Set.univ y₀ := by
    rw [isMinOn_univ_iff]
    intro z
    have ht1 : 0 ≤ (β * EuclideanSpace.l1Norm z - ⟪x, z⟫_ℝ) / β :=
      div_nonneg (sub_nonneg.mpr (by simpa [h] using inner_le_pi_norm_mul_l1Norm x z)) hβ.le
    have ht2 : 0 ≤ (‖z‖ - α * β) ^ 2 / (2 * β) := by positivity
    have hz_gap := hgap_eq z
    linarith
  have hmem_iff_terms : y ∈ l1SubL2ProxSet x α β ↔
      β * EuclideanSpace.l1Norm y = ⟪x, y⟫_ℝ ∧ ‖y‖ = α * β := by
    have ht1 : 0 ≤ (β * EuclideanSpace.l1Norm y - ⟪x, y⟫_ℝ) / β :=
      div_nonneg (sub_nonneg.mpr (by simpa [h] using inner_le_pi_norm_mul_l1Norm x y)) hβ.le
    have ht2 : 0 ≤ (‖y‖ - α * β) ^ 2 / (2 * β) := by positivity
    constructor
    · intro hy
      have hle : l1SubL2ProxObj x α β y ≤ l1SubL2ProxObj x α β y₀ :=
        (mem_l1SubL2ProxSet_iff.mp hy) (Set.mem_univ _)
      have hy_gap := hgap_eq y
      have hsum_nonpos : (β * EuclideanSpace.l1Norm y - ⟪x, y⟫_ℝ) / β +
          (‖y‖ - α * β) ^ 2 / (2 * β) ≤ 0 := by linarith
      have hdiv1 : (β * EuclideanSpace.l1Norm y - ⟪x, y⟫_ℝ) / β = 0 := by linarith
      have hdiv2 : (‖y‖ - α * β) ^ 2 / (2 * β) = 0 := by linarith
      refine ⟨?_, ?_⟩
      · by_contra hne_in
        exact (div_ne_zero (sub_ne_zero.mpr hne_in) hβ.ne') hdiv1
      · have hsq : (‖y‖ - α * β) ^ 2 = 0 := by
          by_contra hne_sq
          have hpos : 0 < (‖y‖ - α * β) ^ 2 / (2 * β) :=
            div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne_sq)) (by positivity)
          linarith
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · rintro ⟨hlin, hnorm⟩
      rw [mem_l1SubL2ProxSet_iff, isMinOn_univ_iff]
      intro z
      have ht1z : 0 ≤ (β * EuclideanSpace.l1Norm z - ⟪x, z⟫_ℝ) / β :=
        div_nonneg (sub_nonneg.mpr (by simpa [h] using inner_le_pi_norm_mul_l1Norm x z)) hβ.le
      have ht2z : 0 ≤ (‖z‖ - α * β) ^ 2 / (2 * β) := by positivity
      have hy_gap0 :
          l1SubL2ProxObj x α β y - l1SubL2ProxObj x α β 0 + (α * β) ^ 2 / (2 * β) = 0 := by
        rw [hgap_eq y, hlin, hnorm, sub_self]
        ring
      have hz_gap := hgap_eq z
      linarith
  rw [hmem_iff_terms]
  have hsum_iff : β * EuclideanSpace.l1Norm y = ⟪x, y⟫_ℝ ↔
      ∀ j : ι, |x j| * |y j| = x j * y j ∧ (y j ≠ 0 → |x j| = β) := by
    have hdiff_sum : β * EuclideanSpace.l1Norm y - ⟪x, y⟫_ℝ =
        ∑ j : ι, (β * |y j| - x j * y j) := by
      rw [EuclideanSpace.l1Norm_def, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    have hnonneg_term : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ β * |y j| - x j * y j := fun j _ ↦ by
      have hxj : |x j| ≤ β := h ▸ EuclideanSpace.abs_apply_le_pi_norm x j
      have hmul : x j * y j ≤ |x j| * |y j| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg (y j)]
    rw [← sub_eq_zero, hdiff_sum, Finset.sum_eq_zero_iff_of_nonneg hnonneg_term]
    refine ⟨fun hzero j ↦ ?_, fun hcoord j _ ↦ ?_⟩
    · have hjb : β * |y j| = x j * y j := sub_eq_zero.mp (hzero j (Finset.mem_univ j))
      have hxj : |x j| ≤ β := h ▸ EuclideanSpace.abs_apply_le_pi_norm x j
      have hmul : x j * y j ≤ |x j| * |y j| := by rw [← abs_mul]; exact le_abs_self _
      have habs_mul : |x j| * |y j| = x j * y j := by
        nlinarith [abs_nonneg (y j)]
      refine ⟨habs_mul, fun hyj ↦ ?_⟩
      have hby : |x j| * |y j| = β * |y j| := by linarith
      exact mul_right_cancel₀ (abs_ne_zero.mpr hyj) hby
    · obtain ⟨habs_mul, himp⟩ := hcoord j
      by_cases hyj : y j = 0
      · simp [hyj]
      · rw [← himp hyj, habs_mul, sub_self]
  exact and_congr_left' hsum_iff

end CaseTwo

section CaseThree

variable {ι : Type*} [Fintype ι]

/-- Quadratic optimality gap in Case 3 ($\|x\|_\infty \le (1 - \alpha)\beta$, $\alpha \ge 0$,
$\beta > 0$): $\|y\|_2^2 / (2\beta) \le J_{x,\alpha,\beta}(y) - J_{x,\alpha,\beta}(0)$ for every
$y \in \mathbb{R}^\iota$. -/
theorem l1SubL2ProxObj_sub_zero_of_le
    {x : EuclideanSpace ℝ ι} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (h : ‖WithLp.ofLp x‖ ≤ (1 - α) * β) (y : EuclideanSpace ℝ ι) :
    ‖y‖ ^ 2 / (2 * β) ≤ l1SubL2ProxObj x α β y - l1SubL2ProxObj x α β 0 := by
  have hinner : ⟪x, y⟫_ℝ ≤ (1 - α) * β * EuclideanSpace.l1Norm y :=
    (inner_le_pi_norm_mul_l1Norm x y).trans
      (mul_le_mul_of_nonneg_right h (EuclideanSpace.l1Norm_nonneg y))
  have hdiv : ⟪x, y⟫_ℝ / β ≤ (1 - α) * EuclideanSpace.l1Norm y :=
    (div_le_iff₀ hβ).mpr (by linarith)
  have hl1 : (1 - α) * EuclideanSpace.l1Norm y ≤ l1SubL2 α y :=
    one_sub_mul_l1Norm_le_l1SubL2 hα y
  have hobj := l1SubL2ProxObj_sub_zero_eq x α β y
  rw [← l1SubL2_def] at hobj
  have hsplit : (‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) / (2 * β) =
      ‖y‖ ^ 2 / (2 * β) - ⟪x, y⟫_ℝ / β := by
    field_simp [hβ.ne']
  rw [hsplit] at hobj
  linarith

/-- Global optimality of $0$ in Case 3 ($\|x\|_\infty \le (1 - \alpha)\beta$, $\alpha \ge 0$,
$\beta > 0$). -/
theorem isMinOn_l1SubL2ProxObj_of_le
    {x : EuclideanSpace ℝ ι} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (h : ‖WithLp.ofLp x‖ ≤ (1 - α) * β) :
    IsMinOn (l1SubL2ProxObj x α β) Set.univ 0 := by
  rw [isMinOn_univ_iff]
  intro y
  have hnonneg : 0 ≤ ‖y‖ ^ 2 / (2 * β) := by positivity
  have hle := l1SubL2ProxObj_sub_zero_of_le hα hβ h y
  linarith

/-- Uniqueness of the zero global minimizer in Case 3 ($\|x\|_\infty \le (1 - \alpha)\beta$,
$\alpha \ge 0$, $\beta > 0$). -/
theorem eq_zero_of_isMinOn_of_le
    {x : EuclideanSpace ℝ ι} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (h : ‖WithLp.ofLp x‖ ≤ (1 - α) * β) {y : EuclideanSpace ℝ ι}
    (hy : IsMinOn (l1SubL2ProxObj x α β) Set.univ y) :
    y = 0 := by
  have hle_min : l1SubL2ProxObj x α β y ≤ l1SubL2ProxObj x α β 0 := hy (Set.mem_univ _)
  have hgap := l1SubL2ProxObj_sub_zero_of_le hα hβ h y
  have hsq_nonpos : ‖y‖ ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hdiv_pos : 0 < ‖y‖ ^ 2 / (2 * β) := div_pos hpos (by positivity)
    linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _)))

end CaseThree

section UnifiedAndDualBounds

variable {ι : Type*} [Fintype ι]

/-- Unified global optimality of Lou and Yan's closed-form operator `Optimization.l1SubL2Prox x α β`
for all $x \in \mathbb{R}^\iota$, $0 \le \alpha \le 1$, and $\beta > 0$. -/
theorem isMinOn_l1SubL2ProxObj [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < β) :
    IsMinOn (l1SubL2ProxObj x α β) Set.univ (l1SubL2Prox x α β) := by
  rcases lt_or_ge β ‖WithLp.ofLp x‖ with h1 | h1
  · exact isMinOn_l1SubL2ProxObj_of_beta_lt hα0 hβ h1
  · rcases lt_or_ge ((1 - α) * β) ‖WithLp.ofLp x‖ with h2 | h2
    · have hM_pos : 0 < ‖WithLp.ofLp x‖ :=
        lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hα1) hβ.le) h2
      have hne : Nonempty ι := nonempty_of_pi_norm_pos hM_pos
      rw [l1SubL2Prox_eq_l1SubL2ProxAt]
      exact isMinOn_l1SubL2ProxObj_of_between hα1 hβ h2 h1 (isArgmaxAbsIdx_argmaxAbsIdx x)
    · rw [l1SubL2Prox_of_le hα0 hβ.le h2]
      exact isMinOn_l1SubL2ProxObj_of_le hα0 hβ h2

/-- Membership of `Optimization.l1SubL2Prox x α β` in `Optimization.l1SubL2ProxSet x α β` for
$0 \le \alpha \le 1$ and $\beta > 0$. -/
theorem l1SubL2Prox_mem_l1SubL2ProxSet [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < β) :
    l1SubL2Prox x α β ∈ l1SubL2ProxSet x α β :=
  mem_l1SubL2ProxSet_iff.mpr (isMinOn_l1SubL2ProxObj x hα0 hα1 hβ)

/-- Nonemptiness of the global minimizer set `Optimization.l1SubL2ProxSet x α β` for
$0 \le \alpha \le 1$ and $\beta > 0$. -/
theorem nonempty_l1SubL2ProxSet
    (x : EuclideanSpace ℝ ι) {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < β) :
    (l1SubL2ProxSet x α β).Nonempty := by
  classical
  exact ⟨l1SubL2Prox x α β, l1SubL2Prox_mem_l1SubL2ProxSet x hα0 hα1 hβ⟩

/-- Specialization of `Optimization.l1SubL2Prox` at weight $\alpha = 0$ ($\beta > 0$): it reduces
to coordinatewise soft thresholding `EuclideanSpace.softThreshold β x`. -/
@[simp]
theorem l1SubL2Prox_zero_weight [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) {β : ℝ} (hβ : 0 < β) :
    l1SubL2Prox x 0 β = EuclideanSpace.softThreshold β x := by
  rcases lt_or_ge β ‖WithLp.ofLp x‖ with h1 | h1
  · have hxi_ne : ‖EuclideanSpace.softThreshold β x‖ ≠ 0 :=
      (norm_softThreshold_pos_of_beta_lt hβ.le h1).ne'
    rw [l1SubL2Prox_of_beta_lt hβ.le h1, zero_mul, add_zero, div_self hxi_ne, one_smul]
  · have hle : ‖WithLp.ofLp x‖ ≤ (1 - (0 : ℝ)) * β := by simpa using h1
    rw [l1SubL2Prox_of_le le_rfl hβ.le hle]
    symm
    exact (EuclideanSpace.softThreshold_eq_zero_iff hβ.le x).mpr fun j ↦
      (EuclideanSpace.abs_apply_le_pi_norm x j).trans h1

private lemma pi_norm_sub_softThreshold_le {x : EuclideanSpace ℝ ι} {β : ℝ} (hβ : 0 ≤ β) :
    ‖WithLp.ofLp (x - EuclideanSpace.softThreshold β x)‖ ≤ β := by
  rw [Pi.norm_def]
  exact_mod_cast Finset.sup_le (a := (⟨β, hβ⟩ : NNReal)) fun j _ ↦ by
    change |(x - EuclideanSpace.softThreshold β x) j| ≤ β
    rw [WithLp.ofLp_sub, Pi.sub_apply, EuclideanSpace.softThreshold_apply, abs_sub_comm]
    exact Real.abs_softThreshold_sub_self_le hβ (x j)

private lemma pi_norm_sub_le_of_mem_l1SubL2ProxSet_of_le
    {x y : EuclideanSpace ℝ ι} {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hle : ‖WithLp.ofLp x‖ ≤ β) (hy : y ∈ l1SubL2ProxSet x α β) :
    ‖WithLp.ofLp (x - y)‖ ≤ β := by
  classical
  rw [Pi.norm_def]
  exact_mod_cast Finset.sup_le (a := (⟨β, hβ.le⟩ : NNReal)) fun j _ ↦ by
    change |x j - y j| ≤ β
    rcases le_or_gt ‖WithLp.ofLp x‖ ((1 - α) * β) with hlow | hlow
    · have hy0 : y = 0 := eq_zero_of_isMinOn_of_le hα0 hβ hlow hy
      rw [hy0, PiLp.zero_apply, sub_zero]
      exact (EuclideanSpace.abs_apply_le_pi_norm x j).trans hle
    · rcases lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨i, hi, hyi⟩ := eq_l1SubL2ProxAt_of_isMinOn_of_between_lt hα1 hβ hlow hlt hy
        rw [hyi, l1SubL2ProxAt_of_between i hlow hle]
        by_cases hji : j = i
        · subst hji
          have hM_eq : |x j| = ‖WithLp.ofLp x‖ := isArgmaxAbsIdx_iff_abs_eq_pi_norm.mp hi
          set r : ℝ := |x j| + (α - 1) * β
          have hcoord : ((r * Real.sign (x j)) • EuclideanSpace.single j (1 : ℝ)) j =
              r * Real.sign (x j) := by
            simp
          rw [hcoord]
          have hsub : x j - r * Real.sign (x j) = Real.sign (x j) * ((1 - α) * β) := by
            calc x j - r * Real.sign (x j)
                = Real.sign (x j) * |x j| - r * Real.sign (x j) := by rw [sign_mul_abs]
              _ = Real.sign (x j) * ((1 - α) * β) := by dsimp only [r]; ring
          have hnonneg_rem : 0 ≤ (1 - α) * β := mul_nonneg (sub_nonneg.mpr hα1) hβ.le
          rw [hsub, abs_mul, abs_of_nonneg hnonneg_rem]
          calc |Real.sign (x j)| * ((1 - α) * β)
              ≤ 1 * ((1 - α) * β) := by
                rcases Real.sign_apply_eq (x j) with hs | hs | hs <;> simp [hs, hnonneg_rem]
            _ = (1 - α) * β := one_mul _
            _ ≤ β := by nlinarith [mul_nonneg hα0 hβ.le]
        · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_of_ne (p := 2) hji, mul_zero,
            sub_zero]
          exact (EuclideanSpace.abs_apply_le_pi_norm x j).trans hle
      · obtain ⟨hcoord, hnorm⟩ := (mem_l1SubL2ProxSet_iff_of_between_eq hα0 hβ heq y).mp hy
        by_cases hyj : y j = 0
        · rw [hyj, sub_zero]
          exact (EuclideanSpace.abs_apply_le_pi_norm x j).trans hle
        · obtain ⟨habs_mul, himp⟩ := hcoord j
          have hxj : |x j| = β := himp hyj
          have hyj_le_norm : |y j| ≤ ‖y‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j
          have hyj_le_beta : |y j| ≤ β := by
            calc |y j| ≤ ‖y‖ := hyj_le_norm
              _ = α * β := hnorm
              _ ≤ 1 * β := mul_le_mul_of_nonneg_right hα1 hβ.le
              _ = β := one_mul β
          have hsq : (x j - y j) ^ 2 ≤ β ^ 2 := by
            calc (x j - y j) ^ 2
                = (x j) ^ 2 - 2 * (x j * y j) + (y j) ^ 2 := by ring
              _ = |x j| ^ 2 - 2 * (|x j| * |y j|) + |y j| ^ 2 := by
                  rw [sq_abs, sq_abs, habs_mul]
              _ = (β - |y j|) ^ 2 := by rw [hxj]; ring
              _ ≤ β ^ 2 :=
                sq_le_sq' (by linarith [abs_nonneg (y j)])
                  (by linarith [abs_nonneg (y j)])
          exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hβ.le)

/-- Dual $\ell_\infty$ residual bound: every global minimizer
$y \in \mathrm{prox}_{\alpha,\beta}(x)$ ($0 \le \alpha \le 1$, $\beta > 0$) satisfies
$\|x - y\|_\infty / \beta \le 1 + \alpha$. -/
theorem pi_norm_sub_div_le_of_mem_l1SubL2ProxSet
    {x y : EuclideanSpace ℝ ι} {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hy : y ∈ l1SubL2ProxSet x α β) :
    ‖WithLp.ofLp (x - y)‖ / β ≤ 1 + α := by
  classical
  refine (div_le_iff₀ hβ).mpr ?_
  rcases lt_or_ge β ‖WithLp.ofLp x‖ with hgt | hle
  · set ξ := EuclideanSpace.softThreshold β x
    have hxi_pos : 0 < ‖ξ‖ := norm_softThreshold_pos_of_beta_lt hβ.le hgt
    have hy_eq : y = ((‖ξ‖ + α * β) / ‖ξ‖) • ξ := by
      rw [eq_l1SubL2Prox_of_isMinOn_of_beta_lt hα0 hβ hgt hy, l1SubL2Prox_of_beta_lt hβ.le hgt]
    have hdecomp : x - y = (x - ξ) - (α * β / ‖ξ‖) • ξ := by
      rw [hy_eq, show (‖ξ‖ + α * β) / ‖ξ‖ = 1 + α * β / ‖ξ‖ from by field_simp [hxi_pos.ne'],
        add_smul, one_smul, sub_add_eq_sub_sub]
    have hsmul_norm : ‖(α * β / ‖ξ‖) • ξ‖ = α * β := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      field_simp [hxi_pos.ne']
    calc ‖WithLp.ofLp (x - y)‖
        = ‖WithLp.ofLp (x - ξ) - WithLp.ofLp ((α * β / ‖ξ‖) • ξ)‖ := by
            rw [hdecomp, WithLp.ofLp_sub]
      _ ≤ ‖WithLp.ofLp (x - ξ)‖ + ‖WithLp.ofLp ((α * β / ‖ξ‖) • ξ)‖ := norm_sub_le _ _
      _ ≤ β + ‖(α * β / ‖ξ‖) • ξ‖ :=
            add_le_add (pi_norm_sub_softThreshold_le hβ.le) (EuclideanSpace.pi_norm_le_norm _)
      _ = (1 + α) * β := by rw [hsmul_norm]; ring
  · exact (pi_norm_sub_le_of_mem_l1SubL2ProxSet_of_le hα0 hα1 hβ hle hy).trans
      (by nlinarith [mul_nonneg hα0 hβ.le])

/-- Dual $\ell_2$ residual bound: every global minimizer $y \in \mathrm{prox}_{\alpha,\beta}(x)$
($0 \le \alpha \le 1$, $\beta > 0$) satisfies $\|x - y\|_2 / \beta \le \sqrt{|\iota|} + \alpha$. -/
theorem norm_sub_div_le_of_mem_l1SubL2ProxSet
    {x y : EuclideanSpace ℝ ι} {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hy : y ∈ l1SubL2ProxSet x α β) :
    ‖x - y‖ / β ≤ Real.sqrt (Fintype.card ι) + α := by
  classical
  refine (div_le_iff₀ hβ).mpr ?_
  rcases lt_or_ge β ‖WithLp.ofLp x‖ with hgt | hle
  · set ξ := EuclideanSpace.softThreshold β x
    have hxi_pos : 0 < ‖ξ‖ := norm_softThreshold_pos_of_beta_lt hβ.le hgt
    have hy_eq : y = ((‖ξ‖ + α * β) / ‖ξ‖) • ξ := by
      rw [eq_l1SubL2Prox_of_isMinOn_of_beta_lt hα0 hβ hgt hy, l1SubL2Prox_of_beta_lt hβ.le hgt]
    have hdecomp : x - y = (x - ξ) - (α * β / ‖ξ‖) • ξ := by
      rw [hy_eq, show (‖ξ‖ + α * β) / ‖ξ‖ = 1 + α * β / ‖ξ‖ from by field_simp [hxi_pos.ne'],
        add_smul, one_smul, sub_add_eq_sub_sub]
    have hsmul_norm : ‖(α * β / ‖ξ‖) • ξ‖ = α * β := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      field_simp [hxi_pos.ne']
    have hx_xi_l2 : ‖x - ξ‖ ≤ Real.sqrt (Fintype.card ι) * β :=
      (EuclideanSpace.norm_le_sqrt_card_mul_pi_norm (x - ξ)).trans
        (mul_le_mul_of_nonneg_left (pi_norm_sub_softThreshold_le hβ.le) (Real.sqrt_nonneg _))
    calc ‖x - y‖
        = ‖(x - ξ) - (α * β / ‖ξ‖) • ξ‖ := by rw [hdecomp]
      _ ≤ ‖x - ξ‖ + ‖(α * β / ‖ξ‖) • ξ‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (Fintype.card ι) * β + α * β := add_le_add hx_xi_l2 hsmul_norm.le
      _ = (Real.sqrt (Fintype.card ι) + α) * β := by ring
  · have hpi := pi_norm_sub_le_of_mem_l1SubL2ProxSet_of_le hα0 hα1 hβ hle hy
    have hl2 : ‖x - y‖ ≤ Real.sqrt (Fintype.card ι) * β :=
      (EuclideanSpace.norm_le_sqrt_card_mul_pi_norm (x - y)).trans
        (mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg _))
    nlinarith [mul_nonneg hα0 hβ.le]

end UnifiedAndDualBounds

section Witnesses

private lemma pi_norm_fin2_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.ofLp u‖ = max |u 0| |u 1| := by
  rw [Pi.norm_def]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sup_insert, Finset.sup_singleton]
  simp [NNReal.coe_max, Real.norm_eq_abs]

private lemma norm_fin2_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ = Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

/-- Concrete `Fin 2` witnesses confirming non-vacuity, exact closed-form values, and unique
global optimality across all three proximal regimes of `Optimization.l1SubL2Prox`. -/
theorem exists_l1SubL2Prox_three_regimes_fin2 :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∃ (x : EuclideanSpace ℝ (Fin 2)) (α β : ℝ),
        0 ≤ α ∧ α ≤ 1 ∧ 0 < β ∧ β < ‖WithLp.ofLp x‖ ∧
          EuclideanSpace.l0Norm (l1SubL2Prox x α β) = 2 ∧
          l1SubL2ProxSet x α β = {l1SubL2Prox x α β}) ∧
      (∃ (x : EuclideanSpace ℝ (Fin 2)) (α β : ℝ),
        0 ≤ α ∧ α ≤ 1 ∧ 0 < β ∧ (1 - α) * β < ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ < β ∧
          EuclideanSpace.l0Norm (l1SubL2Prox x α β) = 1 ∧
          l1SubL2ProxSet x α β = {l1SubL2Prox x α β}) ∧
      (∃ (x : EuclideanSpace ℝ (Fin 2)) (α β : ℝ),
        0 ≤ α ∧ α ≤ 1 ∧ 0 < β ∧ ‖WithLp.ofLp x‖ ≤ (1 - α) * β ∧
          l1SubL2Prox x α β = 0 ∧
          l1SubL2ProxSet x α β = {0}) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · set x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 5]
    have hpi₁ : ‖WithLp.ofLp x₁‖ = 5 := by
      rw [pi_norm_fin2_eq]; norm_num [x₁]
    have hgt₁ : (1 : ℝ) < ‖WithLp.ofLp x₁‖ := by linarith
    have hxi_eq : EuclideanSpace.softThreshold 1 x₁ = WithLp.toLp 2 ![3, 4] := by
      ext i; fin_cases i
      · change Real.softThreshold 1 (x₁ 0) = 3
        rw [show x₁ 0 = 4 from rfl, Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
      · change Real.softThreshold 1 (x₁ 1) = 4
        rw [show x₁ 1 = 5 from rfl, Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
    have hxi_norm : ‖EuclideanSpace.softThreshold 1 x₁‖ = 5 := by
      rw [hxi_eq, norm_fin2_eq]
      have hsq : ((WithLp.toLp 2 (![3, 4] : Fin 2 → ℝ)) 0) ^ 2 +
          ((WithLp.toLp 2 (![3, 4] : Fin 2 → ℝ)) 1) ^ 2 = 5 ^ 2 := by
        norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hprox₁ : l1SubL2Prox x₁ (1 / 2) 1 = WithLp.toLp 2 ![33 / 10, 22 / 5] := by
      rw [l1SubL2Prox_of_beta_lt (by norm_num) hgt₁, hxi_norm, hxi_eq]
      ext i; fin_cases i <;> norm_num
    have hl0₁ : EuclideanSpace.l0Norm (l1SubL2Prox x₁ (1 / 2) 1) = 2 := by
      rw [hprox₁, EuclideanSpace.l0Norm_def]
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦
          (WithLp.toLp 2 (![33 / 10, 22 / 5] : Fin 2 → ℝ)) j ≠ 0) = Finset.univ := by
        ext j; fin_cases j <;> norm_num
      rw [hfilt, Finset.card_fin]
    have hset₁ : l1SubL2ProxSet x₁ (1 / 2) 1 = {l1SubL2Prox x₁ (1 / 2) 1} := by
      rw [Set.eq_singleton_iff_unique_mem]
      exact ⟨l1SubL2Prox_mem_l1SubL2ProxSet x₁ (by norm_num) (by norm_num) (by norm_num),
        fun y hy ↦ eq_l1SubL2Prox_of_isMinOn_of_beta_lt (by norm_num) (by norm_num) hgt₁ hy⟩
    exact ⟨x₁, 1 / 2, 1, by norm_num, by norm_num, by norm_num, hgt₁, hl0₁, hset₁⟩
  · set x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 2]
    have hpi₂ : ‖WithLp.ofLp x₂‖ = 3 / 4 := by
      rw [pi_norm_fin2_eq]; norm_num [x₂]
    have hlow₂ : (1 - (1 / 2 : ℝ)) * 1 < ‖WithLp.ofLp x₂‖ := by linarith
    have hhigh₂ : ‖WithLp.ofLp x₂‖ < 1 := by linarith
    have hnot1 : ¬ IsArgmaxAbsIdx x₂ 1 := by
      intro h
      have h01 := h 0
      norm_num [x₂] at h01
    have hset₂ : l1SubL2ProxSet x₂ (1 / 2) 1 = {l1SubL2Prox x₂ (1 / 2) 1} := by
      rw [Set.eq_singleton_iff_unique_mem]
      refine ⟨l1SubL2Prox_mem_l1SubL2ProxSet x₂ (by norm_num) (by norm_num) (by norm_num),
        fun y hy ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ :=
        eq_l1SubL2ProxAt_of_isMinOn_of_between_lt (by norm_num) (by norm_num) hlow₂ hhigh₂ hy
      have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · exact False.elim (hnot1 hi)
      have harg_eq : argmaxAbsIdx x₂ = 0 := by
        have ha := isArgmaxAbsIdx_argmaxAbsIdx x₂
        rcases Fin.exists_fin_two.mp ⟨argmaxAbsIdx x₂, rfl⟩ with hidx | hidx
        · exact hidx
        · rw [hidx] at ha; exact False.elim (hnot1 ha)
      rw [hi0, l1SubL2Prox_eq_l1SubL2ProxAt, harg_eq]
    obtain ⟨i, hi_arg, hi_eq⟩ := l1SubL2Prox_of_between (x := x₂) (α := 1 / 2) (β := 1)
      (by norm_num) (by norm_num) hlow₂ hhigh₂.le
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · exact False.elim (hnot1 hi_arg)
    subst hi0
    have hne_coeff : (|x₂ 0| + (1 / 2 - 1) * 1) * Real.sign (x₂ 0) ≠ 0 := by
      rw [show x₂ 0 = 3 / 4 from rfl, Real.sign_of_pos (by norm_num)]
      norm_num
    have hl0₂ : EuclideanSpace.l0Norm (l1SubL2Prox x₂ (1 / 2) 1) = 1 := by
      rw [hi_eq, EuclideanSpace.l0Norm_smul_of_ne_zero hne_coeff,
        EuclideanSpace.l0Norm_single_of_ne_zero 0 one_ne_zero]
    exact ⟨x₂, 1 / 2, 1, by norm_num, by norm_num, by norm_num, hlow₂, hhigh₂, hl0₂, hset₂⟩
  · set x₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -1 / 4]
    have hpi₃ : ‖WithLp.ofLp x₃‖ = 1 / 2 := by
      rw [pi_norm_fin2_eq]; norm_num [x₃]
    have hle₃ : ‖WithLp.ofLp x₃‖ ≤ (1 - (1 / 2 : ℝ)) * 1 := by linarith
    have hprox₃ : l1SubL2Prox x₃ (1 / 2) 1 = 0 :=
      l1SubL2Prox_of_le (by norm_num) (by norm_num) hle₃
    have hset₃ : l1SubL2ProxSet x₃ (1 / 2) 1 = {0} := by
      rw [Set.eq_singleton_iff_unique_mem]
      exact ⟨mem_l1SubL2ProxSet_iff.mpr (isMinOn_l1SubL2ProxObj_of_le (by norm_num) (by norm_num)
        hle₃), fun y hy ↦ eq_zero_of_isMinOn_of_le (by norm_num) (by norm_num) hle₃ hy⟩
    exact ⟨x₃, 1 / 2, 1, by norm_num, by norm_num, by norm_num, hle₃, hprox₃, hset₃⟩

/-- Concrete `Fin 2` witnesses demonstrating tie multiplicity in Case 2: both strict-interior
coordinate ties (`(1 - α) * β < ‖WithLp.ofLp x‖ < β`, yielding two distinct 1-sparse minimizers)
and boundary ties (`‖WithLp.ofLp x‖ = β`, yielding a 2-sparse minimizer on the sphere of radius
`α * β`). -/
theorem exists_l1SubL2Prox_tie_multiplicity_fin2 :
    (∃ (x : EuclideanSpace ℝ (Fin 2)) (α β : ℝ),
      0 ≤ α ∧ α ≤ 1 ∧ 0 < β ∧ (1 - α) * β < ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ < β ∧
        l1SubL2ProxAt x α β 0 ∈ l1SubL2ProxSet x α β ∧
        l1SubL2ProxAt x α β 1 ∈ l1SubL2ProxSet x α β ∧
        l1SubL2ProxAt x α β 0 ≠ l1SubL2ProxAt x α β 1 ∧
        l1SubL2ProxSet x α β = {l1SubL2ProxAt x α β 0, l1SubL2ProxAt x α β 1}) ∧
    (∃ (x y : EuclideanSpace ℝ (Fin 2)) (α β : ℝ),
      0 ≤ α ∧ α ≤ 1 ∧ 0 < β ∧ ‖WithLp.ofLp x‖ = β ∧
        y ∈ l1SubL2ProxSet x α β ∧ EuclideanSpace.l0Norm y = 2 ∧
        l1SubL2ProxAt x α β 0 ∈ l1SubL2ProxSet x α β ∧
        y ≠ l1SubL2ProxAt x α β 0) := by
  refine ⟨?_, ?_⟩
  · set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, -3 / 4]
    have hpi : ‖WithLp.ofLp x‖ = 3 / 4 := by
      rw [pi_norm_fin2_eq]; norm_num [x]
    have hlow : (1 - (1 / 2 : ℝ)) * 1 < ‖WithLp.ofLp x‖ := by linarith
    have hhigh : ‖WithLp.ofLp x‖ < 1 := by linarith
    have harg0 : IsArgmaxAbsIdx x 0 :=
      isArgmaxAbsIdx_iff_abs_eq_pi_norm.mpr (by rw [hpi]; norm_num [x])
    have harg1 : IsArgmaxAbsIdx x 1 :=
      isArgmaxAbsIdx_iff_abs_eq_pi_norm.mpr (by rw [hpi]; norm_num [x])
    have hmem0 : l1SubL2ProxAt x (1 / 2) 1 0 ∈ l1SubL2ProxSet x (1 / 2) 1 :=
      mem_l1SubL2ProxSet_iff.mpr
        (isMinOn_l1SubL2ProxObj_of_between (by norm_num) (by norm_num) hlow hhigh.le harg0)
    have hmem1 : l1SubL2ProxAt x (1 / 2) 1 1 ∈ l1SubL2ProxSet x (1 / 2) 1 :=
      mem_l1SubL2ProxSet_iff.mpr
        (isMinOn_l1SubL2ProxObj_of_between (by norm_num) (by norm_num) hlow hhigh.le harg1)
    have hne : l1SubL2ProxAt x (1 / 2) 1 0 ≠ l1SubL2ProxAt x (1 / 2) 1 1 := by
      rw [l1SubL2ProxAt_of_between 0 hlow hhigh.le, l1SubL2ProxAt_of_between 1 hlow hhigh.le]
      intro h
      have h0 := PiLp.ext_iff.mp h 0
      rw [show x 0 = 3 / 4 from rfl, Real.sign_of_pos (by norm_num)] at h0
      norm_num at h0
    have hset : l1SubL2ProxSet x (1 / 2) 1 =
        {l1SubL2ProxAt x (1 / 2) 1 0, l1SubL2ProxAt x (1 / 2) 1 1} := by
      ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ :=
          eq_l1SubL2ProxAt_of_isMinOn_of_between_lt (by norm_num) (by norm_num) hlow hhigh hy
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact hmem0
        · exact hmem1
    exact ⟨x, 1 / 2, 1, by norm_num, by norm_num, by norm_num, hlow, hhigh, hmem0, hmem1, hne, hset⟩
  · set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 10, 4 / 10]
    have hpi : ‖WithLp.ofLp x‖ = 1 := by
      rw [pi_norm_fin2_eq]; norm_num [x]
    have hnorm_y : ‖y‖ = (1 / 2 : ℝ) * 1 := by
      rw [norm_fin2_eq]
      have hsq : (y 0) ^ 2 + (y 1) ^ 2 = (1 / 2 : ℝ) ^ 2 := by norm_num [y]
      rw [hsq, Real.sqrt_sq (by norm_num)]
      ring
    have hymem : y ∈ l1SubL2ProxSet x (1 / 2) 1 := by
      rw [mem_l1SubL2ProxSet_iff_of_between_eq (by norm_num) (by norm_num) hpi y]
      refine ⟨fun j ↦ ?_, hnorm_y⟩
      fin_cases j
      · norm_num [x, y]
      · norm_num [x, y]
    have hl0_y : EuclideanSpace.l0Norm y = 2 := by
      rw [EuclideanSpace.l0Norm_def]
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ y j ≠ 0) = Finset.univ := by
        ext j; fin_cases j <;> norm_num [y]
      rw [hfilt, Finset.card_fin]
    have hlow : (1 - (1 / 2 : ℝ)) * 1 < ‖WithLp.ofLp x‖ := by linarith
    have harg0 : IsArgmaxAbsIdx x 0 :=
      isArgmaxAbsIdx_iff_abs_eq_pi_norm.mpr (by rw [hpi]; norm_num [x])
    have hmem0 : l1SubL2ProxAt x (1 / 2) 1 0 ∈ l1SubL2ProxSet x (1 / 2) 1 :=
      mem_l1SubL2ProxSet_iff.mpr
        (isMinOn_l1SubL2ProxObj_of_between (by norm_num) (by norm_num) hlow hpi.le harg0)
    have hne : y ≠ l1SubL2ProxAt x (1 / 2) 1 0 := by
      rw [l1SubL2ProxAt_of_between 0 hlow hpi.le]
      intro h
      have h1 := PiLp.ext_iff.mp h 1
      norm_num [y] at h1
    exact ⟨x, y, 1 / 2, 1, by norm_num, by norm_num, by norm_num, hpi, hymem, hl0_y, hmem0, hne⟩

end Witnesses

end Optimization
