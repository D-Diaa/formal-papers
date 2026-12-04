/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Closed-Ball Chord-Angle Bounds in Real Inner Product Spaces

This module establishes the sharp unoriented chord-angle bound from an exterior point `x` to any
point `y` in a closed ball `Metric.closedBall c R` of a real inner product space, together with
exact attainment under an orthogonal unit direction (or `2 ≤ Module.finrank ℝ E` in finite
dimensions) and concrete `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)` evaluations.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.InnerProductGeometry.sub_ne_zero_of_mem_closedBall`: lower bound
  `‖x - c‖ - R ≤ ‖x - y‖` and nonvanishing `x - y ≠ 0` whenever `R < ‖x - c‖` and
  `y ∈ Metric.closedBall c R`.
* `PaperLib.InnerProductGeometry.cos_arcsin_div_le_cos_angle_sub`: algebraic cosine lower bound
  `Real.cos (Real.arcsin (R / ‖x - c‖)) ≤ Real.cos (angle (x - y) (x - c))` and positivity
  `0 < ⟪x - y, x - c⟫_ℝ`.
* `PaperLib.InnerProductGeometry.angle_sub_le_arcsin_of_mem_closedBall`,
  `PaperLib.InnerProductGeometry.angle_sub_right_le_arcsin_of_mem_closedBall`,
  `PaperLib.InnerProductGeometry.angle_sub_lt_pi_div_two_of_mem_closedBall`: sharp closed-ball
  chord-angle bounds `angle (x - y) (x - c) ≤ Real.arcsin (R / ‖x - c‖)`,
  `angle (y - x) (c - x) ≤ Real.arcsin (R / ‖x - c‖)`, and `angle (x - y) (x - c) < π / 2`.
* `PaperLib.InnerProductGeometry.exists_mem_closedBall_angle_eq_arcsin_of_orthogonal`,
  `PaperLib.InnerProductGeometry.isGreatest_angle_closedBall_of_orthogonal`,
  `PaperLib.InnerProductGeometry.sSup_angle_closedBall_eq_arcsin_of_orthogonal`: exact attainment,
  `IsGreatest`, and `sSup` characterizations when `R = 0` or an orthogonal unit vector exists.
* `PaperLib.InnerProductGeometry.exists_unit_orthogonal_of_two_le_finrank`,
  `PaperLib.InnerProductGeometry.isGreatest_angle_closedBall_of_two_le_finrank`,
  `PaperLib.InnerProductGeometry.sSup_angle_closedBall_eq_arcsin_of_two_le_finrank`: existence of
  unit orthogonal vectors and exact closed-ball chord-angle maxima when
  `2 ≤ Module.finrank ℝ E ∨ R = 0`.
* `PaperLib.InnerProductGeometry.isGreatest_angle_closedBall_euclideanFinTwo`,
  `PaperLib.InnerProductGeometry.sSup_angle_closedBall_euclideanFinTwo`,
  `PaperLib.InnerProductGeometry.angle_eq_zero_of_mem_closedBall_euclideanFinOne`,
  `PaperLib.InnerProductGeometry.sSup_angle_closedBall_lt_arcsin_euclideanFinOne`: explicit
  `EuclideanSpace ℝ (Fin 2)` attainment (`π / 6`) and `EuclideanSpace ℝ (Fin 1)` dimension
  sharpness separation.

## References

* Frank Deutsch, *Best Approximation in Inner Product Spaces*, Springer, New York, 2001,
  `doi:10.1007/978-1-4684-9298-9`.
* Ivan Singer, *Best Approximation in Normed Linear Spaces by Elements of Linear Subspaces*,
  Springer, Berlin, 1970, `doi:10.1007/978-3-662-41583-2`.
* John B. Conway, *A Course in Functional Analysis*, Springer, New York, 1985,
  `doi:10.1007/978-1-4757-3828-5`.
* Charles R. Diminnie, Edward Z. Andalafte, and Raymond W. Freese, *Angles in Normed Linear
  Spaces and a Characterization of Real Inner Product Spaces*, Math. Nachr. (1986),
  `doi:10.1002/mana.19861290118`.
* David T. Yost, *Best approximation and intersections of balls in Banach spaces*, Bull. Austral.
  Math. Soc. (1979), `doi:10.1017/s0004972700010972`.

## Tags

inner product space, closed ball, chord angle, arcsin bound, orthogonal vector
-/

public section

noncomputable section

open scoped InnerProductSpace
open InnerProductGeometry

namespace PaperLib.InnerProductGeometry

private lemma cos_arcsin_div_eq {R s : ℝ} (hR : 0 ≤ R) (hs : R < s) :
    Real.cos (Real.arcsin (R / s)) = √(s ^ 2 - R ^ 2) / s := by
  have hs_pos : 0 < s := lt_of_le_of_lt hR hs
  have hs2 : 0 ≤ s ^ 2 - R ^ 2 := by nlinarith
  rw [Real.cos_arcsin]
  have h1 : 1 - (R / s) ^ 2 = (s ^ 2 - R ^ 2) / s ^ 2 := by
    field_simp [hs_pos.ne']
  rw [h1, Real.sqrt_div hs2, Real.sqrt_sq hs_pos.le]

private lemma arcsin_div_mem_Icc {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) :
    Real.arcsin (R / s) ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arcsin_nonneg.2 (div_nonneg hR hs),
    (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])⟩

private lemma norm_smul_add_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u e : E} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hue : ⟪u, e⟫_ℝ = 0) (a b : ℝ) :
    ‖a • u + b • e‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    hu, he, mul_one, mul_one, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, hue]
  ring

private lemma norm_smul_sub_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u e : E} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hue : ⟪u, e⟫_ℝ = 0) (a b : ℝ) :
    ‖a • u - b • e‖ ^ 2 = a ^ 2 + b ^ 2 := by
  simpa only [sub_eq_add_neg, ← neg_smul, neg_sq] using
    norm_smul_add_smul_sq hu he hue a (-b)

private lemma exists_unit_smul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : 0 < ‖v‖) :
    ∃ u : E, ‖u‖ = 1 ∧ ⟪u, u⟫_ℝ = 1 ∧ ‖v‖ • u = v := by
  have hv_ne : v ≠ 0 := norm_pos_iff.1 hv
  have hnorm : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv_ne
  refine ⟨‖v‖⁻¹ • v, hnorm, ?_, smul_inv_smul₀ hv.ne' v⟩
  rw [real_inner_self_eq_norm_sq, hnorm, one_pow]

/-! ### Unconditional Closed-Ball Chord-Angle Bound -/

section NormBound

variable {E : Type*} [NormedAddCommGroup E]

/-- A point `y` in `Metric.closedBall c R` with `R < ‖x - c‖` satisfies
`‖x - c‖ - R ≤ ‖x - y‖` and `x - y ≠ 0`. -/
theorem sub_ne_zero_of_mem_closedBall {c x y : E} {R : ℝ}
    (hx : R < ‖x - c‖) (hy : y ∈ Metric.closedBall c R) :
    ‖x - c‖ - R ≤ ‖x - y‖ ∧ x - y ≠ 0 := by
  have hyc : ‖y - c‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
  have htri : ‖x - c‖ ≤ ‖x - y‖ + ‖y - c‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - c)
  have hle : ‖x - c‖ - R ≤ ‖x - y‖ := by linarith
  have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le (sub_pos.2 hx) hle
  exact ⟨hle, norm_pos_iff.1 hpos⟩

end NormBound

section ChordAngleBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algebraic cosine lower bound and positive inner product for chords from an exterior point
`x` (`0 ≤ R < ‖x - c‖`) to `y ∈ Metric.closedBall c R`. -/
theorem cos_arcsin_div_le_cos_angle_sub {c x y : E} {R : ℝ}
    (hR : 0 ≤ R) (hx : R < ‖x - c‖) (hy : y ∈ Metric.closedBall c R) :
    Real.cos (Real.arcsin (R / ‖x - c‖)) ≤ Real.cos (angle (x - y) (x - c)) ∧
      0 < ⟪x - y, x - c⟫_ℝ := by
  -- Step 1: Decompose `w = y - c` along the unit radial vector `u = ‖x - c‖⁻¹ • (x - c)`.
  have hs_pos : 0 < ‖x - c‖ := lt_of_le_of_lt hR hx
  obtain ⟨u, hu_norm, hu_inner, hsu⟩ := exists_unit_smul_eq hs_pos
  set s : ℝ := ‖x - c‖
  set w : E := y - c
  have hw_norm : ‖w‖ ≤ R := by
    simpa only [w, Metric.mem_closedBall, dist_eq_norm] using hy
  have hw_sq : ‖w‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg w) hR).2 hw_norm
  set wPar : ℝ := ⟪w, u⟫_ℝ
  set wPerp : E := w - wPar • u
  have hwPerp_inner : ⟪wPerp, u⟫_ℝ = 0 := by
    simp only [wPerp, wPar, inner_sub_left, real_inner_smul_left, hu_inner, mul_one, sub_self]
  have hw_pyth : ‖w‖ ^ 2 = wPar ^ 2 + ‖wPerp‖ ^ 2 := by
    have hnorm : ‖wPerp‖ ^ 2 = ‖w‖ ^ 2 - wPar ^ 2 := by
      dsimp only [wPerp]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs,
        real_inner_smul_right]
      change ‖w‖ ^ 2 - 2 * (wPar * wPar) + wPar ^ 2 = ‖w‖ ^ 2 - wPar ^ 2
      ring
    linarith
  have hwPar_le : wPar ≤ R := by
    have hcs := abs_real_inner_le_norm w u
    rw [hu_norm, mul_one] at hcs
    exact (abs_le.1 (hcs.trans hw_norm)).2
  have hs_wPar_pos : 0 < s - wPar := by linarith
  -- Step 2: Express `x - y` and `⟪x - y, x - c⟫_ℝ` in terms of `s`, `wPar`, and `wPerp`.
  have hxy_eq : x - y = (s - wPar) • u - wPerp := by
    dsimp only [wPerp]
    rw [sub_smul]
    calc x - y = (x - c) - (y - c) := (sub_sub_sub_cancel_right x y c).symm
      _ = s • u - w := by rw [hsu]
      _ = s • u - wPar • u - (w - wPar • u) := by abel
  have hinner_xy : ⟪x - y, x - c⟫_ℝ = s * (s - wPar) := by
    rw [hxy_eq, ← hsu, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, hu_inner, hwPerp_inner]
    ring
  -- Step 3: Compare cosines via `(s ^ 2 - R ^ 2) * ‖x - y‖ ^ 2 ≤ s ^ 2 * (s - wPar) ^ 2`.
  refine ⟨?_, ?_⟩
  · have huw : ⟪u, wPerp⟫_ℝ = 0 := by rw [real_inner_comm]; exact hwPerp_inner
    have hxy_norm_sq : ‖x - y‖ ^ 2 = (s - wPar) ^ 2 + ‖wPerp‖ ^ 2 := by
      rw [hxy_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
        sq_abs, real_inner_smul_left, huw]
      ring
    have hs2_nonneg : 0 ≤ s ^ 2 - R ^ 2 := by nlinarith
    have hkey : (s ^ 2 - R ^ 2) * ‖x - y‖ ^ 2 ≤ s ^ 2 * (s - wPar) ^ 2 := by
      have h1 : ‖x - y‖ ^ 2 ≤ (s - wPar) ^ 2 + (R ^ 2 - wPar ^ 2) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hs2_nonneg
      have halg : s ^ 2 * (s - wPar) ^ 2 -
          (s ^ 2 - R ^ 2) * ((s - wPar) ^ 2 + (R ^ 2 - wPar ^ 2)) =
          (s * wPar - R ^ 2) ^ 2 := by ring
      linarith only [h2, halg, sq_nonneg (s * wPar - R ^ 2)]
    have hsqrt_le : √(s ^ 2 - R ^ 2) * ‖x - y‖ ≤ (s - wPar) * s := by
      have hsq : √(s ^ 2 - R ^ 2) * ‖x - y‖ = √((s ^ 2 - R ^ 2) * ‖x - y‖ ^ 2) := by
        rw [Real.sqrt_mul hs2_nonneg, Real.sqrt_sq (norm_nonneg _)]
      rw [hsq, mul_comm (s - wPar) s]
      calc √((s ^ 2 - R ^ 2) * ‖x - y‖ ^ 2)
          ≤ √(s ^ 2 * (s - wPar) ^ 2) := Real.sqrt_le_sqrt hkey
        _ = s * (s - wPar) := by
            rw [← mul_pow, Real.sqrt_sq (mul_nonneg hs_pos.le hs_wPar_pos.le)]
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero_of_mem_closedBall hx hy).2
    have hcos_angle : Real.cos (angle (x - y) (x - c)) = (s - wPar) / ‖x - y‖ := by
      rw [cos_angle, hinner_xy]
      change s * (s - wPar) / (‖x - y‖ * s) = (s - wPar) / ‖x - y‖
      field_simp [hs_pos.ne', hxy_pos.ne']
    rw [cos_arcsin_div_eq hR hx, hcos_angle, div_le_div_iff₀ hs_pos hxy_pos]
    exact hsqrt_le
  · rw [hinner_xy]
    exact mul_pos hs_pos hs_wPar_pos

/-- Sharp closed-ball chord-angle bound: for `0 ≤ R < ‖x - c‖` and `y ∈ Metric.closedBall c R`,
`angle (x - y) (x - c) ≤ Real.arcsin (R / ‖x - c‖)`. -/
theorem angle_sub_le_arcsin_of_mem_closedBall {c x y : E} {R : ℝ}
    (hR : 0 ≤ R) (hx : R < ‖x - c‖) (hy : y ∈ Metric.closedBall c R) :
    angle (x - y) (x - c) ≤ Real.arcsin (R / ‖x - c‖) := by
  have hmem := arcsin_div_mem_Icc hR (norm_nonneg (x - c))
  calc angle (x - y) (x - c)
      = Real.arccos (Real.cos (angle (x - y) (x - c))) :=
        (Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)).symm
    _ ≤ Real.arccos (Real.cos (Real.arcsin (R / ‖x - c‖))) :=
        Real.arccos_le_arccos (cos_arcsin_div_le_cos_angle_sub hR hx hy).1
    _ = Real.arcsin (R / ‖x - c‖) := Real.arccos_cos hmem.1 hmem.2

/-- Reversed-orientation closed-ball chord-angle bound: for `0 ≤ R < ‖x - c‖` and
`y ∈ Metric.closedBall c R`, `angle (y - x) (c - x) ≤ Real.arcsin (R / ‖x - c‖)`. -/
theorem angle_sub_right_le_arcsin_of_mem_closedBall {c x y : E} {R : ℝ}
    (hR : 0 ≤ R) (hx : R < ‖x - c‖) (hy : y ∈ Metric.closedBall c R) :
    angle (y - x) (c - x) ≤ Real.arcsin (R / ‖x - c‖) := by
  rw [← angle_neg_neg, neg_sub, neg_sub]
  exact angle_sub_le_arcsin_of_mem_closedBall hR hx hy

/-- Strict acute-angle bound for chords to a closed ball from an exterior point: for
`0 ≤ R < ‖x - c‖` and `y ∈ Metric.closedBall c R`, `angle (x - y) (x - c) < π / 2`. -/
theorem angle_sub_lt_pi_div_two_of_mem_closedBall {c x y : E} {R : ℝ}
    (hR : 0 ≤ R) (hx : R < ‖x - c‖) (hy : y ∈ Metric.closedBall c R) :
    angle (x - y) (x - c) < Real.pi / 2 :=
  lt_of_le_of_lt (angle_sub_le_arcsin_of_mem_closedBall hR hx hy)
    (Real.arcsin_lt_pi_div_two.2 ((div_lt_one (lt_of_le_of_lt hR hx)).2 hx))

end ChordAngleBound

/-! ### Exact Attainment and Maxima -/

section ChordAngleMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact attainment of `Real.arcsin (R / ‖x - c‖)` on `Metric.closedBall c R` whenever `R = 0`
or there exists a unit vector `e` orthogonal to `x - c`. -/
theorem exists_mem_closedBall_angle_eq_arcsin_of_orthogonal {c x : E} {R : ℝ}
    (hR : 0 ≤ R) (hx : R < ‖x - c‖)
    (horth : R = 0 ∨ ∃ e : E, ‖e‖ = 1 ∧ ⟪e, x - c⟫_ℝ = 0) :
    ∃ y ∈ Metric.closedBall c R, angle (x - y) (x - c) = Real.arcsin (R / ‖x - c‖) := by
  have hs_pos : 0 < ‖x - c‖ := lt_of_le_of_lt hR hx
  rcases horth with rfl | ⟨e, he_norm, he_inner⟩
  · refine ⟨c, Metric.mem_closedBall_self hR, ?_⟩
    have hxc_ne : x - c ≠ 0 := norm_pos_iff.1 hs_pos
    rw [angle_self hxc_ne, zero_div, Real.arcsin_zero]
  · -- Step 1: Set up orthonormal pair `{u, e}` and tangent point `y = c + a • u + b • e`.
    obtain ⟨u, hu_norm, hu_inner, hsu⟩ := exists_unit_smul_eq hs_pos
    set s : ℝ := ‖x - c‖
    have heu : ⟪e, u⟫_ℝ = 0 := by
      have hs0 : ⟪e, s • u⟫_ℝ = 0 := by rwa [hsu]
      rw [real_inner_smul_right] at hs0
      exact (mul_eq_zero.mp hs0).resolve_left hs_pos.ne'
    have hue : ⟪u, e⟫_ℝ = 0 := by rw [real_inner_comm, heu]
    have hs2_pos : 0 < s ^ 2 - R ^ 2 := by nlinarith
    set d : ℝ := √(s ^ 2 - R ^ 2)
    have hd_pos : 0 < d := Real.sqrt_pos.2 hs2_pos
    have hd_sq : d ^ 2 = s ^ 2 - R ^ 2 := Real.sq_sqrt hs2_pos.le
    set a : ℝ := R ^ 2 / s
    set b : ℝ := R * d / s
    set y : E := c + (a • u + b • e)
    -- Step 2: Verify `y ∈ Metric.closedBall c R`, `‖x - y‖ = d`, and `⟪x - y, x - c⟫_ℝ = d ^ 2`.
    have hy_mem : y ∈ Metric.closedBall c R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hyc_sq : ‖y - c‖ ^ 2 = R ^ 2 := by
        have hyc : y - c = a • u + b • e := by simp only [y, add_sub_cancel_left]
        rw [hyc, norm_smul_add_smul_sq hu_norm he_norm hue]
        dsimp only [a, b]
        have hsne : s ≠ 0 := hs_pos.ne'
        calc (R ^ 2 / s) ^ 2 + (R * d / s) ^ 2
            = (R ^ 4 + R ^ 2 * d ^ 2) / s ^ 2 := by field_simp [hsne]
          _ = (R ^ 4 + R ^ 2 * (s ^ 2 - R ^ 2)) / s ^ 2 := by rw [hd_sq]
          _ = R ^ 2 * s ^ 2 / s ^ 2 := by ring
          _ = R ^ 2 := mul_div_cancel_right₀ _ (pow_ne_zero 2 hsne)
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) hR).1 hyc_sq)
    have hxy_eq : x - y = (s - a) • u - b • e := by
      have hyc : y - c = a • u + b • e := by simp only [y, add_sub_cancel_left]
      calc x - y = (x - c) - (y - c) := (sub_sub_sub_cancel_right x y c).symm
        _ = s • u - (a • u + b • e) := by rw [hsu, hyc]
        _ = (s - a) • u - b • e := by rw [sub_smul]; abel
    have hxy_norm : ‖x - y‖ = d := by
      have hxy_sq : ‖x - y‖ ^ 2 = d ^ 2 := by
        rw [hxy_eq, norm_smul_sub_smul_sq hu_norm he_norm hue]
        dsimp only [a, b]
        have hsne : s ≠ 0 := hs_pos.ne'
        calc (s - R ^ 2 / s) ^ 2 + (R * d / s) ^ 2
            = ((s ^ 2 - R ^ 2) ^ 2 + R ^ 2 * d ^ 2) / s ^ 2 := by field_simp [hsne]
          _ = ((s ^ 2 - R ^ 2) ^ 2 + R ^ 2 * (s ^ 2 - R ^ 2)) / s ^ 2 := by rw [hd_sq]
          _ = (s ^ 2 - R ^ 2) * s ^ 2 / s ^ 2 := by ring
          _ = s ^ 2 - R ^ 2 := mul_div_cancel_right₀ _ (pow_ne_zero 2 hsne)
          _ = d ^ 2 := hd_sq.symm
      exact (sq_eq_sq₀ (norm_nonneg _) hd_pos.le).1 hxy_sq
    have hinner_xy : ⟪x - y, x - c⟫_ℝ = d ^ 2 := by
      rw [hxy_eq, ← hsu, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, hu_inner, heu]
      dsimp only [a]
      rw [hd_sq]
      field_simp [hs_pos.ne']
      ring
    -- Step 3: Match cosines and apply injectivity of `Real.cos` on `[0, π]`.
    have hcos : Real.cos (angle (x - y) (x - c)) = Real.cos (Real.arcsin (R / s)) := by
      rw [cos_angle, hinner_xy, hxy_norm, cos_arcsin_div_eq hR hx]
      change d ^ 2 / (d * s) = d / s
      field_simp [hd_pos.ne', hs_pos.ne']
    have hmem := arcsin_div_mem_Icc hR hs_pos.le
    refine ⟨y, hy_mem, ?_⟩
    rw [← Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _), hcos,
      Real.arccos_cos hmem.1 hmem.2]

/-- Greatest-element characterization of the closed-ball chord-angle bound under an orthogonal
unit vector (or `R = 0`). -/
theorem isGreatest_angle_closedBall_of_orthogonal {c x : E} {R : ℝ}
    (hR : 0 ≤ R) (hx : R < ‖x - c‖)
    (horth : R = 0 ∨ ∃ e : E, ‖e‖ = 1 ∧ ⟪e, x - c⟫_ℝ = 0) :
    IsGreatest ((fun y ↦ angle (x - y) (x - c)) '' Metric.closedBall c R)
      (Real.arcsin (R / ‖x - c‖)) := by
  refine ⟨exists_mem_closedBall_angle_eq_arcsin_of_orthogonal hR hx horth, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact angle_sub_le_arcsin_of_mem_closedBall hR hx hy

/-- Supremum formula for closed-ball chord angles under an orthogonal unit vector (or `R = 0`). -/
theorem sSup_angle_closedBall_eq_arcsin_of_orthogonal {c x : E} {R : ℝ}
    (hR : 0 ≤ R) (hx : R < ‖x - c‖)
    (horth : R = 0 ∨ ∃ e : E, ‖e‖ = 1 ∧ ⟪e, x - c⟫_ℝ = 0) :
    sSup ((fun y ↦ angle (x - y) (x - c)) '' Metric.closedBall c R) =
      Real.arcsin (R / ‖x - c‖) :=
  (isGreatest_angle_closedBall_of_orthogonal hR hx horth).csSup_eq

/-- Every finite-dimensional real inner product space of dimension at least `2` contains a unit
vector orthogonal to any prescribed vector `v`. -/
theorem exists_unit_orthogonal_of_two_le_finrank [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) (v : E) :
    ∃ e : E, ‖e‖ = 1 ∧ ⟪e, v⟫_ℝ = 0 := by
  have hsum := (Submodule.span ℝ ({v} : Set E)).finrank_add_finrank_orthogonal
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({v} : Set E)) ≤ 1 := by
    by_cases hv : v = 0
    · rw [hv, Submodule.span_zero_singleton, finrank_bot]
      exact zero_le_one
    · rw [finrank_span_singleton hv]
  have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ ({v} : Set E))ᗮ := by omega
  have : Nontrivial (Submodule.span ℝ ({v} : Set E))ᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w, hw⟩ := exists_ne (0 : (Submodule.span ℝ ({v} : Set E))ᗮ)
  have hw0 : (w : E) ≠ 0 := by simpa using hw
  refine ⟨‖(w : E)‖⁻¹ • (w : E), norm_smul_inv_norm hw0, ?_⟩
  rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2, mul_zero]

/-- Greatest-element characterization of the closed-ball chord-angle bound in finite dimensions
when `2 ≤ Module.finrank ℝ E ∨ R = 0`. -/
theorem isGreatest_angle_closedBall_of_two_le_finrank [FiniteDimensional ℝ E]
    {c x : E} {R : ℝ} (hR : 0 ≤ R) (hx : R < ‖x - c‖)
    (hdim : 2 ≤ Module.finrank ℝ E ∨ R = 0) :
    IsGreatest ((fun y ↦ angle (x - y) (x - c)) '' Metric.closedBall c R)
      (Real.arcsin (R / ‖x - c‖)) := by
  refine isGreatest_angle_closedBall_of_orthogonal hR hx ?_
  rcases hdim with hdim | rfl
  · exact Or.inr (exists_unit_orthogonal_of_two_le_finrank hdim (x - c))
  · exact Or.inl rfl

/-- Supremum formula for closed-ball chord angles in finite dimensions when
`2 ≤ Module.finrank ℝ E ∨ R = 0`. -/
theorem sSup_angle_closedBall_eq_arcsin_of_two_le_finrank [FiniteDimensional ℝ E]
    {c x : E} {R : ℝ} (hR : 0 ≤ R) (hx : R < ‖x - c‖)
    (hdim : 2 ≤ Module.finrank ℝ E ∨ R = 0) :
    sSup ((fun y ↦ angle (x - y) (x - c)) '' Metric.closedBall c R) =
      Real.arcsin (R / ‖x - c‖) :=
  (isGreatest_angle_closedBall_of_two_le_finrank hR hx hdim).csSup_eq

end ChordAngleMax

/-! ### Concrete `Fin 2` Attainment and `Fin 1` Dimension Sharpness -/

section ConcreteEvaluations

-- Explicit `EuclideanSpace ℝ (Fin 2)` tangent check: for `c = 0`, `x = (2, 0)`, and `R = 1`,
-- `y = (1 / 2, √3 / 2)` lies in `Metric.closedBall 0 1` with `angle (x - y) (x - 0) = π / 6`.
example :
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    let y : EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (√3 / 2 : ℝ) • EuclideanSpace.single 1 1
    y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      angle (x - y) (x - 0) = Real.pi / 6 := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  set x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  set y : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀ + (√3 / 2 : ℝ) • e₁
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single, PiLp.norm_single]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hx_eq : x = (2 : ℝ) • e₀ := by
    ext i
    fin_cases i <;> simp [x, e₀]
  have hx_norm : ‖x - 0‖ = 2 := by simp [x, EuclideanSpace.single, PiLp.norm_single]
  have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy_sq : ‖y‖ ^ 2 = 1 ^ 2 := by
      dsimp only [y]
      rw [norm_smul_add_smul_sq he₀_norm he₁_norm he₀₁]
      simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hy_sq)
  have hxy_eq : x - y = (3 / 2 : ℝ) • e₀ - (√3 / 2 : ℝ) • e₁ := by
    rw [hx_eq]
    dsimp only [y]
    rw [sub_add_eq_sub_sub, ← sub_smul]
    norm_num
  have hxy_norm : ‖x - y‖ = √3 := by
    have hxy_sq : ‖x - y‖ ^ 2 = (√3) ^ 2 := by
      rw [hxy_eq, norm_smul_sub_smul_sq he₀_norm he₁_norm he₀₁]
      simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 3)).1 hxy_sq
  have hinner_xy : ⟪x - y, x - 0⟫_ℝ = 3 := by
    rw [hxy_eq, sub_zero, hx_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, he₀_inner, he₁₀]
    norm_num
  have hcos : Real.cos (angle (x - y) (x - 0)) = Real.cos (Real.pi / 6) := by
    rw [cos_angle, hinner_xy, hxy_norm, hx_norm, Real.cos_pi_div_six]
    have hsq3 : √3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp [hsq3]
    norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  refine ⟨hy_mem, ?_⟩
  rw [← Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _), hcos,
    Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- Exact `IsGreatest` attainment on `EuclideanSpace ℝ (Fin 2)` for `c = 0`, `x = (2, 0)`,
`R = 1` with maximum angle `π / 6`. -/
theorem isGreatest_angle_closedBall_euclideanFinTwo :
    IsGreatest
      ((fun y : EuclideanSpace ℝ (Fin 2) ↦
          angle (EuclideanSpace.single 0 2 - y) (EuclideanSpace.single 0 2 - 0)) ''
        Metric.closedBall 0 1)
      (Real.pi / 6) := by
  have hx_norm : ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ) - 0‖ = 2 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have hgr := isGreatest_angle_closedBall_of_two_le_finrank (c := (0 : EuclideanSpace ℝ (Fin 2)))
    (x := EuclideanSpace.single 0 2) zero_le_one (by rw [hx_norm]; norm_num) (Or.inl hdim)
  have harcsin :
      Real.arcsin (1 / ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ) - 0‖) = Real.pi / 6 := by
    rw [hx_norm, ← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rwa [harcsin] at hgr

/-- Exact `sSup` evaluation on `EuclideanSpace ℝ (Fin 2)` for `c = 0`, `x = (2, 0)`, `R = 1`. -/
theorem sSup_angle_closedBall_euclideanFinTwo :
    sSup
      ((fun y : EuclideanSpace ℝ (Fin 2) ↦
          angle (EuclideanSpace.single 0 2 - y) (EuclideanSpace.single 0 2 - 0)) ''
        Metric.closedBall 0 1) =
      Real.pi / 6 :=
  isGreatest_angle_closedBall_euclideanFinTwo.csSup_eq

/-- One-dimensional sharpness evaluation on `EuclideanSpace ℝ (Fin 1)`: for `c = 0`, `x = (2)`,
and `R = 1`, every point `y ∈ Metric.closedBall 0 1` satisfies `angle (x - y) (x - 0) = 0`. -/
theorem angle_eq_zero_of_mem_closedBall_euclideanFinOne
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ Metric.closedBall 0 1) :
    angle (EuclideanSpace.single 0 2 - y) (EuclideanSpace.single 0 2 - 0) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hy_norm : ‖y‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hy0_le : y 0 ≤ 1 := by
    have hcoord : |y 0| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
    exact (le_abs_self (y 0)).trans (hcoord.trans hy_norm)
  have hxy : EuclideanSpace.single (0 : Fin 1) (2 : ℝ) - y = (2 - y 0) • e₀ := by
    ext i
    fin_cases i
    simp [e₀, EuclideanSpace.single]
  have hx0 : EuclideanSpace.single (0 : Fin 1) (2 : ℝ) - 0 = (2 : ℝ) • e₀ := by
    ext i
    fin_cases i
    simp [e₀, EuclideanSpace.single]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  rw [hxy, hx0, angle_smul_left_of_pos _ _ (by linarith),
    angle_smul_right_of_pos _ _ (by norm_num), angle_self he₀_ne]

/-- One-dimensional supremum separation on `EuclideanSpace ℝ (Fin 1)`: the closed-ball
chord-angle supremum is `0`, strictly below `Real.arcsin (1 / ‖x - 0‖) = π / 6`. -/
theorem sSup_angle_closedBall_lt_arcsin_euclideanFinOne :
    sSup
        ((fun y : EuclideanSpace ℝ (Fin 1) ↦
            angle (EuclideanSpace.single 0 2 - y) (EuclideanSpace.single 0 2 - 0)) ''
          Metric.closedBall 0 1) = 0 ∧
      Real.arcsin (1 / ‖EuclideanSpace.single (0 : Fin 1) (2 : ℝ) - 0‖) = Real.pi / 6 ∧
      sSup
        ((fun y : EuclideanSpace ℝ (Fin 1) ↦
            angle (EuclideanSpace.single 0 2 - y) (EuclideanSpace.single 0 2 - 0)) ''
          Metric.closedBall 0 1) <
        Real.arcsin (1 / ‖EuclideanSpace.single (0 : Fin 1) (2 : ℝ) - 0‖) := by
  have himg :
      ((fun y : EuclideanSpace ℝ (Fin 1) ↦
          angle (EuclideanSpace.single 0 2 - y) (EuclideanSpace.single 0 2 - 0)) ''
        Metric.closedBall 0 1) = {0} := by
    ext θ
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact angle_eq_zero_of_mem_closedBall_euclideanFinOne hy
    · rintro rfl
      exact ⟨0, Metric.mem_closedBall_self zero_le_one,
        angle_eq_zero_of_mem_closedBall_euclideanFinOne (Metric.mem_closedBall_self zero_le_one)⟩
  have hsup :
      sSup
        ((fun y : EuclideanSpace ℝ (Fin 1) ↦
            angle (EuclideanSpace.single 0 2 - y) (EuclideanSpace.single 0 2 - 0)) ''
          Metric.closedBall 0 1) = 0 := by
    rw [himg, csSup_singleton]
  have hx_norm : ‖EuclideanSpace.single (0 : Fin 1) (2 : ℝ) - 0‖ = 2 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have harcsin :
      Real.arcsin (1 / ‖EuclideanSpace.single (0 : Fin 1) (2 : ℝ) - 0‖) = Real.pi / 6 := by
    rw [hx_norm, ← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  refine ⟨hsup, harcsin, ?_⟩
  rw [hsup, harcsin]
  exact div_pos Real.pi_pos (by norm_num)

end ConcreteEvaluations

end PaperLib.InnerProductGeometry
