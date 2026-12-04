/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.LocalOrthogonality
public import PaperLib.Analysis.NonlinearKineticDecoupling.MultilinearKakeya

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Paraboloid Dual Tubes and Local Constancy Tube Majorization

This module connects paraboloid ball-cap localization to Euclidean Kakeya tubes:
- `PaperLib.Analysis.NonlinearKineticDecoupling.paraboloidNormal`: unit normal
  $v(c) = (1 + 4\|c\|^2)^{-1/2} (-2c, 1)$ to the paraboloid;
- Two-sided equivalence between the transverse projection
  `PaperLib.Analysis.NonlinearKineticDecoupling.paraboloidTransverse` and the sheared coordinate
  `PaperLib.Analysis.NonlinearKineticDecoupling.paraboloidShear`, together with the general shear
  norm bounds `PaperLib.Analysis.NonlinearKineticDecoupling.norm_paraboloidShear_le` and
  `PaperLib.Analysis.NonlinearKineticDecoupling.norm_le_paraboloidShear_add`;
- `PaperLib.Analysis.NonlinearKineticDecoupling.norm_capKernel_dualTube_decay`: dual-tube decay
  for `capKernel` at arbitrary scale $\alpha r^{-2}$ ($\alpha > 0$, $\|c\| \le R$, $r \ge 1$) in
  terms of `PaperLib.Analysis.NonlinearKineticDecoupling.dualTubeDecayKernel`;
- `PaperLib.Analysis.NonlinearKineticDecoupling.sum_lattice_poly_le`: uniform lattice sum bound on
  $\mathbb{Z}^k$ via unit-cube comparison;
- `PaperLib.Analysis.NonlinearKineticDecoupling.weightedAvgLp_le_tube_sum`: local constancy tube
  majorization on $\overline{B}(x_0, r^2)$ for functions Fourier-supported in an
  $r^{-2}$-paraboloid ball cap.
-/

public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open scoped ENNReal NNReal SchwartzMap Convolution RealInnerProductSpace Real ContDiff

namespace PaperLib.Analysis.NonlinearKineticDecoupling

section ParaboloidNormal

/-- Unit normal vector $v(c) = (1 + 4\|c\|^2)^{-1/2} (-2c, 1)$ to the paraboloid at `c`. -/
@[expose]
noncomputable def paraboloidNormal {d : ℕ}
    (c : EuclideanSpace ℝ (Fin (d - 1))) : EuclideanSpace ℝ (Fin d) :=
  (1 + 4 * ‖c‖ ^ 2) ^ (-(1 / 2 : ℝ)) • euclidSnoc ((-2 : ℝ) • c) 1

lemma paraboloidNormal_apply {d : ℕ} (c : EuclideanSpace ℝ (Fin (d - 1))) (i : Fin d) :
    paraboloidNormal c i =
      (1 + 4 * ‖c‖ ^ 2) ^ (-(1 / 2 : ℝ)) * euclidSnoc ((-2 : ℝ) • c) 1 i :=
  rfl

lemma paraboloidNormal_eq_inv_sqrt_smul {d : ℕ} (c : EuclideanSpace ℝ (Fin (d - 1))) :
    paraboloidNormal c =
      (Real.sqrt (1 + 4 * ‖c‖ ^ 2))⁻¹ • euclidSnoc ((-2 : ℝ) • c) 1 := by
  unfold paraboloidNormal
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]

lemma norm_paraboloidNormal {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1))) :
    ‖paraboloidNormal (d := d) c‖ = 1 := by
  unfold paraboloidNormal
  have hpos : 0 < 1 + 4 * ‖c‖ ^ 2 := by positivity
  have hsnoc : ‖euclidSnoc (d := d) ((-2 : ℝ) • c) 1‖ = (1 + 4 * ‖c‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have hsq : ‖euclidSnoc (d := d) ((-2 : ℝ) • c) 1‖ ^ 2 = 1 + 4 * ‖c‖ ^ 2 := by
      rw [norm_sq_euclidSnoc hd, norm_smul, norm_neg, Real.norm_ofNat, mul_pow]
      ring
    rw [← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hsnoc, ← Real.rpow_add hpos,
    neg_add_cancel, Real.rpow_zero]

/-- Orthogonal projection of `z` onto the hyperplane orthogonal to `paraboloidNormal c`. -/
@[expose]
noncomputable def paraboloidTransverse {d : ℕ}
    (c : EuclideanSpace ℝ (Fin (d - 1))) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  z - ⟪z, paraboloidNormal c⟫ • paraboloidNormal c

lemma paraboloidTransverse_sub {d : ℕ}
    (c : EuclideanSpace ℝ (Fin (d - 1))) (x y : EuclideanSpace ℝ (Fin d)) :
    paraboloidTransverse c (x - y) =
      paraboloidTransverse c x - paraboloidTransverse c y := by
  simp only [paraboloidTransverse, inner_sub_left, sub_smul]
  abel

lemma norm_sq_paraboloidTransverse {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) (z : EuclideanSpace ℝ (Fin d)) :
    ‖paraboloidTransverse c z‖ ^ 2 = ‖z‖ ^ 2 - ⟪z, paraboloidNormal c⟫ ^ 2 := by
  unfold paraboloidTransverse
  rw [norm_sub_sq_real, norm_smul, norm_paraboloidNormal hd, mul_one, Real.norm_eq_abs, sq_abs,
    inner_smul_right]
  ring

lemma norm_paraboloidTransverse_le {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) (z : EuclideanSpace ℝ (Fin d)) :
    ‖paraboloidTransverse c z‖ ≤ ‖z‖ := by
  have hsq : ‖paraboloidTransverse c z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_paraboloidTransverse hd c z]
    linarith [sq_nonneg ⟪z, paraboloidNormal c⟫]
  nlinarith [norm_nonneg (paraboloidTransverse c z), norm_nonneg z]

lemma continuous_paraboloidTransverse {d : ℕ}
    (c : EuclideanSpace ℝ (Fin (d - 1))) :
    Continuous (paraboloidTransverse (d := d) c) := by
  unfold paraboloidTransverse
  fun_prop

/-- Sheared transverse coordinate $w_c(z) = z' + 2 z_d c \in \mathbb{R}^{d-1}$. -/
@[expose]
noncomputable def paraboloidShear {d : ℕ}
    (c : EuclideanSpace ℝ (Fin (d - 1))) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d - 1)) :=
  euclidInit z + (2 * euclidLast z) • c

lemma paraboloidShear_sub {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) (x y : EuclideanSpace ℝ (Fin d)) :
    paraboloidShear c (x - y) = paraboloidShear c x - paraboloidShear c y := by
  simp only [paraboloidShear, euclidInit_sub, euclidLast_sub hd]
  rw [mul_sub, sub_smul]
  abel

lemma paraboloidShear_euclidSnoc_zero {d : ℕ} (hd : 0 < d)
    (c a : EuclideanSpace ℝ (Fin (d - 1))) :
    paraboloidShear c (euclidSnoc (d := d) a 0) = a := by
  simp [paraboloidShear, euclidInit_euclidSnoc, euclidLast_euclidSnoc hd]

lemma euclidSnoc_paraboloidShear_eq {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) (z : EuclideanSpace ℝ (Fin d)) :
    euclidSnoc (paraboloidShear c z) 0 = z - euclidLast z • euclidSnoc ((-2 : ℝ) • c) 1 := by
  have h1 : euclidSnoc (paraboloidShear c z) 0 +
      euclidLast z • euclidSnoc ((-2 : ℝ) • c) 1 = z := by
    rw [← euclidSnoc_smul, ← euclidSnoc_add, mul_one, zero_add]
    have hinit : paraboloidShear c z + euclidLast z • ((-2 : ℝ) • c) = euclidInit z := by
      unfold paraboloidShear
      rw [smul_smul, add_assoc, ← add_smul,
        show 2 * euclidLast z + euclidLast z * -2 = 0 by ring, zero_smul, add_zero]
    rw [hinit, euclidSnoc_init_last hd z]
  exact eq_sub_of_add_eq h1

lemma paraboloidTransverse_eq_euclidSnoc_shear {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) (z : EuclideanSpace ℝ (Fin d)) :
    paraboloidTransverse c z =
      paraboloidTransverse c (euclidSnoc (paraboloidShear c z) 0) := by
  rw [euclidSnoc_paraboloidShear_eq hd c z, paraboloidTransverse_sub]
  have hzero : paraboloidTransverse c (euclidLast z • euclidSnoc ((-2 : ℝ) • c) 1) = 0 := by
    unfold paraboloidTransverse paraboloidNormal
    set s : ℝ := (1 + 4 * ‖c‖ ^ 2) ^ (-(1 / 2 : ℝ))
    have hpos : 0 < 1 + 4 * ‖c‖ ^ 2 := by positivity
    have hs2 : s ^ 2 * (1 + 4 * ‖c‖ ^ 2) = 1 := by
      dsimp only [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by push_cast; ring,
        Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']
    have hnorm : ⟪euclidSnoc (d := d) ((-2 : ℝ) • c) 1,
        euclidSnoc (d := d) ((-2 : ℝ) • c) 1⟫ = 1 + 4 * ‖c‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_sq_euclidSnoc hd, norm_smul, norm_neg,
        Real.norm_ofNat, mul_pow]
      ring
    rw [inner_smul_left, inner_smul_right, hnorm, smul_smul]
    simp only [conj_trivial]
    have hcoeff : euclidLast z * (s * (1 + 4 * ‖c‖ ^ 2)) * s = euclidLast z := by
      have : euclidLast z * (s * (1 + 4 * ‖c‖ ^ 2)) * s =
          euclidLast z * (s ^ 2 * (1 + 4 * ‖c‖ ^ 2)) := by ring
      rw [this, hs2, mul_one]
    rw [hcoeff, sub_self]
  rw [hzero, sub_zero]

lemma norm_paraboloidTransverse_le_shear {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) (z : EuclideanSpace ℝ (Fin d)) :
    ‖paraboloidTransverse c z‖ ≤ ‖paraboloidShear c z‖ := by
  rw [paraboloidTransverse_eq_euclidSnoc_shear hd c z]
  have h1 := norm_paraboloidTransverse_le hd c (euclidSnoc (paraboloidShear c z) 0)
  have h2 : ‖euclidSnoc (d := d) (paraboloidShear c z) 0‖ = ‖paraboloidShear c z‖ := by
    have hsq : ‖euclidSnoc (d := d) (paraboloidShear c z) 0‖ ^ 2 =
        ‖paraboloidShear c z‖ ^ 2 := by
      rw [norm_sq_euclidSnoc hd]; ring
    nlinarith [norm_nonneg (euclidSnoc (d := d) (paraboloidShear c z) 0),
      norm_nonneg (paraboloidShear c z)]
  linarith

lemma norm_shear_le_sqrt_mul_paraboloidTransverse {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) (z : EuclideanSpace ℝ (Fin d)) :
    ‖paraboloidShear c z‖ ≤
      Real.sqrt (1 + 4 * ‖c‖ ^ 2) * ‖paraboloidTransverse c z‖ := by
  set w := paraboloidShear c z
  have hpos : 0 < 1 + 4 * ‖c‖ ^ 2 := by positivity
  have hsq : ‖w‖ ^ 2 ≤ (1 + 4 * ‖c‖ ^ 2) * ‖paraboloidTransverse c z‖ ^ 2 := by
    rw [paraboloidTransverse_eq_euclidSnoc_shear hd c z, norm_sq_paraboloidTransverse hd c]
    have hnw : ‖euclidSnoc (d := d) w 0‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_sq_euclidSnoc hd]; ring
    have hinn : ⟪euclidSnoc (d := d) w 0, paraboloidNormal c⟫ =
        (1 + 4 * ‖c‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (-2 * ⟪w, c⟫) := by
      unfold paraboloidNormal
      rw [inner_smul_right, inner_euclidSnoc hd, inner_smul_right]
      ring
    have hs2 : ((1 + 4 * ‖c‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + 4 * ‖c‖ ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by push_cast; ring, Real.rpow_neg_one]
    have hcs : ⟪w, c⟫ ^ 2 ≤ ‖w‖ ^ 2 * ‖c‖ ^ 2 := by
      have h := abs_real_inner_le_norm w c
      have hsq' : |⟪w, c⟫| ^ 2 ≤ (‖w‖ * ‖c‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs, mul_pow] using hsq'
    rw [hnw, hinn, mul_pow, hs2]
    have hmul : (1 + 4 * ‖c‖ ^ 2) *
        (‖w‖ ^ 2 - (1 + 4 * ‖c‖ ^ 2)⁻¹ * (-2 * ⟪w, c⟫) ^ 2) =
        (1 + 4 * ‖c‖ ^ 2) * ‖w‖ ^ 2 - 4 * ⟪w, c⟫ ^ 2 := by
      field_simp [hpos.ne']
      ring
    rw [hmul]
    nlinarith
  have hsq2 : ‖w‖ ^ 2 ≤ (Real.sqrt (1 + 4 * ‖c‖ ^ 2) * ‖paraboloidTransverse c z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos.le]
    exact hsq
  have hprod_nn : 0 ≤ Real.sqrt (1 + 4 * ‖c‖ ^ 2) * ‖paraboloidTransverse c z‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg w, hprod_nn]

lemma norm_paraboloidShear_le {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) (z : EuclideanSpace ℝ (Fin d)) :
    ‖paraboloidShear c z‖ ≤ (1 + 2 * ‖c‖) * ‖z‖ := by
  unfold paraboloidShear
  have h1 : ‖euclidInit z‖ ≤ ‖z‖ := norm_euclidInit_le hd z
  have h2 : |euclidLast z| ≤ ‖z‖ := abs_euclidLast_le hd z
  calc ‖euclidInit z + (2 * euclidLast z) • c‖
      ≤ ‖euclidInit z‖ + ‖(2 * euclidLast z) • c‖ := norm_add_le _ _
    _ = ‖euclidInit z‖ + 2 * |euclidLast z| * ‖c‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ ‖z‖ + 2 * ‖z‖ * ‖c‖ := by gcongr
    _ = (1 + 2 * ‖c‖) * ‖z‖ := by ring

lemma norm_le_paraboloidShear_add {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ≤ ‖paraboloidShear c z‖ + Real.sqrt (1 + 4 * ‖c‖ ^ 2) * |euclidLast z| := by
  have hdecomp : z = euclidSnoc (paraboloidShear c z) 0 +
      euclidLast z • euclidSnoc ((-2 : ℝ) • c) 1 := by
    rw [euclidSnoc_paraboloidShear_eq hd c z, sub_add_cancel]
  have hn1 : ‖euclidSnoc (d := d) (paraboloidShear c z) 0‖ = ‖paraboloidShear c z‖ := by
    have hsq : ‖euclidSnoc (d := d) (paraboloidShear c z) 0‖ ^ 2 =
        ‖paraboloidShear c z‖ ^ 2 := by
      rw [norm_sq_euclidSnoc hd]; ring
    nlinarith [norm_nonneg (euclidSnoc (d := d) (paraboloidShear c z) 0),
      norm_nonneg (paraboloidShear c z)]
  have hn2 : ‖euclidSnoc (d := d) ((-2 : ℝ) • c) 1‖ = Real.sqrt (1 + 4 * ‖c‖ ^ 2) := by
    have hsq : ‖euclidSnoc (d := d) ((-2 : ℝ) • c) 1‖ ^ 2 = 1 + 4 * ‖c‖ ^ 2 := by
      rw [norm_sq_euclidSnoc hd, norm_smul, norm_neg, Real.norm_ofNat, mul_pow]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  calc ‖z‖
      = ‖euclidSnoc (paraboloidShear c z) 0 +
          euclidLast z • euclidSnoc ((-2 : ℝ) • c) 1‖ := by
        rw [← hdecomp]
    _ ≤ ‖euclidSnoc (paraboloidShear c z) 0‖ +
          ‖euclidLast z • euclidSnoc ((-2 : ℝ) • c) 1‖ :=
        norm_add_le _ _
    _ = ‖paraboloidShear c z‖ + |euclidLast z| * Real.sqrt (1 + 4 * ‖c‖ ^ 2) := by
        rw [hn1, norm_smul, Real.norm_eq_abs, hn2]
    _ = ‖paraboloidShear c z‖ + Real.sqrt (1 + 4 * ‖c‖ ^ 2) * |euclidLast z| := by ring

lemma mem_euclidTube_of_norm_shear_le {d : ℕ} (hd : 0 < d)
    (c a : EuclideanSpace ℝ (Fin (d - 1))) {r : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (h : ‖paraboloidShear c y - a‖ ≤ r) :
    y ∈ euclidTube (euclidSnoc a 0) (paraboloidNormal c) r := by
  rw [mem_euclidTube_iff]
  have h1 : ‖(y - euclidSnoc a 0) -
      ⟪y - euclidSnoc a 0, paraboloidNormal c⟫ • paraboloidNormal c‖ =
      ‖paraboloidTransverse c (y - euclidSnoc a 0)‖ := rfl
  rw [h1]
  calc ‖paraboloidTransverse c (y - euclidSnoc a 0)‖
      ≤ ‖paraboloidShear c (y - euclidSnoc a 0)‖ :=
        norm_paraboloidTransverse_le_shear hd c _
    _ = ‖paraboloidShear c y - a‖ := by
        rw [paraboloidShear_sub hd c, paraboloidShear_euclidSnoc_zero hd c]
    _ ≤ r := h

end ParaboloidNormal

section DualTubeKernelDecay

/-- Scale-$r$ dual-tube decay envelope for an $r^{-2}$-paraboloid ball cap at center `c`:
$r^{-(d+1)} (1 + \|z_\perp(c)\| / r)^{-M_1} (1 + \|z\| / r^2)^{-M_2}$. -/
@[expose]
noncomputable def dualTubeDecayKernel {d : ℕ}
    (c : EuclideanSpace ℝ (Fin (d - 1))) (r : ℝ) (M₁ M₂ : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  r ^ (-((d : ℝ) + 1)) * (1 + ‖paraboloidTransverse c z‖ / r) ^ (-(M₁ : ℝ)) *
    (1 + ‖z‖ / r ^ 2) ^ (-(M₂ : ℝ))

lemma dualTubeDecayKernel_nonneg {d : ℕ}
    (c : EuclideanSpace ℝ (Fin (d - 1))) {r : ℝ} (hr : 0 < r) (M₁ M₂ : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dualTubeDecayKernel c r M₁ M₂ z := by
  unfold dualTubeDecayKernel
  positivity

lemma continuous_dualTubeDecayKernel {d : ℕ}
    (c : EuclideanSpace ℝ (Fin (d - 1))) {r : ℝ} (hr : 0 < r) (M₁ M₂ : ℕ) :
    Continuous (dualTubeDecayKernel (d := d) c r M₁ M₂) := by
  unfold dualTubeDecayKernel
  refine (continuous_const.mul ?_).mul ?_
  · exact Continuous.rpow_const
      (continuous_const.add ((continuous_paraboloidTransverse c).norm.div_const r))
      fun z ↦ Or.inl (by positivity)
  · exact Continuous.rpow_const
      (continuous_const.add (continuous_norm.div_const (r ^ 2)))
      fun z ↦ Or.inl (by positivity)

/-- Dual-tube decay estimate for `capKernel` at scale `α * r⁻²` for any `α > 0` and `‖c‖ ≤ R`. -/
lemma norm_capKernel_dualTube_decay {d : ℕ} (hd : 0 < d) {α R : ℝ} (hα : 0 < α)
    (M₁ M₂ : ℕ) :
    ∃ C > (0 : ℝ), ∀ (c : EuclideanSpace ℝ (Fin (d - 1))), ‖c‖ ≤ R →
      ∀ {r : ℝ}, (hr : 1 ≤ r) → ∀ (z : EuclideanSpace ℝ (Fin d)),
        ‖capKernel hd c (δ := α * r ^ (-(2 : ℝ)))
            (mul_pos hα
              (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) (-(2 : ℝ)))) z‖ ≤
          C * dualTubeDecayKernel c r M₁ M₂ z := by
  obtain ⟨C₀, hC₀, hdec⟩ := norm_capKernel_le_decay hd (M₁ + M₂)
  set A : ℝ := max 1 (Real.sqrt α)⁻¹
  set B : ℝ := max 1 ((Real.sqrt α)⁻¹ + Real.sqrt (1 + 4 * (max R 0) ^ 2) / α)
  have hA_ge : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge
  have hB_ge : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge
  refine ⟨C₀ * α ^ (((d : ℝ) + 1) / 2) * A ^ (M₁ : ℝ) * B ^ (M₂ : ℝ),
    by positivity, fun c hc r hr z ↦ ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hδ_pos : (0 : ℝ) < α * r ^ (-(2 : ℝ)) := by positivity
  set σ : ℝ := (α * r ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ)
  have hσ_eq : σ = Real.sqrt α / r := by
    dsimp only [σ]
    rw [Real.mul_rpow hα.le (by positivity), ← Real.rpow_mul hr_pos.le,
      show (-(2 : ℝ)) * (1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hδ_pos (1 / 2)
  have hsqα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  set y : EuclideanSpace ℝ (Fin d) := parabolicDualLinEquiv hd c hσ_pos z
  have hinit_y : euclidInit y = σ • paraboloidShear c z := by
    simp [y, parabolicDualLinEquiv_apply, euclidInit_euclidSnoc, paraboloidShear]
  have hlast_y : euclidLast y = σ ^ 2 * euclidLast z := by
    simp [y, parabolicDualLinEquiv_apply, euclidLast_euclidSnoc hd]
  have hshear_div_r : ‖paraboloidShear c z‖ / r ≤ (Real.sqrt α)⁻¹ * ‖y‖ := by
    have hnorm_init : ‖euclidInit y‖ = (Real.sqrt α / r) * ‖paraboloidShear c z‖ := by
      rw [hinit_y, norm_smul, Real.norm_of_nonneg hσ_pos.le, hσ_eq]
    have heq : ‖paraboloidShear c z‖ / r = (Real.sqrt α)⁻¹ * ‖euclidInit y‖ := by
      rw [hnorm_init, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ hsqα_pos.ne', one_mul, mul_comm]
    rw [heq]
    gcongr
    exact norm_euclidInit_le hd y
  have h1 : 1 + ‖paraboloidTransverse c z‖ / r ≤ A * (1 + ‖y‖) := by
    have htr : ‖paraboloidTransverse c z‖ / r ≤ A * ‖y‖ := by
      calc ‖paraboloidTransverse c z‖ / r
          ≤ ‖paraboloidShear c z‖ / r :=
            div_le_div_of_nonneg_right (norm_paraboloidTransverse_le_shear hd c z) hr_pos.le
        _ ≤ (Real.sqrt α)⁻¹ * ‖y‖ := hshear_div_r
        _ ≤ A * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y)
    rw [mul_add, mul_one]
    linarith
  have h2 : 1 + ‖z‖ / r ^ 2 ≤ B * (1 + ‖y‖) := by
    have hz_le := norm_le_paraboloidShear_add hd c z
    have hr2_pos : 0 < r ^ 2 := by positivity
    have hterm1 : ‖paraboloidShear c z‖ / r ^ 2 ≤ (Real.sqrt α)⁻¹ * ‖y‖ := by
      calc ‖paraboloidShear c z‖ / r ^ 2
          ≤ ‖paraboloidShear c z‖ / r :=
            div_le_div_of_nonneg_left (norm_nonneg _) hr_pos (by nlinarith)
        _ ≤ (Real.sqrt α)⁻¹ * ‖y‖ := hshear_div_r
    have hc_sq : ‖c‖ ^ 2 ≤ (max R 0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg c) (hc.trans (le_max_left R 0)) 2
    have hsqrt_le : Real.sqrt (1 + 4 * ‖c‖ ^ 2) ≤ Real.sqrt (1 + 4 * (max R 0) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hlast_div : |euclidLast z| / r ^ 2 ≤ α⁻¹ * ‖y‖ := by
      have habs_y : |euclidLast y| = (α / r ^ 2) * |euclidLast z| := by
        rw [hlast_y, hσ_eq, abs_mul, abs_of_nonneg (sq_nonneg _), div_pow, Real.sq_sqrt hα.le]
      have heq : |euclidLast z| / r ^ 2 = α⁻¹ * |euclidLast y| := by
        rw [habs_y, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
          inv_mul_cancel₀ hα.ne', one_mul, mul_comm]
      rw [heq]
      gcongr
      exact abs_euclidLast_le hd y
    have hterm2 : Real.sqrt (1 + 4 * ‖c‖ ^ 2) * |euclidLast z| / r ^ 2 ≤
        (Real.sqrt (1 + 4 * (max R 0) ^ 2) / α) * ‖y‖ := by
      calc Real.sqrt (1 + 4 * ‖c‖ ^ 2) * |euclidLast z| / r ^ 2
          = Real.sqrt (1 + 4 * ‖c‖ ^ 2) * (|euclidLast z| / r ^ 2) := mul_div_assoc _ _ _
        _ ≤ Real.sqrt (1 + 4 * (max R 0) ^ 2) * (α⁻¹ * ‖y‖) := by gcongr
        _ = (Real.sqrt (1 + 4 * (max R 0) ^ 2) / α) * ‖y‖ := by rw [div_eq_mul_inv, mul_assoc]
    have hdiv : ‖z‖ / r ^ 2 ≤
        ‖paraboloidShear c z‖ / r ^ 2 +
          Real.sqrt (1 + 4 * ‖c‖ ^ 2) * |euclidLast z| / r ^ 2 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hz_le hr2_pos.le
    have hB_mul : (Real.sqrt α)⁻¹ * ‖y‖ + (Real.sqrt (1 + 4 * (max R 0) ^ 2) / α) * ‖y‖ ≤
        B * ‖y‖ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y)
    rw [mul_add, mul_one]
    linarith
  have hpow1 : (1 + ‖y‖) ^ (-(M₁ : ℝ)) ≤
      A ^ (M₁ : ℝ) * (1 + ‖paraboloidTransverse c z‖ / r) ^ (-(M₁ : ℝ)) := by
    have ha : (1 + ‖paraboloidTransverse c z‖ / r) ^ (M₁ : ℝ) ≤
        A ^ (M₁ : ℝ) * (1 + ‖y‖) ^ (M₁ : ℝ) := by
      calc (1 + ‖paraboloidTransverse c z‖ / r) ^ (M₁ : ℝ)
          ≤ (A * (1 + ‖y‖)) ^ (M₁ : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = A ^ (M₁ : ℝ) * (1 + ‖y‖) ^ (M₁ : ℝ) := Real.mul_rpow hA_pos.le (by positivity)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      inv_eq_one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact ha
  have hpow2 : (1 + ‖y‖) ^ (-(M₂ : ℝ)) ≤ B ^ (M₂ : ℝ) * (1 + ‖z‖ / r ^ 2) ^ (-(M₂ : ℝ)) := by
    have ha : (1 + ‖z‖ / r ^ 2) ^ (M₂ : ℝ) ≤ B ^ (M₂ : ℝ) * (1 + ‖y‖) ^ (M₂ : ℝ) := by
      calc (1 + ‖z‖ / r ^ 2) ^ (M₂ : ℝ)
          ≤ (B * (1 + ‖y‖)) ^ (M₂ : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by positivity)
        _ = B ^ (M₂ : ℝ) * (1 + ‖y‖) ^ (M₂ : ℝ) := Real.mul_rpow hB_pos.le (by positivity)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      inv_eq_one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact ha
  have hfac : (α * r ^ (-(2 : ℝ))) ^ (((d : ℝ) + 1) / 2) =
      α ^ (((d : ℝ) + 1) / 2) * r ^ (-((d : ℝ) + 1)) := by
    rw [Real.mul_rpow hα.le (by positivity), ← Real.rpow_mul hr_pos.le,
      show (-(2 : ℝ)) * (((d : ℝ) + 1) / 2) = -((d : ℝ) + 1) by ring]
  have hsplit : (1 + ‖y‖) ^ (-((M₁ + M₂ : ℕ) : ℝ)) =
      (1 + ‖y‖) ^ (-(M₁ : ℝ)) * (1 + ‖y‖) ^ (-(M₂ : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
  have hbase := hdec c hδ_pos z
  change ‖capKernel hd c hδ_pos z‖ ≤
      C₀ * (α * r ^ (-(2 : ℝ))) ^ (((d : ℝ) + 1) / 2) *
        (1 + ‖y‖) ^ (-((M₁ + M₂ : ℕ) : ℝ)) at hbase
  rw [hfac, hsplit] at hbase
  unfold dualTubeDecayKernel
  calc ‖capKernel hd c hδ_pos z‖
      ≤ C₀ * (α ^ (((d : ℝ) + 1) / 2) * r ^ (-((d : ℝ) + 1))) *
          ((1 + ‖y‖) ^ (-(M₁ : ℝ)) * (1 + ‖y‖) ^ (-(M₂ : ℝ))) := hbase
    _ ≤ C₀ * (α ^ (((d : ℝ) + 1) / 2) * r ^ (-((d : ℝ) + 1))) *
          ((A ^ (M₁ : ℝ) * (1 + ‖paraboloidTransverse c z‖ / r) ^ (-(M₁ : ℝ))) *
            (B ^ (M₂ : ℝ) * (1 + ‖z‖ / r ^ 2) ^ (-(M₂ : ℝ)))) := by
        gcongr
    _ = C₀ * α ^ (((d : ℝ) + 1) / 2) * A ^ (M₁ : ℝ) * B ^ (M₂ : ℝ) *
          (r ^ (-((d : ℝ) + 1)) * (1 + ‖paraboloidTransverse c z‖ / r) ^ (-(M₁ : ℝ)) *
            (1 + ‖z‖ / r ^ 2) ^ (-(M₂ : ℝ))) := by ring

/-- Peetre's inequality for `dualTubeDecayKernel` at scale `r ≥ 1`. -/
lemma dualTubeDecayKernel_peetre {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) {r : ℝ} (hr : 1 ≤ r) (M₁ M₂ : ℕ)
    (y z u : EuclideanSpace ℝ (Fin d)) :
    dualTubeDecayKernel c r M₁ M₂ (z - u) ≤
      (1 + ‖z - y‖ / r) ^ ((M₁ + M₂ : ℕ) : ℝ) * dualTubeDecayKernel c r M₁ M₂ (y - u) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hr2_pos : 0 < r ^ 2 := by positivity
  have h1 : 1 + ‖paraboloidTransverse c (y - u)‖ / r ≤
      (1 + ‖z - y‖ / r) * (1 + ‖paraboloidTransverse c (z - u)‖ / r) := by
    have htri : ‖paraboloidTransverse c (y - u)‖ ≤
        ‖z - y‖ + ‖paraboloidTransverse c (z - u)‖ := by
      have heq : y - u = (z - u) - (z - y) := by abel
      rw [heq, paraboloidTransverse_sub]
      calc ‖paraboloidTransverse c (z - u) - paraboloidTransverse c (z - y)‖
          ≤ ‖paraboloidTransverse c (z - u)‖ + ‖paraboloidTransverse c (z - y)‖ :=
            norm_sub_le _ _
        _ ≤ ‖paraboloidTransverse c (z - u)‖ + ‖z - y‖ := by
            gcongr; exact norm_paraboloidTransverse_le hd c _
        _ = ‖z - y‖ + ‖paraboloidTransverse c (z - u)‖ := add_comm _ _
    have hdiv : ‖paraboloidTransverse c (y - u)‖ / r ≤
        ‖z - y‖ / r + ‖paraboloidTransverse c (z - u)‖ / r := by
      rw [← add_div]; exact div_le_div_of_nonneg_right htri hr_pos.le
    have hprod : 0 ≤ (‖z - y‖ / r) * (‖paraboloidTransverse c (z - u)‖ / r) := by positivity
    nlinarith
  have h2 : 1 + ‖y - u‖ / r ^ 2 ≤ (1 + ‖z - y‖ / r) * (1 + ‖z - u‖ / r ^ 2) := by
    have htri : ‖y - u‖ ≤ ‖z - y‖ + ‖z - u‖ := by
      have heq : y - u = (z - u) - (z - y) := by abel
      rw [heq]; linarith [norm_sub_le (z - u) (z - y)]
    have hdiv1 : ‖z - y‖ / r ^ 2 ≤ ‖z - y‖ / r :=
      div_le_div_of_nonneg_left (norm_nonneg _) hr_pos (by nlinarith)
    have hdiv : ‖y - u‖ / r ^ 2 ≤ ‖z - y‖ / r + ‖z - u‖ / r ^ 2 := by
      calc ‖y - u‖ / r ^ 2 ≤ (‖z - y‖ + ‖z - u‖) / r ^ 2 :=
            div_le_div_of_nonneg_right htri hr2_pos.le
        _ = ‖z - y‖ / r ^ 2 + ‖z - u‖ / r ^ 2 := add_div _ _ _
        _ ≤ ‖z - y‖ / r + ‖z - u‖ / r ^ 2 := by linarith
    have hprod : 0 ≤ (‖z - y‖ / r) * (‖z - u‖ / r ^ 2) := by positivity
    nlinarith
  have hp1 : (1 + ‖paraboloidTransverse c (z - u)‖ / r) ^ (-(M₁ : ℝ)) ≤
      (1 + ‖z - y‖ / r) ^ (M₁ : ℝ) *
        (1 + ‖paraboloidTransverse c (y - u)‖ / r) ^ (-(M₁ : ℝ)) := by
    have ha : (1 + ‖paraboloidTransverse c (y - u)‖ / r) ^ (M₁ : ℝ) ≤
        (1 + ‖z - y‖ / r) ^ (M₁ : ℝ) *
          (1 + ‖paraboloidTransverse c (z - u)‖ / r) ^ (M₁ : ℝ) := by
      calc (1 + ‖paraboloidTransverse c (y - u)‖ / r) ^ (M₁ : ℝ)
          ≤ ((1 + ‖z - y‖ / r) * (1 + ‖paraboloidTransverse c (z - u)‖ / r)) ^ (M₁ : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = (1 + ‖z - y‖ / r) ^ (M₁ : ℝ) *
              (1 + ‖paraboloidTransverse c (z - u)‖ / r) ^ (M₁ : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      inv_eq_one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact ha
  have hp2 : (1 + ‖z - u‖ / r ^ 2) ^ (-(M₂ : ℝ)) ≤
      (1 + ‖z - y‖ / r) ^ (M₂ : ℝ) * (1 + ‖y - u‖ / r ^ 2) ^ (-(M₂ : ℝ)) := by
    have ha : (1 + ‖y - u‖ / r ^ 2) ^ (M₂ : ℝ) ≤
        (1 + ‖z - y‖ / r) ^ (M₂ : ℝ) * (1 + ‖z - u‖ / r ^ 2) ^ (M₂ : ℝ) := by
      calc (1 + ‖y - u‖ / r ^ 2) ^ (M₂ : ℝ)
          ≤ ((1 + ‖z - y‖ / r) * (1 + ‖z - u‖ / r ^ 2)) ^ (M₂ : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2 (by positivity)
        _ = (1 + ‖z - y‖ / r) ^ (M₂ : ℝ) * (1 + ‖z - u‖ / r ^ 2) ^ (M₂ : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      inv_eq_one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact ha
  unfold dualTubeDecayKernel
  have hcomb : (1 + ‖z - y‖ / r) ^ ((M₁ + M₂ : ℕ) : ℝ) =
      (1 + ‖z - y‖ / r) ^ (M₁ : ℝ) * (1 + ‖z - y‖ / r) ^ (M₂ : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
  rw [hcomb]
  calc r ^ (-((d : ℝ) + 1)) * (1 + ‖paraboloidTransverse c (z - u)‖ / r) ^ (-(M₁ : ℝ)) *
          (1 + ‖z - u‖ / r ^ 2) ^ (-(M₂ : ℝ))
      ≤ r ^ (-((d : ℝ) + 1)) *
          ((1 + ‖z - y‖ / r) ^ (M₁ : ℝ) *
            (1 + ‖paraboloidTransverse c (y - u)‖ / r) ^ (-(M₁ : ℝ))) *
          ((1 + ‖z - y‖ / r) ^ (M₂ : ℝ) * (1 + ‖y - u‖ / r ^ 2) ^ (-(M₂ : ℝ))) := by
        gcongr
    _ = (1 + ‖z - y‖ / r) ^ (M₁ : ℝ) * (1 + ‖z - y‖ / r) ^ (M₂ : ℝ) *
          (r ^ (-((d : ℝ) + 1)) * (1 + ‖paraboloidTransverse c (y - u)‖ / r) ^ (-(M₁ : ℝ)) *
            (1 + ‖y - u‖ / r ^ 2) ^ (-(M₂ : ℝ))) := by ring

end DualTubeKernelDecay

section LatticeSumBound

/-- Embed an integer lattice vector `m : Fin k → ℤ` into `EuclideanSpace ℝ (Fin k)`. -/
@[expose]
noncomputable def intToEuclid {k : ℕ} (m : Fin k → ℤ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i ↦ (m i : ℝ))

@[simp]
lemma intToEuclid_apply {k : ℕ} (m : Fin k → ℤ) (i : Fin k) :
    intToEuclid m i = (m i : ℝ) :=
  rfl

/-- Uniform finite-sum bound for `(1 + ‖m - v‖)^{-(k + 1)}` over any finite subset of `ℤ^k`. -/
lemma sum_lattice_poly_le (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (Q : Finset (Fin k → ℤ)) (v : EuclideanSpace ℝ (Fin k)),
      ∑ m ∈ Q, (1 + ‖intToEuclid m - v‖) ^ (-((k : ℝ) + 1)) ≤ C := by
  have hmass_ne : polyWeightMass k ((k : ℝ) + 1) ≠ (∞ : ℝ≥0∞) :=
    polyWeightMass_ne_top (by linarith)
  have hmass_pos : 0 < (polyWeightMass k ((k : ℝ) + 1)).toReal :=
    ENNReal.toReal_pos (polyWeightMass_pos k _).ne' hmass_ne
  let C : ℝ := (1 + Real.sqrt (k : ℝ)) ^ ((k : ℝ) + 1) *
    (polyWeightMass k ((k : ℝ) + 1)).toReal
  refine ⟨C, by positivity, fun Q v ↦ ?_⟩
  let cube : (Fin k → ℤ) → Set (EuclideanSpace ℝ (Fin k)) := fun m ↦
    (EuclideanSpace.equiv (Fin k) ℝ) ⁻¹'
      (Set.pi Set.univ fun i ↦ Set.Ico (m i : ℝ) ((m i : ℝ) + 1))
  have hmeas_cube : ∀ m, MeasurableSet (cube m) := fun m ↦
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
      (EuclideanSpace.equiv (Fin k) ℝ).continuous.measurable
  have hvol_cube : ∀ m, volume (cube m) = 1 := fun m ↦ by
    have hmp := PiLp.volume_preserving_ofLp (Fin k)
    have hpi : MeasurableSet (Set.pi Set.univ fun i : Fin k ↦
        Set.Ico (m i : ℝ) ((m i : ℝ) + 1)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    have heq : cube m = (@WithLp.ofLp 2 (Fin k → ℝ)) ⁻¹'
        (Set.pi Set.univ fun i ↦ Set.Ico (m i : ℝ) ((m i : ℝ) + 1)) := rfl
    rw [heq, hmp.measure_preimage hpi.nullMeasurableSet, volume_pi_pi]
    simp [Real.volume_Ico]
  have hdisj : Set.PairwiseDisjoint (Q : Set (Fin k → ℤ)) cube := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    ext i
    have h1 := hx1 i (Set.mem_univ i)
    have h2 := hx2 i (Set.mem_univ i)
    simp only [Set.mem_Ico] at h1 h2
    have hf1 : ⌊x i⌋ = m₁ i := Int.floor_eq_iff.mpr h1
    have hf2 : ⌊x i⌋ = m₂ i := Int.floor_eq_iff.mpr h2
    exact hf1.symm.trans hf2
  have hterm : ∀ m ∈ Q,
      ENNReal.ofReal ((1 + ‖intToEuclid m - v‖) ^ (-((k : ℝ) + 1))) ≤
        ENNReal.ofReal ((1 + Real.sqrt (k : ℝ)) ^ ((k : ℝ) + 1)) *
          ∫⁻ x in cube m, ENNReal.ofReal (polyWeight 1 ((k : ℝ) + 1) (x - v)) := by
    intro m _
    calc ENNReal.ofReal ((1 + ‖intToEuclid m - v‖) ^ (-((k : ℝ) + 1)))
        = ∫⁻ _ in cube m, ENNReal.ofReal ((1 + ‖intToEuclid m - v‖) ^ (-((k : ℝ) + 1))) := by
          rw [setLIntegral_const, hvol_cube m, mul_one]
      _ ≤ ∫⁻ x in cube m, ENNReal.ofReal ((1 + Real.sqrt (k : ℝ)) ^ ((k : ℝ) + 1)) *
            ENNReal.ofReal (polyWeight 1 ((k : ℝ) + 1) (x - v)) := by
          refine setLIntegral_mono' (hmeas_cube m) fun x hx ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hdist : ‖x - intToEuclid m‖ ≤ Real.sqrt (k : ℝ) := by
            have hsq : ‖x - intToEuclid m‖ ^ 2 ≤ (k : ℝ) := by
              rw [EuclideanSpace.norm_sq_eq]
              calc ∑ i : Fin k, ‖(x - intToEuclid m) i‖ ^ 2
                  ≤ ∑ _i : Fin k, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun i _ ↦ ?_
                    have hi := hx i (Set.mem_univ i)
                    simp only [Set.mem_Ico] at hi
                    change (m i : ℝ) ≤ x i ∧ x i < (m i : ℝ) + 1 at hi
                    have habs : |x i - (m i : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
                    rw [PiLp.sub_apply, intToEuclid_apply, Real.norm_eq_abs, sq_abs]
                    nlinarith [abs_le.mp habs]
                _ = (k : ℝ) := by simp
            have hsq2 : ‖x - intToEuclid m‖ ^ 2 ≤ (Real.sqrt (k : ℝ)) ^ 2 := by
              rwa [Real.sq_sqrt (Nat.cast_nonneg k)]
            nlinarith [norm_nonneg (x - intToEuclid m), Real.sqrt_nonneg (k : ℝ)]
          have htri : 1 + ‖x - v‖ ≤ (1 + Real.sqrt (k : ℝ)) * (1 + ‖intToEuclid m - v‖) := by
            have hsub : ‖x - v‖ ≤ ‖x - intToEuclid m‖ + ‖intToEuclid m - v‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (x - intToEuclid m) (intToEuclid m - v)
            have hprod : 0 ≤ Real.sqrt (k : ℝ) * ‖intToEuclid m - v‖ := by positivity
            nlinarith
          have ha : (1 + ‖x - v‖) ^ ((k : ℝ) + 1) ≤
              (1 + Real.sqrt (k : ℝ)) ^ ((k : ℝ) + 1) *
                (1 + ‖intToEuclid m - v‖) ^ ((k : ℝ) + 1) := by
            calc (1 + ‖x - v‖) ^ ((k : ℝ) + 1)
                ≤ ((1 + Real.sqrt (k : ℝ)) * (1 + ‖intToEuclid m - v‖)) ^ ((k : ℝ) + 1) :=
                  Real.rpow_le_rpow (by positivity) htri (by positivity)
              _ = (1 + Real.sqrt (k : ℝ)) ^ ((k : ℝ) + 1) *
                    (1 + ‖intToEuclid m - v‖) ^ ((k : ℝ) + 1) :=
                  Real.mul_rpow (by positivity) (by positivity)
          simp only [polyWeight_apply, Real.one_rpow, one_mul, div_one]
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            inv_eq_one_div, ← div_eq_mul_inv,
            div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact ha
      _ = ENNReal.ofReal ((1 + Real.sqrt (k : ℝ)) ^ ((k : ℝ) + 1)) *
            ∫⁻ x in cube m, ENNReal.ofReal (polyWeight 1 ((k : ℝ) + 1) (x - v)) := by
          have hm : Measurable fun x : EuclideanSpace ℝ (Fin k) ↦
              ENNReal.ofReal (polyWeight 1 ((k : ℝ) + 1) (x - v)) :=
            ((continuous_polyWeight zero_lt_one _).comp
              (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
          exact lintegral_const_mul _ hm
  have hsum_enn : ENNReal.ofReal (∑ m ∈ Q, (1 + ‖intToEuclid m - v‖) ^ (-((k : ℝ) + 1))) ≤
      ENNReal.ofReal C := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ by positivity)]
    calc ∑ m ∈ Q, ENNReal.ofReal ((1 + ‖intToEuclid m - v‖) ^ (-((k : ℝ) + 1)))
        ≤ ∑ m ∈ Q, ENNReal.ofReal ((1 + Real.sqrt (k : ℝ)) ^ ((k : ℝ) + 1)) *
            ∫⁻ x in cube m, ENNReal.ofReal (polyWeight 1 ((k : ℝ) + 1) (x - v)) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal ((1 + Real.sqrt (k : ℝ)) ^ ((k : ℝ) + 1)) *
            ∑ m ∈ Q, ∫⁻ x in cube m, ENNReal.ofReal (polyWeight 1 ((k : ℝ) + 1) (x - v)) := by
          rw [Finset.mul_sum]
      _ = ENNReal.ofReal ((1 + Real.sqrt (k : ℝ)) ^ ((k : ℝ) + 1)) *
            ∫⁻ x in ⋃ m ∈ Q, cube m, ENNReal.ofReal (polyWeight 1 ((k : ℝ) + 1) (x - v)) := by
          rw [← lintegral_biUnion_finset hdisj (fun m _ ↦ hmeas_cube m)]
      _ ≤ ENNReal.ofReal ((1 + Real.sqrt (k : ℝ)) ^ ((k : ℝ) + 1)) *
            ∫⁻ x, ENNReal.ofReal (polyWeight 1 ((k : ℝ) + 1) (x - v)) := by
          gcongr; exact Measure.restrict_le_self
      _ = ENNReal.ofReal ((1 + Real.sqrt (k : ℝ)) ^ ((k : ℝ) + 1)) *
            polyWeightMass k ((k : ℝ) + 1) := by
          rw [lintegral_polyWeight_sub_right zero_lt_one _ v]
      _ = ENNReal.ofReal C := by
          dsimp only [C]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hmass_ne]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_enn

end LatticeSumBound

section TubeMajorization

/-- Every Schwartz function has finite `weightedAvgLp` for `E > d`. -/
lemma weightedAvgLp_schwartz_ne_top {d : ℕ} {q r E : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hE : (d : ℝ) < E) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    weightedAvgLp q r E g x ≠ (∞ : ℝ≥0∞) := by
  obtain ⟨M, hM⟩ := g.decay' 0 0
  have hbound : ∀ y, ‖g y‖ₑ ≤ ENNReal.ofReal M := fun y ↦ by
    have hy := hM y
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hy
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hy
  have hle : weightedAvgLp q r E g x ≤
      (polyWeightMass d E * ENNReal.ofReal M ^ q) ^ (1 / q) := by
    rw [weightedAvgLp_apply]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ y, ENNReal.ofReal (polyWeight r E (y - x)) * ‖g y‖ₑ ^ q
        ≤ ∫⁻ y, ENNReal.ofReal (polyWeight r E (y - x)) * ENNReal.ofReal M ^ q :=
          lintegral_mono fun y ↦ by gcongr; exact hbound y
      _ = (∫⁻ y, ENNReal.ofReal (polyWeight r E (y - x))) * ENNReal.ofReal M ^ q := by
          have hm : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (polyWeight r E (y - x)) :=
            ((continuous_polyWeight hr E).comp
              (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
          exact lintegral_mul_const _ hm
      _ = polyWeightMass d E * ENNReal.ofReal M ^ q := by
          rw [lintegral_polyWeight_sub_right hr E x]
  refine ne_top_of_le_ne_top ?_ hle
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (polyWeightMass_ne_top hE)
      (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top))

/-- Trivial pointwise ball bound comparing `weightedAvgLp q r E_hi g x` (for `x ∈ B(x₀, r²)`)
to `weightedAvgLp q (r²) E' g x₀`. -/
lemma weightedAvgLp_ball_trivial_le {d : ℕ} {q r E' Ehi : ℝ} (hq : 0 < q) (hr : 1 ≤ r)
    (hE' : 0 ≤ E') (hE : E' ≤ Ehi) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall x₀ (r * r)) :
    weightedAvgLp q r Ehi g x ≤
      ENNReal.ofReal (2 ^ (E' / q) * r ^ ((d : ℝ) / q)) *
        weightedAvgLp q (r * r) E' g x₀ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hr2_pos : 0 < r * r := by positivity
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hpt : ∀ y, ENNReal.ofReal (polyWeight r Ehi (y - x)) * ‖g y‖ₑ ^ q ≤
      ENNReal.ofReal (2 ^ E' * r ^ (d : ℝ)) *
        (ENNReal.ofReal (polyWeight (r * r) E' (y - x₀)) * ‖g y‖ₑ ^ q) := fun y ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    have h1 : polyWeight r Ehi (y - x) ≤ polyWeight r E' (y - x) :=
      polyWeight_exp_le hr_pos hE (y - x)
    have h2 : polyWeight r E' (y - x) ≤ (r * r / r) ^ (d : ℝ) * polyWeight (r * r) E' (y - x) :=
      polyWeight_scale_le hr_pos (by nlinarith) hE' (y - x)
    rw [mul_div_cancel_right₀ r hr_pos.ne'] at h2
    have h3 : polyWeight (r * r) E' (y - x) ≤
        (1 + ‖(y - x) - (y - x₀)‖ / (r * r)) ^ E' * polyWeight (r * r) E' (y - x₀) :=
      polyWeight_peetre hr2_pos hE' (y - x) (y - x₀)
    have hsub : ‖(y - x) - (y - x₀)‖ = ‖x - x₀‖ := by
      rw [show (y - x) - (y - x₀) = -(x - x₀) by abel, norm_neg]
    rw [hsub] at h3
    have h4 : (1 + ‖x - x₀‖ / (r * r)) ^ E' ≤ 2 ^ E' := by
      refine Real.rpow_le_rpow (by positivity) ?_ hE'
      have : ‖x - x₀‖ / (r * r) ≤ 1 := (div_le_one hr2_pos).mpr hx
      linarith
    calc polyWeight r Ehi (y - x)
        ≤ polyWeight r E' (y - x) := h1
      _ ≤ r ^ (d : ℝ) * polyWeight (r * r) E' (y - x) := h2
      _ ≤ r ^ (d : ℝ) * ((1 + ‖x - x₀‖ / (r * r)) ^ E' * polyWeight (r * r) E' (y - x₀)) := by
          gcongr
      _ ≤ r ^ (d : ℝ) * (2 ^ E' * polyWeight (r * r) E' (y - x₀)) := by
          gcongr; exact polyWeight_nonneg hr2_pos E' _
      _ = 2 ^ E' * r ^ (d : ℝ) * polyWeight (r * r) E' (y - x₀) := by ring
  rw [weightedAvgLp_apply, weightedAvgLp_apply]
  calc (∫⁻ y, ENNReal.ofReal (polyWeight r Ehi (y - x)) * ‖g y‖ₑ ^ q) ^ (1 / q)
      ≤ (∫⁻ y, ENNReal.ofReal (2 ^ E' * r ^ (d : ℝ)) *
          (ENNReal.ofReal (polyWeight (r * r) E' (y - x₀)) * ‖g y‖ₑ ^ q)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ = (ENNReal.ofReal (2 ^ E' * r ^ (d : ℝ)) *
          ∫⁻ y, ENNReal.ofReal (polyWeight (r * r) E' (y - x₀)) * ‖g y‖ₑ ^ q) ^ (1 / q) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (2 ^ E' * r ^ (d : ℝ)) ^ (1 / q) *
          (∫⁻ y, ENNReal.ofReal (polyWeight (r * r) E' (y - x₀)) * ‖g y‖ₑ ^ q) ^ (1 / q) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (2 ^ (E' / q) * r ^ ((d : ℝ) / q)) *
          (∫⁻ y, ENNReal.ofReal (polyWeight (r * r) E' (y - x₀)) * ‖g y‖ₑ ^ q) ^ (1 / q) := by
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hr_pos.le,
          mul_one_div, mul_one_div]

/-- **Local constancy tube majorization on $\overline{B}(x_0, r^2)$**: for a Schwartz function `g`
Fourier-supported in `paraboloidBallCap d c (r⁻²)` with `‖c‖ ≤ 1`, its scale-`r` weighted $L^q$
average on $\overline{B}(x_0, r^2)$ is pointwise majorized by a finite weighted sum of radius-`r`
tubes in direction `paraboloidNormal c` whose total weight is bounded by
$C \cdot r^{d-1} \cdot A_{q, r^2, E'}(g)(x_0)^q$. -/
theorem weightedAvgLp_le_tube_sum {d : ℕ} (hd : 2 ≤ d) {q E' : ℝ} (hq : 1 ≤ q)
    (hE' : (d : ℝ) < E') :
    ∃ C > (0 : ℝ), ∀ {r : ℝ}, 1 ≤ r →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin (d - 1))), ‖c‖ ≤ 1 →
        ∀ (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          tsupport ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c (r ^ (-(2 : ℝ))) →
          ∃ (Q : Finset (Fin (d - 1) → ℤ))
            (a : (Fin (d - 1) → ℤ) → EuclideanSpace ℝ (Fin d))
            (w : (Fin (d - 1) → ℤ) → ℝ≥0∞),
            (∀ y ∈ Metric.closedBall x₀ (r * r),
              weightedAvgLp q r (E' + 2 * (d : ℝ) + 2) g y ^ q ≤
                ∑ m ∈ Q, w m *
                  (euclidTube (a m) (paraboloidNormal c) r).indicator 1 y) ∧
            ∑ m ∈ Q, w m ≤
              ENNReal.ofReal (C * r ^ ((d : ℝ) - 1)) *
                weightedAvgLp q (r * r) E' g x₀ ^ q := by
  have hd0 : 0 < d := by omega
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hE'_pos : 0 < E' := lt_trans (by positivity) hE'
  let M₁ : ℕ := d
  let M₂ : ℕ := Nat.ceil E'
  have hM₂_ge : E' ≤ (M₂ : ℝ) := Nat.le_ceil E'
  have hM₂_lt : (M₂ : ℝ) < E' + 1 := Nat.ceil_lt_add_one hE'_pos.le
  let Ehi : ℝ := E' + 2 * (d : ℝ) + 2
  let Erem : ℝ := Ehi - ((M₁ + M₂ : ℕ) : ℝ)
  have hErem_gt : (d : ℝ) < Erem := by
    dsimp only [Erem, Ehi, M₁]
    push_cast
    linarith
  obtain ⟨CK, hCK_pos, hCK⟩ :=
    norm_capKernel_dualTube_decay hd0 (α := 16) (R := 1) (by norm_num) M₁ M₂
  obtain ⟨Clat, hClat_pos, hClat⟩ := sum_lattice_poly_le (d - 1)
  have hK0_ne : eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume ≠ (∞ : ℝ≥0∞) :=
    ((capKernel0 d).memLp 1 volume).eLpNorm_ne_top
  set L1 : ℝ := (eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume).toReal
  have hL1_nn : 0 ≤ L1 := ENNReal.toReal_nonneg
  have hMrem_ne : polyWeightMass d Erem ≠ (∞ : ℝ≥0∞) := polyWeightMass_ne_top hErem_gt
  set Mrem : ℝ := (polyWeightMass d Erem).toReal
  have hMrem_pos : 0 < Mrem := ENNReal.toReal_pos (polyWeightMass_pos d Erem).ne' hMrem_ne
  -- Constant `C1` from Hölder + Peetre + cell rounding; `C` includes the lattice sum.
  let C1 : ℝ := (L1 + 1) ^ (q - 1) * CK * Mrem * 2 ^ ((M₁ + M₂ : ℕ) : ℝ)
  have hC1_pos : 0 < C1 := by positivity
  let C : ℝ := C1 * (5 * (d : ℝ)) ^ ((d : ℝ) / 2) * Clat
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {r} hr x₀ c hc g hg ↦ ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hδ_pos : (0 : ℝ) < 16 * r ^ (-(2 : ℝ)) := by positivity
  let K : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := capKernel hd0 c hδ_pos
  -- Step 1: Reproduction `g = K * g` and pointwise Hölder bound for `‖g z‖ₑ ^ q`.
  have hconv : ∀ z, g z = ∫ u, K (z - u) * g u := by
    have heq := conv_capKernel_eq_self hd0 c (show (0 : ℝ) < r ^ (-(2 : ℝ)) by positivity) hg
    intro z
    have h1 := congrFun heq z
    change (⇑K ⋆[lsmul ℂ ℂ, volume] ⇑g) z = g z at h1
    rw [MeasureTheory.convolution_def] at h1
    have h2 : g z = ∫ t, K t * g (z - t) := by simpa [smul_eq_mul] using h1.symm
    rw [h2, ← integral_sub_left_eq_self (fun u ↦ K (z - u) * g u) volume z]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [sub_sub_cancel]
  have hKL1 : ∫⁻ t, ‖K t‖ₑ ≤ ENNReal.ofReal (L1 + 1) := by
    have h1 : ∫⁻ t, ‖K t‖ₑ = eLpNorm (K : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume :=
      (eLpNorm_one_eq_lintegral_eNorm K.continuous.aestronglyMeasurable).symm
    rw [h1, eLpNorm_capKernel_one hd0 c hδ_pos, ← ENNReal.ofReal_toReal hK0_ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hg_pow : ∀ z, ‖g z‖ₑ ^ q ≤
      ENNReal.ofReal ((L1 + 1) ^ (q - 1) * CK) *
        ∫⁻ u, ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u)) * ‖g u‖ₑ ^ q := by
    intro z
    have h1 : ‖g z‖ₑ ≤ ∫⁻ u, ‖K (z - u)‖ₑ * ‖g u‖ₑ := by
      rw [hconv z]
      calc ‖∫ u, K (z - u) * g u‖ₑ
          ≤ ∫⁻ u, ‖K (z - u) * g u‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ u, ‖K (z - u)‖ₑ * ‖g u‖ₑ := lintegral_congr fun u ↦ eNorm_mul _ _
    have hholder : (∫⁻ u, ‖K (z - u)‖ₑ * ‖g u‖ₑ) ^ q ≤
        (∫⁻ u, ‖K (z - u)‖ₑ) ^ (q - 1) * ∫⁻ u, ‖K (z - u)‖ₑ * ‖g u‖ₑ ^ q := by
      rcases eq_or_lt_of_le hq with rfl | hq1
      · simp
      · let q' : ℝ := q / (q - 1)
        have hconj : q.HolderConjugate q' := by
          refine Real.holderConjugate_iff.mpr ⟨hq1, ?_⟩
          dsimp only [q']; field_simp [(sub_pos.mpr hq1).ne']; ring
        have hq'0 : 0 < q' := by dsimp only [q']; positivity
        have hsplit : ∀ u, ‖K (z - u)‖ₑ * ‖g u‖ₑ =
            (‖K (z - u)‖ₑ ^ (1 / q) * ‖g u‖ₑ) * ‖K (z - u)‖ₑ ^ (1 / q') := fun u ↦ by
          rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
          simp only [one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
        have hm1 : AEMeasurable (fun u ↦ ‖K (z - u)‖ₑ ^ (1 / q) * ‖g u‖ₑ) volume :=
          ((((K.continuous.comp (continuous_const.sub continuous_id)).eNorm.measurable.pow_const
            (1 / q)).mul g.continuous.eNorm.measurable)).aemeasurable
        have hm2 : AEMeasurable (fun u ↦ ‖K (z - u)‖ₑ ^ (1 / q')) volume :=
          ((K.continuous.comp (continuous_const.sub continuous_id)).eNorm.measurable.pow_const
            (1 / q')).aemeasurable
        have hhl := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hm1 hm2
        have hsimp1 : (∫⁻ u, (‖K (z - u)‖ₑ ^ (1 / q) * ‖g u‖ₑ) ^ q) =
            ∫⁻ u, ‖K (z - u)‖ₑ * ‖g u‖ₑ ^ q := by
          refine lintegral_congr fun u ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
        have hsimp2 : (∫⁻ u, (‖K (z - u)‖ₑ ^ (1 / q')) ^ q') = ∫⁻ u, ‖K (z - u)‖ₑ := by
          refine lintegral_congr fun u ↦ ?_
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'0.ne', ENNReal.rpow_one]
        rw [hsimp1, hsimp2] at hhl
        calc (∫⁻ u, ‖K (z - u)‖ₑ * ‖g u‖ₑ) ^ q
            = (∫⁻ u, (‖K (z - u)‖ₑ ^ (1 / q) * ‖g u‖ₑ) * ‖K (z - u)‖ₑ ^ (1 / q')) ^ q := by
              congr 1; exact lintegral_congr hsplit
          _ ≤ ((∫⁻ u, ‖K (z - u)‖ₑ * ‖g u‖ₑ ^ q) ^ (1 / q) *
                (∫⁻ u, ‖K (z - u)‖ₑ) ^ (1 / q')) ^ q :=
              ENNReal.rpow_le_rpow hhl hq0.le
          _ = (∫⁻ u, ‖K (z - u)‖ₑ * ‖g u‖ₑ ^ q) * (∫⁻ u, ‖K (z - u)‖ₑ) ^ (q - 1) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
                one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
              congr 2
              dsimp only [q']; field_simp [hq0.ne', (sub_pos.mpr hq1).ne']
          _ = (∫⁻ u, ‖K (z - u)‖ₑ) ^ (q - 1) * ∫⁻ u, ‖K (z - u)‖ₑ * ‖g u‖ₑ ^ q := mul_comm _ _
    have hK_shift : ∫⁻ u, ‖K (z - u)‖ₑ = ∫⁻ t, ‖K t‖ₑ :=
      lintegral_sub_left_eq_self (fun t ↦ ‖K t‖ₑ) z
    have hK_bd : ∀ u, ‖K (z - u)‖ₑ ≤
        ENNReal.ofReal CK * ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u)) := fun u ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hCK_pos.le]
      exact ENNReal.ofReal_le_ofReal (hCK c hc hr (z - u))
    calc ‖g z‖ₑ ^ q
        ≤ (∫⁻ u, ‖K (z - u)‖ₑ * ‖g u‖ₑ) ^ q := ENNReal.rpow_le_rpow h1 hq0.le
      _ ≤ (∫⁻ u, ‖K (z - u)‖ₑ) ^ (q - 1) * ∫⁻ u, ‖K (z - u)‖ₑ * ‖g u‖ₑ ^ q := hholder
      _ ≤ ENNReal.ofReal (L1 + 1) ^ (q - 1) *
            ∫⁻ u, (ENNReal.ofReal CK *
              ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u))) * ‖g u‖ₑ ^ q := by
          rw [hK_shift]
          exact mul_le_mul (ENNReal.rpow_le_rpow hKL1 (by linarith))
            (lintegral_mono fun u ↦ mul_le_mul_left (hK_bd u) _) bot_le bot_le
      _ = ENNReal.ofReal ((L1 + 1) ^ (q - 1) * CK) *
            ∫⁻ u, ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u)) * ‖g u‖ₑ ^ q := by
          simp_rw [mul_assoc]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
            ← ENNReal.ofReal_mul (by positivity)]
  -- Step 2: Convolve `hg_pow` with `polyWeight r Ehi (z - y)` and apply Peetre's inequality.
  have havg_bd : ∀ y, weightedAvgLp q r Ehi g y ^ q ≤
      ENNReal.ofReal ((L1 + 1) ^ (q - 1) * CK * Mrem) *
        ∫⁻ u, ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (y - u)) * ‖g u‖ₑ ^ q := by
    intro y
    rw [weightedAvgLp_apply, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    have hmeas_prod : AEMeasurable
        (Function.uncurry fun z u : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (polyWeight r Ehi (z - y)) *
            (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u)) * ‖g u‖ₑ ^ q))
        (volume.prod volume) := by
      have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (polyWeight r Ehi (p.1 - y)) :=
        ((continuous_polyWeight hr_pos Ehi).comp
          (continuous_fst.sub continuous_const)).measurable.ennreal_ofReal
      have hm2 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (p.1 - p.2)) :=
        ((continuous_dualTubeDecayKernel (d := d) c hr_pos M₁ M₂).comp
          (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
      have hm3 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖g p.2‖ₑ ^ q :=
        (g.continuous.comp continuous_snd).eNorm.measurable.pow_const q
      exact (hm1.mul (hm2.mul hm3)).aemeasurable
    have hinner : ∀ u,
        ∫⁻ z, ENNReal.ofReal (polyWeight r Ehi (z - y)) *
            (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u)) * ‖g u‖ₑ ^ q) ≤
          ENNReal.ofReal Mrem *
            (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (y - u)) * ‖g u‖ₑ ^ q) := by
      intro u
      have hpt : ∀ z,
          ENNReal.ofReal (polyWeight r Ehi (z - y)) *
              (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u)) * ‖g u‖ₑ ^ q) ≤
            ENNReal.ofReal (polyWeight r Erem (z - y)) *
              (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (y - u)) * ‖g u‖ₑ ^ q) := by
        intro z
        rw [← mul_assoc, ← mul_assoc]
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_mul (polyWeight_nonneg hr_pos Ehi _),
          ← ENNReal.ofReal_mul (polyWeight_nonneg hr_pos Erem _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpeet := dualTubeDecayKernel_peetre hd0 c hr M₁ M₂ y z u
        have hpw : polyWeight r Ehi (z - y) * (1 + ‖z - y‖ / r) ^ ((M₁ + M₂ : ℕ) : ℝ) =
            polyWeight r Erem (z - y) := by
          simp only [polyWeight_apply]
          rw [mul_assoc, ← Real.rpow_add (by positivity)]
          congr 2; dsimp only [Erem]; ring
        calc polyWeight r Ehi (z - y) * dualTubeDecayKernel c r M₁ M₂ (z - u)
            ≤ polyWeight r Ehi (z - y) *
                ((1 + ‖z - y‖ / r) ^ ((M₁ + M₂ : ℕ) : ℝ) *
                  dualTubeDecayKernel c r M₁ M₂ (y - u)) :=
              mul_le_mul_of_nonneg_left hpeet (polyWeight_nonneg hr_pos Ehi _)
          _ = polyWeight r Erem (z - y) * dualTubeDecayKernel c r M₁ M₂ (y - u) := by
              rw [← mul_assoc, hpw]
      calc ∫⁻ z, ENNReal.ofReal (polyWeight r Ehi (z - y)) *
              (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u)) * ‖g u‖ₑ ^ q)
          ≤ ∫⁻ z, ENNReal.ofReal (polyWeight r Erem (z - y)) *
              (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (y - u)) * ‖g u‖ₑ ^ q) :=
            lintegral_mono hpt
        _ = (∫⁻ z, ENNReal.ofReal (polyWeight r Erem (z - y))) *
              (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (y - u)) * ‖g u‖ₑ ^ q) := by
            have hm : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
                ENNReal.ofReal (polyWeight r Erem (z - y)) :=
              ((continuous_polyWeight hr_pos Erem).comp
                (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
            exact lintegral_mul_const _ hm
        _ = ENNReal.ofReal Mrem *
              (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (y - u)) * ‖g u‖ₑ ^ q) := by
            rw [lintegral_polyWeight_sub_right hr_pos Erem y, ENNReal.ofReal_toReal hMrem_ne]
    calc ∫⁻ z, ENNReal.ofReal (polyWeight r Ehi (z - y)) * ‖g z‖ₑ ^ q
        ≤ ∫⁻ z, ENNReal.ofReal (polyWeight r Ehi (z - y)) *
            (ENNReal.ofReal ((L1 + 1) ^ (q - 1) * CK) *
              ∫⁻ u, ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u)) * ‖g u‖ₑ ^ q) :=
          lintegral_mono fun z ↦ by gcongr; exact hg_pow z
      _ = ENNReal.ofReal ((L1 + 1) ^ (q - 1) * CK) *
            ∫⁻ z, ∫⁻ u, ENNReal.ofReal (polyWeight r Ehi (z - y)) *
              (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u)) * ‖g u‖ₑ ^ q) := by
          have hrew : ∀ z, ENNReal.ofReal (polyWeight r Ehi (z - y)) *
              (ENNReal.ofReal ((L1 + 1) ^ (q - 1) * CK) *
                ∫⁻ u, ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u)) * ‖g u‖ₑ ^ q) =
              ENNReal.ofReal ((L1 + 1) ^ (q - 1) * CK) *
                ∫⁻ u, ENNReal.ofReal (polyWeight r Ehi (z - y)) *
                  (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u)) * ‖g u‖ₑ ^ q) := by
            intro z
            rw [mul_left_comm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp_rw [hrew]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((L1 + 1) ^ (q - 1) * CK) *
            ∫⁻ u, ∫⁻ z, ENNReal.ofReal (polyWeight r Ehi (z - y)) *
              (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (z - u)) * ‖g u‖ₑ ^ q) := by
          rw [lintegral_lintegral_swap hmeas_prod]
      _ ≤ ENNReal.ofReal ((L1 + 1) ^ (q - 1) * CK) *
            ∫⁻ u, ENNReal.ofReal Mrem *
              (ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (y - u)) * ‖g u‖ₑ ^ q) := by
          gcongr with u; exact hinner u
      _ = ENNReal.ofReal ((L1 + 1) ^ (q - 1) * CK * Mrem) *
            ∫⁻ u, ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (y - u)) * ‖g u‖ₑ ^ q := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
  -- Step 3: Tube lattice in direction `paraboloidNormal c` covering `closedBall x₀ (r * r)`.
  let h : ℝ := r / Real.sqrt (d : ℝ)
  have hh_pos : 0 < h := by positivity
  let a : (Fin (d - 1) → ℤ) → EuclideanSpace ℝ (Fin d) := fun m ↦
    euclidSnoc (h • intToEuclid m) 0
  let w0 : EuclideanSpace ℝ (Fin (d - 1)) := paraboloidShear c x₀
  let lo : Fin (d - 1) → ℤ := fun i ↦ ⌊(w0 i - 3 * (r * r)) / h⌋
  let hi : Fin (d - 1) → ℤ := fun i ↦ ⌊(w0 i + 3 * (r * r)) / h⌋
  let Q : Finset (Fin (d - 1) → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (lo i) (hi i)
  let w : (Fin (d - 1) → ℤ) → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal C1 *
      ∫⁻ u, ENNReal.ofReal (r ^ (-((d : ℝ) + 1)) *
        (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) *
        (1 + ‖u - x₀‖ / (r * r)) ^ (-E')) * ‖g u‖ₑ ^ q
  refine ⟨Q, a, w, ?_, ?_⟩
  · -- Pointwise majorization on `closedBall x₀ (r * r)`
    intro y hy
    let m : Fin (d - 1) → ℤ := fun i ↦ ⌊paraboloidShear c y i / h⌋
    have hm_mem : m ∈ Q := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have hsh : ‖paraboloidShear c y - w0‖ ≤ 3 * (r * r) := by
        dsimp only [w0]
        rw [← paraboloidShear_sub hd0 c]
        calc ‖paraboloidShear c (y - x₀)‖
            ≤ (1 + 2 * ‖c‖) * ‖y - x₀‖ := norm_paraboloidShear_le hd0 c (y - x₀)
          _ ≤ (1 + 2 * 1) * (r * r) := by gcongr
          _ = 3 * (r * r) := by ring
      have hcoord : |paraboloidShear c y i - w0 i| ≤ 3 * (r * r) := by
        calc |paraboloidShear c y i - w0 i|
            = ‖(paraboloidShear c y - w0) i‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
          _ ≤ ‖paraboloidShear c y - w0‖ := PiLp.norm_apply_le _ i
          _ ≤ 3 * (r * r) := hsh
      have hle_l : w0 i - 3 * (r * r) ≤ paraboloidShear c y i := by
        linarith [(abs_le.mp hcoord).1]
      have hle_u : paraboloidShear c y i ≤ w0 i + 3 * (r * r) := by
        linarith [(abs_le.mp hcoord).2]
      exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hle_l hh_pos.le),
        Int.floor_mono (div_le_div_of_nonneg_right hle_u hh_pos.le)⟩
    have hsh_dist : ‖paraboloidShear c y - h • intToEuclid m‖ ≤ r := by
      have hsq : ‖paraboloidShear c y - h • intToEuclid m‖ ^ 2 ≤ r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin (d - 1), ‖(paraboloidShear c y - h • intToEuclid m) i‖ ^ 2
            ≤ ∑ _i : Fin (d - 1), h ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hfl := Int.floor_le (paraboloidShear c y i / h)
              have hlt := Int.lt_floor_add_one (paraboloidShear c y i / h)
              have hlo : h * (m i : ℝ) ≤ paraboloidShear c y i := by
                have := (le_div_iff₀ hh_pos).mp hfl; linarith
              have hhi : paraboloidShear c y i ≤ h * (m i : ℝ) + h := by
                have := (div_lt_iff₀ hh_pos).mp hlt; linarith
              have habs : |paraboloidShear c y i - h * (m i : ℝ)| ≤ h :=
                abs_le.mpr ⟨by linarith, by linarith⟩
              rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intToEuclid_apply,
                Real.norm_eq_abs, sq_abs]
              nlinarith [abs_nonneg (paraboloidShear c y i - h * (m i : ℝ))]
          _ = ((d - 1 : ℕ) : ℝ) * h ^ 2 := by simp
          _ ≤ (d : ℝ) * h ^ 2 := by
              gcongr; exact Nat.cast_le.mpr (Nat.sub_le d 1)
          _ = r ^ 2 := by
              dsimp only [h]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
              field_simp [(Nat.cast_pos.mpr hd0).ne']
      nlinarith [norm_nonneg (paraboloidShear c y - h • intToEuclid m)]
    have htube : y ∈ euclidTube (a m) (paraboloidNormal c) r :=
      mem_euclidTube_of_norm_shear_le hd0 c (h • intToEuclid m) hsh_dist
    have htr_ya : ‖paraboloidTransverse c (y - a m)‖ ≤ r := by
      have h1 : paraboloidShear c (y - a m) = paraboloidShear c y - h • intToEuclid m := by
        rw [paraboloidShear_sub hd0 c, paraboloidShear_euclidSnoc_zero hd0 c]
      exact (norm_paraboloidTransverse_le_shear hd0 c _).trans (h1 ▸ hsh_dist)
    have hker_le : ∀ u,
        dualTubeDecayKernel c r M₁ M₂ (y - u) ≤
          2 ^ ((M₁ + M₂ : ℕ) : ℝ) *
            (r ^ (-((d : ℝ) + 1)) *
              (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) *
              (1 + ‖u - x₀‖ / (r * r)) ^ (-E')) := by
      intro u
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have h1 : 1 + ‖paraboloidTransverse c (a m - u)‖ / r ≤
          2 * (1 + ‖paraboloidTransverse c (y - u)‖ / r) := by
        have htri : ‖paraboloidTransverse c (a m - u)‖ ≤
            ‖paraboloidTransverse c (y - u)‖ + ‖paraboloidTransverse c (y - a m)‖ := by
          have heq : a m - u = (y - u) - (y - a m) := by abel
          rw [heq, paraboloidTransverse_sub]
          exact norm_sub_le _ _
        have hdiv : ‖paraboloidTransverse c (y - a m)‖ / r ≤ 1 :=
          (div_le_one hr_pos).mpr htr_ya
        have hdiv2 : ‖paraboloidTransverse c (a m - u)‖ / r ≤
            ‖paraboloidTransverse c (y - u)‖ / r + 1 := by
          calc ‖paraboloidTransverse c (a m - u)‖ / r
              ≤ (‖paraboloidTransverse c (y - u)‖ +
                  ‖paraboloidTransverse c (y - a m)‖) / r :=
                div_le_div_of_nonneg_right htri hr_pos.le
            _ = ‖paraboloidTransverse c (y - u)‖ / r +
                  ‖paraboloidTransverse c (y - a m)‖ / r := add_div _ _ _
            _ ≤ ‖paraboloidTransverse c (y - u)‖ / r + 1 := by linarith
        linarith [div_nonneg (norm_nonneg (paraboloidTransverse c (y - u))) hr_pos.le]
      have h2 : 1 + ‖u - x₀‖ / r ^ 2 ≤ 2 * (1 + ‖y - u‖ / r ^ 2) := by
        have htri : ‖u - x₀‖ ≤ ‖y - u‖ + ‖y - x₀‖ := by
          have heq : u - x₀ = (y - x₀) - (y - u) := by abel
          rw [heq]; linarith [norm_sub_le (y - x₀) (y - u)]
        have hr2_pos : 0 < r ^ 2 := by positivity
        have hdiv : ‖y - x₀‖ / r ^ 2 ≤ 1 := by
          rw [sq]; exact (div_le_one (by positivity)).mpr hy
        have hdiv2 : ‖u - x₀‖ / r ^ 2 ≤ ‖y - u‖ / r ^ 2 + 1 := by
          calc ‖u - x₀‖ / r ^ 2
              ≤ (‖y - u‖ + ‖y - x₀‖) / r ^ 2 := div_le_div_of_nonneg_right htri hr2_pos.le
            _ = ‖y - u‖ / r ^ 2 + ‖y - x₀‖ / r ^ 2 := add_div _ _ _
            _ ≤ ‖y - u‖ / r ^ 2 + 1 := by linarith
        linarith [div_nonneg (norm_nonneg (y - u)) hr2_pos.le]
      have hp1 : (1 + ‖paraboloidTransverse c (y - u)‖ / r) ^ (-(M₁ : ℝ)) ≤
          2 ^ (M₁ : ℝ) * (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) := by
        have ha : (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (M₁ : ℝ) ≤
            2 ^ (M₁ : ℝ) * (1 + ‖paraboloidTransverse c (y - u)‖ / r) ^ (M₁ : ℝ) := by
          calc (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (M₁ : ℝ)
              ≤ (2 * (1 + ‖paraboloidTransverse c (y - u)‖ / r)) ^ (M₁ : ℝ) :=
                Real.rpow_le_rpow (by positivity) h1 (by positivity)
            _ = 2 ^ (M₁ : ℝ) * (1 + ‖paraboloidTransverse c (y - u)‖ / r) ^ (M₁ : ℝ) :=
                Real.mul_rpow (by norm_num) (by positivity)
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
          inv_eq_one_div, ← div_eq_mul_inv,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact ha
      have hp2 : (1 + ‖y - u‖ / r ^ 2) ^ (-(M₂ : ℝ)) ≤
          2 ^ (M₂ : ℝ) * (1 + ‖u - x₀‖ / (r * r)) ^ (-E') := by
        have ha : (1 + ‖u - x₀‖ / r ^ 2) ^ (M₂ : ℝ) ≤
            2 ^ (M₂ : ℝ) * (1 + ‖y - u‖ / r ^ 2) ^ (M₂ : ℝ) := by
          calc (1 + ‖u - x₀‖ / r ^ 2) ^ (M₂ : ℝ)
              ≤ (2 * (1 + ‖y - u‖ / r ^ 2)) ^ (M₂ : ℝ) :=
                Real.rpow_le_rpow (by positivity) h2 (by positivity)
            _ = 2 ^ (M₂ : ℝ) * (1 + ‖y - u‖ / r ^ 2) ^ (M₂ : ℝ) :=
                Real.mul_rpow (by norm_num) (by positivity)
        have hstep : (1 + ‖y - u‖ / r ^ 2) ^ (-(M₂ : ℝ)) ≤
            2 ^ (M₂ : ℝ) * (1 + ‖u - x₀‖ / r ^ 2) ^ (-(M₂ : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            inv_eq_one_div, ← div_eq_mul_inv,
            div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact ha
        calc (1 + ‖y - u‖ / r ^ 2) ^ (-(M₂ : ℝ))
            ≤ 2 ^ (M₂ : ℝ) * (1 + ‖u - x₀‖ / r ^ 2) ^ (-(M₂ : ℝ)) := hstep
          _ ≤ 2 ^ (M₂ : ℝ) * (1 + ‖u - x₀‖ / (r * r)) ^ (-E') := by
              rw [sq]
              have hnn : (0 : ℝ) ≤ ‖u - x₀‖ / (r * r) := by positivity
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
      unfold dualTubeDecayKernel
      have h2sum : (2 : ℝ) ^ ((M₁ + M₂ : ℕ) : ℝ) = 2 ^ (M₁ : ℝ) * 2 ^ (M₂ : ℝ) := by
        rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
      rw [h2sum]
      calc r ^ (-((d : ℝ) + 1)) *
              (1 + ‖paraboloidTransverse c (y - u)‖ / r) ^ (-(M₁ : ℝ)) *
              (1 + ‖y - u‖ / r ^ 2) ^ (-(M₂ : ℝ))
          ≤ r ^ (-((d : ℝ) + 1)) *
              (2 ^ (M₁ : ℝ) * (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ))) *
              (2 ^ (M₂ : ℝ) * (1 + ‖u - x₀‖ / (r * r)) ^ (-E')) := by gcongr
        _ = 2 ^ (M₁ : ℝ) * 2 ^ (M₂ : ℝ) *
              (r ^ (-((d : ℝ) + 1)) *
                (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) *
                (1 + ‖u - x₀‖ / (r * r)) ^ (-E')) := by ring
    have hle_wm : weightedAvgLp q r Ehi g y ^ q ≤ w m := by
      calc weightedAvgLp q r Ehi g y ^ q
          ≤ ENNReal.ofReal ((L1 + 1) ^ (q - 1) * CK * Mrem) *
              ∫⁻ u, ENNReal.ofReal (dualTubeDecayKernel c r M₁ M₂ (y - u)) * ‖g u‖ₑ ^ q :=
            havg_bd y
        _ ≤ ENNReal.ofReal ((L1 + 1) ^ (q - 1) * CK * Mrem) *
              ∫⁻ u, ENNReal.ofReal (2 ^ ((M₁ + M₂ : ℕ) : ℝ)) *
                (ENNReal.ofReal (r ^ (-((d : ℝ) + 1)) *
                  (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) *
                  (1 + ‖u - x₀‖ / (r * r)) ^ (-E')) * ‖g u‖ₑ ^ q) := by
            refine mul_le_mul_right (lintegral_mono fun u ↦ ?_) _
            rw [← mul_assoc]
            refine mul_le_mul_left ?_ _
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hker_le u)
        _ = w m := by
            dsimp only [w, C1]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
    calc weightedAvgLp q r Ehi g y ^ q
        ≤ w m := hle_wm
      _ = w m * (euclidTube (a m) (paraboloidNormal c) r).indicator 1 y := by
          rw [Set.indicator_of_mem htube, Pi.one_apply, mul_one]
      _ ≤ ∑ m' ∈ Q, w m' * (euclidTube (a m') (paraboloidNormal c) r).indicator 1 y :=
          Finset.single_le_sum
            (f := fun m' ↦ w m' * (euclidTube (a m') (paraboloidNormal c) r).indicator 1 y)
            (fun _ _ ↦ bot_le) hm_mem
  · -- Total tube weight bound via `sum_lattice_poly_le`
    have hmeas_w : ∀ m : Fin (d - 1) → ℤ,
        Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (r ^ (-((d : ℝ) + 1)) *
            (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) *
            (1 + ‖u - x₀‖ / (r * r)) ^ (-E')) * ‖g u‖ₑ ^ q := by
      intro m
      have hc1 : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
          r ^ (-((d : ℝ) + 1)) *
            (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) *
            (1 + ‖u - x₀‖ / (r * r)) ^ (-E') := by
        refine (continuous_const.mul ?_).mul ?_
        · exact Continuous.rpow_const
            (continuous_const.add (((continuous_paraboloidTransverse (d := d) c).comp
              (continuous_const.sub continuous_id)).norm.div_const r))
            fun _ ↦ Or.inl (by positivity)
        · exact Continuous.rpow_const
            (continuous_const.add ((continuous_id.sub continuous_const).norm.div_const (r * r)))
            fun _ ↦ Or.inl (by positivity)
      exact hc1.measurable.ennreal_ofReal.mul (g.continuous.eNorm.measurable.pow_const q)
    have hsum_pt : ∀ u : EuclideanSpace ℝ (Fin d),
        ∑ m ∈ Q, ENNReal.ofReal (r ^ (-((d : ℝ) + 1)) *
            (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) *
            (1 + ‖u - x₀‖ / (r * r)) ^ (-E')) ≤
          ENNReal.ofReal ((5 * (d : ℝ)) ^ ((d : ℝ) / 2) * Clat * r ^ ((d : ℝ) - 1)) *
            ENNReal.ofReal (polyWeight (r * r) E' (u - x₀)) := by
      intro u
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      let v_u : EuclideanSpace ℝ (Fin (d - 1)) := h⁻¹ • paraboloidShear c u
      have hterm_m : ∀ m ∈ Q,
          (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) ≤
            (5 * (d : ℝ)) ^ ((d : ℝ) / 2) *
              (1 + ‖intToEuclid m - v_u‖) ^ (-(((d - 1 : ℕ) : ℝ) + 1)) := by
        intro m _
        have hcomp : 1 + ‖intToEuclid m - v_u‖ ≤
            Real.sqrt (5 * (d : ℝ)) * (1 + ‖paraboloidTransverse c (a m - u)‖ / r) := by
          have hsh : paraboloidShear c (a m - u) = h • (intToEuclid m - v_u) := by
            rw [paraboloidShear_sub hd0 c, paraboloidShear_euclidSnoc_zero hd0 c,
              smul_sub, smul_inv_smul₀ hh_pos.ne']
          have hsh_norm : ‖intToEuclid m - v_u‖ =
              Real.sqrt (d : ℝ) * (‖paraboloidShear c (a m - u)‖ / r) := by
            rw [hsh, norm_smul, Real.norm_of_nonneg hh_pos.le]
            dsimp only [h]
            field_simp [hr_pos.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd0)).ne']
          have htr := norm_shear_le_sqrt_mul_paraboloidTransverse hd0 c (a m - u)
          have h5 : Real.sqrt (1 + 4 * ‖c‖ ^ 2) ≤ Real.sqrt 5 := by
            refine Real.sqrt_le_sqrt ?_
            have hc2 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
            linarith
          have hsqrt5d : Real.sqrt (d : ℝ) * Real.sqrt 5 = Real.sqrt (5 * (d : ℝ)) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg d), mul_comm]
          have hge1 : 1 ≤ Real.sqrt (5 * (d : ℝ)) := by
            rw [← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_
            have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
            linarith
          have hnorm_le : ‖intToEuclid m - v_u‖ ≤
              Real.sqrt (5 * (d : ℝ)) * (‖paraboloidTransverse c (a m - u)‖ / r) := by
            rw [hsh_norm, ← hsqrt5d, mul_assoc]
            gcongr
            calc ‖paraboloidShear c (a m - u)‖ / r
                ≤ Real.sqrt (1 + 4 * ‖c‖ ^ 2) *
                    ‖paraboloidTransverse c (a m - u)‖ / r :=
                  div_le_div_of_nonneg_right htr hr_pos.le
              _ ≤ Real.sqrt 5 * ‖paraboloidTransverse c (a m - u)‖ / r := by gcongr
              _ = Real.sqrt 5 * (‖paraboloidTransverse c (a m - u)‖ / r) := by ring
          linarith
        have hd_eq : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
        rw [hd_eq]
        have ha : (1 + ‖intToEuclid m - v_u‖) ^ (d : ℝ) ≤
            (5 * (d : ℝ)) ^ ((d : ℝ) / 2) *
              (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (d : ℝ) := by
          calc (1 + ‖intToEuclid m - v_u‖) ^ (d : ℝ)
              ≤ (Real.sqrt (5 * (d : ℝ)) *
                  (1 + ‖paraboloidTransverse c (a m - u)‖ / r)) ^ (d : ℝ) :=
                Real.rpow_le_rpow (by positivity) hcomp (Nat.cast_nonneg d)
            _ = (Real.sqrt (5 * (d : ℝ))) ^ (d : ℝ) *
                  (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (d : ℝ) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ = (5 * (d : ℝ)) ^ ((d : ℝ) / 2) *
                  (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (d : ℝ) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
                  show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring]
        dsimp only [M₁]
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
          inv_eq_one_div, ← div_eq_mul_inv,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact ha
      have hr_pow : r ^ (-((d : ℝ) + 1)) = r ^ ((d : ℝ) - 1) * (r * r) ^ (-(d : ℝ)) := by
        rw [← sq, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le,
          ← Real.rpow_add hr_pos]
        congr 1; push_cast; ring
      calc ∑ m ∈ Q, r ^ (-((d : ℝ) + 1)) *
              (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) *
              (1 + ‖u - x₀‖ / (r * r)) ^ (-E')
          = r ^ (-((d : ℝ) + 1)) * (1 + ‖u - x₀‖ / (r * r)) ^ (-E') *
              ∑ m ∈ Q, (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ r ^ (-((d : ℝ) + 1)) * (1 + ‖u - x₀‖ / (r * r)) ^ (-E') *
              ∑ m ∈ Q, (5 * (d : ℝ)) ^ ((d : ℝ) / 2) *
                (1 + ‖intToEuclid m - v_u‖) ^ (-(((d - 1 : ℕ) : ℝ) + 1)) := by
            gcongr with m hm; exact hterm_m m hm
        _ = r ^ (-((d : ℝ) + 1)) * (1 + ‖u - x₀‖ / (r * r)) ^ (-E') *
              ((5 * (d : ℝ)) ^ ((d : ℝ) / 2) *
                ∑ m ∈ Q, (1 + ‖intToEuclid m - v_u‖) ^ (-(((d - 1 : ℕ) : ℝ) + 1))) := by
            congr 1; rw [Finset.mul_sum]
        _ ≤ r ^ (-((d : ℝ) + 1)) * (1 + ‖u - x₀‖ / (r * r)) ^ (-E') *
              ((5 * (d : ℝ)) ^ ((d : ℝ) / 2) * Clat) := by
            gcongr; exact hClat Q v_u
        _ = (5 * (d : ℝ)) ^ ((d : ℝ) / 2) * Clat * r ^ ((d : ℝ) - 1) *
              polyWeight (r * r) E' (u - x₀) := by
            simp only [polyWeight_apply]
            rw [hr_pow]
            ring
    calc ∑ m ∈ Q, w m
        = ENNReal.ofReal C1 *
            ∑ m ∈ Q, ∫⁻ u, ENNReal.ofReal (r ^ (-((d : ℝ) + 1)) *
              (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) *
              (1 + ‖u - x₀‖ / (r * r)) ^ (-E')) * ‖g u‖ₑ ^ q := by
          dsimp only [w]; rw [Finset.mul_sum]
      _ = ENNReal.ofReal C1 *
            ∫⁻ u, ∑ m ∈ Q, ENNReal.ofReal (r ^ (-((d : ℝ) + 1)) *
              (1 + ‖paraboloidTransverse c (a m - u)‖ / r) ^ (-(M₁ : ℝ)) *
              (1 + ‖u - x₀‖ / (r * r)) ^ (-E')) * ‖g u‖ₑ ^ q := by
          rw [lintegral_finsetSum Q (fun m _ ↦ hmeas_w m)]
      _ ≤ ENNReal.ofReal C1 *
            ∫⁻ u, (ENNReal.ofReal ((5 * (d : ℝ)) ^ ((d : ℝ) / 2) * Clat * r ^ ((d : ℝ) - 1)) *
              ENNReal.ofReal (polyWeight (r * r) E' (u - x₀))) * ‖g u‖ₑ ^ q := by
          gcongr with u
          rw [← Finset.sum_mul]
          gcongr
          exact hsum_pt u
      _ = ENNReal.ofReal (C * r ^ ((d : ℝ) - 1)) *
            ∫⁻ u, ENNReal.ofReal (polyWeight (r * r) E' (u - x₀)) * ‖g u‖ₑ ^ q := by
          simp_rw [mul_assoc]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul hC1_pos.le]
          congr 2; dsimp only [C]; ring
      _ = ENNReal.ofReal (C * r ^ ((d : ℝ) - 1)) * weightedAvgLp q (r * r) E' g x₀ ^ q := by
          rw [weightedAvgLp_apply, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
            ENNReal.rpow_one]

end TubeMajorization

end PaperLib.Analysis.NonlinearKineticDecoupling
