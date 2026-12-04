module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Off-Cut Quadratic Square Root on the Slit Plane

Defines the closed real branch cut `Complex.InUnitCut` ($[-1, 1] \subset \mathbb{C}$) and the
principal off-cut quadratic square root `Complex.cquadSqrt z = (z - 1)^{1/2} (z + 1)^{1/2}`
satisfying `Complex.cquadSqrt z ^ 2 = z ^ 2 - 1`. Establishes holomorphicity on
$\mathbb{C} \setminus [-1, 1]$, ray evaluations along the real axis $[1, \infty)$ and the
positive imaginary axis $i(0, \infty)$, derivatives, and quadratic norm bounds.

## Main declarations

* `Complex.InUnitCut`, `Complex.inUnitCut_def`, `Complex.inUnitCut_iff`,
  `Complex.isClosed_setOf_inUnitCut`, `Complex.isOpen_compl_inUnitCut`,
  `Complex.not_inUnitCut_ofReal_of_one_lt`, `Complex.not_inUnitCut_I_mul_of_pos`,
  `Complex.not_inUnitCut_of_one_lt_norm`, `Complex.sub_ne_zero_of_not_inUnitCut`,
  `Complex.one_sub_sq_ne_zero_of_not_inUnitCut`,
  `Complex.sq_sub_one_ne_zero_of_not_inUnitCut`.
* `Complex.cquadSqrt`, `Complex.cquadSqrt_def`, `Complex.cquadSqrt_sq`,
  `Complex.cquadSqrt_pow_two_mul`, `Complex.cquadSqrt_ne_zero`,
  `Complex.cquadSqrt_ofReal_of_one_le`, `Complex.cquadSqrt_I_mul_of_pos`,
  `Complex.differentiableAt_cquadSqrt`, `Complex.hasDerivAt_cquadSqrt`,
  `Complex.hasDerivAt_cquadSqrt_pow`, `Complex.sq_norm_cquadSqrt`,
  `Complex.norm_cquadSqrt_le_of_one_le`.

## References

* E. W. Hobson, *The Theory of Spherical and Ellipsoidal Harmonics*, Cambridge University Press
  (1931).
* F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark (eds.), *NIST Handbook of
  Mathematical Functions*, Cambridge University Press (2010), Chapter 14.
-/

public section

noncomputable section

open Set Filter
open scoped Real Topology

namespace Complex

/-- Predicate identifying the closed real branch cut $[-1, 1] \subset \mathbb{C}$, defined by
$\mathrm{Im}(z) = 0$ and $|\mathrm{Re}(z)| \le 1$. -/
def InUnitCut (z : ℂ) : Prop :=
  z.im = 0 ∧ |z.re| ≤ 1

/-- Definitional unfolding of `Complex.InUnitCut`. -/
theorem inUnitCut_def (z : ℂ) : InUnitCut z ↔ z.im = 0 ∧ |z.re| ≤ 1 := by rfl

@[simp, grind =]
theorem inUnitCut_iff (z : ℂ) : InUnitCut z ↔ z.im = 0 ∧ |z.re| ≤ 1 := by rfl

/-- Real arguments strictly greater than $1$ lie outside the unit branch cut $[-1, 1]$. -/
theorem not_inUnitCut_ofReal_of_one_lt {u : ℝ} (hu : 1 < u) : ¬ InUnitCut (u : ℂ) := by
  rw [inUnitCut_iff, ofReal_re, ofReal_im]
  rintro ⟨_, hle⟩
  linarith [le_abs_self u]

/-- Purely imaginary arguments $i u$ with $u > 0$ lie outside the unit branch cut $[-1, 1]$. -/
theorem not_inUnitCut_I_mul_of_pos {u : ℝ} (hu : 0 < u) : ¬ InUnitCut (I * (u : ℂ)) := by
  rw [inUnitCut_iff]
  rintro ⟨him, _⟩
  simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add] at him
  linarith

/-- The unit branch cut $\{z \in \mathbb{C} \mid \mathrm{InUnitCut}(z)\}$ is closed in
$\mathbb{C}$. -/
theorem isClosed_setOf_inUnitCut : IsClosed {z : ℂ | InUnitCut z} :=
  (isClosed_eq continuous_im continuous_const).inter
    (isClosed_le continuous_re.abs continuous_const)

/-- The slit plane $\mathbb{C} \setminus [-1, 1]$ is open in $\mathbb{C}$. -/
theorem isOpen_compl_inUnitCut : IsOpen {z : ℂ | ¬ InUnitCut z} :=
  isClosed_setOf_inUnitCut.isOpen_compl

/-- Every $z \in \mathbb{C}$ with $\|z\| > 1$ lies outside the unit branch cut $[-1, 1]$. -/
theorem not_inUnitCut_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) : ¬ InUnitCut z := by
  rintro ⟨him, hre⟩
  have hnorm : ‖z‖ = |z.re| := by
    have hz_eq : z = (z.re : ℂ) := ext (by simp) (by simp [him])
    conv_lhs => rw [hz_eq]
    rw [norm_real, Real.norm_eq_abs]
  linarith

/-- Every point $z \notin [-1, 1]$ has $z - t \ne 0$ for all $t \in [-1, 1]$. -/
theorem sub_ne_zero_of_not_inUnitCut {z : ℂ} (hz : ¬ InUnitCut z) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : z - (t : ℂ) ≠ 0 := by
  intro hsub
  have hzt : z = (t : ℂ) := sub_eq_zero.mp hsub
  apply hz
  rw [hzt, inUnitCut_iff, ofReal_im, ofReal_re]
  exact ⟨rfl, abs_le.mpr ⟨ht.1, ht.2⟩⟩

/-- For every $z \notin [-1, 1]$, one has $1 - z^2 \ne 0$. -/
theorem one_sub_sq_ne_zero_of_not_inUnitCut {z : ℂ} (hz : ¬ InUnitCut z) : 1 - z ^ 2 ≠ 0 := by
  have h1 : z - ((1 : ℝ) : ℂ) ≠ 0 :=
    sub_ne_zero_of_not_inUnitCut hz ⟨by norm_num, le_rfl⟩
  have h2 : z - ((-1 : ℝ) : ℂ) ≠ 0 :=
    sub_ne_zero_of_not_inUnitCut hz ⟨le_rfl, by norm_num⟩
  rw [ofReal_one] at h1
  rw [ofReal_neg, ofReal_one, sub_neg_eq_add] at h2
  rw [show (1 : ℂ) - z ^ 2 = -(z - 1) * (z + 1) by ring]
  exact mul_ne_zero (neg_ne_zero.mpr h1) h2

/-- For every $z \notin [-1, 1]$, one has $z^2 - 1 \ne 0$. -/
theorem sq_sub_one_ne_zero_of_not_inUnitCut {z : ℂ} (hz : ¬ InUnitCut z) :
    z ^ 2 - 1 ≠ 0 := by
  rw [show z ^ 2 - 1 = -(1 - z ^ 2) by ring]
  exact neg_ne_zero.mpr (one_sub_sq_ne_zero_of_not_inUnitCut hz)

/-- Off-the-cut quadratic square root
$\sqrt{z^2 - 1} := (z - 1)^{1/2} (z + 1)^{1/2}$, holomorphic on $\mathbb{C} \setminus [-1, 1]$. -/
def cquadSqrt (z : ℂ) : ℂ :=
  (z - 1) ^ (1 / 2 : ℂ) * (z + 1) ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `Complex.cquadSqrt`. -/
theorem cquadSqrt_def (z : ℂ) :
    cquadSqrt z = (z - 1) ^ (1 / 2 : ℂ) * (z + 1) ^ (1 / 2 : ℂ) := by rfl

private lemma cpow_one_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  by_cases hw : w = 0
  · subst hw; rw [zero_cpow (by norm_num), zero_pow (by norm_num)]
  · rw [sq, ← cpow_add _ _ hw, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, cpow_one]

@[simp, grind =]
theorem cquadSqrt_sq (z : ℂ) : cquadSqrt z ^ 2 = z ^ 2 - 1 := by
  rw [cquadSqrt_def, mul_pow, cpow_one_half_sq, cpow_one_half_sq]
  ring

/-- Even-power reduction $\mathrm{cquadSqrt}(z)^{2k} = (-1)^k (1 - z^2)^k$. -/
theorem cquadSqrt_pow_two_mul (k : ℕ) (z : ℂ) :
    cquadSqrt z ^ (2 * k) = (-1 : ℂ) ^ k * (1 - z ^ 2) ^ k := by
  rw [pow_mul, cquadSqrt_sq, ← mul_pow]
  congr 1; ring

/-- `Complex.cquadSqrt z` is nonzero for every $z \notin [-1, 1]$. -/
theorem cquadSqrt_ne_zero {z : ℂ} (hz : ¬ InUnitCut z) : cquadSqrt z ≠ 0 := by
  intro h0
  apply sq_sub_one_ne_zero_of_not_inUnitCut hz
  rw [← cquadSqrt_sq, h0, zero_pow (by norm_num)]

/-- Squared-norm identity `‖cquadSqrt z‖ ^ 2 = ‖z ^ 2 - 1‖`. -/
theorem sq_norm_cquadSqrt (z : ℂ) : ‖cquadSqrt z‖ ^ 2 = ‖z ^ 2 - 1‖ := by
  rw [← norm_pow, cquadSqrt_sq]

/-- Linear norm bound `‖cquadSqrt z‖ ≤ √2 * ‖z‖` whenever `1 ≤ ‖z‖`. -/
theorem norm_cquadSqrt_le_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖cquadSqrt z‖ ≤ Real.sqrt 2 * ‖z‖ := by
  have hsq : ‖cquadSqrt z‖ ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
    rw [sq_norm_cquadSqrt, mul_pow, Real.sq_sqrt (by norm_num)]
    calc ‖z ^ 2 - 1‖ ≤ ‖z ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ 2 + 1 := by rw [norm_pow, norm_one]
      _ ≤ ‖z‖ ^ 2 + ‖z‖ ^ 2 := by nlinarith
      _ = 2 * ‖z‖ ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- On the prolate ray $[1, \infty)$, `Complex.cquadSqrt u` equals $\sqrt{u^2 - 1}$. -/
theorem cquadSqrt_ofReal_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    cquadSqrt (u : ℂ) = (Real.sqrt (u ^ 2 - 1) : ℂ) := by
  have hu1 : 0 ≤ u - 1 := by linarith
  have hu2 : 0 ≤ u + 1 := by linarith
  rw [cquadSqrt_def, show (u : ℂ) - 1 = ((u - 1 : ℝ) : ℂ) by push_cast; rfl,
    show (u : ℂ) + 1 = ((u + 1 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow hu1, ← ofReal_cpow hu2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← ofReal_mul, ← Real.sqrt_mul hu1, show (u - 1) * (u + 1) = u ^ 2 - 1 by ring]

private lemma arg_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < w.arg :=
  lt_of_le_of_ne (arg_nonneg_iff.mpr hw.le) fun h0 ↦ hw.ne' (arg_eq_zero_iff.mp h0.symm).2

private lemma mul_one_half_im (a b : ℂ) :
    ((a + b) * (1 / 2 : ℂ)).im = (a.im + b.im) / 2 := by
  simp only [one_div, mul_im, add_re, add_im, inv_re, inv_im, re_ofNat, im_ofNat, normSq_ofNat]
  ring

/-- On the positive oblate imaginary ray $i(0, \infty)$, `Complex.cquadSqrt (I * u)` equals
$i \sqrt{u^2 + 1}$. -/
theorem cquadSqrt_I_mul_of_pos {u : ℝ} (hu : 0 < u) :
    cquadSqrt (I * (u : ℂ)) = I * (Real.sqrt (u ^ 2 + 1) : ℂ) := by
  set w₁ : ℂ := I * (u : ℂ) - 1
  set w₂ : ℂ := I * (u : ℂ) + 1
  have hw₁_im : 0 < w₁.im := by simp [w₁, hu]
  have hw₂_im : 0 < w₂.im := by simp [w₂, hu]
  have hw₂_re : 0 < w₂.re := by simp [w₂]
  have hw₁0 : w₁ ≠ 0 := fun h ↦ by simp [h] at hw₁_im
  have hw₂0 : w₂ ≠ 0 := fun h ↦ by simp [h] at hw₂_im
  have hsq : cquadSqrt (I * (u : ℂ)) ^ 2 = (I * (Real.sqrt (u ^ 2 + 1) : ℂ)) ^ 2 := by
    have hrt : ((Real.sqrt (u ^ 2 + 1) : ℂ)) ^ 2 = ((u ^ 2 + 1 : ℝ) : ℂ) := by
      rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
    rw [cquadSqrt_sq, mul_pow, mul_pow, I_sq, hrt]
    push_cast; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hpos
  · exfalso
    have hprod : cquadSqrt (I * (u : ℂ)) =
        exp ((log w₁ + log w₂) * (1 / 2 : ℂ)) := by
      rw [cquadSqrt_def, cpow_def_of_ne_zero hw₁0, cpow_def_of_ne_zero hw₂0, ← exp_add, add_mul]
    have ha₁_pos : 0 < w₁.arg := arg_pos_of_im_pos hw₁_im
    have ha₁_lt : w₁.arg < Real.pi :=
      lt_of_le_of_ne (arg_le_pi w₁) (fun hpi ↦ hw₁_im.ne' (arg_eq_pi_iff.mp hpi).2)
    have ha₂_pos : 0 < w₂.arg := arg_pos_of_im_pos hw₂_im
    have ha₂_lt : w₂.arg < Real.pi / 2 :=
      (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw₂_re))).2
    have him_angle : ((log w₁ + log w₂) * (1 / 2 : ℂ)).im = (w₁.arg + w₂.arg) / 2 := by
      rw [mul_one_half_im, log_im, log_im]
    have hsin : 0 < Real.sin ((w₁.arg + w₂.arg) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have him_pos : 0 < (cquadSqrt (I * (u : ℂ))).im := by
      rw [hprod, exp_im, him_angle]
      exact mul_pos (Real.exp_pos _) hsin
    rw [hneg, neg_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
      at him_pos
    have hsqrt_pos : 0 < Real.sqrt (u ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    linarith

private lemma cquadSqrt_eq_neg_of_re_lt_neg_one {w : ℂ} (hw : w.re < -1) :
    cquadSqrt w = -((1 - w) ^ (1 / 2 : ℂ) * (-1 - w) ^ (1 / 2 : ℂ)) := by
  set g : ℂ := (1 - w) ^ (1 / 2 : ℂ) * (-1 - w) ^ (1 / 2 : ℂ)
  have hsq : cquadSqrt w ^ 2 = (-g) ^ 2 := by
    dsimp only [g]
    rw [cquadSqrt_sq, neg_sq, mul_pow, cpow_one_half_sq, cpow_one_half_sq]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    rw [neg_neg] at h
    have h1w_re : 0 < (1 - w).re := by simp [sub_re]; linarith
    have h2w_re : 0 < (-1 - w).re := by simp [sub_re]; linarith
    have h1w0 : 1 - w ≠ 0 := fun h0 ↦ by simp [h0] at h1w_re
    have h2w0 : -1 - w ≠ 0 := fun h0 ↦ by simp [h0] at h2w_re
    have hg_exp : g = exp ((log (1 - w) + log (-1 - w)) * (1 / 2 : ℂ)) := by
      dsimp only [g]
      rw [cpow_def_of_ne_zero h1w0, cpow_def_of_ne_zero h2w0, ← exp_add, add_mul]
    have hg_im : ((log (1 - w) + log (-1 - w)) * (1 / 2 : ℂ)).im =
        ((1 - w).arg + (-1 - w).arg) / 2 := by
      rw [mul_one_half_im, log_im, log_im]
    have ha1 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1w_re))
    have ha2 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2w_re))
    have hg_re_pos : 0 < g.re := by
      rw [hg_exp, exp_re, hg_im]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    have hw1_re : (w - 1).re < 0 := by simp [sub_re]; linarith
    have hw2_re : (w + 1).re < 0 := by simp [add_re]; linarith
    have hw10 : w - 1 ≠ 0 := fun h0 ↦ by simp [h0] at hw1_re
    have hw20 : w + 1 ≠ 0 := fun h0 ↦ by simp [h0] at hw2_re
    have hf_exp : cquadSqrt w = exp ((log (w - 1) + log (w + 1)) * (1 / 2 : ℂ)) := by
      rw [cquadSqrt_def, cpow_def_of_ne_zero hw10, cpow_def_of_ne_zero hw20, ← exp_add, add_mul]
    have hf_im : ((log (w - 1) + log (w + 1)) * (1 / 2 : ℂ)).im =
        ((w - 1).arg + (w + 1).arg) / 2 := by
      rw [mul_one_half_im, log_im, log_im]
    have hcos_neg : Real.cos (((w - 1).arg + (w + 1).arg) / 2) < 0 := by
      have hb1 : Real.pi / 2 < |(w - 1).arg| := by
        by_contra hle; push Not at hle
        have hcos : 0 ≤ Real.cos (w - 1).arg :=
          Real.cos_nonneg_of_mem_Icc ⟨(abs_le.mp hle).1, (abs_le.mp hle).2⟩
        rw [cos_arg hw10] at hcos
        exact not_lt_of_ge hcos (div_neg_of_neg_of_pos hw1_re (norm_pos_iff.mpr hw10))
      have hb2 : Real.pi / 2 < |(w + 1).arg| := by
        by_contra hle; push Not at hle
        have hcos : 0 ≤ Real.cos (w + 1).arg :=
          Real.cos_nonneg_of_mem_Icc ⟨(abs_le.mp hle).1, (abs_le.mp hle).2⟩
        rw [cos_arg hw20] at hcos
        exact not_lt_of_ge hcos (div_neg_of_neg_of_pos hw2_re (norm_pos_iff.mpr hw20))
      rcases le_or_gt 0 w.im with hwim | hwim
      · have hnn1 : 0 ≤ (w - 1).arg := arg_nonneg_iff.mpr (by simpa using hwim)
        have hnn2 : 0 ≤ (w + 1).arg := arg_nonneg_iff.mpr (by simpa using hwim)
        rw [abs_of_nonneg hnn1] at hb1
        rw [abs_of_nonneg hnn2] at hb2
        have hle1 := arg_le_pi (w - 1)
        have hle2 := arg_le_pi (w + 1)
        have hsin_pos : 0 < Real.sin (((w - 1).arg + (w + 1).arg) / 2 - Real.pi / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
        rwa [Real.sin_sub_pi_div_two, neg_pos] at hsin_pos
      · have hneg1 : (w - 1).arg < 0 := arg_neg_iff.mpr (by simpa using hwim)
        have hneg2 : (w + 1).arg < 0 := arg_neg_iff.mpr (by simpa using hwim)
        rw [abs_of_neg hneg1] at hb1
        rw [abs_of_neg hneg2] at hb2
        have hgt1 := neg_pi_lt_arg (w - 1)
        have hgt2 := neg_pi_lt_arg (w + 1)
        have hcos_neg_eq : Real.cos (((w - 1).arg + (w + 1).arg) / 2) =
            Real.cos (-(((w - 1).arg + (w + 1).arg) / 2)) := (Real.cos_neg _).symm
        rw [hcos_neg_eq]
        have hsin_pos : 0 < Real.sin (-(((w - 1).arg + (w + 1).arg) / 2) - Real.pi / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
        rwa [Real.sin_sub_pi_div_two, neg_pos] at hsin_pos
    have hf_re_neg : (cquadSqrt w).re < 0 := by
      rw [hf_exp, exp_re, hf_im]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) hcos_neg
    rw [h] at hf_re_neg
    linarith

/-- Off the cut $[-1, 1]$, `Complex.cquadSqrt` is complex differentiable. -/
theorem differentiableAt_cquadSqrt {z : ℂ} (hz : ¬ InUnitCut z) :
    DifferentiableAt ℂ cquadSqrt z := by
  by_cases h : 1 < z.re ∨ z.im ≠ 0
  · have hs1 : z - 1 ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      rcases h with hre | him
      · exact Or.inl (by simp [sub_re]; linarith)
      · exact Or.inr (by simpa [sub_im] using him)
    have hs2 : z + 1 ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      rcases h with hre | him
      · exact Or.inl (by simp [add_re]; linarith)
      · exact Or.inr (by simpa [add_im] using him)
    exact (((differentiableAt_id.sub_const 1).cpow_const hs1).mul
      ((differentiableAt_id.add_const 1).cpow_const hs2))
  · push Not at h
    have hz_lt : z.re < -1 := by
      by_contra hge; push Not at hge
      exact hz ⟨h.2, abs_le.mpr ⟨hge, h.1⟩⟩
    have hs1 : 1 - z ∈ slitPlane :=
      mem_slitPlane_iff.mpr (Or.inl (by simp [sub_re]; linarith))
    have hs2 : -1 - z ∈ slitPlane :=
      mem_slitPlane_iff.mpr (Or.inl (by simp [sub_re]; linarith))
    have hd : DifferentiableAt ℂ
        (fun w : ℂ ↦ -((1 - w) ^ (1 / 2 : ℂ) * (-1 - w) ^ (1 / 2 : ℂ))) z :=
      ((((differentiableAt_const 1).sub differentiableAt_id).cpow_const hs1).mul
        (((differentiableAt_const (-1 : ℂ)).sub differentiableAt_id).cpow_const hs2)).neg
    have heq : cquadSqrt =ᶠ[𝓝 z]
        fun w : ℂ ↦ -((1 - w) ^ (1 / 2 : ℂ) * (-1 - w) ^ (1 / 2 : ℂ)) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_re continuous_const).mem_nhds hz_lt)
        fun w hw ↦ cquadSqrt_eq_neg_of_re_lt_neg_one hw
    exact hd.congr_of_eventuallyEq heq

/-- Off the cut $[-1, 1]$, `Complex.cquadSqrt` is complex differentiable with derivative
$z / \mathrm{cquadSqrt}(z)$. -/
theorem hasDerivAt_cquadSqrt {z : ℂ} (hz : ¬ InUnitCut z) :
    HasDerivAt cquadSqrt (z / cquadSqrt z) z := by
  have hd := (differentiableAt_cquadSqrt hz).hasDerivAt
  have hd_sq1 : HasDerivAt (fun w ↦ cquadSqrt w ^ 2)
      ((2 : ℂ) * cquadSqrt z ^ 1 * deriv cquadSqrt z) z := hd.pow 2
  have hd_sq2 : HasDerivAt (fun w ↦ cquadSqrt w ^ 2) (2 * z) z := by
    have hfun : (fun w ↦ cquadSqrt w ^ 2) = fun w : ℂ ↦ w ^ 2 - 1 := funext cquadSqrt_sq
    rw [hfun]
    exact ((hasDerivAt_pow 2 z).sub_const 1).congr_deriv (by simp)
  have heq := hd_sq1.unique hd_sq2
  have hc0 : cquadSqrt z ≠ 0 := cquadSqrt_ne_zero hz
  have hderiv : deriv cquadSqrt z = z / cquadSqrt z := by
    rw [eq_div_iff hc0]
    linear_combination (1 / 2 : ℂ) * heq
  rwa [← hderiv]

/-- Off the cut $[-1, 1]$, $w \mapsto \mathrm{cquadSqrt}(w)^k$ has derivative
$k z\,\mathrm{cquadSqrt}(z)^k / (z^2 - 1)$ for every $k \in \mathbb{N}$. -/
theorem hasDerivAt_cquadSqrt_pow (k : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    HasDerivAt (fun w ↦ cquadSqrt w ^ k) ((k : ℂ) * z * cquadSqrt z ^ k / (z ^ 2 - 1)) z := by
  rcases k with _ | k
  · simp only [pow_zero, Nat.cast_zero, zero_mul, zero_div]
    exact hasDerivAt_const z 1
  · refine ((hasDerivAt_cquadSqrt hz).pow (k + 1)).congr_deriv ?_
    have hc0 : cquadSqrt z ≠ 0 := cquadSqrt_ne_zero hz
    have hsq0 : z ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero_of_not_inUnitCut hz
    rw [Nat.add_sub_cancel, eq_div_iff hsq0, ← cquadSqrt_sq z, sq (cquadSqrt z),
      ← mul_assoc, mul_assoc _ (z / cquadSqrt z), div_mul_cancel₀ _ hc0, pow_succ]
    ring

end Complex

end
