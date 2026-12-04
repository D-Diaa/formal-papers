/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Contour.Hankel
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Sectorial and Shifted-Frequency Resolvent Bounds

Elementary scalar resolvent bounds on punctured complex sectors, additive frequency-shift modulus
and midpoint-sector stability on closed truncated sectors, fractional-power shifted-frequency
resolvent and interpolation estimates, and an operator-norm resolvent bound from Hilbert-space
coercivity, proved under standard Lean axioms.

## Main declarations

- `PaperLib.Complex.sectorResolventConst`, `PaperLib.Complex.sectorResolventConst_def`,
  `PaperLib.Complex.sectorResolventConst_pos`: sector resolvent constant $\cos(\varphi / 2)$ and
  its positivity on $[0, \pi)$.
- `PaperLib.Complex.norm_add_ofReal_ge_of_mem_puncturedSector`,
  `PaperLib.Complex.norm_inv_add_ofReal_le_of_mem_puncturedSector`,
  `PaperLib.Complex.norm_mul_inv_add_ofReal_le_of_mem_puncturedSector`: scalar resolvent lower and
  upper bounds for $w + \lambda$ with $w \in \overline{\Sigma}_\varphi \setminus \{0\}$ and
  $\lambda \ge 0$.
- `PaperLib.Complex.norm_add_ge_of_mem_closedTruncatedSector`,
  `PaperLib.Complex.norm_add_le_of_mem_closedTruncatedSector`,
  `PaperLib.Complex.half_norm_le_norm_add_of_two_mul_lt_mul_sin`,
  `PaperLib.Complex.norm_add_le_three_halves_norm_of_two_mul_lt_mul_sin`,
  `PaperLib.Complex.add_mem_openSector_midpoint`,
  `PaperLib.Complex.add_mem_puncturedSector_midpoint`,
  `PaperLib.Complex.cpow_mem_puncturedSector`: modulus comparison, midpoint-sector stability under
  small additive shifts on closed truncated sectors, and fractional power contraction on punctured
  sectors.
- `PaperLib.Complex.norm_inv_add_cpow_add_ofReal_le`,
  `PaperLib.Complex.norm_mul_inv_add_cpow_add_ofReal_le`,
  `PaperLib.Complex.re_add_cpow_ge_of_mem_closedTruncatedSector`,
  `PaperLib.Complex.norm_inv_add_cpow_add_ofReal_le_of_coercive`,
  `PaperLib.Complex.rpow_mul_norm_inv_add_cpow_add_ofReal_le`: fractional-power shifted-frequency
  resolvent, real-part coercivity, and interpolation bounds.
- `PaperLib.ContinuousLinearMap.opNorm_resolvent_le_of_coercive`: operator-norm resolvent bound
  on a complex inner-product space from a coercive real-part lower bound.

## References

- M. Haase, *The Functional Calculus for Sectorial Operators*, Birkhäuser Basel, 2006,
  DOI: `10.1007/3-7643-7698-8`.
- A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*,
  Springer Nature, 1995, DOI: `10.1007/978-3-0348-0557-5`.
- W. Arendt, C. J. K. Batty, M. Hieber, and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, Springer Nature, 2001, DOI: `10.1007/978-3-0348-5075-9`.
- K.-J. Engel and R. J. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer Nature, 2000, DOI: `10.1007/b97696`.
-/

public section

namespace PaperLib.Complex

/-! ### Sector resolvent constant and punctured-sector scalar bounds -/

section PuncturedSectorResolvent

/-- Sector resolvent constant $\cos(\varphi / 2)$ for half-angle $\varphi$. -/
noncomputable def sectorResolventConst (φ : ℝ) : ℝ := Real.cos (φ / 2)

lemma sectorResolventConst_def (φ : ℝ) : sectorResolventConst φ = Real.cos (φ / 2) := by rfl

/-- Positivity of the sector resolvent constant on $[0, \pi)$. -/
lemma sectorResolventConst_pos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφπ : φ < Real.pi) :
    0 < sectorResolventConst φ := by
  rw [sectorResolventConst_def]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

/-- Lower bound $\cos(\varphi / 2)(\|w\| + \lambda) \le \|w + \lambda\|$ for
$w \in \overline{\Sigma}_\varphi \setminus \{0\}$ with $0 \le \varphi < \pi$ and $\lambda \ge 0$. -/
theorem norm_add_ofReal_ge_of_mem_puncturedSector {φ : ℝ} {w : ℂ} {lam : ℝ}
    (hφ₀ : 0 ≤ φ) (hφπ : φ < Real.pi) (hw : w ∈ puncturedSector φ) (hlam : 0 ≤ lam) :
    sectorResolventConst φ * (‖w‖ + lam) ≤ ‖w + (lam : ℂ)‖ := by
  have hcos_pos : 0 < sectorResolventConst φ := sectorResolventConst_pos hφ₀ hφπ
  have hw_arg : |w.arg| ≤ φ := (mem_puncturedSector_iff.mp hw).right
  have hcos_le : Real.cos φ ≤ Real.cos w.arg := by
    rw [← Real.cos_abs w.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hφπ.le hw_arg
  have hsq : (sectorResolventConst φ * (‖w‖ + lam)) ^ 2 ≤ ‖w + (lam : ℂ)‖ ^ 2 := by
    have hnorm_sq : ‖w + (lam : ℂ)‖ ^ 2 = ‖w‖ ^ 2 + 2 * lam * w.re + lam ^ 2 := by
      rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, _root_.Complex.add_re,
        _root_.Complex.add_im, _root_.Complex.ofReal_re, _root_.Complex.ofReal_im, add_zero,
        _root_.Complex.sq_norm, _root_.Complex.normSq_apply]
      ring
    have hhalf : sectorResolventConst φ ^ 2 = (1 + Real.cos φ) / 2 := by
      rw [sectorResolventConst_def]
      have h := Real.cos_two_mul (φ / 2)
      rw [mul_div_cancel₀ φ two_ne_zero] at h
      linarith
    rw [hnorm_sq, ← _root_.Complex.norm_mul_cos_arg w, mul_pow, hhalf]
    have h1 : 0 ≤ 2 * lam * ‖w‖ * (Real.cos w.arg - Real.cos φ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam) (norm_nonneg w))
        (sub_nonneg.mpr hcos_le)
    have h2 : 0 ≤ (1 - Real.cos φ) / 2 * (‖w‖ - lam) ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one φ)) (by norm_num)) (sq_nonneg _)
    nlinarith
  have hmul_nn : 0 ≤ sectorResolventConst φ * (‖w‖ + lam) :=
    mul_nonneg hcos_pos.le (add_nonneg (norm_nonneg w) hlam)
  nlinarith [norm_nonneg (w + (lam : ℂ))]

/-- Scalar resolvent bound $\|(w + \lambda)^{-1}\| \le \cos(\varphi / 2)^{-1} \|w\|^{-1}$ on a
punctured sector. -/
theorem norm_inv_add_ofReal_le_of_mem_puncturedSector {φ : ℝ} {w : ℂ} {lam : ℝ}
    (hφ₀ : 0 ≤ φ) (hφπ : φ < Real.pi) (hw : w ∈ puncturedSector φ) (hlam : 0 ≤ lam) :
    ‖(w + (lam : ℂ))⁻¹‖ ≤ (sectorResolventConst φ)⁻¹ * ‖w‖⁻¹ := by
  have hcos : 0 < sectorResolventConst φ := sectorResolventConst_pos hφ₀ hφπ
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (mem_puncturedSector_iff.mp hw).left
  have hlow : sectorResolventConst φ * ‖w‖ ≤ ‖w + (lam : ℂ)‖ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlam) hcos.le).trans
      (norm_add_ofReal_ge_of_mem_puncturedSector hφ₀ hφπ hw hlam)
  rw [norm_inv, ← mul_inv]
  exact inv_anti₀ (mul_pos hcos hw_pos) hlow

/-- Uniformly bounded scaled scalar resolvent
$\|\lambda (w + \lambda)^{-1}\| \le \cos(\varphi / 2)^{-1}$ on a punctured sector. -/
theorem norm_mul_inv_add_ofReal_le_of_mem_puncturedSector {φ : ℝ} {w : ℂ} {lam : ℝ}
    (hφ₀ : 0 ≤ φ) (hφπ : φ < Real.pi) (hw : w ∈ puncturedSector φ) (hlam : 0 ≤ lam) :
    ‖(lam : ℂ) * (w + (lam : ℂ))⁻¹‖ ≤ (sectorResolventConst φ)⁻¹ := by
  have hcos : 0 < sectorResolventConst φ := sectorResolventConst_pos hφ₀ hφπ
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (mem_puncturedSector_iff.mp hw).left
  have hlow : sectorResolventConst φ * (‖w‖ + lam) ≤ ‖w + (lam : ℂ)‖ :=
    norm_add_ofReal_ge_of_mem_puncturedSector hφ₀ hφπ hw hlam
  have hden_pos : 0 < ‖w + (lam : ℂ)‖ :=
    lt_of_lt_of_le (mul_pos hcos (by linarith)) hlow
  have hlam_le : sectorResolventConst φ * lam ≤ ‖w + (lam : ℂ)‖ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw_pos.le) hcos.le).trans hlow
  rw [norm_mul, _root_.Complex.norm_real, Real.norm_of_nonneg hlam, norm_inv]
  calc lam * ‖w + (lam : ℂ)‖⁻¹
      = (sectorResolventConst φ)⁻¹ * (sectorResolventConst φ * lam) * ‖w + (lam : ℂ)‖⁻¹ := by
          field_simp [hcos.ne']
    _ ≤ (sectorResolventConst φ)⁻¹ * ‖w + (lam : ℂ)‖ * ‖w + (lam : ℂ)‖⁻¹ := by
          gcongr
    _ = (sectorResolventConst φ)⁻¹ := by field_simp [hden_pos.ne']

end PuncturedSectorResolvent

/-! ### Shifted-frequency modulus and midpoint-sector stability -/

section ShiftedTruncatedSector

private lemma kappa_pos_of_two_mul_lt_mul_sin {θ κ : ℝ} {c : ℂ}
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (hc : 2 * ‖c‖ < κ * Real.sin θ) :
    0 < κ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ₂
  have hprod : 0 < κ * Real.sin θ := lt_of_le_of_lt (by positivity) hc
  nlinarith

private lemma norm_div_kappa_lt_half {θ κ : ℝ} {c : ℂ}
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (hc : 2 * ‖c‖ < κ * Real.sin θ) :
    ‖c‖ / κ < 1 / 2 := by
  have hκ : 0 < κ := kappa_pos_of_two_mul_lt_mul_sin hθ₁ hθ₂ hc
  have h2c : 2 * ‖c‖ < κ := by
    have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
    nlinarith
  rw [div_lt_div_iff₀ hκ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Lower modulus bound $(1 - \|c\| / \kappa)\|z\| \le \|z + c\|$ on a closed truncated sector. -/
theorem norm_add_ge_of_mem_closedTruncatedSector {θ κ : ℝ} {z c : ℂ}
    (hκ : 0 < κ) (hz : z ∈ closedTruncatedSector θ κ) :
    (1 - ‖c‖ / κ) * ‖z‖ ≤ ‖z + c‖ := by
  have hκz : κ ≤ ‖z‖ := (mem_closedTruncatedSector_iff.mp hz).left
  have hc_le : ‖c‖ ≤ (‖c‖ / κ) * ‖z‖ := by
    calc ‖c‖ = (‖c‖ / κ) * κ := by field_simp [hκ.ne']
      _ ≤ (‖c‖ / κ) * ‖z‖ := mul_le_mul_of_nonneg_left hκz (div_nonneg (norm_nonneg c) hκ.le)
  have htri : ‖z‖ - ‖c‖ ≤ ‖z + c‖ := by
    have h := norm_sub_norm_le z (-c)
    simpa [norm_neg, sub_neg_eq_add] using h
  linarith

/-- Upper modulus bound $\|z + c\| \le (1 + \|c\| / \kappa)\|z\|$ on a closed truncated sector. -/
theorem norm_add_le_of_mem_closedTruncatedSector {θ κ : ℝ} {z c : ℂ}
    (hκ : 0 < κ) (hz : z ∈ closedTruncatedSector θ κ) :
    ‖z + c‖ ≤ (1 + ‖c‖ / κ) * ‖z‖ := by
  have hκz : κ ≤ ‖z‖ := (mem_closedTruncatedSector_iff.mp hz).left
  have hc_le : ‖c‖ ≤ (‖c‖ / κ) * ‖z‖ := by
    calc ‖c‖ = (‖c‖ / κ) * κ := by field_simp [hκ.ne']
      _ ≤ (‖c‖ / κ) * ‖z‖ := mul_le_mul_of_nonneg_left hκz (div_nonneg (norm_nonneg c) hκ.le)
  have htri : ‖z + c‖ ≤ ‖z‖ + ‖c‖ := norm_add_le z c
  linarith

/-- Half-modulus lower bound $\frac{1}{2}\|z\| \le \|z + c\|$ when $2\|c\| < \kappa \sin\theta$. -/
lemma half_norm_le_norm_add_of_two_mul_lt_mul_sin {θ κ : ℝ} {z c : ℂ}
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (hc : 2 * ‖c‖ < κ * Real.sin θ)
    (hz : z ∈ closedTruncatedSector θ κ) :
    (1 / 2 : ℝ) * ‖z‖ ≤ ‖z + c‖ := by
  have hκ : 0 < κ := kappa_pos_of_two_mul_lt_mul_sin hθ₁ hθ₂ hc
  have hdiv : ‖c‖ / κ < 1 / 2 := norm_div_kappa_lt_half hθ₁ hθ₂ hc
  exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)).trans
    (norm_add_ge_of_mem_closedTruncatedSector hκ hz)

/-- Three-halves modulus upper bound $\|z + c\| \le \frac{3}{2}\|z\|$ when
$2\|c\| < \kappa \sin\theta$. -/
lemma norm_add_le_three_halves_norm_of_two_mul_lt_mul_sin {θ κ : ℝ} {z c : ℂ}
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (hc : 2 * ‖c‖ < κ * Real.sin θ)
    (hz : z ∈ closedTruncatedSector θ κ) :
    ‖z + c‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
  have hκ : 0 < κ := kappa_pos_of_two_mul_lt_mul_sin hθ₁ hθ₂ hc
  have hdiv : ‖c‖ / κ < 1 / 2 := norm_div_kappa_lt_half hθ₁ hθ₂ hc
  exact (norm_add_le_of_mem_closedTruncatedSector hκ hz).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))

/-- Midpoint open-sector stability: if $\pi / 2 < \theta < \pi$, $2\|c\| < \kappa \sin\theta$, and
$z \in \Sigma_{\theta,\kappa}$, then $z + c \in \Sigma_{(\theta + \pi) / 2}$. -/
theorem add_mem_openSector_midpoint {θ κ : ℝ} {z c : ℂ}
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (hc : 2 * ‖c‖ < κ * Real.sin θ)
    (hz : z ∈ closedTruncatedSector θ κ) :
    z + c ∈ _root_.Complex.openSector ((θ + Real.pi) / 2) := by
  have hκ : 0 < κ := kappa_pos_of_two_mul_lt_mul_sin hθ₁ hθ₂ hc
  have hz_ne : z ≠ 0 := ne_zero_of_mem_closedTruncatedSector hκ hz
  have hκz : κ ≤ ‖z‖ := (mem_closedTruncatedSector_iff.mp hz).left
  have hz_arg : |z.arg| ≤ θ := (mem_closedTruncatedSector_iff.mp hz).right
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hκ hκz
  have hzc_pos : 0 < ‖z + c‖ :=
    lt_of_lt_of_le (by linarith) (half_norm_le_norm_add_of_two_mul_lt_mul_sin hθ₁ hθ₂ hc hz)
  have hzc_ne : z + c ≠ 0 := norm_pos_iff.mp hzc_pos
  -- Bound the angular deviation of `1 + c / z` by `δ = (π - θ) / 2`.
  let δ : ℝ := (Real.pi - θ) / 2
  let u : ℂ := c / z
  have hδ₀ : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < Real.pi / 4 := by dsimp only [δ]; linarith
  have hsinδ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ₀ (by linarith [Real.pi_pos])
  have hcosδ_pos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcosδ_le : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hsin_θ : Real.sin θ = 2 * Real.sin δ * Real.cos δ := by
    have h1 : θ = Real.pi - 2 * δ := by dsimp only [δ]; ring
    rw [h1, Real.sin_pi_sub, Real.sin_two_mul]
  have hu_lt : ‖u‖ < Real.sin δ := by
    have hc_lt : ‖c‖ < κ * (Real.sin δ * Real.cos δ) := by
      rw [hsin_θ] at hc
      linarith
    have hu_le : ‖u‖ ≤ ‖c‖ / κ := by
      dsimp only [u]
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg c) hκ hκz
    have hdiv_lt : ‖c‖ / κ < Real.sin δ * Real.cos δ := (div_lt_iff₀ hκ).mpr (by linarith)
    exact lt_of_le_of_lt hu_le
      (lt_of_lt_of_le hdiv_lt (mul_le_of_le_one_right hsinδ_pos.le hcosδ_le))
  have hsinδ_lt_one : Real.sin δ < 1 := by
    calc Real.sin δ < Real.sin (Real.pi / 2) :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl
            (by linarith [Real.pi_pos])
      _ = 1 := Real.sin_pi_div_two
  have h1u_re_pos : 0 < (1 + u).re := by
    have hre : -‖u‖ ≤ u.re := neg_le_of_abs_le (_root_.Complex.abs_re_le_norm u)
    rw [_root_.Complex.add_re, _root_.Complex.one_re]
    linarith
  have h1u_ne : 1 + u ≠ 0 := fun h ↦ by
    rw [h, _root_.Complex.zero_re] at h1u_re_pos
    exact lt_irrefl 0 h1u_re_pos
  have h1u_pos : 0 < ‖1 + u‖ := norm_pos_iff.mpr h1u_ne
  -- Identity: `‖1 + u‖^2 sin^2 δ - u.im^2 = (u.re + sin^2 δ)^2 + (sin^2 δ - ‖u‖^2) cos^2 δ`.
  have him_sq : u.im ^ 2 < (‖1 + u‖ * Real.sin δ) ^ 2 := by
    have hnorm1u : ‖1 + u‖ ^ 2 = (1 + u.re) ^ 2 + u.im ^ 2 := by
      rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, _root_.Complex.add_re,
        _root_.Complex.add_im, _root_.Complex.one_re, _root_.Complex.one_im, zero_add]
      ring
    have hnormu : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply]; ring
    have hsc : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
    have hdiff_pos : 0 < (Real.sin δ ^ 2 - ‖u‖ ^ 2) * Real.cos δ ^ 2 := by
      have hu_sq : ‖u‖ ^ 2 < Real.sin δ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg u]) hu_lt
      exact mul_pos (sub_pos.mpr hu_sq) (sq_pos_of_pos hcosδ_pos)
    have hid : (‖1 + u‖ * Real.sin δ) ^ 2 - u.im ^ 2 =
        (u.re + Real.sin δ ^ 2) ^ 2 + (Real.sin δ ^ 2 - ‖u‖ ^ 2) * Real.cos δ ^ 2 := by
      rw [mul_pow, hnorm1u, hnormu]
      nlinarith [hsc]
    nlinarith [sq_nonneg (u.re + Real.sin δ ^ 2)]
  have him_lt : |(1 + u).im| < ‖1 + u‖ * Real.sin δ := by
    have h1 : |u.im| < ‖1 + u‖ * Real.sin δ := by
      have hsq_abs : |u.im| ^ 2 < (‖1 + u‖ * Real.sin δ) ^ 2 := by simpa [sq_abs] using him_sq
      nlinarith [abs_nonneg u.im, mul_pos h1u_pos hsinδ_pos]
    simpa [_root_.Complex.add_im, _root_.Complex.one_im] using h1
  have h1u_arg_lt_half : |(1 + u).arg| < Real.pi / 2 :=
    _root_.Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1u_re_pos)
  have hsin_arg_lt : Real.sin |(1 + u).arg| < Real.sin δ := by
    have hsin_abs : Real.sin |(1 + u).arg| = |(1 + u).im| / ‖1 + u‖ := by
      have hsin_nn : 0 ≤ Real.sin |(1 + u).arg| :=
        Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      rcases le_or_gt 0 (1 + u).arg with harg | harg
      · rw [abs_of_nonneg harg, _root_.Complex.sin_arg] at hsin_nn ⊢
        have him_nn : 0 ≤ (1 + u).im := (div_nonneg_iff.mp hsin_nn).elim
          (fun h ↦ h.left) (fun h ↦ by linarith)
        rw [abs_of_nonneg him_nn]
      · rw [abs_of_neg harg, Real.sin_neg, _root_.Complex.sin_arg, ← neg_div] at hsin_nn ⊢
        have him_np : (1 + u).im ≤ 0 := by
          have h := (div_nonneg_iff.mp hsin_nn).elim
            (fun h ↦ h.left) (fun h ↦ by linarith)
          linarith
        rw [abs_of_nonpos him_np]
    rw [hsin_abs]
    exact (div_lt_iff₀ h1u_pos).mpr (by linarith)
  have h1u_arg_lt : |(1 + u).arg| < δ := by
    by_contra hge
    push Not at hge
    have hle : Real.sin δ ≤ Real.sin |(1 + u).arg| :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1u_arg_lt_half.le hge
    linarith
  have hsum_abs : |z.arg + (1 + u).arg| < (θ + Real.pi) / 2 := by
    calc |z.arg + (1 + u).arg| ≤ |z.arg| + |(1 + u).arg| := abs_add_le _ _
      _ < θ + δ := add_lt_add_of_le_of_lt hz_arg h1u_arg_lt
      _ = (θ + Real.pi) / 2 := by dsimp only [δ]; ring
  have hsum_mem : z.arg + (1 + u).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hmid_lt : (θ + Real.pi) / 2 < Real.pi := by linarith
    have habs : |z.arg + (1 + u).arg| < Real.pi := lt_trans hsum_abs hmid_lt
    exact ⟨(abs_lt.mp habs).left, (abs_lt.mp habs).right.le⟩
  have hzc_eq : z + c = z * (1 + u) := by
    dsimp only [u]
    field_simp [hz_ne]
  have harg_zc : (z + c).arg = z.arg + (1 + u).arg := by
    rw [hzc_eq, _root_.Complex.arg_mul hz_ne h1u_ne hsum_mem]
  rw [_root_.Complex.mem_openSector_iff]
  exact ⟨hzc_ne, by rw [harg_zc]; exact hsum_abs⟩

/-- Midpoint punctured-sector stability for additive shifts on a closed truncated sector. -/
theorem add_mem_puncturedSector_midpoint {θ κ : ℝ} {z c : ℂ}
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (hc : 2 * ‖c‖ < κ * Real.sin θ)
    (hz : z ∈ closedTruncatedSector θ κ) :
    z + c ∈ puncturedSector ((θ + Real.pi) / 2) :=
  openSector_subset_puncturedSector _ (add_mem_openSector_midpoint hθ₁ hθ₂ hc hz)

/-- Principal fractional powers $w \mapsto w^\alpha$ ($0 < \alpha < 1$) contract punctured sectors
from half-angle $\varphi$ to $\alpha \varphi$. -/
lemma cpow_mem_puncturedSector {w : ℂ} {φ α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hw : w ∈ puncturedSector φ) :
    w ^ (α : ℂ) ∈ puncturedSector (α * φ) := by
  rcases mem_puncturedSector_iff.mp hw with ⟨hw_ne, hw_arg⟩
  rw [mem_puncturedSector_iff]
  refine ⟨by rw [_root_.Complex.cpow_def_of_ne_zero hw_ne]; exact _root_.Complex.exp_ne_zero _, ?_⟩
  have harg_range : α * w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hlo : -Real.pi < w.arg := _root_.Complex.neg_pi_lt_arg w
    have hhi : w.arg ≤ Real.pi := _root_.Complex.arg_le_pi w
    constructor
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have harg_eq : (w ^ (α : ℂ)).arg = α * w.arg := by
    rw [_root_.Complex.cpow_def_of_ne_zero hw_ne]
    have hlog : _root_.Complex.log w * (α : ℂ) =
        ((Real.log ‖w‖ * α : ℝ) : ℂ) + ((α * w.arg : ℝ) : ℂ) * _root_.Complex.I := by
      rw [← _root_.Complex.re_add_im (_root_.Complex.log w), _root_.Complex.log_re,
        _root_.Complex.log_im, add_mul]
      push_cast
      ring
    rw [hlog, _root_.Complex.exp_add, ← _root_.Complex.ofReal_exp,
      _root_.Complex.arg_real_mul _ (Real.exp_pos _), _root_.Complex.exp_mul_I,
      _root_.Complex.arg_cos_add_sin_mul_I harg_range]
  rw [harg_eq, abs_mul, abs_of_pos hα₀]
  exact mul_le_mul_of_nonneg_left hw_arg hα₀.le

end ShiftedTruncatedSector

/-! ### Fractional-power shifted-frequency resolvent and interpolation bounds -/

section FractionalShiftedResolvent

private lemma cpow_shifted_setup {θ κ α : ℝ} {z c : ℂ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi)
    (hc : 2 * ‖c‖ < κ * Real.sin θ) (hz : z ∈ closedTruncatedSector θ κ) :
    0 < κ ∧ 0 < 1 - ‖c‖ / κ ∧ 0 < ‖z‖ ∧
      0 ≤ α * ((θ + Real.pi) / 2) ∧ α * ((θ + Real.pi) / 2) < Real.pi ∧
      (z + c) ^ (α : ℂ) ∈ puncturedSector (α * ((θ + Real.pi) / 2)) ∧
      ‖(z + c) ^ (α : ℂ)‖ = ‖z + c‖ ^ α ∧
      (1 - ‖c‖ / κ) * ‖z‖ ≤ ‖z + c‖ := by
  have hκ : 0 < κ := kappa_pos_of_two_mul_lt_mul_sin hθ₁ hθ₂ hc
  have hdiv : ‖c‖ / κ < 1 / 2 := norm_div_kappa_lt_half hθ₁ hθ₂ hc
  have h1c : 0 < 1 - ‖c‖ / κ := by linarith
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hκ (mem_closedTruncatedSector_iff.mp hz).left
  have hφ₀ : 0 ≤ α * ((θ + Real.pi) / 2) := by
    have : 0 < (θ + Real.pi) / 2 := by linarith [Real.pi_pos]
    positivity
  have hφπ : α * ((θ + Real.pi) / 2) < Real.pi := by
    have hmid : (θ + Real.pi) / 2 < Real.pi := by linarith
    nlinarith [Real.pi_pos]
  have hzc_mem : z + c ∈ puncturedSector ((θ + Real.pi) / 2) :=
    add_mem_puncturedSector_midpoint hθ₁ hθ₂ hc hz
  have hw_mem : (z + c) ^ (α : ℂ) ∈ puncturedSector (α * ((θ + Real.pi) / 2)) :=
    cpow_mem_puncturedSector hα₀ hα₁ hzc_mem
  have hzc_ne : z + c ≠ 0 := (mem_puncturedSector_iff.mp hzc_mem).left
  have hnorm_w : ‖(z + c) ^ (α : ℂ)‖ = ‖z + c‖ ^ α := by
    rw [_root_.Complex.norm_cpow_of_ne_zero hzc_ne (α : ℂ)]
    simp
  have hlow : (1 - ‖c‖ / κ) * ‖z‖ ≤ ‖z + c‖ :=
    norm_add_ge_of_mem_closedTruncatedSector hκ hz
  exact ⟨hκ, h1c, hz_pos, hφ₀, hφπ, hw_mem, hnorm_w, hlow⟩

/-- Fractional-power shifted-frequency resolvent bound on a closed truncated sector:
$\|((z + c)^\alpha + \lambda)^{-1}\| \le
\cos(\alpha(\theta + \pi) / 4)^{-1} (1 - \|c\| / \kappa)^{-\alpha} \|z\|^{-\alpha}$. -/
theorem norm_inv_add_cpow_add_ofReal_le {θ κ α lam : ℝ} {z c : ℂ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi)
    (hc : 2 * ‖c‖ < κ * Real.sin θ) (hlam : 0 ≤ lam) (hz : z ∈ closedTruncatedSector θ κ) :
    ‖((z + c) ^ (α : ℂ) + (lam : ℂ))⁻¹‖ ≤
      (sectorResolventConst (α * ((θ + Real.pi) / 2)))⁻¹ *
        (1 - ‖c‖ / κ) ^ (-α) * ‖z‖ ^ (-α) := by
  obtain ⟨_, h1c, hz_pos, hφ₀, hφπ, hw_mem, hnorm_w, hlow⟩ :=
    cpow_shifted_setup hα₀ hα₁ hθ₁ hθ₂ hc hz
  have hcos : 0 < sectorResolventConst (α * ((θ + Real.pi) / 2)) :=
    sectorResolventConst_pos hφ₀ hφπ
  have hres := norm_inv_add_ofReal_le_of_mem_puncturedSector hφ₀ hφπ hw_mem hlam
  rw [hnorm_w, ← Real.rpow_neg (norm_nonneg (z + c))] at hres
  have hrpow_le : ‖z + c‖ ^ (-α) ≤ (1 - ‖c‖ / κ) ^ (-α) * ‖z‖ ^ (-α) := by
    rw [← Real.mul_rpow h1c.le hz_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos h1c hz_pos) hlow (by linarith)
  calc ‖((z + c) ^ (α : ℂ) + (lam : ℂ))⁻¹‖
      ≤ (sectorResolventConst (α * ((θ + Real.pi) / 2)))⁻¹ * ‖z + c‖ ^ (-α) := hres
    _ ≤ (sectorResolventConst (α * ((θ + Real.pi) / 2)))⁻¹ *
          ((1 - ‖c‖ / κ) ^ (-α) * ‖z‖ ^ (-α)) :=
        mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr hcos.le)
    _ = (sectorResolventConst (α * ((θ + Real.pi) / 2)))⁻¹ *
          (1 - ‖c‖ / κ) ^ (-α) * ‖z‖ ^ (-α) := by ring

/-- Uniform bound on the scaled fractional-power shifted-frequency resolvent
$\|\lambda ((z + c)^\alpha + \lambda)^{-1}\| \le \cos(\alpha(\theta + \pi) / 4)^{-1}$. -/
theorem norm_mul_inv_add_cpow_add_ofReal_le {θ κ α lam : ℝ} {z c : ℂ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi)
    (hc : 2 * ‖c‖ < κ * Real.sin θ) (hlam : 0 ≤ lam) (hz : z ∈ closedTruncatedSector θ κ) :
    ‖(lam : ℂ) * ((z + c) ^ (α : ℂ) + (lam : ℂ))⁻¹‖ ≤
      (sectorResolventConst (α * ((θ + Real.pi) / 2)))⁻¹ := by
  obtain ⟨_, _, _, hφ₀, hφπ, hw_mem, _, _⟩ :=
    cpow_shifted_setup hα₀ hα₁ hθ₁ hθ₂ hc hz
  exact norm_mul_inv_add_ofReal_le_of_mem_puncturedSector hφ₀ hφπ hw_mem hlam

/-- Real-part coercivity lower bound for $(z + c)^\alpha$ when
$\alpha(\theta + \pi) / 2 \le \pi / 2$. -/
theorem re_add_cpow_ge_of_mem_closedTruncatedSector {θ κ α : ℝ} {z c : ℂ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi)
    (hαθ : α * ((θ + Real.pi) / 2) ≤ Real.pi / 2) (hc : 2 * ‖c‖ < κ * Real.sin θ)
    (hz : z ∈ closedTruncatedSector θ κ) :
    Real.cos (α * ((θ + Real.pi) / 2)) * (1 - ‖c‖ / κ) ^ α * ‖z‖ ^ α ≤
      ((z + c) ^ (α : ℂ)).re := by
  obtain ⟨_, h1c, hz_pos, hφ₀, hφπ, hw_mem, hnorm_w, hlow⟩ :=
    cpow_shifted_setup hα₀ hα₁ hθ₁ hθ₂ hc hz
  set φ : ℝ := α * ((θ + Real.pi) / 2)
  set w : ℂ := (z + c) ^ (α : ℂ)
  have hcos_nn : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hαθ⟩
  have hcos_le : Real.cos φ ≤ Real.cos w.arg := by
    rw [← Real.cos_abs w.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hφπ.le
      (mem_puncturedSector_iff.mp hw_mem).right
  have hrpow_le : (1 - ‖c‖ / κ) ^ α * ‖z‖ ^ α ≤ ‖z + c‖ ^ α := by
    rw [← Real.mul_rpow h1c.le hz_pos.le]
    exact Real.rpow_le_rpow (mul_pos h1c hz_pos).le hlow hα₀.le
  calc Real.cos φ * (1 - ‖c‖ / κ) ^ α * ‖z‖ ^ α
      = Real.cos φ * ((1 - ‖c‖ / κ) ^ α * ‖z‖ ^ α) := by ring
    _ ≤ Real.cos φ * ‖z + c‖ ^ α := mul_le_mul_of_nonneg_left hrpow_le hcos_nn
    _ = ‖w‖ * Real.cos φ := by rw [hnorm_w, mul_comm]
    _ ≤ ‖w‖ * Real.cos w.arg := mul_le_mul_of_nonneg_left hcos_le (norm_nonneg w)
    _ = w.re := _root_.Complex.norm_mul_cos_arg w

/-- Coercive right-half-plane resolvent bound when $\alpha(\theta + \pi) / 2 < \pi / 2$. -/
theorem norm_inv_add_cpow_add_ofReal_le_of_coercive {θ κ α lam : ℝ} {z c : ℂ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi)
    (hαθ : α * ((θ + Real.pi) / 2) < Real.pi / 2) (hc : 2 * ‖c‖ < κ * Real.sin θ)
    (hlam : 0 ≤ lam) (hz : z ∈ closedTruncatedSector θ κ) :
    ‖((z + c) ^ (α : ℂ) + (lam : ℂ))⁻¹‖ ≤
      (Real.cos (α * ((θ + Real.pi) / 2)) * (1 - ‖c‖ / κ) ^ α)⁻¹ * ‖z‖ ^ (-α) := by
  obtain ⟨_, h1c, hz_pos, hφ₀, _, _, _, _⟩ :=
    cpow_shifted_setup hα₀ hα₁ hθ₁ hθ₂ hc hz
  set φ : ℝ := α * ((θ + Real.pi) / 2)
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαθ⟩
  have hre : Real.cos φ * (1 - ‖c‖ / κ) ^ α * ‖z‖ ^ α ≤ ((z + c) ^ (α : ℂ)).re :=
    re_add_cpow_ge_of_mem_closedTruncatedSector hα₀ hα₁ hθ₁ hθ₂ hαθ.le hc hz
  have hlow : Real.cos φ * (1 - ‖c‖ / κ) ^ α * ‖z‖ ^ α ≤ ‖(z + c) ^ (α : ℂ) + (lam : ℂ)‖ := by
    calc Real.cos φ * (1 - ‖c‖ / κ) ^ α * ‖z‖ ^ α
        ≤ ((z + c) ^ (α : ℂ)).re := hre
      _ ≤ ((z + c) ^ (α : ℂ)).re + lam := le_add_of_nonneg_right hlam
      _ = ((z + c) ^ (α : ℂ) + (lam : ℂ)).re := by
            rw [_root_.Complex.add_re, _root_.Complex.ofReal_re]
      _ ≤ ‖(z + c) ^ (α : ℂ) + (lam : ℂ)‖ := _root_.Complex.re_le_norm _
  have hlhs_pos : 0 < Real.cos φ * (1 - ‖c‖ / κ) ^ α * ‖z‖ ^ α := by positivity
  rw [norm_inv]
  calc ‖(z + c) ^ (α : ℂ) + (lam : ℂ)‖⁻¹
      ≤ (Real.cos φ * (1 - ‖c‖ / κ) ^ α * ‖z‖ ^ α)⁻¹ := inv_anti₀ hlhs_pos hlow
    _ = (Real.cos φ * (1 - ‖c‖ / κ) ^ α)⁻¹ * (‖z‖ ^ α)⁻¹ := mul_inv _ _
    _ = (Real.cos φ * (1 - ‖c‖ / κ) ^ α)⁻¹ * ‖z‖ ^ (-α) := by
          rw [Real.rpow_neg (norm_nonneg z)]

/-- Interpolated fractional-power shifted-frequency resolvent bound for $q \in [0, 2]$:
$\lambda^{q/2} \|((z + c)^\alpha + \lambda)^{-1}\| \le
\cos(\alpha(\theta + \pi) / 4)^{-1} (1 - \|c\| / \kappa)^{(q / 2 - 1)\alpha}
\|z\|^{(q / 2 - 1)\alpha}$. -/
theorem rpow_mul_norm_inv_add_cpow_add_ofReal_le {θ κ α lam q : ℝ} {z c : ℂ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hq : q ∈ Set.Icc 0 2)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (hc : 2 * ‖c‖ < κ * Real.sin θ)
    (hlam : 0 ≤ lam) (hz : z ∈ closedTruncatedSector θ κ) :
    lam ^ (q / 2) * ‖((z + c) ^ (α : ℂ) + (lam : ℂ))⁻¹‖ ≤
      (sectorResolventConst (α * ((θ + Real.pi) / 2)))⁻¹ *
        (1 - ‖c‖ / κ) ^ ((q / 2 - 1) * α) * ‖z‖ ^ ((q / 2 - 1) * α) := by
  obtain ⟨_, h1c, hz_pos, hφ₀, hφπ, hw_mem, _, _⟩ :=
    cpow_shifted_setup hα₀ hα₁ hθ₁ hθ₂ hc hz
  set φ : ℝ := α * ((θ + Real.pi) / 2)
  set M : ℝ := (sectorResolventConst φ)⁻¹
  set r : ℝ := ‖((z + c) ^ (α : ℂ) + (lam : ℂ))⁻¹‖
  have hM_pos : 0 < M := inv_pos.mpr (sectorResolventConst_pos hφ₀ hφπ)
  have h1 := norm_inv_add_cpow_add_ofReal_le hα₀ hα₁ hθ₁ hθ₂ hc hlam hz
  have h2 := norm_mul_inv_add_cpow_add_ofReal_le hα₀ hα₁ hθ₁ hθ₂ hc hlam hz
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rcases hq.left.eq_or_lt with rfl | hq_pos
    · simp only [zero_div, Real.rpow_zero, one_mul, zero_sub, neg_one_mul]
      exact h1
    · have hq2 : q / 2 ≠ 0 := by linarith
      rw [Real.zero_rpow hq2, zero_mul]
      positivity
  · let s : ℝ := q / 2
    have hs₀ : 0 ≤ s := by dsimp only [s]; linarith [hq.left]
    have hs₁ : 0 ≤ 1 - s := by dsimp only [s]; linarith [hq.right]
    have hw_pos : 0 < ‖(z + c) ^ (α : ℂ)‖ :=
      norm_pos_iff.mpr (mem_puncturedSector_iff.mp hw_mem).left
    have hden_pos : 0 < ‖(z + c) ^ (α : ℂ) + (lam : ℂ)‖ :=
      lt_of_lt_of_le (mul_pos (sectorResolventConst_pos hφ₀ hφπ) (by linarith))
        (norm_add_ofReal_ge_of_mem_puncturedSector hφ₀ hφπ hw_mem hlam)
    have hr_pos : 0 < r := by
      dsimp only [r]
      rw [norm_inv]
      exact inv_pos.mpr hden_pos
    have hlam_r : lam * r ≤ M := by
      simpa [r, norm_mul, _root_.Complex.norm_real, Real.norm_of_nonneg hlam] using h2
    set A : ℝ := (1 - ‖c‖ / κ) * ‖z‖
    have hA_pos : 0 < A := mul_pos h1c hz_pos
    have hr_le : r ≤ M * A ^ (-α) := by
      simpa [M, r, A, Real.mul_rpow h1c.le hz_pos.le, mul_assoc] using h1
    have hpow1 : (lam * r) ^ s ≤ M ^ s :=
      Real.rpow_le_rpow (mul_pos hlam_pos hr_pos).le hlam_r hs₀
    have hpow2 : r ^ (1 - s) ≤ (M * A ^ (-α)) ^ (1 - s) :=
      Real.rpow_le_rpow hr_pos.le hr_le hs₁
    have hsplit : lam ^ s * r = (lam * r) ^ s * r ^ (1 - s) := by
      rw [Real.mul_rpow hlam_pos.le hr_pos.le, mul_assoc, ← Real.rpow_add hr_pos,
        add_sub_cancel, Real.rpow_one]
    calc lam ^ s * r
        = (lam * r) ^ s * r ^ (1 - s) := hsplit
      _ ≤ M ^ s * (M * A ^ (-α)) ^ (1 - s) :=
            mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg hM_pos.le _)
      _ = M ^ s * (M ^ (1 - s) * (A ^ (-α)) ^ (1 - s)) := by
            rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg hA_pos.le _)]
      _ = M ^ (s + (1 - s)) * A ^ ((-α) * (1 - s)) := by
            rw [← mul_assoc, ← Real.rpow_add hM_pos, ← Real.rpow_mul hA_pos.le]
      _ = M * A ^ ((s - 1) * α) := by
            rw [add_sub_cancel, Real.rpow_one]
            congr 2
            ring
      _ = M * (1 - ‖c‖ / κ) ^ ((s - 1) * α) * ‖z‖ ^ ((s - 1) * α) := by
            rw [Real.mul_rpow h1c.le hz_pos.le, mul_assoc]

end FractionalShiftedResolvent

/-! ### Non-vacuity examples -/

section Examples

example :
    hankelRayPoint (3 * Real.pi / 4) 2 + (1 / 4 : ℂ) ∈
      _root_.Complex.openSector ((3 * Real.pi / 4 + Real.pi) / 2) ∧
    (1 / 2 : ℝ) * ‖hankelRayPoint (3 * Real.pi / 4) 2‖ ≤
      ‖hankelRayPoint (3 * Real.pi / 4) 2 + (1 / 4 : ℂ)‖ := by
  have hθ₁ : Real.pi / 2 < 3 * Real.pi / 4 := by linarith [Real.pi_pos]
  have hθ₂ : 3 * Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hc : 2 * ‖(1 / 4 : ℂ)‖ < (2 : ℝ) * Real.sin (3 * Real.pi / 4) := by
    rw [hsin]
    have hnorm : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [hnorm]
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hz : hankelRayPoint (3 * Real.pi / 4) 2 ∈ closedTruncatedSector (3 * Real.pi / 4) 2 := by
    rw [mem_closedTruncatedSector_iff, norm_hankelRayPoint _ (by norm_num),
      arg_hankelRayPoint (by norm_num) ⟨by linarith [Real.pi_pos], hθ₂.le⟩,
      abs_of_pos (by linarith [Real.pi_pos])]
    exact ⟨le_rfl, le_rfl⟩
  exact ⟨add_mem_openSector_midpoint hθ₁ hθ₂ hc hz,
    half_norm_le_norm_add_of_two_mul_lt_mul_sin hθ₁ hθ₂ hc hz⟩

example :
    (1 : ℝ) ^ ((1 : ℝ) / 2) *
      ‖((hankelRayPoint (3 * Real.pi / 4) 2 + (1 / 4 : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) + (1 : ℂ))⁻¹‖ ≤
      (sectorResolventConst ((1 / 2 : ℝ) * ((3 * Real.pi / 4 + Real.pi) / 2)))⁻¹ *
        (1 - ‖(1 / 4 : ℂ)‖ / 2) ^ (((1 : ℝ) / 2 - 1) * (1 / 2 : ℝ)) *
        ‖hankelRayPoint (3 * Real.pi / 4) 2‖ ^ (((1 : ℝ) / 2 - 1) * (1 / 2 : ℝ)) := by
  have hθ₁ : Real.pi / 2 < 3 * Real.pi / 4 := by linarith [Real.pi_pos]
  have hθ₂ : 3 * Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hc : 2 * ‖(1 / 4 : ℂ)‖ < (2 : ℝ) * Real.sin (3 * Real.pi / 4) := by
    rw [hsin]
    have hnorm : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [hnorm]
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hz : hankelRayPoint (3 * Real.pi / 4) 2 ∈ closedTruncatedSector (3 * Real.pi / 4) 2 := by
    rw [mem_closedTruncatedSector_iff, norm_hankelRayPoint _ (by norm_num),
      arg_hankelRayPoint (by norm_num) ⟨by linarith [Real.pi_pos], hθ₂.le⟩,
      abs_of_pos (by linarith [Real.pi_pos])]
    exact ⟨le_rfl, le_rfl⟩
  exact rpow_mul_norm_inv_add_cpow_add_ofReal_le (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ hθ₁ hθ₂ hc zero_le_one hz

end Examples

end PaperLib.Complex

namespace PaperLib.ContinuousLinearMap

/-! ### Coercive Hilbert-space resolvent norm bound -/

/-- Operator-norm resolvent bound $\|R\| \le c^{-1} \|z\|^{-\alpha}$ on a complex inner-product
space from the coercivity inequality
$c \|z\|^\alpha \|R v\|^2 \le \mathrm{Re}\,\langle v, R v \rangle$. -/
theorem opNorm_resolvent_le_of_coercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (R : H →L[ℂ] H) {c α : ℝ} {z : ℂ} (hc : 0 < c) (hz : z ≠ 0)
    (hcoer : ∀ v : H, c * ‖z‖ ^ α * ‖R v‖ ^ 2 ≤ (inner ℂ v (R v)).re) :
    ‖R‖ ≤ c⁻¹ * ‖z‖ ^ (-α) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcz_pos : 0 < c * ‖z‖ ^ α := mul_pos hc (Real.rpow_pos_of_pos hz_pos α)
  refine _root_.ContinuousLinearMap.opNorm_le_bound R (by positivity) fun v ↦ ?_
  by_cases hRv : ‖R v‖ = 0
  · rw [hRv]
    positivity
  · have hRv_pos : 0 < ‖R v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hRv)
    have hcs : c * ‖z‖ ^ α * ‖R v‖ ^ 2 ≤ ‖v‖ * ‖R v‖ :=
      (hcoer v).trans ((_root_.Complex.re_le_norm _).trans (norm_inner_le_norm v (R v)))
    have hlin : c * ‖z‖ ^ α * ‖R v‖ ≤ ‖v‖ := by
      have hmul : (c * ‖z‖ ^ α * ‖R v‖) * ‖R v‖ ≤ ‖v‖ * ‖R v‖ := by
        calc (c * ‖z‖ ^ α * ‖R v‖) * ‖R v‖ = c * ‖z‖ ^ α * ‖R v‖ ^ 2 := by ring
          _ ≤ ‖v‖ * ‖R v‖ := hcs
      exact le_of_mul_le_mul_right hmul hRv_pos
    calc ‖R v‖ = (c * ‖z‖ ^ α)⁻¹ * (c * ‖z‖ ^ α * ‖R v‖) := by field_simp [hcz_pos.ne']
      _ ≤ (c * ‖z‖ ^ α)⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hcz_pos.le)
      _ = c⁻¹ * ‖z‖ ^ (-α) * ‖v‖ := by rw [mul_inv, Real.rpow_neg hz_pos.le]

example :
    ‖((1 / 2 : ℂ) • _root_.ContinuousLinearMap.id ℂ ℂ)‖ ≤
      (1 : ℝ)⁻¹ * ‖(2 : ℂ)‖ ^ (-(1 : ℝ)) := by
  refine opNorm_resolvent_le_of_coercive
    ((1 / 2 : ℂ) • _root_.ContinuousLinearMap.id ℂ ℂ) zero_lt_one (by norm_num) fun v ↦ ?_
  have hre :
      (inner ℂ v (((1 / 2 : ℂ) • _root_.ContinuousLinearMap.id ℂ ℂ) v)).re =
        (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    simp [_root_.Complex.sq_norm, _root_.Complex.normSq_apply]
    ring
  have hnorm :
      ‖((1 / 2 : ℂ) • _root_.ContinuousLinearMap.id ℂ ℂ) v‖ = (1 / 2 : ℝ) * ‖v‖ := by
    simp
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hre, hnorm, h2, Real.rpow_one]
  linarith

end PaperLib.ContinuousLinearMap
