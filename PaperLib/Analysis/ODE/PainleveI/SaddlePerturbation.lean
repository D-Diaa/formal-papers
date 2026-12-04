/-
Copyright (c) 2026 PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Formalization Team
-/
module

public import PaperLib.Analysis.ODE.PainleveI.SaddleGeometry
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Saddle-Ray Perturbation Theory for Painlevé I Lax Volterra Solutions

For two spectral Lax states `(y₁, yp₁)` and `(y₂, yp₂)` near the saddle point `(s, 0)` along
the canonical saddle rays $\gamma_k(r) = s + r e_k$ ($k \in \{0, 2\}$), this module establishes
parameterized and asymptotic steepest-descent Gaussian perturbation estimates for the Volterra
profiles $m_1(r) - m_2(r)$:
1. `saddleRay_u_bounds`: fourth-root branch stability and $u_k^2 - \sqrt{3s}$ approximation
   for all $s \ge 100$ and $\|y - s\| \le 1$.
2. `saddleRay_q_norm_le` and `saddleRay_q_bounds`: pointwise bounds and linear perturbation
   estimates for the gauge coefficients $q_\pm$ with arbitrary parameters `yp, ypp : ℂ`.
3. `saddleRay_phase_bounds`: exponential phase decay, phase-difference stability, and local
   Gaussian quadratic approximation on $(0, R]$ with arbitrary error radii and cutoff $R$.
4. `saddleRay_volterra_diff_eval` and `saddleRay_volterra_diff_isLittleO`: quantitative and
   asymptotic (`Filter.atTop`) evaluations of $m_1(0) - m_2(0)$ isolating the leading Gaussian
   contribution
   $$\sigma_k \frac{\sqrt{\pi}}{2 (12s)^{1/4}}
     \bigl(2\sqrt{3s}(y_1 - y_2) - (y_1' - y_2')\bigr).$$

## References

- A. A. Kapaev, *Quasi-linear Stokes phenomenon for the Painlevé first equation*,
  J. Phys. A: Math. Gen. **37** (2004), no. 46, 11149–11167,
  DOI: `10.1088/0305-4470/37/46/005`.
- A. S. Fokas, A. R. Its, A. A. Kapaev, and V. Yu. Novokshenov,
  *Painlevé Transcendents: The Riemann–Hilbert Approach*,
  AMS Math. Surveys Monogr. **128** (2006).
-/

namespace PaperLib.Analysis.ODE.PainleveI

open Filter Topology MeasureTheory Set Asymptotics PaperLib.Analysis.PainleveI

/-- Derivative of `stokesU k y ζ` with respect to `y` when $e_k^{-1}(\zeta + 2y)$ lies in the
slit plane. -/
private lemma hasDerivAt_stokesU_y (k : ℤ) (ζ y₀ : ℂ)
    (hslit : (stokesDir k)⁻¹ * (ζ + 2 * y₀) ∈ Complex.slitPlane) :
    HasDerivAt (fun y : ℂ ↦ stokesU k y ζ)
      (2 * stokesU k y₀ ζ / (4 * (ζ + 2 * y₀))) y₀ := by
  set e := stokesDir k
  have hne_w : e⁻¹ * (ζ + 2 * y₀) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hne : ζ + 2 * y₀ ≠ 0 := fun h ↦ hne_w (by simp [h])
  have hlin : HasDerivAt (fun y : ℂ ↦ e⁻¹ * (ζ + 2 * y)) (e⁻¹ * 2) y₀ :=
    (by simpa using ((hasDerivAt_id y₀).const_mul (2 : ℂ)).const_add ζ :
      HasDerivAt (fun y : ℂ ↦ ζ + 2 * y) 2 y₀).const_mul e⁻¹
  have hcp := (hlin.cpow_const (c := (1 / 4 : ℂ)) hslit).const_mul (stokesUPref k)
  rw [show (fun y : ℂ ↦ stokesU k y ζ) =
      fun y : ℂ ↦ stokesUPref k * (e⁻¹ * (ζ + 2 * y)) ^ (1 / 4 : ℂ) from
    funext fun y ↦ stokesU_def k y ζ]
  refine hcp.congr_deriv ?_
  rw [stokesU_def, show (1 / 4 : ℂ) - 1 = (1 / 4 : ℂ) + (-1 : ℂ) by ring,
    Complex.cpow_add _ _ hne_w, Complex.cpow_neg_one]
  dsimp [e]; field_simp [stokesDir_ne_zero k, hne]

/-- At the saddle point $y = \lambda = s > 0$, $(u_k(s))^2 = \sqrt{3s}$ for $k \in \{0, 2\}$. -/
private lemma stokesU_sq_at_s {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ} (hs : 0 < s) :
    (stokesU k (s : ℂ) (s : ℂ)) ^ 2 = ((Real.sqrt (3 * s) : ℝ) : ℂ) := by
  have h0 : (stokesU 0 (s : ℂ) (s : ℂ)) ^ 2 = ((Real.sqrt (3 * s) : ℝ) : ℂ) := by
    rw [stokesU_def, stokesUPref_def, stokesDir_zero, inv_one, one_mul]
    simp only [Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul]
    rw [show (s : ℂ) + 2 * (s : ℂ) = ((3 * s : ℝ) : ℂ) by push_cast; ring, ← Complex.cpow_nat_mul,
      show ((2 : ℕ) : ℂ) * (1 / 4 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  rcases hk with rfl | rfl; · exact h0
  · rw [stokesU_two_eq_neg_zero hs (by rw [sub_self, norm_zero]; positivity), neg_sq, h0]

/-- Key algebraic identity $e_k^2 u_k(\gamma_k(r))^2 = (e_k^{-1}(\gamma_k(r) + 2y))^{1/2}$. -/
private lemma stokesDir_sq_mul_stokesU_sq (k : ℤ) (y ζ : ℂ) :
    (stokesDir k) ^ 2 * (stokesU k y ζ) ^ 2 = ((stokesDir k)⁻¹ * (ζ + 2 * y)) ^ (1 / 2 : ℂ) := by
  rw [stokesU_def, mul_pow, ← Complex.cpow_nat_mul,
    show ((2 : ℕ) : ℂ) * (1 / 4 : ℂ) = 1 / 2 by push_cast; ring, ← mul_assoc,
    mul_comm ((stokesDir k) ^ 2), stokesUPref_sq_mul_stokesDir_sq k, one_mul]

/-- Single-solution geometry and $u_k^2$ bounds along the saddle ray $\gamma_k(r) = s + r e_k$
for $k \in \{0, 2\}$, $s \ge 100$, and any $y$ in the unit neighborhood $\|y - s\| \le 1$. -/
public theorem saddleRay_u_bounds {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ}
    (hs : 100 ≤ s) {y : ℂ} (hy : ‖y - (s : ℂ)‖ ≤ 1) :
    let e := stokesDir k
    let γ : ℝ → ℂ := fun r ↦ (s : ℂ) + (r : ℂ) * e
    (∀ r ≥ 0, (1 / 5 : ℝ) * (s + r) ≤ ‖γ r + 2 * y‖ ∧
      ‖γ r + 2 * y‖ ≤ 4 * (s + r) ∧
      e⁻¹ * (γ r + 2 * y) ∈ Complex.slitPlane ∧
      (1 / 20 : ℝ) * Real.sqrt (s + r) ≤ ((e⁻¹ * (γ r + 2 * y)) ^ (1 / 2 : ℂ)).re) ∧
    (∀ r ≥ 0, (1 / 3 : ℝ) * Real.sqrt (s + r) ≤ ‖(stokesU k y (γ r)) ^ 2‖) ∧
    (∀ r ≥ 0, ‖(stokesU k y (γ r)) ^ 2‖ ≤ 2 * Real.sqrt (s + r)) ∧
    (∀ r ≥ 0, ‖(stokesU k y (γ r)) ^ 2 - ((Real.sqrt (3 * s) : ℝ) : ℂ)‖ ≤
      (10 * r + 20 * ‖y - (s : ℂ)‖) / Real.sqrt s) := by
  dsimp only; set e := stokesDir k; let γ : ℝ → ℂ := fun r ↦ (s : ℂ) + (r : ℂ) * e
  have hs_pos : (0 : ℝ) < s := by linarith only [hs]
  have hw : ∀ r ≥ 0, (1 / 5 : ℝ) * (s + r) ≤ ‖γ r + 2 * y‖ ∧ ‖γ r + 2 * y‖ ≤ 4 * (s + r) ∧
      e⁻¹ * (γ r + 2 * y) ∈ Complex.slitPlane ∧
      (1 / 20 : ℝ) * Real.sqrt (s + r) ≤ ((e⁻¹ * (γ r + 2 * y)) ^ (1 / 2 : ℂ)).re := fun r hr ↦ by
    have h := saddleRay_w_bounds hk hs hy hr; dsimp only at h
    rwa [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul] at h
  have hu_eq : ∀ r : ℝ, ‖(stokesU k y (γ r)) ^ 2‖ = Real.sqrt ‖γ r + 2 * y‖ := fun r ↦ by
    rw [norm_pow, norm_stokesU, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  refine ⟨hw, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [hu_eq, Real.le_sqrt (by positivity) (norm_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith only [hs_pos, hr])]
    have h1 := (hw r hr).1; dsimp [γ] at h1; nlinarith only [h1, hs, hr]
  · rw [hu_eq]; exact (Real.sqrt_le_sqrt (hw r hr).2.1).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num])
  · have hwy := saddleRay_w_bounds hk hs hy hr
    have hws := saddleRay_w_bounds hk hs (y := (s : ℂ))
      (by rw [sub_self, norm_zero]; norm_num) le_rfl
    have hne_y : γ r + 2 * y ≠ 0 := fun h0 ↦ by
      have h := (hw r hr).1; rw [h0, norm_zero] at h; linarith only [hs_pos, hr, h]
    have h4 : (stokesU k y (γ r)) ^ 4 - (((Real.sqrt (3 * s) : ℝ) : ℂ)) ^ 2 =
        (r : ℂ) * e + 2 * (y - (s : ℂ)) := by
      rw [stokesU_pow_four k hne_y, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      dsimp [γ]; push_cast; ring
    have hsum_lo : (1 / 10 : ℝ) * Real.sqrt s ≤
        ‖(stokesU k y (γ r)) ^ 2 + ((Real.sqrt (3 * s) : ℝ) : ℂ)‖ := by
      rw [show ‖(stokesU k y (γ r)) ^ 2 + ((Real.sqrt (3 * s) : ℝ) : ℂ)‖ =
          ‖(e⁻¹ * (γ r + 2 * y)) ^ (1 / 2 : ℂ) +
            (e⁻¹ * ((s : ℂ) + (0 : ℂ) * e + 2 * (s : ℂ))) ^ (1 / 2 : ℂ)‖ by
        rw [← stokesU_sq_at_s hk hs_pos, ← stokesDir_sq_mul_stokesU_sq k y (γ r),
          show (s : ℂ) + (0 : ℂ) * e + 2 * (s : ℂ) = (s : ℂ) + 2 * (s : ℂ) by ring,
          ← stokesDir_sq_mul_stokesU_sq k (s : ℂ) (s : ℂ), ← mul_add, norm_mul, norm_pow,
          norm_stokesDir, one_pow, one_mul]]
      refine le_trans ?_ (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
      rw [Complex.add_re]
      have h1 := le_trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith only [hr] : s ≤ s + r)) (by norm_num)) hwy.2.2.2
      linarith only [h1, show (1 / 20 : ℝ) * Real.sqrt s ≤
        ((e⁻¹ * ((s : ℂ) + (0 : ℂ) * e + 2 * (s : ℂ))) ^ (1 / 2 : ℂ)).re from by
          simpa using hws.2.2.2]
    have hsum_ne : (stokesU k y (γ r)) ^ 2 + ((Real.sqrt (3 * s) : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
      have hsq_pos := Real.sqrt_pos.mpr hs_pos; rw [h0, norm_zero] at hsum_lo
      linarith only [hsq_pos, hsum_lo]
    rw [show (stokesU k y (γ r)) ^ 2 - ((Real.sqrt (3 * s) : ℝ) : ℂ) =
        ((r : ℂ) * e + 2 * (y - (s : ℂ))) /
          ((stokesU k y (γ r)) ^ 2 + ((Real.sqrt (3 * s) : ℝ) : ℂ)) by
      rw [eq_div_iff hsum_ne]; linear_combination h4, norm_div]
    have hnum : ‖(r : ℂ) * e + 2 * (y - (s : ℂ))‖ ≤ r + 2 * ‖y - (s : ℂ)‖ := le_trans
      (norm_add_le _ _) (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
        norm_stokesDir, mul_one, norm_mul, Complex.norm_ofNat])
    exact (div_le_div₀ (by positivity) hnum (by positivity) hsum_lo).trans_eq (by ring)

/-- Pointwise norm bound on the gauge off-diagonal entries `laxQPlus` and `laxQMinus` along the
saddle ray $\gamma_k(r) = s + r e_k$ for $k \in \{0, 2\}$, $s \ge 100$, $\|y - s\| \le 1$, and
arbitrary parameters `yp ypp : ℂ`. -/
public theorem saddleRay_q_norm_le {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ}
    (hs : 100 ≤ s) {y yp ypp : ℂ} (hy : ‖y - (s : ℂ)‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    let e := stokesDir k
    let γ : ℂ := (s : ℂ) + (r : ℂ) * e
    ‖e * laxQPlus y yp ypp (stokesU k y γ) γ‖ ≤
        ‖yp‖ + (3 / 2 : ℝ) * ‖ypp‖ / Real.sqrt s + 5 / (4 * s) ∧
      ‖e * laxQMinus y yp ypp (stokesU k y γ) γ‖ ≤
        ‖yp‖ + (3 / 2 : ℝ) * ‖ypp‖ / Real.sqrt s + 5 / (4 * s) := by
  dsimp only
  set e := stokesDir k; set γ : ℂ := (s : ℂ) + (r : ℂ) * e
  have hs_pos : (0 : ℝ) < s := by linarith only [hs]
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  obtain ⟨hw, hu2_lo, _, _⟩ := saddleRay_u_bounds hk hs hy
  have hu_lo : (1 / 3 : ℝ) * Real.sqrt s ≤ ‖(stokesU k y γ) ^ 2‖ :=
    le_trans (by gcongr; linarith only [hr]) (hu2_lo r hr)
  have hterm2 : ‖ypp / (2 * (stokesU k y γ) ^ 2)‖ ≤ (3 / 2 : ℝ) * ‖ypp‖ / Real.sqrt s := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (by linarith only [hu_lo] : 2 * ((1 / 3 : ℝ) * Real.sqrt s) ≤
        2 * ‖(stokesU k y γ) ^ 2‖)).trans_eq (by ring)
  have hterm3 : ‖(1 : ℂ) / (4 * (γ + 2 * y))‖ ≤ 5 / (4 * s) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    have hw1 := (hw r hr).1; dsimp only at hw1
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by linarith only [hw1, hr] : 4 * ((1 / 5 : ℝ) * s) ≤ 4 * ‖γ + 2 * y‖)).trans_eq (by ring)
  constructor
  · rw [norm_mul, norm_stokesDir, one_mul, laxQPlus_def]
    linarith only [norm_sub_le (yp - ypp / (2 * (stokesU k y γ) ^ 2)) (1 / (4 * (γ + 2 * y))),
      norm_sub_le yp (ypp / (2 * (stokesU k y γ) ^ 2)), hterm2, hterm3]
  · rw [norm_mul, norm_stokesDir, one_mul, laxQMinus_def]
    linarith only [norm_sub_le (yp + ypp / (2 * (stokesU k y γ) ^ 2)) (1 / (4 * (γ + 2 * y))),
      norm_add_le yp (ypp / (2 * (stokesU k y γ) ^ 2)), hterm2, hterm3]

/-- Pointwise difference and leading-order linear perturbation bounds for the gauge coefficients
along the saddle ray $\gamma_k(r) = s + r e_k$ for $k \in \{0, 2\}$, $s \ge 100$,
$\|y_j - s\| \le 1$, and arbitrary parameters `yp₁ yp₂ ypp₁ ypp₂ : ℂ`. -/
public theorem saddleRay_q_bounds {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ}
    (hs : 100 ≤ s) {y₁ y₂ yp₁ yp₂ ypp₁ ypp₂ : ℂ}
    (hy₁ : ‖y₁ - (s : ℂ)‖ ≤ 1) (hy₂ : ‖y₂ - (s : ℂ)‖ ≤ 1) :
    let e := stokesDir k
    let γ : ℝ → ℂ := fun r ↦ (s : ℂ) + (r : ℂ) * e
    let q₁₁ : ℝ → ℂ := fun r ↦ e * laxQPlus y₁ yp₁ ypp₁ (stokesU k y₁ (γ r)) (γ r)
    let q₁₂ : ℝ → ℂ := fun r ↦ e * laxQPlus y₂ yp₂ ypp₂ (stokesU k y₂ (γ r)) (γ r)
    let q₂₁ : ℝ → ℂ := fun r ↦ e * laxQMinus y₁ yp₁ ypp₁ (stokesU k y₁ (γ r)) (γ r)
    let q₂₂ : ℝ → ℂ := fun r ↦ e * laxQMinus y₂ yp₂ ypp₂ (stokesU k y₂ (γ r)) (γ r)
    let qLead : ℂ := e * ((yp₁ - yp₂) - ((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂))
    let Δpp : ℝ := ‖(ypp₁ - ypp₂) - ((12 * s : ℝ) : ℂ) * (y₁ - y₂)‖
    (∀ r ≥ 0,
      ‖q₁₁ r - q₁₂ r‖ ≤ ‖yp₁ - yp₂‖ +
        (18 * Real.sqrt s + 90 * ‖ypp₂‖ / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * ‖y₁ - y₂‖ +
        (3 / 2 : ℝ) * Δpp / Real.sqrt s ∧
      ‖q₂₁ r - q₂₂ r‖ ≤ ‖yp₁ - yp₂‖ +
        (18 * Real.sqrt s + 90 * ‖ypp₂‖ / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * ‖y₁ - y₂‖ +
        (3 / 2 : ℝ) * Δpp / Real.sqrt s) ∧
    (∀ t ≥ 0,
      ‖(q₁₁ t - q₁₂ t) - qLead‖ ≤
        ((180 * t + 360 * ‖y₁ - (s : ℂ)‖) / Real.sqrt s +
          90 * ‖ypp₂‖ / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * ‖y₁ - y₂‖ +
        (3 / 2 : ℝ) * Δpp / Real.sqrt s) := by
  dsimp only
  set e := stokesDir k; let γ : ℝ → ℂ := fun r ↦ (s : ℂ) + (r : ℂ) * e
  let u₁ : ℝ → ℂ := fun r ↦ stokesU k y₁ (γ r); let u₂ : ℝ → ℂ := fun r ↦ stokesU k y₂ (γ r)
  let q₁₁ : ℝ → ℂ := fun r ↦ e * laxQPlus y₁ yp₁ ypp₁ (u₁ r) (γ r)
  let q₁₂ : ℝ → ℂ := fun r ↦ e * laxQPlus y₂ yp₂ ypp₂ (u₂ r) (γ r)
  let q₂₁ : ℝ → ℂ := fun r ↦ e * laxQMinus y₁ yp₁ ypp₁ (u₁ r) (γ r)
  let q₂₂ : ℝ → ℂ := fun r ↦ e * laxQMinus y₂ yp₂ ypp₂ (u₂ r) (γ r)
  set qLead : ℂ := e * ((yp₁ - yp₂) - ((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂))
  set Δpp : ℝ := ‖(ypp₁ - ypp₂) - ((12 * s : ℝ) : ℂ) * (y₁ - y₂)‖
  have hs_pos : (0 : ℝ) < s := by linarith only [hs]
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  obtain ⟨hw₁, hu₁_sq_lo, _, hu₁_sub_3s⟩ := saddleRay_u_bounds hk hs hy₁
  obtain ⟨hw₂, hu₂_sq_lo, _, _⟩ := saddleRay_u_bounds hk hs hy₂
  have hu1_lo : ∀ r ≥ 0, (1 / 3 : ℝ) * Real.sqrt s ≤ ‖(u₁ r) ^ 2‖ := fun r hr ↦
    le_trans (by gcongr; linarith only [hr]) (hu₁_sq_lo r hr)
  have hu2_lo : ∀ r ≥ 0, (1 / 3 : ℝ) * Real.sqrt s ≤ ‖(u₂ r) ^ 2‖ := fun r hr ↦
    le_trans (by gcongr; linarith only [hr]) (hu₂_sq_lo r hr)
  have hu1_ne : ∀ r ≥ 0, u₁ r ≠ 0 := fun r hr h0 ↦ by
    have h := hu1_lo r hr; rw [h0, zero_pow two_ne_zero, norm_zero] at h; linarith only [hsq_pos, h]
  have hu_sq_sub : ∀ r ≥ 0, ‖(u₁ r) ^ 2 - (u₂ r) ^ 2‖ ≤ 20 * ‖y₁ - y₂‖ / Real.sqrt (s + r) :=
    fun r hr ↦ by
      have hne1 : γ r + 2 * y₁ ≠ 0 := fun h0 ↦ by
        have h := (hw₁ r hr).1; rw [h0, norm_zero] at h; linarith only [hs_pos, hr, h]
      have hne2 : γ r + 2 * y₂ ≠ 0 := fun h0 ↦ by
        have h := (hw₂ r hr).1; rw [h0, norm_zero] at h; linarith only [hs_pos, hr, h]
      have h4 : (u₁ r) ^ 4 - (u₂ r) ^ 4 = 2 * (y₁ - y₂) := by
        rw [stokesU_pow_four k hne1, stokesU_pow_four k hne2]; ring
      have hsum_lo : (1 / 10 : ℝ) * Real.sqrt (s + r) ≤ ‖(u₁ r) ^ 2 + (u₂ r) ^ 2‖ := by
        rw [show ‖(u₁ r) ^ 2 + (u₂ r) ^ 2‖ = ‖(e⁻¹ * (γ r + 2 * y₁)) ^ (1 / 2 : ℂ) +
            (e⁻¹ * (γ r + 2 * y₂)) ^ (1 / 2 : ℂ)‖ by
          rw [← stokesDir_sq_mul_stokesU_sq, ← stokesDir_sq_mul_stokesU_sq, ← mul_add, norm_mul,
            norm_pow, norm_stokesDir, one_pow, one_mul]]
        refine le_trans ?_ (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
        rw [Complex.add_re]; linarith only [(hw₁ r hr).2.2.2, (hw₂ r hr).2.2.2]
      have hsum_ne : (u₁ r) ^ 2 + (u₂ r) ^ 2 ≠ 0 := fun h0 ↦ by
        have h := Real.sqrt_pos.mpr (by linarith only [hs_pos, hr] : 0 < s + r)
        rw [h0, norm_zero] at hsum_lo; linarith only [h, hsum_lo]
      rw [show (u₁ r) ^ 2 - (u₂ r) ^ 2 = 2 * (y₁ - y₂) / ((u₁ r) ^ 2 + (u₂ r) ^ 2) by
        rw [eq_div_iff hsum_ne]; linear_combination h4, norm_div, norm_mul, Complex.norm_ofNat]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hsum_lo).trans_eq (by ring)
  have hpiece_u : ∀ r ≥ 0, ‖ypp₂ / (2 * (u₁ r) ^ 2) - ypp₂ / (2 * (u₂ r) ^ 2)‖ ≤
      (90 * ‖ypp₂‖ / s ^ (3 / 2 : ℝ)) * ‖y₁ - y₂‖ := fun r hr ↦ by
    have hu2_ne : u₂ r ≠ 0 := fun h0 ↦ by
      have h := hu2_lo r hr; rw [h0, zero_pow two_ne_zero, norm_zero] at h
      linarith only [hsq_pos, h]
    rw [show ypp₂ / (2 * (u₁ r) ^ 2) - ypp₂ / (2 * (u₂ r) ^ 2) =
        ypp₂ * ((u₂ r) ^ 2 - (u₁ r) ^ 2) / (2 * (u₁ r) ^ 2 * (u₂ r) ^ 2) by
      field_simp [hu1_ne r hr, hu2_ne], norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      norm_sub_rev ((u₂ r) ^ 2) ((u₁ r) ^ 2)]
    have hsq_sr : Real.sqrt s ≤ Real.sqrt (s + r) := Real.sqrt_le_sqrt (by linarith only [hr])
    have hs32 : s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hden : (2 / 9 : ℝ) * s ≤ 2 * ‖(u₁ r) ^ 2‖ * ‖(u₂ r) ^ 2‖ :=
      (show (2 / 9 : ℝ) * s = 2 * ((1 / 3 : ℝ) * Real.sqrt s) * ((1 / 3 : ℝ) * Real.sqrt s) by
        nlinarith only [Real.mul_self_sqrt hs_pos.le]) ▸
        (by gcongr <;> [exact hu1_lo r hr; exact hu2_lo r hr])
    exact (by gcongr; exact le_trans (hu_sq_sub r hr) (by gcongr) :
      _ ≤ ‖ypp₂‖ * (20 * ‖y₁ - y₂‖ / Real.sqrt s) / ((2 / 9 : ℝ) * s)).trans_eq
      (by rw [hs32]; field_simp [hs_pos.ne', hsq_pos.ne']; ring)
  have hpiece_pole : ∀ r ≥ 0,
      ‖(1 : ℂ) / (4 * (γ r + 2 * y₁)) - 1 / (4 * (γ r + 2 * y₂))‖ ≤
        (25 / (2 * s ^ 2)) * ‖y₁ - y₂‖ := fun r hr ↦ by
    have h1_lo : (1 / 5 : ℝ) * s ≤ ‖γ r + 2 * y₁‖ := by linarith only [(hw₁ r hr).1, hr]
    have h2_lo : (1 / 5 : ℝ) * s ≤ ‖γ r + 2 * y₂‖ := by linarith only [(hw₂ r hr).1, hr]
    have h1_ne : γ r + 2 * y₁ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at h1_lo; linarith only [hs_pos, h1_lo]
    have h2_ne : γ r + 2 * y₂ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at h2_lo; linarith only [hs_pos, h2_lo]
    rw [show (1 : ℂ) / (4 * (γ r + 2 * y₁)) - 1 / (4 * (γ r + 2 * y₂)) =
        2 * (y₂ - y₁) / (4 * (γ r + 2 * y₁) * (γ r + 2 * y₂)) by field_simp [h1_ne, h2_ne]; ring,
      norm_div, norm_mul, Complex.norm_ofNat, norm_sub_rev, norm_mul, norm_mul, Complex.norm_ofNat]
    exact (by gcongr : _ ≤ 2 * ‖y₁ - y₂‖ / (4 * ((1 / 5 : ℝ) * s) * ((1 / 5 : ℝ) * s))).trans_eq
      (by field_simp [hs_pos.ne']; ring)
  constructor
  · intro r hr
    have hdypp_le : ‖ypp₁ - ypp₂‖ ≤ 12 * s * ‖y₁ - y₂‖ + Δpp := by
      have htri := norm_add_le (((12 * s : ℝ) : ℂ) * (y₁ - y₂))
        ((ypp₁ - ypp₂) - ((12 * s : ℝ) : ℂ) * (y₁ - y₂))
      rwa [add_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at htri
    have hterm_ypp : ‖(ypp₁ - ypp₂) / (2 * (u₁ r) ^ 2)‖ ≤
        18 * Real.sqrt s * ‖y₁ - y₂‖ + (3 / 2 : ℝ) * Δpp / Real.sqrt s := by
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      exact (by gcongr; exact hu1_lo r hr :
        _ ≤ (12 * s * ‖y₁ - y₂‖ + Δpp) / (2 * ((1 / 3 : ℝ) * Real.sqrt s))).trans_eq (by
        rw [show (12 * s * ‖y₁ - y₂‖ + Δpp) / (2 * ((1 / 3 : ℝ) * Real.sqrt s)) =
          18 * (s / Real.sqrt s) * ‖y₁ - y₂‖ + (3 / 2 : ℝ) * Δpp / Real.sqrt s by ring,
          Real.div_sqrt])
    constructor
    · rw [show q₁₁ r - q₁₂ r = e * ((yp₁ - yp₂) - (ypp₁ - ypp₂) / (2 * (u₁ r) ^ 2) -
          (ypp₂ / (2 * (u₁ r) ^ 2) - ypp₂ / (2 * (u₂ r) ^ 2)) -
          (1 / (4 * (γ r + 2 * y₁)) - 1 / (4 * (γ r + 2 * y₂)))) by
        dsimp [q₁₁, q₁₂]; rw [laxQPlus_def, laxQPlus_def]; ring, norm_mul, norm_stokesDir, one_mul]
      linarith only [norm_sub_le ((yp₁ - yp₂) - (ypp₁ - ypp₂) / (2 * (u₁ r) ^ 2) -
          (ypp₂ / (2 * (u₁ r) ^ 2) - ypp₂ / (2 * (u₂ r) ^ 2))) (1 / (4 * (γ r + 2 * y₁)) -
          1 / (4 * (γ r + 2 * y₂))), norm_sub_le ((yp₁ - yp₂) - (ypp₁ - ypp₂) / (2 * (u₁ r) ^ 2))
          (ypp₂ / (2 * (u₁ r) ^ 2) - ypp₂ / (2 * (u₂ r) ^ 2)), norm_sub_le (yp₁ - yp₂)
          ((ypp₁ - ypp₂) / (2 * (u₁ r) ^ 2)), hterm_ypp, hpiece_u r hr, hpiece_pole r hr]
    · rw [show q₂₁ r - q₂₂ r = e * ((yp₁ - yp₂) + (ypp₁ - ypp₂) / (2 * (u₁ r) ^ 2) +
          (ypp₂ / (2 * (u₁ r) ^ 2) - ypp₂ / (2 * (u₂ r) ^ 2)) -
          (1 / (4 * (γ r + 2 * y₁)) - 1 / (4 * (γ r + 2 * y₂)))) by
        dsimp [q₂₁, q₂₂]; rw [laxQMinus_def, laxQMinus_def]; ring,
        norm_mul, norm_stokesDir, one_mul]
      linarith only [norm_sub_le ((yp₁ - yp₂) + (ypp₁ - ypp₂) / (2 * (u₁ r) ^ 2) +
          (ypp₂ / (2 * (u₁ r) ^ 2) - ypp₂ / (2 * (u₂ r) ^ 2))) (1 / (4 * (γ r + 2 * y₁)) -
          1 / (4 * (γ r + 2 * y₂))), norm_add_le ((yp₁ - yp₂) + (ypp₁ - ypp₂) / (2 * (u₁ r) ^ 2))
          (ypp₂ / (2 * (u₁ r) ^ 2) - ypp₂ / (2 * (u₂ r) ^ 2)), norm_add_le (yp₁ - yp₂)
          ((ypp₁ - ypp₂) / (2 * (u₁ r) ^ 2)), hterm_ypp, hpiece_u r hr, hpiece_pole r hr]
  · intro t ht
    have hsq3_ne : ((Real.sqrt (3 * s) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have h12s : ((2 * Real.sqrt (3 * s) : ℝ) : ℂ) =
        ((12 * s : ℝ) : ℂ) / (2 * ((Real.sqrt (3 * s) : ℝ) : ℂ)) := by
      exact_mod_cast (show 2 * Real.sqrt (3 * s) = 12 * s / (2 * Real.sqrt (3 * s)) by
        rw [eq_div_iff (by positivity), show (2 * Real.sqrt (3 * s)) * (2 * Real.sqrt (3 * s)) =
          4 * (Real.sqrt (3 * s)) ^ 2 by ring, Real.sq_sqrt (by positivity)]; ring)
    have hmain_id : ((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) -
        (ypp₁ - ypp₂) / (2 * (u₁ t) ^ 2) =
        (((12 * s : ℝ) : ℂ) * (y₁ - y₂) - (ypp₁ - ypp₂)) / (2 * (u₁ t) ^ 2) +
          ((12 * s : ℝ) : ℂ) * (y₁ - y₂) * ((u₁ t) ^ 2 - ((Real.sqrt (3 * s) : ℝ) : ℂ)) /
            (2 * (u₁ t) ^ 2 * ((Real.sqrt (3 * s) : ℝ) : ℂ)) := by
      have h2u : 2 * (u₁ t) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu1_ne t ht))
      have h2r : 2 * ((Real.sqrt (3 * s) : ℝ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hsq3_ne
      have h2ur : 2 * (u₁ t) ^ 2 * ((Real.sqrt (3 * s) : ℝ) : ℂ) ≠ 0 := mul_ne_zero h2u hsq3_ne
      rw [h12s, div_mul_eq_mul_div, div_sub_div _ _ h2r h2u, div_add_div _ _ h2u h2ur,
        div_eq_div_iff (mul_ne_zero h2r h2u) (mul_ne_zero h2u h2ur)]; ring
    have hp_a : ‖(((12 * s : ℝ) : ℂ) * (y₁ - y₂) - (ypp₁ - ypp₂)) / (2 * (u₁ t) ^ 2)‖ ≤
        (3 / 2 : ℝ) * Δpp / Real.sqrt s := by
      rw [norm_div, norm_sub_rev, norm_mul, Complex.norm_ofNat]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (by linarith only [hu1_lo t ht] :
          2 * ((1 / 3 : ℝ) * Real.sqrt s) ≤ 2 * ‖(u₁ t) ^ 2‖)).trans_eq (by ring)
    have hp_b : ‖((12 * s : ℝ) : ℂ) * (y₁ - y₂) * ((u₁ t) ^ 2 - ((Real.sqrt (3 * s) : ℝ) : ℂ)) /
        (2 * (u₁ t) ^ 2 * ((Real.sqrt (3 * s) : ℝ) : ℂ))‖ ≤
        ((180 * t + 360 * ‖y₁ - (s : ℂ)‖) / Real.sqrt s) * ‖y₁ - y₂‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsq3 : Real.sqrt s ≤ Real.sqrt (3 * s) := Real.sqrt_le_sqrt (by linarith only [hs_pos])
      exact (by gcongr <;> [exact hu₁_sub_3s t ht; exact hu1_lo t ht] :
        _ ≤ 12 * s * ‖y₁ - y₂‖ * ((10 * t + 20 * ‖y₁ - (s : ℂ)‖) / Real.sqrt s) /
          (2 * ((1 / 3 : ℝ) * Real.sqrt s) * Real.sqrt s)).trans_eq (by
        rw [show 2 * ((1 / 3 : ℝ) * Real.sqrt s) * Real.sqrt s =
          (2 / 3 : ℝ) * (Real.sqrt s) ^ 2 by ring, Real.sq_sqrt hs_pos.le]
        field_simp [hs_pos.ne', hsq_pos.ne']; ring)
    rw [show (q₁₁ t - q₁₂ t) - qLead =
        e * (((((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) - (ypp₁ - ypp₂) / (2 * (u₁ t) ^ 2)) -
          (ypp₂ / (2 * (u₁ t) ^ 2) - ypp₂ / (2 * (u₂ t) ^ 2))) -
          (1 / (4 * (γ t + 2 * y₁)) - 1 / (4 * (γ t + 2 * y₂)))) by
      dsimp [q₁₁, q₁₂, qLead]; rw [laxQPlus_def, laxQPlus_def]; ring,
      norm_mul, norm_stokesDir, one_mul]
    have htri3 := (le_trans (norm_add_le _ _) (add_le_add hp_a hp_b)).trans_eq (add_comm _ _)
    rw [← hmain_id] at htri3
    linarith only [norm_sub_le ((((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) -
        (ypp₁ - ypp₂) / (2 * (u₁ t) ^ 2)) - (ypp₂ / (2 * (u₁ t) ^ 2) - ypp₂ / (2 * (u₂ t) ^ 2)))
      (1 / (4 * (γ t + 2 * y₁)) - 1 / (4 * (γ t + 2 * y₂))),
      norm_sub_le (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) -
        (ypp₁ - ypp₂) / (2 * (u₁ t) ^ 2)) (ypp₂ / (2 * (u₁ t) ^ 2) - ypp₂ / (2 * (u₂ t) ^ 2)),
      htri3, hpiece_u t ht, hpiece_pole t ht]

/-- Integrated phase difference bound along $\gamma_k(r) = s + r e_k$ for $s \ge 100$ and
general error radii `ρy ≤ 1/80` and `ρypp ≥ 0` satisfying the parabolic threshold condition. -/
private lemma saddleRay_phase_re_sub_le_of_radius {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ}
    (hs : 100 ≤ s) {x y : ℂ} {ρy ρypp : ℝ}
    (hρy_le : ρy ≤ 1 / 80) (hρypp_nn : 0 ≤ ρypp)
    (hc₀ : (4 * Real.sqrt (2 * s) * ρy + (3 / 2 : ℝ) * ρypp / Real.sqrt s) ^ 2 ≤
      (1 / 40 : ℝ) * Real.sqrt s)
    (hy : ‖y - (s : ℂ)‖ ≤ ρy) (hypp : ‖6 * y ^ 2 - x‖ ≤ ρypp)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    let e := stokesDir k
    let φ : ℝ → ℂ := fun τ ↦
      laxPhase y (6 * y ^ 2 - x) (stokesU k y ((s : ℂ) + (τ : ℂ) * e)) ((s : ℂ) + (τ : ℂ) * e)
    2 * ((φ r).re - (φ t).re) ≤ 1 - (1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2) := by
  dsimp only
  set e := stokesDir k; let γ : ℝ → ℂ := fun τ ↦ (s : ℂ) + (τ : ℂ) * e
  let φ : ℝ → ℂ := fun τ ↦ laxPhase y (6 * y ^ 2 - x) (stokesU k y (γ τ)) (γ τ)
  set c₀ : ℝ := 4 * Real.sqrt (2 * s) * ρy + (3 / 2 : ℝ) * ρypp / Real.sqrt s
  have hs_pos : (0 : ℝ) < s := by linarith only [hs]
  have hy1 : ‖y - (s : ℂ)‖ ≤ 1 := le_trans hy (by linarith only [hρy_le])
  have hγ_d : ∀ τ : ℝ, HasDerivAt γ e τ := fun τ ↦ by
    simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const e).const_add (s : ℂ)
  have hφ_re_d : ∀ τ ≥ 0, HasDerivAt (fun ξ ↦ (φ ξ).re)
      (e * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y (γ τ)) (γ τ)).re τ := fun τ hτ ↦ by
    have hw := saddleRay_w_bounds hk hs hy1 hτ
    have hγ2y_ne : γ τ + 2 * y ≠ 0 := fun h0 ↦ by
      have h1 := hw.1; rw [h0, mul_zero, norm_zero] at h1; linarith only [hs, hτ, h1]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_laxPhase_lambda
      (y := y) (ypp := 6 * y ^ 2 - x) (γ := γ) (u := fun ξ ↦ stokesU k y (γ ξ))
      (stokesU_ne_zero k hγ2y_ne) (stokesU_pow_four k hγ2y_ne) (hγ_d τ)
      (hasDerivAt_stokesU_comp k y (hγ_d τ) hw.2.2.1))
  have hderiv_ge : ∀ τ ≥ 0, (1 / 20 : ℝ) * τ * Real.sqrt (s + τ) - c₀ ≤
      (e * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y (γ τ)) (γ τ)).re := fun τ hτ ↦ by
    set u := stokesU k y (γ τ); set w := e⁻¹ * (γ τ + 2 * y)
    have hw := saddleRay_w_bounds hk hs hy1 hτ
    rw [show e * laxPhaseDeriv y (6 * y ^ 2 - x) u (γ τ) =
        2 * (τ : ℂ) * (w ^ (1 / 2 : ℂ)) + 2 * e * u ^ 2 * ((s : ℂ) - y) +
          e * (6 * y ^ 2 - x) / (2 * u ^ 2) by
      rw [laxPhaseDeriv_def, show γ τ - y = (τ : ℂ) * e + ((s : ℂ) - y) by dsimp [γ]; ring,
        ← stokesDir_sq_mul_stokesU_sq k y (γ τ)]; ring, Complex.add_re, Complex.add_re]
    have hmain_re : (1 / 10 : ℝ) * τ * Real.sqrt (s + τ) ≤
        (2 * (τ : ℂ) * w ^ (1 / 2 : ℂ)).re := by
      rw [show (2 : ℂ) * (τ : ℂ) = ((2 * τ : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
      nlinarith only [hw.2.2.2, hτ]
    have hu2_norm : ‖u ^ 2‖ = Real.sqrt ‖w‖ := by
      have hγ2y : ‖γ τ + 2 * y‖ = ‖w‖ := by
        dsimp [w]; rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul]
      rw [norm_pow, norm_stokesU, hγ2y, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have herr1 : ‖2 * e * u ^ 2 * ((s : ℂ) - y)‖ ≤ 4 * Real.sqrt (s + τ) * ρy := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_stokesDir, mul_one, hu2_norm,
        norm_sub_rev]
      have hsq : Real.sqrt ‖w‖ ≤ 2 * Real.sqrt (s + τ) := (Real.sqrt_le_sqrt hw.2.1).trans_eq
        (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num])
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hy (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have herr2 : ‖e * (6 * y ^ 2 - x) / (2 * u ^ 2)‖ ≤ (3 / 2 : ℝ) * ρypp / Real.sqrt s := by
      rw [norm_div, norm_mul, norm_stokesDir, one_mul, norm_mul, Complex.norm_ofNat, hu2_norm]
      have h2 : (1 / 3 : ℝ) * Real.sqrt s ≤ Real.sqrt ‖w‖ := by
        rw [Real.le_sqrt (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt hs_pos.le]
        linarith only [hw.1, hτ, hs_pos]
      exact (div_le_div₀ hρypp_nn hypp (by positivity)
        (by linarith only [h2] : (2 / 3 : ℝ) * Real.sqrt s ≤ 2 * Real.sqrt ‖w‖)).trans_eq (by ring)
    have hre1 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) herr1)).1
    have hre2 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) herr2)).1
    have hρy_nn : 0 ≤ ρy := le_trans (norm_nonneg _) hy
    rcases le_or_gt τ 1 with hle | hgt
    · have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (by linarith only [hle, hs] : s + τ ≤ 2 * s)) (by norm_num : (0 : ℝ) ≤ 4)) hρy_nn
      dsimp [c₀]; linarith only [hmain_re, hre1, hre2, hbd,
        show 0 ≤ (1 / 20 : ℝ) * τ * Real.sqrt (s + τ) by positivity]
    · have hbd : 4 * Real.sqrt (s + τ) * ρy ≤ (1 / 20 : ℝ) * τ * Real.sqrt (s + τ) := by
        nlinarith only [hρy_le, hgt, Real.sqrt_nonneg (s + τ)]
      dsimp [c₀]; linarith only [hmain_re, hre1, hre2, hbd,
        show 0 ≤ 4 * Real.sqrt (2 * s) * ρy by positivity]
  let g : ℝ → ℝ := fun τ ↦ (φ τ).re - ((1 / 40 : ℝ) * Real.sqrt (s + r) * τ ^ 2 - c₀ * τ)
  have hg_d : ∀ τ ≥ 0, HasDerivAt g ((e * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y (γ τ))
      (γ τ)).re - ((1 / 20 : ℝ) * Real.sqrt (s + r) * τ - c₀)) τ := fun τ hτ ↦
    ((hφ_re_d τ hτ).sub (((hasDerivAt_pow 2 τ).const_mul ((1 / 40 : ℝ) * Real.sqrt (s + r))).sub
      ((hasDerivAt_id τ).const_mul c₀))).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Icc r t) := monotoneOn_of_deriv_nonneg (convex_Icc r t)
    (fun τ hτ ↦ (hg_d τ (le_trans hr hτ.1)).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hg_d τ
      (le_trans hr (interior_subset hτ).1)).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ by
      have h1 : r ≤ τ := (interior_subset hτ).1; rw [(hg_d τ (le_trans hr h1)).deriv]
      have hsq := Real.sqrt_le_sqrt (by linarith only [h1] : s + r ≤ s + τ)
      nlinarith only [hderiv_ge τ (le_trans hr h1), hsq, hr, h1])
  have hge := hg_mono (left_mem_Icc.mpr hrt) (right_mem_Icc.mpr hrt) hrt; dsimp [g] at hge
  have hc₀_le_a := le_trans hc₀ (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith only [hr] : s ≤ s + r)) (by norm_num))
  have ha_pos : 0 < (1 / 40 : ℝ) * Real.sqrt (s + r) := by positivity
  have hcu : c₀ * (t - r) ≤ 1 / 2 + (1 / 40 : ℝ) * Real.sqrt (s + r) * (t - r) ^ 2 / 2 := by
    nlinarith only [sq_nonneg ((1 / 40 : ℝ) * Real.sqrt (s + r) * (t - r) - c₀), hc₀_le_a, ha_pos]
  nlinarith only [hge, hcu, show (t - r) ^ 2 ≤ t ^ 2 - r ^ 2 by nlinarith only [hr, hrt], ha_pos]

/-- Phase exponential bounds, phase-difference stability, and local Gaussian quadratic
approximation along the saddle ray $\gamma_k(r) = s + r e_k$ for $s \ge 100$ and parameterized
error radii `ρy`, `ρypp` and cutoff `R ∈ (0, s]`. -/
public theorem saddleRay_phase_bounds {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ}
    (hs : 100 ≤ s) {x y₁ y₂ : ℂ} {ρy ρypp R : ℝ}
    (hρy_nn : 0 ≤ ρy) (hρy_le : ρy ≤ 1 / 80) (hρypp_nn : 0 ≤ ρypp)
    (hc₀ : (4 * Real.sqrt (2 * s) * ρy + (3 / 2 : ℝ) * ρypp / Real.sqrt s) ^ 2 ≤
      (1 / 40 : ℝ) * Real.sqrt s)
    (hy₁ : ‖y₁ - (s : ℂ)‖ ≤ ρy) (hy₂ : ‖y₂ - (s : ℂ)‖ ≤ ρy)
    (hypp₂ : ‖6 * y₂ ^ 2 - x‖ ≤ ρypp)
    (hΔ : 8 * (3 * ρypp / Real.sqrt s + 108 * Real.sqrt s * ρy) * ρy ≤ 1)
    (hR_pos : 0 < R) (hR_le : R ≤ s)
    (hH_le1 : R * (40 * R ^ 2 / Real.sqrt s +
      (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * ρy + 3 * ρypp / Real.sqrt s) ≤ 1) :
    let e := stokesDir k
    let γ : ℝ → ℂ := fun r ↦ (s : ℂ) + (r : ℂ) * e
    let φ₁ : ℝ → ℂ := fun r ↦ laxPhase y₁ (6 * y₁ ^ 2 - x) (stokesU k y₁ (γ r)) (γ r)
    let φ₂ : ℝ → ℂ := fun r ↦ laxPhase y₂ (6 * y₂ ^ 2 - x) (stokesU k y₂ (γ r)) (γ r)
    let b : ℂ := ((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * e ^ 2
    let ηφ : ℝ := 3 * ρypp / Real.sqrt s + 108 * Real.sqrt s * ρy
    let Hbd : ℝ := 40 * R ^ 2 / Real.sqrt s +
      (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * ρy + 3 * ρypp / Real.sqrt s
    (∀ r ≥ 0, ∀ t ≥ r, ‖Complex.exp (2 * (φ₂ r - φ₂ t))‖ ≤
      3 * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2))) ∧
    (∀ r ≥ 0, ∀ t ≥ r,
      ‖Complex.exp (2 * (φ₁ r - φ₁ t)) - Complex.exp (2 * (φ₂ r - φ₂ t))‖ ≤
        24 * ηφ * ‖y₁ - y₂‖ *
          Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2))) ∧
    (∀ t ∈ Ioc (0 : ℝ) R,
      ‖Complex.exp (2 * (φ₂ 0 - φ₂ t)) - Complex.exp (-b * (t : ℂ) ^ 2)‖ ≤ 2 * R * Hbd) := by
  dsimp only; set e := stokesDir k; let γ : ℝ → ℂ := fun r ↦ (s : ℂ) + (r : ℂ) * e
  let u₁ : ℝ → ℂ := fun r ↦ stokesU k y₁ (γ r); let u₂ : ℝ → ℂ := fun r ↦ stokesU k y₂ (γ r)
  let φ₁ : ℝ → ℂ := fun r ↦ laxPhase y₁ (6 * y₁ ^ 2 - x) (u₁ r) (γ r)
  let φ₂ : ℝ → ℂ := fun r ↦ laxPhase y₂ (6 * y₂ ^ 2 - x) (u₂ r) (γ r)
  set b : ℂ := ((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * e ^ 2
  set ηφ : ℝ := 3 * ρypp / Real.sqrt s + 108 * Real.sqrt s * ρy
  set Hbd : ℝ := 40 * R ^ 2 / Real.sqrt s + (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * ρy +
    3 * ρypp / Real.sqrt s
  have hs_pos : (0 : ℝ) < s := by linarith only [hs]
  have hy₂1 : ‖y₂ - (s : ℂ)‖ ≤ 1 := le_trans hy₂ (by linarith only [hρy_le])
  obtain ⟨hw₂, hu₂_sq_lo, hu₂_sq_hi, hu₂_sub_3s⟩ := saddleRay_u_bounds hk hs hy₂1
  have hdy : ‖y₁ - y₂‖ ≤ 2 * ρy := by
    rw [show y₁ - y₂ = (y₁ - (s : ℂ)) - (y₂ - (s : ℂ)) by ring]
    linarith only [norm_sub_le (y₁ - (s : ℂ)) (y₂ - (s : ℂ)), hy₁, hy₂]
  have hφ_sub : ∀ r ≥ 0, ‖φ₁ r - φ₂ r‖ ≤ ηφ * ‖y₁ - y₂‖ := fun r hr ↦ by
    let yseg : ℝ → ℂ := fun τ ↦ y₂ + (τ : ℂ) * (y₁ - y₂)
    let F : ℝ → ℂ := fun τ ↦
      laxPhase (yseg τ) (6 * (yseg τ) ^ 2 - x) (stokesU k (yseg τ) (γ r)) (γ r)
    have hseg_d : ∀ τ : ℝ, HasDerivAt yseg (y₁ - y₂) τ := fun τ ↦ by
      simpa [yseg] using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const (y₁ - y₂)).const_add y₂
    have hseg_dist : ∀ τ ∈ Icc (0 : ℝ) 1, ‖yseg τ - (s : ℂ)‖ ≤ ρy := fun τ hτ ↦ by
      rw [show yseg τ - (s : ℂ) = ((1 - τ : ℝ) : ℂ) * (y₂ - (s : ℂ)) +
          (τ : ℂ) * (y₁ - (s : ℂ)) by dsimp [yseg]; push_cast; ring]
      have htri := norm_add_le (((1 - τ : ℝ) : ℂ) * (y₂ - (s : ℂ))) ((τ : ℂ) * (y₁ - (s : ℂ)))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hτ.2]), Real.norm_of_nonneg hτ.1] at htri
      nlinarith only [htri, hy₁, hy₂, hτ.1, hτ.2]
    have hF_d : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt F
        ((y₁ - y₂) * ((6 * (yseg τ) ^ 2 - x) / (stokesU k (yseg τ) (γ r)) ^ 2)) τ := fun τ hτ ↦ by
      have hw := saddleRay_w_bounds hk hs (le_trans (hseg_dist τ hτ) (by linarith only [hρy_le])) hr
      have hne : γ r + 2 * yseg τ ≠ 0 := fun h0 ↦
        Complex.slitPlane_ne_zero hw.2.2.1 (by rw [h0, mul_zero])
      simpa [F, Function.comp_def, smul_eq_mul, mul_comm] using
        ((hasDerivAt_laxPhase_y (x := x) (ζ := γ r) (u := fun y ↦ stokesU k y (γ r))
          (y₀ := yseg τ) (stokesU_ne_zero k hne) (stokesU_pow_four k hne)
          (hasDerivAt_stokesU_y k (γ r) (yseg τ) hw.2.2.1)).hasFDerivAt.restrictScalars
          ℝ).comp_hasDerivAt τ (hseg_d τ)
    have hF_bd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖(y₁ - y₂) *
        ((6 * (yseg τ) ^ 2 - x) / (stokesU k (yseg τ) (γ r)) ^ 2)‖ ≤ ηφ * ‖y₁ - y₂‖ :=
      fun τ hτ ↦ by
        have hdist := hseg_dist τ hτ
        have hypp_seg : ‖6 * (yseg τ) ^ 2 - x‖ ≤ ρypp + 36 * s * ρy := by
          have hsum : ‖yseg τ + y₂‖ ≤ 3 * s := by
            rw [show yseg τ + y₂ = (yseg τ - (s : ℂ)) + (y₂ - (s : ℂ)) + 2 * (s : ℂ) by ring]
            have htri := le_trans (norm_add_le ((yseg τ - (s : ℂ)) + (y₂ - (s : ℂ)))
              (2 * (s : ℂ))) (add_le_add (norm_add_le _ _) le_rfl)
            rw [norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg hs_pos.le] at htri
            linarith only [htri, hdist, hy₂, hρy_le, hs]
          rw [show 6 * (yseg τ) ^ 2 - x =
              (6 * y₂ ^ 2 - x) + 6 * (τ : ℂ) * (y₁ - y₂) * (yseg τ + y₂) by dsimp [yseg]; ring]
          have htri := norm_add_le (6 * y₂ ^ 2 - x) (6 * (τ : ℂ) * (y₁ - y₂) * (yseg τ + y₂))
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg hτ.1] at htri
          linarith only [htri, hypp₂, (by gcongr; exact hτ.2 :
            6 * τ * ‖y₁ - y₂‖ * ‖yseg τ + y₂‖ ≤ 6 * 1 * (2 * ρy) * (3 * s))]
        have hu2_lo : (1 / 3 : ℝ) * Real.sqrt s ≤ ‖(stokesU k (yseg τ) (γ r)) ^ 2‖ :=
          le_trans (by gcongr; linarith only [hr])
            ((saddleRay_u_bounds hk hs (le_trans hdist (by linarith only [hρy_le]))).2.1 r hr)
        rw [norm_mul, norm_div]
        exact (by gcongr : _ ≤ ‖y₁ - y₂‖ * ((ρypp + 36 * s * ρy) /
          ((1 / 3 : ℝ) * Real.sqrt s))).trans_eq (by dsimp [ηφ]; rw [show ‖y₁ - y₂‖ *
            ((ρypp + 36 * s * ρy) / ((1 / 3 : ℝ) * Real.sqrt s)) =
            (3 * ρypp / Real.sqrt s + 108 * (s / Real.sqrt s) * ρy) * ‖y₁ - y₂‖ by ring,
            Real.div_sqrt])
    simpa [F, yseg, φ₁, φ₂, u₁, u₂] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (s := Icc (0 : ℝ) 1) (C := ηφ * ‖y₁ - y₂‖)
      (fun τ hτ ↦ (hF_d τ hτ).hasDerivWithinAt) hF_bd (convex_Icc 0 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hE₂_le : ∀ r ≥ 0, ∀ t ≥ r, ‖Complex.exp (2 * (φ₂ r - φ₂ t))‖ ≤
      3 * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) := fun r hr t hrt ↦ by
    rw [Complex.norm_exp, show (2 * (φ₂ r - φ₂ t)).re = 2 * ((φ₂ r).re - (φ₂ t).re) by
      simp [Complex.mul_re]]
    have h1 := Real.exp_le_exp.mpr (saddleRay_phase_re_sub_le_of_radius hk hs hρy_le hρypp_nn hc₀
      hy₂ hypp₂ hr hrt)
    rw [show (1 : ℝ) - (1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2) =
      1 + (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) by ring, Real.exp_add] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9])
      (Real.exp_pos _).le)
  refine ⟨hE₂_le, fun r hr t hrt ↦ ?_, fun t ht ↦ ?_⟩
  · set Δ : ℂ := 2 * ((φ₁ r - φ₂ r) - (φ₁ t - φ₂ t))
    rw [show Complex.exp (2 * (φ₁ r - φ₁ t)) - Complex.exp (2 * (φ₂ r - φ₂ t)) =
        Complex.exp (2 * (φ₂ r - φ₂ t)) * (Complex.exp Δ - 1) by
      rw [mul_sub_one, ← Complex.exp_add]; congr 2; dsimp [Δ]; ring, norm_mul]
    have hΔ_le : ‖Δ‖ ≤ 4 * ηφ * ‖y₁ - y₂‖ := by
      dsimp [Δ]; rw [norm_mul, Complex.norm_ofNat]
      linarith only
        [norm_sub_le (φ₁ r - φ₂ r) (φ₁ t - φ₂ t), hφ_sub r hr, hφ_sub t (le_trans hr hrt)]
    have hΔ_le1 : ‖Δ‖ ≤ 1 := le_trans hΔ_le (by nlinarith only [hdy, hΔ, show 0 ≤ ηφ by positivity])
    have hexp_Δ : ‖Complex.exp Δ - 1‖ ≤ 2 * (4 * ηφ * ‖y₁ - y₂‖) :=
      le_trans (Complex.norm_exp_sub_one_le hΔ_le1) (by linarith only [hΔ_le])
    exact (mul_le_mul (hE₂_le r hr t hrt) hexp_Δ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · have hb_re : 0 < b.re := (saddle_gaussian_integral hk hs_pos).1
    let H : ℝ → ℂ := fun τ ↦ 2 * (φ₂ τ - φ₂ 0) - b * (τ : ℂ) ^ 2
    have hγ_d : ∀ τ : ℝ, HasDerivAt γ e τ := fun τ ↦ by
      simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const e).const_add (s : ℂ)
    have hH_d : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt H (4 * (τ : ℂ) * e ^ 2 *
        ((u₂ τ) ^ 2 - ((Real.sqrt (3 * s) : ℝ) : ℂ)) + 4 * e * (u₂ τ) ^ 2 * ((s : ℂ) - y₂) +
        e * (6 * y₂ ^ 2 - x) / (u₂ τ) ^ 2) τ := fun τ hτ ↦ by
      have hw := hw₂ τ hτ.1
      have hne : γ τ + 2 * y₂ ≠ 0 := fun h0 ↦ by
        have h := hw.1; rw [h0, norm_zero] at h; linarith only [hs, hτ.1, h]
      have hφ_d := hasDerivAt_laxPhase_lambda (y := y₂) (ypp := 6 * y₂ ^ 2 - x) (γ := γ)
        (u := u₂) (stokesU_ne_zero k hne) (stokesU_pow_four k hne) (hγ_d τ)
        (hasDerivAt_stokesU_comp k y₂ (hγ_d τ) hw.2.2.1)
      refine (((hφ_d.sub_const (φ₂ 0)).const_mul 2).sub
        (((Complex.ofRealCLM.hasDerivAt (x := τ)).pow 2).const_mul b)).congr_deriv ?_
      rw [laxPhaseDeriv_def, show γ τ - y₂ = (τ : ℂ) * e + ((s : ℂ) - y₂) by dsimp [γ]; ring]
      dsimp [b]; push_cast; ring
    have hH_bd : ∀ τ ∈ Icc (0 : ℝ) t, ‖4 * (τ : ℂ) * e ^ 2 *
        ((u₂ τ) ^ 2 - ((Real.sqrt (3 * s) : ℝ) : ℂ)) + 4 * e * (u₂ τ) ^ 2 * ((s : ℂ) - y₂) +
        e * (6 * y₂ ^ 2 - x) / (u₂ τ) ^ 2‖ ≤ Hbd := fun τ hτ ↦ by
      have hτR : τ ≤ R := le_trans hτ.2 ht.2
      have hp1 : ‖4 * (τ : ℂ) * e ^ 2 * ((u₂ τ) ^ 2 - ((Real.sqrt (3 * s) : ℝ) : ℂ))‖ ≤
          40 * R ^ 2 / Real.sqrt s + 80 * R * ρy / Real.sqrt s := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hτ.1, norm_pow, norm_stokesDir, one_pow, mul_one]
        exact (by gcongr; exact le_trans (hu₂_sub_3s τ hτ.1) (by gcongr) :
          _ ≤ 4 * R * ((10 * R + 20 * ρy) / Real.sqrt s)).trans_eq (by ring)
      have hp2 : ‖4 * e * (u₂ τ) ^ 2 * ((s : ℂ) - y₂)‖ ≤ 8 * Real.sqrt (2 * s) * ρy := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_stokesDir, mul_one, norm_sub_rev]
        have hsq := Real.sqrt_le_sqrt (by linarith only [hτR, hR_le] : s + τ ≤ 2 * s)
        exact (by gcongr; exact le_trans (hu₂_sq_hi τ hτ.1) (by gcongr) :
          _ ≤ 4 * (2 * Real.sqrt (2 * s)) * ρy).trans_eq (by ring)
      have hp3 : ‖e * (6 * y₂ ^ 2 - x) / (u₂ τ) ^ 2‖ ≤ 3 * ρypp / Real.sqrt s := by
        rw [norm_div, norm_mul, norm_stokesDir, one_mul]
        have hu2_lo : (1 / 3 : ℝ) * Real.sqrt s ≤ ‖(u₂ τ) ^ 2‖ :=
          le_trans (by gcongr; linarith only [hτ.1]) (hu₂_sq_lo τ hτ.1)
        exact (by gcongr : _ ≤ ρypp / ((1 / 3 : ℝ) * Real.sqrt s)).trans_eq (by ring)
      refine le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_)
      dsimp [Hbd]; linarith only [hp1, hp2, hp3, show 40 * R ^ 2 / Real.sqrt s +
        80 * R * ρy / Real.sqrt s + 8 * Real.sqrt (2 * s) * ρy + 3 * ρypp / Real.sqrt s =
        40 * R ^ 2 / Real.sqrt s + (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * ρy +
        3 * ρypp / Real.sqrt s by ring]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := H) (s := Icc (0 : ℝ) t)
      (C := Hbd) (fun τ hτ ↦ (hH_d τ hτ).hasDerivWithinAt) hH_bd (convex_Icc 0 t)
      (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le)
    rw [show H 0 = 0 by simp [H], sub_zero, sub_zero, Real.norm_of_nonneg ht.1.le] at hmv
    have hHt_le : ‖-H t‖ ≤ R * Hbd := by
      rw [norm_neg]; exact le_trans hmv ((mul_le_mul_of_nonneg_left ht.2
        (by dsimp [Hbd]; positivity)).trans_eq (mul_comm _ _))
    have hG_le1 : ‖Complex.exp (-b * (t : ℂ) ^ 2)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff, show (-b * (t : ℂ) ^ 2).re = -b.re * t ^ 2 by
        rw [← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul]; simp; ring]
      nlinarith only [hb_re, sq_nonneg t]
    rw [show Complex.exp (2 * (φ₂ 0 - φ₂ t)) - Complex.exp (-b * (t : ℂ) ^ 2) =
        Complex.exp (-b * (t : ℂ) ^ 2) * (Complex.exp (-H t) - 1) by
      rw [mul_sub_one, ← Complex.exp_add]; congr 2; dsimp [H]; ring, norm_mul]
    have hH_exp : ‖Complex.exp (-H t) - 1‖ ≤ 2 * (R * Hbd) :=
      le_trans (Complex.norm_exp_sub_one_le (le_trans hHt_le hH_le1)) (by linarith only [hHt_le])
    exact (mul_le_mul hG_le1 hH_exp (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Parameterized perturbation bound on the second Volterra component via contraction on
$r \in [0, \infty)$. -/
private lemma saddleRay_m2_diff_bound {s D Q₀ Kq ηφ C₁ M₂bd : ℝ}
    (hs2 : 2 ≤ s) (hD_nn : 0 ≤ D) (hQ₀_nn : 0 ≤ Q₀) (hKq_nn : 0 ≤ Kq)
    (hηφ_nn : 0 ≤ ηφ) (hC₁_nn : 0 ≤ C₁) (hM₂_nn : 0 ≤ M₂bd)
    (hcontr : 3 * Q₀ ^ 2 * (170 / s ^ (1 / 4 : ℝ)) ≤ 1 / 2)
    {φ₁ φ₂ q₁₁ q₁₂ q₂₁ q₂₂ : ℝ → ℂ} {m₁ m₂ : ℝ → ℂ × ℂ}
    (hm₁_int1 : ∀ r : ℝ, 0 ≤ r →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (2 * (φ₁ r - φ₁ t)) * q₁₁ t * (m₁ t).2) (Ioi r) ∧
      (m₁ r).1 = -∫ t in Ioi r, Complex.exp (2 * (φ₁ r - φ₁ t)) * q₁₁ t * (m₁ t).2)
    (hm₂_int1 : ∀ r : ℝ, 0 ≤ r →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (2 * (φ₂ r - φ₂ t)) * q₁₂ t * (m₂ t).2) (Ioi r) ∧
      (m₂ r).1 = -∫ t in Ioi r, Complex.exp (2 * (φ₂ r - φ₂ t)) * q₁₂ t * (m₂ t).2)
    (hm₁_int2 : ∀ r : ℝ, 0 ≤ r →
      IntegrableOn (fun t : ℝ ↦ q₂₁ t * (m₁ t).1) (Ioi r) ∧
      (m₁ r).2 = 1 - ∫ t in Ioi r, q₂₁ t * (m₁ t).1)
    (hm₂_int2 : ∀ r : ℝ, 0 ≤ r →
      IntegrableOn (fun t : ℝ ↦ q₂₂ t * (m₂ t).1) (Ioi r) ∧
      (m₂ r).2 = 1 - ∫ t in Ioi r, q₂₂ t * (m₂ t).1)
    (hm₁_bd1 : ∀ r : ℝ, 0 ≤ r → ‖(m₁ r).1‖ ≤ C₁ * saddleKernelMajorant s r)
    (hm₁_bd2 : ∀ r : ℝ, 0 ≤ r → ‖(m₁ r).2‖ ≤ M₂bd)
    (hm₂_bd2 : ∀ r : ℝ, 0 ≤ r → ‖(m₂ r).2‖ ≤ M₂bd)
    (hq_single : ∀ r : ℝ, 0 ≤ r → ‖q₁₁ r‖ ≤ Q₀ ∧ ‖q₁₂ r‖ ≤ Q₀ ∧ ‖q₂₂ r‖ ≤ Q₀)
    (hq_diff : ∀ r : ℝ, 0 ≤ r → ‖q₁₁ r - q₁₂ r‖ ≤ Kq * D ∧ ‖q₂₁ r - q₂₂ r‖ ≤ Kq * D)
    (hE₂_le : ∀ r : ℝ, 0 ≤ r → ∀ t : ℝ, r ≤ t →
      ‖Complex.exp (2 * (φ₂ r - φ₂ t))‖ ≤
        3 * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)))
    (hE_diff_le : ∀ r : ℝ, 0 ≤ r → ∀ t : ℝ, r ≤ t →
      ‖Complex.exp (2 * (φ₁ r - φ₁ t)) - Complex.exp (2 * (φ₂ r - φ₂ t))‖ ≤
        24 * ηφ * D * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2))) :
    ∀ r : ℝ, 0 ≤ r →
      ‖(m₁ r).2 - (m₂ r).2‖ ≤
        (340 * (Kq * C₁ + Q₀ * (24 * ηφ * Q₀ + 3 * Kq) * M₂bd) / s ^ (1 / 4 : ℝ)) * D := by
  have hs1 : (1 : ℝ) ≤ s := by linarith only [hs2]
  have hs_pos : (0 : ℝ) < s := by linarith only [hs2]
  let S : Set ℝ := Set.range (fun r : Ici (0 : ℝ) ↦ ‖(m₁ r).2 - (m₂ r).2‖)
  have hS_bdd : BddAbove S := ⟨2 * M₂bd, by
    rintro _ ⟨⟨r, hr⟩, rfl⟩
    exact le_trans (norm_sub_le _ _) (by linarith only [hm₁_bd2 r hr, hm₂_bd2 r hr])⟩
  set M₂ : ℝ := sSup S
  have hM₂_le : ∀ r ≥ 0, ‖(m₁ r).2 - (m₂ r).2‖ ≤ M₂ := fun r hr ↦ le_csSup hS_bdd ⟨⟨r, hr⟩, rfl⟩
  have hM₂_nn : 0 ≤ M₂ := le_trans (norm_nonneg _) (hM₂_le 0 le_rfl)
  set A₁ : ℝ := (24 * ηφ * Q₀ + 3 * Kq) * M₂bd
  have hdm1_le : ∀ r ≥ 0,
      ‖(m₁ r).1 - (m₂ r).1‖ ≤ (A₁ * D + 3 * Q₀ * M₂) * saddleKernelMajorant s r := fun r hr ↦ by
    have h1 := hm₁_int1 r hr; have h2 := hm₂_int1 r hr
    rw [h1.2, h2.2, neg_sub_neg, norm_sub_rev, ← integral_sub h1.1 h2.1]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hgauss := saddleKernel_bound_gauss hs1 hr
    set K₁ : ℝ := A₁ * D + 3 * Q₀ * M₂
    have hle := setIntegral_mono_on (h1.1.sub h2.1).norm (hgauss.1.const_mul K₁) measurableSet_Ioi
      fun t ht ↦ by
        have hrt : r ≤ t := (mem_Ioi.mp ht).le; have ht0 : 0 ≤ t := le_trans hr hrt
        dsimp only [Pi.sub_apply]
        rw [show Complex.exp (2 * (φ₁ r - φ₁ t)) * q₁₁ t * (m₁ t).2 -
            Complex.exp (2 * (φ₂ r - φ₂ t)) * q₁₂ t * (m₂ t).2 =
            (Complex.exp (2 * (φ₁ r - φ₁ t)) - Complex.exp (2 * (φ₂ r - φ₂ t))) * q₁₁ t *
              (m₁ t).2 + Complex.exp (2 * (φ₂ r - φ₂ t)) * (q₁₁ t - q₁₂ t) * (m₁ t).2 +
            Complex.exp (2 * (φ₂ r - φ₂ t)) * q₁₂ t * ((m₁ t).2 - (m₂ t).2) by ring]
        set Krt : ℝ := Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2))
        have hp1 : ‖(Complex.exp (2 * (φ₁ r - φ₁ t)) - Complex.exp (2 * (φ₂ r - φ₂ t))) *
            q₁₁ t * (m₁ t).2‖ ≤ (24 * ηφ * Q₀ * M₂bd * D) * Krt := by
          rw [norm_mul, norm_mul]; exact (mul_le_mul (mul_le_mul (hE_diff_le r hr t hrt)
            (hq_single t ht0).1 (norm_nonneg _) (by positivity)) (hm₁_bd2 t ht0) (norm_nonneg _)
            (by positivity)).trans_eq (by ring)
        have hp2 : ‖Complex.exp (2 * (φ₂ r - φ₂ t)) * (q₁₁ t - q₁₂ t) * (m₁ t).2‖ ≤
            (3 * Kq * M₂bd * D) * Krt := by
          rw [norm_mul, norm_mul]; exact (mul_le_mul (mul_le_mul (hE₂_le r hr t hrt)
            (hq_diff t ht0).1 (norm_nonneg _) (by positivity)) (hm₁_bd2 t ht0) (norm_nonneg _)
            (by positivity)).trans_eq (by ring)
        have hp3 : ‖Complex.exp (2 * (φ₂ r - φ₂ t)) * q₁₂ t * ((m₁ t).2 - (m₂ t).2)‖ ≤
            (3 * Q₀ * M₂) * Krt := by
          rw [norm_mul, norm_mul]; exact (mul_le_mul (mul_le_mul (hE₂_le r hr t hrt)
            (hq_single t ht0).2.1 (norm_nonneg _) (by positivity)) (hM₂_le t ht0) (norm_nonneg _)
            (by positivity)).trans_eq (by ring)
        refine le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_)
        dsimp [K₁, A₁]; linarith only [hp1, hp2, hp3]
    rw [integral_const_mul] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left ((saddleKernelMajorant_spec hs2).1 r hr)
      (by positivity))
  have hM₂_step : ∀ r ≥ 0, ‖(m₁ r).2 - (m₂ r).2‖ ≤
      (170 * (Kq * C₁ + Q₀ * A₁) / s ^ (1 / 4 : ℝ)) * D + (1 / 2 : ℝ) * M₂ := fun r hr ↦ by
    have h1 := hm₁_int2 r hr; have h2 := hm₂_int2 r hr
    rw [h1.2, h2.2, sub_sub_sub_cancel_left, norm_sub_rev, ← integral_sub h1.1 h2.1]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hmaj := saddleKernelMajorant_spec hs2
    set K₂ : ℝ := (Kq * C₁ + Q₀ * A₁) * D + 3 * Q₀ ^ 2 * M₂
    have hle1 := setIntegral_mono_on (h1.1.sub h2.1).norm
      ((hmaj.2.1.mono_set (Ioi_subset_Ioi hr)).const_mul K₂) measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 ≤ t := le_trans hr (mem_Ioi.mp ht).le; dsimp only [Pi.sub_apply]
        rw [show q₂₁ t * (m₁ t).1 - q₂₂ t * (m₂ t).1 =
            (q₂₁ t - q₂₂ t) * (m₁ t).1 + q₂₂ t * ((m₁ t).1 - (m₂ t).1) by ring]
        have hp1 : ‖(q₂₁ t - q₂₂ t) * (m₁ t).1‖ ≤ Kq * C₁ * D * saddleKernelMajorant s t := by
          rw [norm_mul]; exact (mul_le_mul (hq_diff t ht0).2 (hm₁_bd1 t ht0) (norm_nonneg _)
            (by positivity)).trans_eq (by ring)
        have hp2 : ‖q₂₂ t * ((m₁ t).1 - (m₂ t).1)‖ ≤
            (Q₀ * A₁ * D + 3 * Q₀ ^ 2 * M₂) * saddleKernelMajorant s t := by
          rw [norm_mul]; exact (mul_le_mul (hq_single t ht0).2.2 (hdm1_le t ht0) (norm_nonneg _)
            (by positivity)).trans_eq (by ring)
        dsimp [K₂]; linarith only [norm_add_le ((q₂₁ t - q₂₂ t) * (m₁ t).1)
          (q₂₂ t * ((m₁ t).1 - (m₂ t).1)), hp1, hp2]
    dsimp only [Pi.sub_apply] at hle1; rw [integral_const_mul] at hle1
    have hle2 := setIntegral_mono_set (hmaj.2.1.const_mul K₂)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (by positivity) (saddleKernelMajorant_nonneg hs_pos (mem_Ioi.mp ht).le))
      (Eventually.of_forall (Ioi_subset_Ioi hr))
    rw [integral_const_mul, integral_const_mul] at hle2
    have hle3 := mul_le_mul_of_nonneg_left hmaj.2.2 (by positivity : 0 ≤ K₂)
    have hterm2 : 3 * Q₀ ^ 2 * M₂ * (170 / s ^ (1 / 4 : ℝ)) ≤ (1 / 2 : ℝ) * M₂ :=
      (mul_le_mul_of_nonneg_right hcontr hM₂_nn).trans_eq' (by ring)
    linarith only [hle1, hle2, hle3, hterm2, show K₂ * (170 / s ^ (1 / 4 : ℝ)) = (170 * (Kq * C₁ +
      Q₀ * A₁) / s ^ (1 / 4 : ℝ)) * D + 3 * Q₀ ^ 2 * M₂ * (170 / s ^ (1 / 4 : ℝ)) by
      dsimp [K₂]; ring]
  have hM₂_bd : M₂ ≤ (340 * (Kq * C₁ + Q₀ * A₁) / s ^ (1 / 4 : ℝ)) * D := by
    linarith only [csSup_le (⟨‖(m₁ 0).2 - (m₂ 0).2‖, ⟨⟨0, le_rfl⟩, rfl⟩⟩ : S.Nonempty)
      (by rintro _ ⟨⟨r, hr⟩, rfl⟩; exact hM₂_step r hr),
      show (340 * (Kq * C₁ + Q₀ * A₁) / s ^ (1 / 4 : ℝ)) * D =
        2 * ((170 * (Kq * C₁ + Q₀ * A₁) / s ^ (1 / 4 : ℝ)) * D) by ring]
  dsimp [A₁] at hM₂_bd; rw [← mul_assoc Q₀] at hM₂_bd
  exact fun r hr ↦ le_trans (hM₂_le r hr) hM₂_bd

/-- Parameterized evaluation bound for `(m₁ 0).1 - (m₂ 0).1` against the Gaussian leading
integral. -/
private lemma saddleRay_m1_diff_bound {s D Q₀ Kq ηφ ηq ε₂ M₂bd C_m2 R Hbd : ℝ}
    (hs1 : 1 ≤ s) (hD_nn : 0 ≤ D) (hQ₀_nn : 0 ≤ Q₀) (hKq_nn : 0 ≤ Kq) (hηφ_nn : 0 ≤ ηφ)
    (hηq_nn : 0 ≤ ηq) (hε₂_nn : 0 ≤ ε₂) (hM₂_nn : 0 ≤ M₂bd) (hCm2_nn : 0 ≤ C_m2)
    (hR_pos : 0 < R) (hHbd_nn : 0 ≤ Hbd)
    {φ₁ φ₂ q₁₁ q₁₂ : ℝ → ℂ} {m₁ m₂ : ℝ → ℂ × ℂ} {b qLead : ℂ}
    (hb_re : 0 < b.re) (hb_re_lo : (1 / 40 : ℝ) * Real.sqrt s ≤ b.re)
    (hqLead_norm : ‖qLead‖ ≤ 5 * Real.sqrt s * D)
    (h1_0 : IntegrableOn (fun t : ℝ ↦ Complex.exp (2 * (φ₁ 0 - φ₁ t)) * q₁₁ t * (m₁ t).2) (Ioi 0) ∧
      (m₁ 0).1 = -∫ t in Ioi (0 : ℝ), Complex.exp (2 * (φ₁ 0 - φ₁ t)) * q₁₁ t * (m₁ t).2)
    (h2_0 : IntegrableOn (fun t : ℝ ↦ Complex.exp (2 * (φ₂ 0 - φ₂ t)) * q₁₂ t * (m₂ t).2) (Ioi 0) ∧
      (m₂ 0).1 = -∫ t in Ioi (0 : ℝ), Complex.exp (2 * (φ₂ 0 - φ₂ t)) * q₁₂ t * (m₂ t).2)
    (hm₁_bd2 : ∀ r : ℝ, 0 ≤ r → ‖(m₁ r).2 - 1‖ ≤ ε₂ ∧ ‖(m₁ r).2‖ ≤ M₂bd)
    (hdm2_bd : ∀ r : ℝ, 0 ≤ r → ‖(m₁ r).2 - (m₂ r).2‖ ≤ C_m2 * D)
    (hq_single : ∀ r ≥ 0, ‖q₁₁ r‖ ≤ Q₀ ∧ ‖q₁₂ r‖ ≤ Q₀)
    (hq_diff1 : ∀ r ≥ 0, ‖q₁₁ r - q₁₂ r‖ ≤ Kq * D)
    (hq1_sub_lead : ∀ t ≥ 0, ‖(q₁₁ t - q₁₂ t) - qLead‖ ≤ (180 * t / Real.sqrt s + ηq) * D)
    (hE₂_le : ∀ r ≥ 0, ∀ t ≥ r, ‖Complex.exp (2 * (φ₂ r - φ₂ t))‖ ≤
        3 * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)))
    (hE_diff_le : ∀ r ≥ 0, ∀ t ≥ r,
      ‖Complex.exp (2 * (φ₁ r - φ₁ t)) - Complex.exp (2 * (φ₂ r - φ₂ t))‖ ≤
        24 * ηφ * D * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)))
    (hE₂_sub_G : ∀ t ∈ Ioc (0 : ℝ) R,
      ‖Complex.exp (2 * (φ₂ 0 - φ₂ t)) - Complex.exp (-b * (t : ℂ) ^ 2)‖ ≤ 2 * R * Hbd) :
    ‖((m₁ 0).1 - (m₂ 0).1) - (-∫ t in Ioi (0 : ℝ), Complex.exp (-b * (t : ℂ) ^ 2) * qLead)‖ ≤
      ((24 * ηφ * Q₀ * M₂bd + 3 * Q₀ * C_m2 + 3 * Kq * ε₂ + 3 * ηq) * (10 / s ^ (1 / 4 : ℝ)) +
        10800 / s + 10 * Real.sqrt s * R ^ 2 * Hbd + 32000 / (Real.sqrt s * R ^ 3)) * D := by
  have hs_pos : (0 : ℝ) < s := by linarith only [hs1]
  have hG_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-b * (t : ℂ) ^ 2) * qLead) (Ioi 0) volume :=
    ((integrable_cexp_neg_mul_sq hb_re).integrableOn).mul_const qLead
  rw [h1_0.2, h2_0.2]
  let F_err : ℝ → ℂ := fun t ↦ Complex.exp (2 * (φ₁ 0 - φ₁ t)) * q₁₁ t * (m₁ t).2 -
    Complex.exp (2 * (φ₂ 0 - φ₂ t)) * q₁₂ t * (m₂ t).2 - Complex.exp (-b * (t : ℂ) ^ 2) * qLead
  have h12_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (2 * (φ₁ 0 - φ₁ t)) * q₁₁ t * (m₁ t).2 -
      Complex.exp (2 * (φ₂ 0 - φ₂ t)) * q₁₂ t * (m₂ t).2) (Ioi 0) volume := h1_0.1.sub h2_0.1
  have hF_int : IntegrableOn F_err (Ioi 0) volume := h12_int.sub hG_int
  rw [show (-∫ t in Ioi (0 : ℝ), Complex.exp (2 * (φ₁ 0 - φ₁ t)) * q₁₁ t * (m₁ t).2) -
      (-∫ t in Ioi (0 : ℝ), Complex.exp (2 * (φ₂ 0 - φ₂ t)) * q₁₂ t * (m₂ t).2) -
      (-∫ t in Ioi (0 : ℝ), Complex.exp (-b * (t : ℂ) ^ 2) * qLead) =
      -(∫ t in Ioi (0 : ℝ), F_err t) by
    dsimp [F_err]; rw [integral_sub h12_int hG_int, integral_sub h1_0.1 h2_0.1]; ring, norm_neg]
  have hgauss0 := saddleKernel_bound_gauss hs1 le_rfl
  set a0 : ℝ := (1 / 40 : ℝ) * Real.sqrt s; have ha0_pos : 0 < a0 := by positivity
  have hK0_eq : ∀ t : ℝ, Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + 0) * (t ^ 2 - 0 ^ 2)) =
      Real.exp (-a0 * t ^ 2) := fun t ↦ by dsimp [a0]; ring_nf
  have hK0_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-a0 * t ^ 2)) (Ioi 0) volume := by
    simpa [a0, hK0_eq] using hgauss0.1
  have hK0_le : ∫ t in Ioi (0 : ℝ), Real.exp (-a0 * t ^ 2) ≤ 10 / s ^ (1 / 4 : ℝ) := by
    simpa [a0, hK0_eq] using hgauss0.2
  rw [(Ioc_union_Ioi_eq_Ioi hR_pos.le).symm, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hF_int.mono_set Ioc_subset_Ioi_self)
    (hF_int.mono_set (Ioi_subset_Ioi hR_pos.le))]
  have htK0 := integral_Ioi_mul_exp_neg_sq ha0_pos
  set B₀ : ℝ := 24 * ηφ * Q₀ * M₂bd + 3 * Q₀ * C_m2 + 3 * Kq * ε₂ + 3 * ηq
  have hE2t_0 : ∀ t ≥ 0, ‖Complex.exp (2 * (φ₂ 0 - φ₂ t))‖ ≤ 3 * Real.exp (-a0 * t ^ 2) :=
    fun t ht ↦ by simpa [a0, hK0_eq t] using hE₂_le 0 le_rfl t ht
  have hP14 : ∀ t > 0,
      ‖F_err t - (Complex.exp (2 * (φ₂ 0 - φ₂ t)) - Complex.exp (-b * (t : ℂ) ^ 2)) * qLead‖ ≤
        B₀ * D * Real.exp (-a0 * t ^ 2) +
          (540 / Real.sqrt s) * D * (t * Real.exp (-a0 * t ^ 2)) := fun t ht ↦ by
    rw [show F_err t -
        (Complex.exp (2 * (φ₂ 0 - φ₂ t)) - Complex.exp (-b * (t : ℂ) ^ 2)) * qLead =
        (Complex.exp (2 * (φ₁ 0 - φ₁ t)) - Complex.exp (2 * (φ₂ 0 - φ₂ t))) * q₁₁ t * (m₁ t).2 +
        Complex.exp (2 * (φ₂ 0 - φ₂ t)) * q₁₂ t * ((m₁ t).2 - (m₂ t).2) +
        Complex.exp (2 * (φ₂ 0 - φ₂ t)) * (q₁₁ t - q₁₂ t) * ((m₁ t).2 - 1) +
        Complex.exp (2 * (φ₂ 0 - φ₂ t)) * ((q₁₁ t - q₁₂ t) - qLead) by dsimp [F_err]; ring]
    set K0t : ℝ := Real.exp (-a0 * t ^ 2); have hE2t := hE2t_0 t ht.le
    have hEdt : ‖Complex.exp (2 * (φ₁ 0 - φ₁ t)) - Complex.exp (2 * (φ₂ 0 - φ₂ t))‖ ≤
        24 * ηφ * D * K0t := by simpa [K0t, a0, hK0_eq t] using hE_diff_le 0 le_rfl t ht.le
    have hp1 : ‖(Complex.exp (2 * (φ₁ 0 - φ₁ t)) - Complex.exp (2 * (φ₂ 0 - φ₂ t))) *
        q₁₁ t * (m₁ t).2‖ ≤ (24 * ηφ * Q₀ * M₂bd) * D * K0t := by
      rw [norm_mul, norm_mul]; exact (mul_le_mul (mul_le_mul hEdt (hq_single t ht.le).1
        (norm_nonneg _) (by positivity)) (hm₁_bd2 t ht.le).2 (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hp2 : ‖Complex.exp (2 * (φ₂ 0 - φ₂ t)) * q₁₂ t * ((m₁ t).2 - (m₂ t).2)‖ ≤
        (3 * Q₀ * C_m2) * D * K0t := by
      rw [norm_mul, norm_mul]; exact (mul_le_mul (mul_le_mul hE2t (hq_single t ht.le).2
        (norm_nonneg _) (by positivity)) (hdm2_bd t ht.le) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hp3 : ‖Complex.exp (2 * (φ₂ 0 - φ₂ t)) * (q₁₁ t - q₁₂ t) * ((m₁ t).2 - 1)‖ ≤
        (3 * Kq * ε₂) * D * K0t := by
      rw [norm_mul, norm_mul]; exact (mul_le_mul (mul_le_mul hE2t (hq_diff1 t ht.le)
        (norm_nonneg _) (by positivity)) (hm₁_bd2 t ht.le).1 (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hp4 : ‖Complex.exp (2 * (φ₂ 0 - φ₂ t)) * ((q₁₁ t - q₁₂ t) - qLead)‖ ≤
        (3 * ηq) * D * K0t + (540 / Real.sqrt s) * D * (t * K0t) := by
      rw [norm_mul]; exact (mul_le_mul hE2t (hq1_sub_lead t ht.le) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    refine le_trans (norm_add_le _ _) (le_trans (add_le_add (le_trans (norm_add_le _ _)
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl) ?_)
    dsimp [B₀]; linarith only [hp1, hp2, hp3, hp4]
  let F_lin : ℝ → ℝ := fun t ↦ B₀ * D * Real.exp (-a0 * t ^ 2) +
    (540 / Real.sqrt s) * D * (t * Real.exp (-a0 * t ^ 2))
  have h14_int : IntegrableOn F_lin (Ioi 0) volume :=
    (hK0_int.const_mul _).add (htK0.1.const_mul _)
  have h14_split : (∫ t in Ioc 0 R, F_lin t) + (∫ t in Ioi R, F_lin t) ≤
      (B₀ * (10 / s ^ (1 / 4 : ℝ)) + 10800 / s) * D := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (h14_int.mono_set Ioc_subset_Ioi_self) (h14_int.mono_set (Ioi_subset_Ioi hR_pos.le)),
      Ioc_union_Ioi_eq_Ioi hR_pos.le]
    dsimp [F_lin]; rw [integral_add (hK0_int.const_mul _) (htK0.1.const_mul _),
      integral_const_mul, integral_const_mul, htK0.2]
    have h2 : (540 / Real.sqrt s) * D * (1 / (2 * a0)) = (10800 / s) * D := by
      dsimp [a0]; rw [show (540 / Real.sqrt s) * D * (1 / (2 * (1 / 40 * Real.sqrt s))) =
        10800 / (Real.sqrt s * Real.sqrt s) * D by ring, Real.mul_self_sqrt hs_pos.le]
    linarith only [(mul_le_mul_of_nonneg_left hK0_le (by positivity) :
      B₀ * D * _ ≤ B₀ * D * (10 / s ^ (1 / 4 : ℝ))), h2,
      show (B₀ * (10 / s ^ (1 / 4 : ℝ)) + 10800 / s) * D =
        B₀ * D * (10 / s ^ (1 / 4 : ℝ)) + (10800 / s) * D by ring]
  have hinner : ‖∫ t in Ioc 0 R, F_err t‖ ≤
      (∫ t in Ioc 0 R, F_lin t) + (10 * Real.sqrt s * R ^ 2 * Hbd) * D := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hc_int : IntegrableOn (fun _ : ℝ ↦ (10 * Real.sqrt s * R * Hbd) * D)
        (Ioc 0 R) volume := integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hle := setIntegral_mono_on (hF_int.mono_set Ioc_subset_Ioi_self).norm
      ((h14_int.mono_set Ioc_subset_Ioi_self).add hc_int) measurableSet_Ioc fun t ht ↦ by
        dsimp only [Pi.add_apply]
        have h5 : ‖(Complex.exp (2 * (φ₂ 0 - φ₂ t)) - Complex.exp (-b * (t : ℂ) ^ 2)) * qLead‖ ≤
            (10 * Real.sqrt s * R * Hbd) * D := by
          rw [norm_mul]; exact (mul_le_mul (hE₂_sub_G t ht) hqLead_norm (norm_nonneg _)
            (by positivity)).trans_eq (by ring)
        have htri := norm_add_le
          (F_err t - (Complex.exp (2 * (φ₂ 0 - φ₂ t)) - Complex.exp (-b * (t : ℂ) ^ 2)) * qLead)
          ((Complex.exp (2 * (φ₂ 0 - φ₂ t)) - Complex.exp (-b * (t : ℂ) ^ 2)) * qLead)
        rw [sub_add_cancel] at htri; exact le_trans htri (add_le_add (hP14 t ht.1) h5)
    dsimp only [Pi.add_apply] at hle
    rw [integral_add (h14_int.mono_set Ioc_subset_Ioi_self) hc_int, setIntegral_const,
      Real.volume_real_Ioc_of_le hR_pos.le, sub_zero, smul_eq_mul] at hle
    exact hle.trans_eq (by ring)
  have htail : ‖∫ t in Ioi R, F_err t‖ ≤
      (∫ t in Ioi R, F_lin t) + (32000 / (Real.sqrt s * R ^ 3)) * D := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hK20_int : IntegrableOn (fun t : ℝ ↦ (20 * Real.sqrt s * D) * Real.exp (-a0 * t ^ 2))
        (Ioi R) volume := (hK0_int.mono_set (Ioi_subset_Ioi hR_pos.le)).const_mul _
    have hle := setIntegral_mono_on (hF_int.mono_set (Ioi_subset_Ioi hR_pos.le)).norm
      ((h14_int.mono_set (Ioi_subset_Ioi hR_pos.le)).add hK20_int) measurableSet_Ioi fun t ht ↦ by
        dsimp only [Pi.add_apply]; have ht_pos : 0 < t := lt_trans hR_pos (mem_Ioi.mp ht)
        have hGt : ‖Complex.exp (-b * (t : ℂ) ^ 2)‖ ≤ Real.exp (-a0 * t ^ 2) := by
          rw [Complex.norm_exp, show (-b * (t : ℂ) ^ 2).re = -b.re * t ^ 2 by
            rw [← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul]; simp; ring]
          exact Real.exp_le_exp.mpr (by nlinarith only [hb_re_lo, sq_nonneg t])
        have h5 : ‖(Complex.exp (2 * (φ₂ 0 - φ₂ t)) - Complex.exp (-b * (t : ℂ) ^ 2)) * qLead‖ ≤
            (20 * Real.sqrt s * D) * Real.exp (-a0 * t ^ 2) := by
          have hsub : ‖Complex.exp (2 * (φ₂ 0 - φ₂ t)) - Complex.exp (-b * (t : ℂ) ^ 2)‖ ≤
              4 * Real.exp (-a0 * t ^ 2) :=
            le_trans (norm_sub_le _ _) (by linarith only [hE2t_0 t ht_pos.le, hGt])
          rw [norm_mul]
          exact (mul_le_mul hsub hqLead_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have htri := norm_add_le
          (F_err t - (Complex.exp (2 * (φ₂ 0 - φ₂ t)) - Complex.exp (-b * (t : ℂ) ^ 2)) * qLead)
          ((Complex.exp (2 * (φ₂ 0 - φ₂ t)) - Complex.exp (-b * (t : ℂ) ^ 2)) * qLead)
        rw [sub_add_cancel] at htri; exact le_trans htri (add_le_add (hP14 t ht_pos) h5)
    dsimp only [Pi.add_apply] at hle
    rw [integral_add (h14_int.mono_set (Ioi_subset_Ioi hR_pos.le)) hK20_int,
      integral_const_mul] at hle
    have hle_tail : (20 * Real.sqrt s * D) * ∫ t in Ioi R, Real.exp (-a0 * t ^ 2) ≤
        (32000 / (Real.sqrt s * R ^ 3)) * D := by
      have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith only [hs1])
      refine (mul_le_mul_of_nonneg_left (integral_Ioi_exp_neg_sq_tail_le ha0_pos hR_pos)
        (by positivity)).trans_eq ?_
      dsimp [a0]; field_simp [hsq_pos.ne', hR_pos.ne']; ring
    linarith only [hle, hle_tail]
  simpa [B₀] using show ‖(∫ t in Ioc 0 R, F_err t) + ∫ t in Ioi R, F_err t‖ ≤
      (B₀ * (10 / s ^ (1 / 4 : ℝ)) + 10800 / s + 10 * Real.sqrt s * R ^ 2 * Hbd +
        32000 / (Real.sqrt s * R ^ 3)) * D by
    have htri := norm_add_le (∫ t in Ioc 0 R, F_err t) (∫ t in Ioi R, F_err t)
    linarith only [htri, hinner, htail, h14_split, show (B₀ * (10 / s ^ (1 / 4 : ℝ)) +
      10800 / s + 10 * Real.sqrt s * R ^ 2 * Hbd + 32000 / (Real.sqrt s * R ^ 3)) * D =
      (B₀ * (10 / s ^ (1 / 4 : ℝ)) + 10800 / s) * D + (10 * Real.sqrt s * R ^ 2 * Hbd) * D +
      (32000 / (Real.sqrt s * R ^ 3)) * D by ring]

/-- Parameterized perturbation estimate for the saddle-point Volterra profiles `m₁` and `m₂` of
two spectral Lax states `(y₁, yp₁)` and `(y₂, yp₂)` near `(s, 0)` at arbitrary parameter `x : ℂ`
with $s \ge 100$, error radii `ρy`, `ρyp`, `ρypp`, Volterra bounds `C₁`, `ε₂`, `M₂bd`, and
Gaussian cutoff `R ∈ (0, s]`. With joint perturbation scale
$D = \|y_1 - y_2\| + \|y'_1 - y'_2\| / \sqrt{s}$ and $\sigma_0 = +1$, $\sigma_2 = -1$, we obtain
explicit parameterized bounds on $\|(m_1(r))_2 - (m_2(r))_2\|$ for all $r \ge 0$ and on
$((m_1(0))_1 - (m_2(0))_1) - \sigma_k \frac{\sqrt{\pi}}{2 (12s)^{1/4}}
\bigl(2\sqrt{3s}(y_1 - y_2) - (y'_1 - y'_2)\bigr)$. -/
public theorem saddleRay_volterra_diff_eval {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ}
    (hs : 100 ≤ s) {x y₁ y₂ yp₁ yp₂ : ℂ} {ρy ρyp ρypp C₁ ε₂ M₂bd R : ℝ}
    (hρy_nn : 0 ≤ ρy) (hρy_le : ρy ≤ 1 / 80) (hρyp_nn : 0 ≤ ρyp) (hρypp_nn : 0 ≤ ρypp)
    (hC₁_nn : 0 ≤ C₁) (hε₂_nn : 0 ≤ ε₂) (hM₂_nn : 0 ≤ M₂bd)
    (hR_pos : 0 < R) (hR_le : R ≤ s)
    (hc₀ : (4 * Real.sqrt (2 * s) * ρy + (3 / 2 : ℝ) * ρypp / Real.sqrt s) ^ 2 ≤
      (1 / 40 : ℝ) * Real.sqrt s)
    (hy₁ : ‖y₁ - (s : ℂ)‖ ≤ ρy) (hy₂ : ‖y₂ - (s : ℂ)‖ ≤ ρy)
    (hyp₁ : ‖yp₁‖ ≤ ρyp) (hyp₂ : ‖yp₂‖ ≤ ρyp)
    (hypp₁ : ‖6 * y₁ ^ 2 - x‖ ≤ ρypp) (hypp₂ : ‖6 * y₂ ^ 2 - x‖ ≤ ρypp)
    (hΔ : 8 * (3 * ρypp / Real.sqrt s + 108 * Real.sqrt s * ρy) * ρy ≤ 1)
    (hcontr : 3 * (ρyp + (3 / 2 : ℝ) * ρypp / Real.sqrt s + 5 / (4 * s)) ^ 2 *
      (170 / s ^ (1 / 4 : ℝ)) ≤ 1 / 2)
    (hH : R * (40 * R ^ 2 / Real.sqrt s +
      (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * ρy + 3 * ρypp / Real.sqrt s) ≤ 1)
    {m₁ m₂ : ℝ → ℂ × ℂ}
    (hm₁_int1 : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦
      Complex.exp (2 * (laxPhase y₁ (6 * y₁ ^ 2 - x) (stokesU k y₁ ((s : ℂ) + (r : ℂ) *
        stokesDir k)) ((s : ℂ) + (r : ℂ) * stokesDir k) - laxPhase y₁ (6 * y₁ ^ 2 - x)
        (stokesU k y₁ ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k))) *
        (stokesDir k * laxQPlus y₁ yp₁ (6 * y₁ ^ 2 - x) (stokesU k y₁ ((s : ℂ) + (t : ℂ) *
          stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₁ t).2) (Ioi r) ∧
      (m₁ r).1 = -∫ t in Ioi r, Complex.exp (2 * (laxPhase y₁ (6 * y₁ ^ 2 - x) (stokesU k y₁
        ((s : ℂ) + (r : ℂ) * stokesDir k)) ((s : ℂ) + (r : ℂ) * stokesDir k) -
        laxPhase y₁ (6 * y₁ ^ 2 - x) (stokesU k y₁ ((s : ℂ) + (t : ℂ) * stokesDir k))
          ((s : ℂ) + (t : ℂ) * stokesDir k))) * (stokesDir k * laxQPlus y₁ yp₁
        (6 * y₁ ^ 2 - x) (stokesU k y₁ ((s : ℂ) + (t : ℂ) * stokesDir k))
        ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₁ t).2)
    (hm₂_int1 : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦
      Complex.exp (2 * (laxPhase y₂ (6 * y₂ ^ 2 - x) (stokesU k y₂ ((s : ℂ) + (r : ℂ) *
        stokesDir k)) ((s : ℂ) + (r : ℂ) * stokesDir k) - laxPhase y₂ (6 * y₂ ^ 2 - x)
        (stokesU k y₂ ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k))) *
        (stokesDir k * laxQPlus y₂ yp₂ (6 * y₂ ^ 2 - x) (stokesU k y₂ ((s : ℂ) + (t : ℂ) *
          stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₂ t).2) (Ioi r) ∧
      (m₂ r).1 = -∫ t in Ioi r, Complex.exp (2 * (laxPhase y₂ (6 * y₂ ^ 2 - x) (stokesU k y₂
        ((s : ℂ) + (r : ℂ) * stokesDir k)) ((s : ℂ) + (r : ℂ) * stokesDir k) -
        laxPhase y₂ (6 * y₂ ^ 2 - x) (stokesU k y₂ ((s : ℂ) + (t : ℂ) * stokesDir k))
          ((s : ℂ) + (t : ℂ) * stokesDir k))) * (stokesDir k * laxQPlus y₂ yp₂
        (6 * y₂ ^ 2 - x) (stokesU k y₂ ((s : ℂ) + (t : ℂ) * stokesDir k))
        ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₂ t).2)
    (hm₁_int2 : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦ (stokesDir k * laxQMinus y₁ yp₁
      (6 * y₁ ^ 2 - x) (stokesU k y₁ ((s : ℂ) + (t : ℂ) * stokesDir k))
      ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₁ t).1) (Ioi r) ∧ (m₁ r).2 = 1 - ∫ t in Ioi r,
      (stokesDir k * laxQMinus y₁ yp₁ (6 * y₁ ^ 2 - x) (stokesU k y₁ ((s : ℂ) + (t : ℂ) *
        stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₁ t).1)
    (hm₂_int2 : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦ (stokesDir k * laxQMinus y₂ yp₂
      (6 * y₂ ^ 2 - x) (stokesU k y₂ ((s : ℂ) + (t : ℂ) * stokesDir k))
      ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₂ t).1) (Ioi r) ∧ (m₂ r).2 = 1 - ∫ t in Ioi r,
      (stokesDir k * laxQMinus y₂ yp₂ (6 * y₂ ^ 2 - x) (stokesU k y₂ ((s : ℂ) + (t : ℂ) *
        stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₂ t).1)
    (hm₁_bd1 : ∀ r : ℝ, 0 ≤ r → ‖(m₁ r).1‖ ≤ C₁ * saddleKernelMajorant s r)
    (hm₁_bd2 : ∀ r : ℝ, 0 ≤ r → ‖(m₁ r).2 - 1‖ ≤ ε₂ ∧ ‖(m₁ r).2‖ ≤ M₂bd)
    (hm₂_bd2 : ∀ r : ℝ, 0 ≤ r → ‖(m₂ r).2‖ ≤ M₂bd) :
    let D : ℝ := ‖y₁ - y₂‖ + ‖yp₁ - yp₂‖ / Real.sqrt s
    let Q₀ : ℝ := ρyp + (3 / 2 : ℝ) * ρypp / Real.sqrt s + 5 / (4 * s)
    let ηφ : ℝ := 3 * ρypp / Real.sqrt s + 108 * Real.sqrt s * ρy
    let Kq : ℝ := 20 * Real.sqrt s + 18 * ρy / Real.sqrt s +
      90 * ρypp / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)
    let ηq : ℝ := 378 * ρy / Real.sqrt s + 90 * ρypp / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)
    let Hbd : ℝ := 40 * R ^ 2 / Real.sqrt s +
      (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * ρy + 3 * ρypp / Real.sqrt s
    let C_m2 : ℝ := 340 * (Kq * C₁ + Q₀ * (24 * ηφ * Q₀ + 3 * Kq) * M₂bd) / s ^ (1 / 4 : ℝ)
    let C_m1 : ℝ := (24 * ηφ * Q₀ * M₂bd + 3 * Q₀ * C_m2 + 3 * Kq * ε₂ + 3 * ηq) *
      (10 / s ^ (1 / 4 : ℝ)) + 10800 / s + 10 * Real.sqrt s * R ^ 2 * Hbd +
      32000 / (Real.sqrt s * R ^ 3)
    (∀ r : ℝ, 0 ≤ r → ‖(m₁ r).2 - (m₂ r).2‖ ≤ C_m2 * D) ∧
    ‖((m₁ 0).1 - (m₂ 0).1) - (if k = 0 then (1 : ℂ) else -1) *
        ((Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) *
        (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) - (yp₁ - yp₂))‖ ≤ C_m1 * D := by
  dsimp only
  set e := stokesDir k; set D : ℝ := ‖y₁ - y₂‖ + ‖yp₁ - yp₂‖ / Real.sqrt s
  set Q₀ : ℝ := ρyp + (3 / 2 : ℝ) * ρypp / Real.sqrt s + 5 / (4 * s)
  set ηφ : ℝ := 3 * ρypp / Real.sqrt s + 108 * Real.sqrt s * ρy
  set Kq : ℝ := 20 * Real.sqrt s + 18 * ρy / Real.sqrt s + 90 * ρypp / s ^ (3 / 2 : ℝ) +
    25 / (2 * s ^ 2)
  set ηq : ℝ := 378 * ρy / Real.sqrt s + 90 * ρypp / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)
  set Hbd : ℝ := 40 * R ^ 2 / Real.sqrt s + (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * ρy +
    3 * ρypp / Real.sqrt s
  set C_m2 : ℝ := 340 * (Kq * C₁ + Q₀ * (24 * ηφ * Q₀ + 3 * Kq) * M₂bd) / s ^ (1 / 4 : ℝ)
  set b : ℂ := ((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * e ^ 2
  set qLead : ℂ := e * ((yp₁ - yp₂) - ((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂))
  have hs_pos : (0 : ℝ) < s := by linarith only [hs]
  have hs1 : (1 : ℝ) ≤ s := by linarith only [hs]
  have hs2 : (2 : ℝ) ≤ s := by linarith only [hs]
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hdy_le : ‖y₁ - y₂‖ ≤ D := le_add_of_nonneg_right (by positivity)
  have hdyp_le : ‖yp₁ - yp₂‖ ≤ Real.sqrt s * D :=
    ((div_le_iff₀ hsq_pos).mp (le_add_of_nonneg_left (norm_nonneg _))).trans_eq (mul_comm _ _)
  have hy₁1 : ‖y₁ - (s : ℂ)‖ ≤ 1 := le_trans hy₁ (by linarith only [hρy_le])
  have hy₂1 : ‖y₂ - (s : ℂ)‖ ≤ 1 := le_trans hy₂ (by linarith only [hρy_le])
  let γ : ℝ → ℂ := fun r ↦ (s : ℂ) + (r : ℂ) * e
  let ypp₁ : ℂ := 6 * y₁ ^ 2 - x; let ypp₂ : ℂ := 6 * y₂ ^ 2 - x
  let φ₁ : ℝ → ℂ := fun r ↦ laxPhase y₁ ypp₁ (stokesU k y₁ (γ r)) (γ r)
  let φ₂ : ℝ → ℂ := fun r ↦ laxPhase y₂ ypp₂ (stokesU k y₂ (γ r)) (γ r)
  let q₁₁ : ℝ → ℂ := fun r ↦ e * laxQPlus y₁ yp₁ ypp₁ (stokesU k y₁ (γ r)) (γ r)
  let q₁₂ : ℝ → ℂ := fun r ↦ e * laxQPlus y₂ yp₂ ypp₂ (stokesU k y₂ (γ r)) (γ r)
  let q₂₁ : ℝ → ℂ := fun r ↦ e * laxQMinus y₁ yp₁ ypp₁ (stokesU k y₁ (γ r)) (γ r)
  let q₂₂ : ℝ → ℂ := fun r ↦ e * laxQMinus y₂ yp₂ ypp₂ (stokesU k y₂ (γ r)) (γ r)
  have hq_single : ∀ r : ℝ, 0 ≤ r → ‖q₁₁ r‖ ≤ Q₀ ∧ ‖q₁₂ r‖ ≤ Q₀ ∧ ‖q₂₂ r‖ ≤ Q₀ := fun r hr ↦ by
    have h1 := saddleRay_q_norm_le hk hs (yp := yp₁) (ypp := ypp₁) hy₁1 hr
    have h2 := saddleRay_q_norm_le hk hs (yp := yp₂) (ypp := ypp₂) hy₂1 hr
    have h3a : (3 / 2 : ℝ) * ‖ypp₁‖ / Real.sqrt s ≤ (3 / 2 : ℝ) * ρypp / Real.sqrt s := by gcongr
    have h3b : (3 / 2 : ℝ) * ‖ypp₂‖ / Real.sqrt s ≤ (3 / 2 : ℝ) * ρypp / Real.sqrt s := by gcongr
    dsimp [Q₀] at *; exact ⟨by linarith only [h1.1, hyp₁, h3a],
      by linarith only [h2.1, hyp₂, h3b], by linarith only [h2.2, hyp₂, h3b]⟩
  obtain ⟨hq_diff_raw, hq1_lead_raw⟩ :=
    saddleRay_q_bounds hk hs (yp₁ := yp₁) (yp₂ := yp₂) (ypp₁ := ypp₁) (ypp₂ := ypp₂) hy₁1 hy₂1
  have h18 : (3 / 2 : ℝ) * ‖(ypp₁ - ypp₂) - ((12 * s : ℝ) : ℂ) * (y₁ - y₂)‖ / Real.sqrt s ≤
      (18 * ρy / Real.sqrt s) * ‖y₁ - y₂‖ := by
    have hΔpp : ‖(ypp₁ - ypp₂) - ((12 * s : ℝ) : ℂ) * (y₁ - y₂)‖ ≤ 12 * ρy * ‖y₁ - y₂‖ := by
      rw [show (ypp₁ - ypp₂) - ((12 * s : ℝ) : ℂ) * (y₁ - y₂) =
          6 * (y₁ - y₂) * ((y₁ - (s : ℂ)) + (y₂ - (s : ℂ))) by dsimp [ypp₁, ypp₂]; push_cast; ring,
        norm_mul, norm_mul, Complex.norm_ofNat]
      have hadd : ‖(y₁ - (s : ℂ)) + (y₂ - (s : ℂ))‖ ≤ 2 * ρy :=
        (norm_add_le _ _).trans (by linarith only [hy₁, hy₂])
      exact (mul_le_mul_of_nonneg_left hadd (by positivity)).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔpp (by norm_num))
      (by positivity)).trans_eq (by ring)
  have hq_diff : ∀ r : ℝ, 0 ≤ r →
      ‖q₁₁ r - q₁₂ r‖ ≤ Kq * D ∧ ‖q₂₁ r - q₂₂ r‖ ≤ Kq * D := fun r hr ↦ by
    have hraw := hq_diff_raw r hr
    have h1 : (18 * Real.sqrt s + 90 * ‖ypp₂‖ / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * ‖y₁ - y₂‖ +
        (18 * ρy / Real.sqrt s) * ‖y₁ - y₂‖ ≤ (18 * Real.sqrt s + 90 * ρypp / s ^ (3 / 2 : ℝ) +
        25 / (2 * s ^ 2) + 18 * ρy / Real.sqrt s) * D := by rw [← add_mul]; gcongr
    have h2 : Real.sqrt s * D + (18 * Real.sqrt s + 90 * ρypp / s ^ (3 / 2 : ℝ) +
        25 / (2 * s ^ 2) + 18 * ρy / Real.sqrt s) * D ≤ Kq * D := by
      dsimp [Kq]; nlinarith only [hsq_pos, show 0 ≤ D by positivity]
    exact ⟨by linarith only [hraw.1, hdyp_le, h18, h1, h2],
      by linarith only [hraw.2, hdyp_le, h18, h1, h2]⟩
  have hq1_sub_lead : ∀ t ≥ 0, ‖(q₁₁ t - q₁₂ t) - qLead‖ ≤ (180 * t / Real.sqrt s + ηq) * D :=
    fun t ht ↦ by
      have hc : (180 * t + 360 * ‖y₁ - (s : ℂ)‖) / Real.sqrt s + 90 * ‖ypp₂‖ / s ^ (3 / 2 : ℝ) +
          25 / (2 * s ^ 2) + 18 * ρy / Real.sqrt s ≤ 180 * t / Real.sqrt s + ηq := by
        have h360 : 360 * ‖y₁ - (s : ℂ)‖ / Real.sqrt s ≤ 360 * ρy / Real.sqrt s := by gcongr
        have h90 : 90 * ‖ypp₂‖ / s ^ (3 / 2 : ℝ) ≤ 90 * ρypp / s ^ (3 / 2 : ℝ) := by gcongr
        rw [add_div, show ηq = 360 * ρy / Real.sqrt s + 18 * ρy / Real.sqrt s +
          90 * ρypp / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2) by dsimp [ηq]; ring]
        linarith only [h360, h90]
      have h1 : ((180 * t + 360 * ‖y₁ - (s : ℂ)‖) / Real.sqrt s + 90 * ‖ypp₂‖ / s ^ (3 / 2 : ℝ) +
          25 / (2 * s ^ 2)) * ‖y₁ - y₂‖ + (18 * ρy / Real.sqrt s) * ‖y₁ - y₂‖ ≤
          (180 * t / Real.sqrt s + ηq) * D := by
        rw [← add_mul]; exact mul_le_mul hc hdy_le (norm_nonneg _) (by dsimp [ηq]; positivity)
      linarith only [hq1_lead_raw t ht, h18, h1]
  obtain ⟨hE₂_le, hE_diff_raw, hE₂_sub_G⟩ :=
    saddleRay_phase_bounds hk hs hρy_nn hρy_le hρypp_nn hc₀ hy₁ hy₂ hypp₂ hΔ hR_pos hR_le hH
  have hE_diff_le : ∀ r ≥ 0, ∀ t ≥ r,
      ‖Complex.exp (2 * (φ₁ r - φ₁ t)) - Complex.exp (2 * (φ₂ r - φ₂ t))‖ ≤
        24 * ηφ * D * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) :=
    fun r hr t hrt ↦ le_trans (hE_diff_raw r hr t hrt) (by gcongr)
  have hdm2_bd := saddleRay_m2_diff_bound hs2 (by positivity) (by positivity) (by positivity)
    (by positivity) hC₁_nn hM₂_nn hcontr hm₁_int1 hm₂_int1 hm₁_int2 hm₂_int2 hm₁_bd1
    (fun r hr ↦ (hm₁_bd2 r hr).2) hm₂_bd2 hq_single hq_diff hE₂_le hE_diff_le
  refine ⟨hdm2_bd, ?_⟩
  have hgauss_ex := saddle_gaussian_integral hk hs_pos
  have hsq3 : Real.sqrt s ≤ Real.sqrt (3 * s) := Real.sqrt_le_sqrt (by linarith only [hs_pos])
  have hb_re_lo : (1 / 40 : ℝ) * Real.sqrt s ≤ b.re := by
    rcases hk with rfl | rfl
    · have : b.re = 2 * Real.sqrt (3 * s) := by dsimp [b, e]; rw [stokesDir_zero]; simp
      linarith only [hsq3, this, hsq_pos]
    · have hcos : 1 / 4 < Real.cos (2 * Real.pi / 5) := by
        rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
        nlinarith [cos_pi_div_five_bounds.1]
      have he2 : e ^ 2 = Complex.exp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) := by
        dsimp [e]; rw [stokesDir_def, stokesAngle_def, sq, ← Complex.exp_add, show ((2 * Real.pi *
          ((2 : ℤ) : ℝ) / 5 : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * ((2 : ℤ) : ℝ) / 5 : ℝ) :
          ℂ) * Complex.I = ((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I
          by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hre : b.re = 2 * Real.sqrt (3 * s) * Real.cos (2 * Real.pi / 5) := by
        dsimp [b]; rw [he2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      rw [hre]; nlinarith only [hcos, hsq3, hsq_pos]
  have hqLead_norm : ‖qLead‖ ≤ 5 * Real.sqrt s * D := by
    dsimp [qLead]; rw [norm_mul, norm_stokesDir, one_mul]
    have hsq3_hi : Real.sqrt (3 * s) ≤ 2 * Real.sqrt s := by
      nlinarith only [Real.mul_self_sqrt (by linarith : 0 ≤ 3 * s), Real.mul_self_sqrt hs_pos.le,
        Real.sqrt_nonneg (3 * s), Real.sqrt_nonneg s]
    have h1 := norm_sub_le (yp₁ - yp₂) (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    nlinarith only [h1, mul_le_mul (by linarith only [hsq3_hi] :
      2 * Real.sqrt (3 * s) ≤ 4 * Real.sqrt s) hdy_le (norm_nonneg _) (by positivity), hdyp_le]
  rw [← show -∫ t in Ioi (0 : ℝ), Complex.exp (-b * (t : ℂ) ^ 2) * qLead =
      (if k = 0 then (1 : ℂ) else -1) * ((Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ)) : ℝ) :
        ℂ) * (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) - (yp₁ - yp₂)) by
    rw [integral_mul_const, ← neg_mul, show -(∫ t in Ioi (0 : ℝ), Complex.exp (-b * (t : ℂ) ^ 2)) *
      qLead = (e * ∫ t in Ioi (0 : ℝ), Complex.exp (-b * (t : ℂ) ^ 2)) *
        (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) - (yp₁ - yp₂)) by dsimp [qLead]; ring,
      hgauss_ex.2]]
  exact saddleRay_m1_diff_bound hs1 (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hε₂_nn hM₂_nn (by positivity) hR_pos (by positivity) hgauss_ex.1 hb_re_lo
    hqLead_norm (hm₁_int1 0 le_rfl) (hm₂_int1 0 le_rfl) hm₁_bd2 hdm2_bd
    (fun r hr ↦ ⟨(hq_single r hr).1, (hq_single r hr).2.1⟩) (fun r hr ↦ (hq_diff r hr).1)
    hq1_sub_lead hE₂_le hE_diff_le hE₂_sub_G

private abbrev VolterraEq1 (k : ℤ) (s : ℝ) (x y yp : ℂ) (m : ℝ → ℂ × ℂ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦
    Complex.exp (2 * (laxPhase y (6 * y ^ 2 - x) (stokesU k y ((s : ℂ) + (r : ℂ) *
      stokesDir k)) ((s : ℂ) + (r : ℂ) * stokesDir k) - laxPhase y (6 * y ^ 2 - x)
      (stokesU k y ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k))) *
      (stokesDir k * laxQPlus y yp (6 * y ^ 2 - x) (stokesU k y ((s : ℂ) + (t : ℂ) *
        stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m t).2) (Ioi r) ∧
    (m r).1 = -∫ t in Ioi r, Complex.exp (2 * (laxPhase y (6 * y ^ 2 - x) (stokesU k y
      ((s : ℂ) + (r : ℂ) * stokesDir k)) ((s : ℂ) + (r : ℂ) * stokesDir k) - laxPhase y
      (6 * y ^ 2 - x) (stokesU k y ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) *
        stokesDir k))) * (stokesDir k * laxQPlus y yp (6 * y ^ 2 - x) (stokesU k y ((s : ℂ) +
      (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m t).2

private abbrev VolterraEq2 (k : ℤ) (s : ℝ) (x y yp : ℂ) (m : ℝ → ℂ × ℂ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦ (stokesDir k * laxQMinus y yp (6 * y ^ 2 - x)
    (stokesU k y ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) *
    (m t).1) (Ioi r) ∧ (m r).2 = 1 - ∫ t in Ioi r, (stokesDir k * laxQMinus y yp
    (6 * y ^ 2 - x) (stokesU k y ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) *
      stokesDir k)) * (m t).1

/-- Pointwise-in-$s$ reduction from algebraic $O(s^{-\alpha})$ bounds to the hypotheses of
`saddleRay_volterra_diff_eval`. -/
private lemma saddleRay_volterra_diff_step {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ}
    (hs100 : 100 ≤ s) {x y₁ y₂ yp₁ yp₂ : ℂ} {m₁ m₂ : ℝ → ℂ × ℂ}
    {Cy Cyp Cypp C₁ Cε M₂bd : ℝ} (hCy : 0 ≤ Cy) (hCyp : 0 ≤ Cyp) (hCypp : 0 ≤ Cypp)
    (hC₁ : 0 ≤ C₁) (hCε : 0 ≤ Cε) (hM₂ : 0 ≤ M₂bd)
    (hy1 : ‖y₁ - (s : ℂ)‖ ≤ Cy / s ^ 2) (hy2 : ‖y₂ - (s : ℂ)‖ ≤ Cy / s ^ 2)
    (hyp1 : ‖yp₁‖ ≤ Cyp / s) (hyp2 : ‖yp₂‖ ≤ Cyp / s) (hypp1 : ‖6 * y₁ ^ 2 - x‖ ≤ Cypp / s)
    (hypp2 : ‖6 * y₂ ^ 2 - x‖ ≤ Cypp / s) (i11 : VolterraEq1 k s x y₁ yp₁ m₁)
    (i21 : VolterraEq1 k s x y₂ yp₂ m₂) (i12 : VolterraEq2 k s x y₁ yp₁ m₁)
    (i22 : VolterraEq2 k s x y₂ yp₂ m₂)
    (hm_b1 : ∀ r : ℝ, 0 ≤ r → ‖(m₁ r).1‖ ≤ (C₁ / s) * saddleKernelMajorant s r)
    (hm_b2 : ∀ r : ℝ, 0 ≤ r →
      ‖(m₁ r).2 - 1‖ ≤ Cε / Real.sqrt s ∧ ‖(m₁ r).2‖ ≤ M₂bd ∧ ‖(m₂ r).2‖ ≤ M₂bd)
    (hCy_le : Cy / s ≤ 1 / 80) (hc₀_le : (8 * Cy + 3 / 2 * Cypp) / s ≤ 1 / 2)
    (hΔ_le : 8 * (3 * Cypp + 108 * Cy) * Cy / s ≤ 1)
    (hct_le : 510 * (Cyp + 3 / 2 * Cypp + 5 / 4) ^ 2 / s ≤ 1 / 2)
    (hH_le : (40 + 96 * Cy + 3 * Cypp) * s ^ (-(1 / 4 : ℝ)) ≤ 1) :
    let K_Q := Cyp + 3 / 2 * Cypp + 5 / 4; let K_ηφ := 3 * Cypp + 108 * Cy
    let K_Kq := 20 + 18 * Cy + 90 * Cypp + 25 / 2; let K_ηq := 378 * Cy + 90 * Cypp + 25 / 2
    let K_H := 40 + 96 * Cy + 3 * Cypp
    let C₂ := 340 * (K_Kq * C₁ + K_Q * (24 * K_ηφ * K_Q + 3 * K_Kq) * M₂bd)
    let K_m1 := (24 * K_ηφ * K_Q * M₂bd + 3 * K_Q * C₂ + 3 * K_Kq * Cε + 3 * K_ηq) * 10 +
      10800 + 10 * K_H + 32000
    (∀ r : ℝ, 0 ≤ r → ‖(m₁ r).2 - (m₂ r).2‖ ≤
      (C₂ / s ^ (3 / 4 : ℝ)) * (‖y₁ - y₂‖ + ‖yp₁ - yp₂‖ / Real.sqrt s)) ∧
    ‖((m₁ 0).1 - (m₂ 0).1) - (if k = 0 then (1 : ℂ) else -1) *
        ((Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) *
        (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) - (yp₁ - yp₂))‖ ≤
      (K_m1 * s ^ (-(1 / 8 : ℝ))) * (‖y₁ - y₂‖ + ‖yp₁ - yp₂‖ / Real.sqrt s) := by
  dsimp only
  have hs_pos : 0 < s := by linarith only [hs100]
  have hs1 : (1 : ℝ) ≤ s := by linarith only [hs100]
  have hs2_1 : (1 : ℝ) ≤ s ^ 2 := by nlinarith only [hs1]
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hsq_ge1 : 1 ≤ Real.sqrt s := (Real.le_sqrt (by norm_num) hs_pos.le).mpr (by linarith)
  have hsq_le : Real.sqrt s ≤ s := (Real.sqrt_le_left hs_pos.le).mpr (by nlinarith only [hs1])
  have hsq_div : Real.sqrt s / s = 1 / Real.sqrt s := by
    rw [div_eq_div_iff hs_pos.ne' hsq_pos.ne', one_mul, Real.mul_self_sqrt hs_pos.le]
  have hrp {e₁ e₂ : ℝ} (h : e₁ ≤ e₂) : s ^ e₁ ≤ s ^ e₂ := Real.rpow_le_rpow_of_exponent_le hs1 h
  set ρy := Cy / s ^ 2; set ρyp := Cyp / s; set ρypp := Cypp / s; set R := s ^ (-(1 / 8 : ℝ))
  set K_Q := Cyp + 3 / 2 * Cypp + 5 / 4; set K_ηφ := 3 * Cypp + 108 * Cy
  set K_Kq := 20 + 18 * Cy + 90 * Cypp + 25 / 2; set K_ηq := 378 * Cy + 90 * Cypp + 25 / 2
  set K_H := 40 + 96 * Cy + 3 * Cypp; set K_prod := K_Q * (24 * K_ηφ * K_Q + 3 * K_Kq) * M₂bd
  set C₂ := 340 * (K_Kq * C₁ + K_prod)
  set K_m1 := (24 * K_ηφ * K_Q * M₂bd + 3 * K_Q * C₂ + 3 * K_Kq * Cε + 3 * K_ηq) * 10 +
    10800 + 10 * K_H + 32000
  set Q₀ := ρyp + (3 / 2 : ℝ) * ρypp / Real.sqrt s + 5 / (4 * s)
  set ηφ := 3 * ρypp / Real.sqrt s + 108 * Real.sqrt s * ρy
  set Kq := 20 * Real.sqrt s + 18 * ρy / Real.sqrt s + 90 * ρypp / s ^ (3 / 2 : ℝ) +
    25 / (2 * s ^ 2)
  set ηq := 378 * ρy / Real.sqrt s + 90 * ρypp / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)
  set Hbd := 40 * R ^ 2 / Real.sqrt s + (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * ρy +
    3 * ρypp / Real.sqrt s
  set C_m2 := 340 * (Kq * (C₁ / s) + Q₀ * (24 * ηφ * Q₀ + 3 * Kq) * M₂bd) / s ^ (1 / 4 : ℝ)
  have hQ₀_nn : 0 ≤ Q₀ := by dsimp [Q₀, ρyp, ρypp]; positivity
  have hR_le1 : R ≤ 1 := (hrp (by norm_num : -(1 / 8 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero s)
  have hρy_le : ρy ≤ 1 / 80 := le_trans (by dsimp [ρy]; gcongr; nlinarith only [hs1]) hCy_le
  have h32_ypp : (3 / 2 : ℝ) * ρypp / Real.sqrt s ≤ (3 / 2 : ℝ) * Cypp / s :=
    (show (3 / 2 : ℝ) * ρypp / Real.sqrt s = ((3 / 2 : ℝ) * Cypp / s) / Real.sqrt s by
      dsimp [ρypp]; ring).symm ▸ div_le_self (by positivity) hsq_ge1
  have h2s_le : Real.sqrt (2 * s) ≤ 2 * Real.sqrt s := by
    rw [Real.sqrt_mul (by norm_num)]
    nlinarith only [(Real.sqrt_le_left (by norm_num)).mpr (by norm_num : (2 : ℝ) ≤ 2 ^ 2), hsq_pos]
  have hc₀ : (4 * Real.sqrt (2 * s) * ρy + (3 / 2 : ℝ) * ρypp / Real.sqrt s) ^ 2 ≤
      (1 / 40 : ℝ) * Real.sqrt s := by
    have h1a : 4 * Real.sqrt (2 * s) * ρy ≤ 8 * Cy / s := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_trans h2s_le (mul_le_mul_of_nonneg_left hsq_le (by norm_num)))
        (by norm_num : (0 : ℝ) ≤ 4)) (by dsimp [ρy]; positivity)).trans_eq
      (by dsimp [ρy]; field_simp [hs_pos.ne']; ring)
    have hval : 4 * Real.sqrt (2 * s) * ρy + (3 / 2 : ℝ) * ρypp / Real.sqrt s ≤ 1 / 2 := by
      rw [add_div] at hc₀_le; linarith only [h1a, h32_ypp, hc₀_le]
    have h10 : 10 ≤ Real.sqrt s := (Real.le_sqrt (by norm_num) hs_pos.le).mpr (by linarith)
    nlinarith only [hval, h10, show 0 ≤ 4 * Real.sqrt (2 * s) * ρy +
      (3 / 2 : ℝ) * ρypp / Real.sqrt s by dsimp [ρy, ρypp]; positivity]
  have hηφ_le : ηφ ≤ K_ηφ / s := by
    have h1a : 3 * ρypp / Real.sqrt s ≤ 3 * Cypp / s := (show 3 * ρypp / Real.sqrt s =
      (3 * Cypp / s) / Real.sqrt s by dsimp [ρypp]; ring).symm ▸ div_le_self (by positivity) hsq_ge1
    have h2a : 108 * Real.sqrt s * ρy ≤ 108 * Cy / s :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 108))
        (by dsimp [ρy]; positivity)).trans_eq (by dsimp [ρy]; field_simp [hs_pos.ne'])
    dsimp [ηφ, K_ηφ]; rw [add_div]; linarith only [h1a, h2a]
  have hΔ : 8 * ηφ * ρy ≤ 1 := le_trans ((mul_le_mul (mul_le_mul_of_nonneg_left hηφ_le
    (by norm_num)) (by dsimp [ρy]; gcongr; nlinarith only [hs1] : ρy ≤ Cy / s)
    (by dsimp [ρy]; positivity) (by positivity)).trans_eq (by ring))
    (div_le_one_of_le₀ (le_trans hΔ_le hs1) hs_pos.le)
  have hQ₀_le : Q₀ ≤ K_Q / s := by
    dsimp [Q₀, K_Q, ρyp]; linarith only [h32_ypp, show (Cyp + 3 / 2 * Cypp + 5 / 4) / s =
      Cyp / s + (3 / 2 : ℝ) * Cypp / s + 5 / (4 * s) by ring]
  have hcontr : 3 * Q₀ ^ 2 * (170 / s ^ (1 / 4 : ℝ)) ≤ 1 / 2 := le_trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ₀_nn hQ₀_le 2) (by norm_num))
    (div_le_self (by norm_num) (Real.one_le_rpow hs1 (by norm_num))) (by positivity)
    (by positivity)).trans_eq (by ring)) (le_trans (div_le_self (by positivity) hs1) hct_le)
  have hR2 : R ^ 2 = s ^ (-(1 / 4 : ℝ)) := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
  have hR3 : R ^ 3 = s ^ (-(3 / 8 : ℝ)) := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
  have hHbd_le : Hbd ≤ K_H * s ^ (-(3 / 4 : ℝ)) := by
    have h1a : 40 * R ^ 2 / Real.sqrt s = 40 * s ^ (-(3 / 4 : ℝ)) := by
      rw [hR2, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le, mul_assoc,
        ← Real.rpow_add hs_pos]; norm_num
    have h2a : 80 * R / Real.sqrt s * ρy ≤ 80 * Cy * s ^ (-(3 / 4 : ℝ)) := by
      rw [show 80 * R / Real.sqrt s * ρy = 80 * Cy * (R / Real.sqrt s) * (1 / s ^ 2) by
        dsimp [ρy]; ring]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_one hsq_pos).mpr
        (le_trans hR_le1 hsq_ge1)) (by positivity))
        (show (1 / s ^ 2 : ℝ) ≤ s ^ (-(3 / 4 : ℝ)) from by
          rw [one_div, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs_pos.le]; exact hrp
            (by norm_num)) (by positivity) (by positivity)).trans_eq (by ring)
    have h2b : 8 * Real.sqrt (2 * s) * ρy ≤ 16 * Cy * s ^ (-(3 / 4 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2s_le
        (by norm_num : (0 : ℝ) ≤ 8)) (show 0 ≤ ρy from by dsimp [ρy]; positivity)
      rw [show 8 * (2 * Real.sqrt s) * ρy = 16 * Cy * (Real.sqrt s / s ^ 2) by
        dsimp [ρy]; ring] at hm
      exact le_trans hm (mul_le_mul_of_nonneg_left (by rw [Real.sqrt_eq_rpow,
        ← Real.rpow_natCast s 2, ← Real.rpow_sub hs_pos]; exact hrp (by norm_num)) (by positivity))
    have h3a : 3 * ρypp / Real.sqrt s ≤ 3 * Cypp * s ^ (-(3 / 4 : ℝ)) :=
      (mul_le_mul_of_nonneg_left (show (1 / (s * Real.sqrt s) : ℝ) ≤ s ^ (-(3 / 4 : ℝ)) from by
        rw [Real.sqrt_eq_rpow, one_div, mul_inv, ← Real.rpow_neg_one s,
          ← Real.rpow_neg hs_pos.le, ← Real.rpow_add hs_pos]; exact hrp (by norm_num))
        (by positivity : 0 ≤ 3 * Cypp)).trans_eq' (by dsimp [ρypp]; ring)
    dsimp [Hbd, K_H]; nlinarith only [h1a, h2a, h2b, h3a]
  have hH : R * Hbd ≤ 1 := le_trans ((mul_le_mul hR_le1 hHbd_le
    (by dsimp [Hbd, ρy, ρypp]; positivity) (by norm_num)).trans_eq (one_mul _))
    (le_trans (mul_le_mul_of_nonneg_left (hrp (by norm_num : -(3 / 4 : ℝ) ≤ -(1 / 4)))
      (by dsimp [K_H]; positivity : 0 ≤ K_H)) hH_le)
  have h_yd : ρy / Real.sqrt s ≤ Cy :=
    le_trans (div_le_self (by dsimp [ρy]; positivity) hsq_ge1) (div_le_self hCy hs2_1)
  have h_yppd : ρypp / s ^ (3 / 2 : ℝ) ≤ Cypp := le_trans
    (div_le_self (by dsimp [ρypp]; positivity) (Real.one_le_rpow hs1 (by norm_num)))
    (div_le_self hCypp hs1)
  have h_c25 : 25 / (2 * s ^ 2) ≤ 25 / 2 :=
    (show (25 : ℝ) / (2 * s ^ 2) = (25 / 2) / s ^ 2 by ring) ▸ div_le_self (by norm_num) hs2_1
  have hηq_le : ηq ≤ K_ηq := by
    rw [show ηq = 378 * (ρy / Real.sqrt s) + 90 * (ρypp / s ^ (3 / 2 : ℝ)) + 25 / (2 * s ^ 2)
      by dsimp [ηq]; ring]; dsimp [K_ηq]; linarith only [h_yd, h_yppd, h_c25]
  have hKq_le : Kq ≤ K_Kq * Real.sqrt s := by
    have h1 : 18 * (ρy / Real.sqrt s) + 90 * (ρypp / s ^ (3 / 2 : ℝ)) + 25 / (2 * s ^ 2) ≤
        18 * Cy + 90 * Cypp + 25 / 2 := by linarith only [h_yd, h_yppd, h_c25]
    dsimp [Kq, K_Kq]; rw [show 18 * ρy / Real.sqrt s = 18 * (ρy / Real.sqrt s) by ring,
      show 90 * ρypp / s ^ (3 / 2 : ℝ) = 90 * (ρypp / s ^ (3 / 2 : ℝ)) by ring]
    nlinarith only [h1, le_mul_of_one_le_right (by positivity :
      0 ≤ 18 * Cy + 90 * Cypp + 25 / 2) hsq_ge1]
  have h24 : 24 * ηφ * Q₀ ≤ 24 * K_ηφ * K_Q := le_trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left hηφ_le (by norm_num)) hQ₀_le hQ₀_nn (by positivity)).trans_eq
    (by ring)) (div_le_self (by positivity) hs2_1)
  have hCm2_le : C_m2 ≤ C₂ / s ^ (3 / 4 : ℝ) := by
    have ht1 : Kq * (C₁ / s) ≤ K_Kq * C₁ / Real.sqrt s :=
      (mul_le_mul_of_nonneg_right hKq_le (by positivity : 0 ≤ C₁ / s)).trans_eq (by
        rw [show K_Kq * Real.sqrt s * (C₁ / s) = K_Kq * C₁ * (Real.sqrt s / s) by ring, hsq_div]
        ring)
    have ha : 24 * ηφ * Q₀ + 3 * Kq ≤ (24 * K_ηφ * K_Q + 3 * K_Kq) * Real.sqrt s := by
      linarith only [h24, le_mul_of_one_le_right (by positivity : 0 ≤ 24 * K_ηφ * K_Q) hsq_ge1,
        hKq_le]
    have ht2 : Q₀ * (24 * ηφ * Q₀ + 3 * Kq) * M₂bd ≤ K_prod / Real.sqrt s :=
      (mul_le_mul_of_nonneg_right (mul_le_mul hQ₀_le ha (by positivity)
        (by positivity)) hM₂).trans_eq (by rw [show K_Q / s * ((24 * K_ηφ * K_Q + 3 * K_Kq) *
        Real.sqrt s) * M₂bd = K_prod * (Real.sqrt s / s) by dsimp [K_prod]; ring, hsq_div]; ring)
    have hsum : Kq * (C₁ / s) + Q₀ * (24 * ηφ * Q₀ + 3 * Kq) * M₂bd ≤
        (K_Kq * C₁ + K_prod) / Real.sqrt s := by rw [add_div]; linarith only [ht1, ht2]
    have hs34 : Real.sqrt s * s ^ (1 / 4 : ℝ) = s ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos]; norm_num
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 340))
      (by positivity : 0 ≤ s ^ (1 / 4 : ℝ))).trans_eq (by rw [mul_div_assoc', div_div, hs34])
  have hCm1_le : (24 * ηφ * Q₀ * M₂bd + 3 * Q₀ * C_m2 + 3 * Kq * (Cε / Real.sqrt s) + 3 * ηq) *
      (10 / s ^ (1 / 4 : ℝ)) + 10800 / s + 10 * Real.sqrt s * R ^ 2 * Hbd +
      32000 / (Real.sqrt s * R ^ 3) ≤ K_m1 * R := by
    have h_p2 : 3 * Q₀ * C_m2 ≤ 3 * K_Q * C₂ := le_trans ((mul_le_mul (mul_le_mul_of_nonneg_left
      hQ₀_le (by norm_num)) hCm2_le (by dsimp [C_m2]; positivity) (by positivity)).trans_eq
      (by ring)) (div_le_self (by positivity)
        (one_le_mul_of_one_le_of_one_le hs1 (Real.one_le_rpow hs1 (by norm_num))))
    have h_p3 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKq_le
      (by norm_num : (0 : ℝ) ≤ 3)) (by positivity : 0 ≤ Cε / Real.sqrt s)).trans_eq (by
      rw [show 3 * (K_Kq * Real.sqrt s) * (Cε / Real.sqrt s) = (3 * K_Kq * Cε) *
        (Real.sqrt s / Real.sqrt s) by ring, div_self hsq_pos.ne', mul_one])
    have h_b0 : (24 * ηφ * Q₀ * M₂bd + 3 * Q₀ * C_m2 + 3 * Kq * (Cε / Real.sqrt s) + 3 * ηq) *
        (10 / s ^ (1 / 4 : ℝ)) ≤
        (24 * K_ηφ * K_Q * M₂bd + 3 * K_Q * C₂ + 3 * K_Kq * Cε + 3 * K_ηq) * 10 * R := by
      have hb_le : 24 * ηφ * Q₀ * M₂bd + 3 * Q₀ * C_m2 + 3 * Kq * (Cε / Real.sqrt s) + 3 * ηq ≤
          24 * K_ηφ * K_Q * M₂bd + 3 * K_Q * C₂ + 3 * K_Kq * Cε + 3 * K_ηq := by
        linarith only [mul_le_mul_of_nonneg_right h24 hM₂, h_p2, h_p3, hηq_le]
      have hr4 : (10 : ℝ) / s ^ (1 / 4 : ℝ) ≤ 10 * R := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hs_pos.le]
        exact mul_le_mul_of_nonneg_left (hrp (by norm_num)) (by norm_num)
      exact (mul_le_mul hb_le hr4 (by positivity) (by positivity)).trans_eq (by ring)
    have h_g' : 10 * Real.sqrt s * R ^ 2 * Hbd ≤ 10 * K_H * R :=
      ((mul_le_mul_of_nonneg_left hHbd_le (by positivity)).trans_eq
        (show 10 * Real.sqrt s * R ^ 2 * (K_H * s ^ (-(3 / 4 : ℝ))) =
            10 * K_H * s ^ (-(1 / 2 : ℝ)) by
          rw [show 10 * Real.sqrt s * R ^ 2 * (K_H * s ^ (-(3 / 4 : ℝ))) =
            10 * K_H * (Real.sqrt s * R ^ 2 * s ^ (-(3 / 4 : ℝ))) by ring, hR2,
            Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos,
            show (1 / 2 : ℝ) + -(1 / 4) + -(3 / 4) = -(1 / 2) by norm_num])).trans
        (mul_le_mul_of_nonneg_left (hrp (by norm_num)) (by positivity))
    have h_t : 32000 / (Real.sqrt s * R ^ 3) = 32000 * R := by
      rw [hR3, Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos, div_eq_mul_inv,
        show (1 / 2 : ℝ) + -(3 / 8) = 1 / 8 by norm_num, ← Real.rpow_neg hs_pos.le]
    have h_c : 10800 / s ≤ 10800 * R := (mul_le_mul_of_nonneg_left (show (1 : ℝ) / s ≤ R by
      rw [one_div, ← Real.rpow_neg_one s]; exact hrp (by norm_num)) (by positivity)).trans_eq'
      (by ring)
    dsimp [K_m1]; linarith only [h_b0, h_c, h_g', h_t]
  have hev := saddleRay_volterra_diff_eval hk hs100 (x := x) (y₁ := y₁) (y₂ := y₂)
    (yp₁ := yp₁) (yp₂ := yp₂) (ρy := ρy) (ρyp := ρyp) (ρypp := ρypp) (C₁ := C₁ / s)
    (ε₂ := Cε / Real.sqrt s) (M₂bd := M₂bd) (R := R) (by positivity) hρy_le (by positivity)
    (by positivity) (by positivity) (by positivity) hM₂ (by positivity) (le_trans hR_le1 hs1)
    hc₀ hy1 hy2 hyp1 hyp2 hypp1 hypp2 hΔ hcontr hH i11 i21 i12 i22 hm_b1
    (fun r hr ↦ ⟨(hm_b2 r hr).1, (hm_b2 r hr).2.1⟩) (fun r hr ↦ (hm_b2 r hr).2.2)
  dsimp only at hev; have hD_nn : 0 ≤ ‖y₁ - y₂‖ + ‖yp₁ - yp₂‖ / Real.sqrt s := by positivity
  exact ⟨fun r hr ↦ le_trans (hev.1 r hr) (mul_le_mul_of_nonneg_right hCm2_le hD_nn),
    le_trans hev.2 (mul_le_mul_of_nonneg_right hCm1_le hD_nn)⟩

/-- Asymptotic (`Filter.atTop`) steepest-descent perturbation estimate for saddle-ray Volterra
profiles as $s \to +\infty$, yielding $O(s^{-3/4} D(s))$ on $m_2$ and $o(D(s))$ on $(m_1)_1$
for $D(s) = \|y_1(s) - y_2(s)\| + \|y_1'(s) - y_2'(s)\| / \sqrt{s}$. -/
public theorem saddleRay_volterra_diff_isLittleO {k : ℤ} (hk : k = 0 ∨ k = 2)
    {x y₁ y₂ yp₁ yp₂ : ℝ → ℂ} {m₁ m₂ : ℝ → ℝ → ℂ × ℂ}
    (hy₁ : (fun s : ℝ ↦ y₁ s - (s : ℂ)) =O[atTop] fun s : ℝ ↦ s ^ (-(2 : ℝ)))
    (hy₂ : (fun s : ℝ ↦ y₂ s - (s : ℂ)) =O[atTop] fun s : ℝ ↦ s ^ (-(2 : ℝ)))
    (hyp₁ : yp₁ =O[atTop] fun s : ℝ ↦ s⁻¹) (hyp₂ : yp₂ =O[atTop] fun s : ℝ ↦ s⁻¹)
    (hypp₁ : (fun s : ℝ ↦ 6 * y₁ s ^ 2 - x s) =O[atTop] fun s : ℝ ↦ s⁻¹)
    (hypp₂ : (fun s : ℝ ↦ 6 * y₂ s ^ 2 - x s) =O[atTop] fun s : ℝ ↦ s⁻¹)
    (hm₁_int1 : ∀ᶠ s in atTop, ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦ Complex.exp (2 *
      (laxPhase (y₁ s) (6 * y₁ s ^ 2 - x s) (stokesU k (y₁ s) ((s : ℂ) + (r : ℂ) * stokesDir k))
        ((s : ℂ) + (r : ℂ) * stokesDir k) - laxPhase (y₁ s) (6 * y₁ s ^ 2 - x s) (stokesU k (y₁ s)
        ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k))) * (stokesDir k *
      laxQPlus (y₁ s) (yp₁ s) (6 * y₁ s ^ 2 - x s) (stokesU k (y₁ s) ((s : ℂ) + (t : ℂ) *
        stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₁ s t).2) (Ioi r) ∧ (m₁ s r).1 =
      -∫ t in Ioi r, Complex.exp (2 * (laxPhase (y₁ s) (6 * y₁ s ^ 2 - x s) (stokesU k (y₁ s)
        ((s : ℂ) + (r : ℂ) * stokesDir k)) ((s : ℂ) + (r : ℂ) * stokesDir k) - laxPhase (y₁ s)
        (6 * y₁ s ^ 2 - x s) (stokesU k (y₁ s) ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) +
        (t : ℂ) * stokesDir k))) * (stokesDir k * laxQPlus (y₁ s) (yp₁ s) (6 * y₁ s ^ 2 - x s)
        (stokesU k (y₁ s) ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) *
        (m₁ s t).2)
    (hm₂_int1 : ∀ᶠ s in atTop, ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦ Complex.exp (2 *
      (laxPhase (y₂ s) (6 * y₂ s ^ 2 - x s) (stokesU k (y₂ s) ((s : ℂ) + (r : ℂ) * stokesDir k))
        ((s : ℂ) + (r : ℂ) * stokesDir k) - laxPhase (y₂ s) (6 * y₂ s ^ 2 - x s) (stokesU k (y₂ s)
        ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k))) * (stokesDir k *
      laxQPlus (y₂ s) (yp₂ s) (6 * y₂ s ^ 2 - x s) (stokesU k (y₂ s) ((s : ℂ) + (t : ℂ) *
        stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₂ s t).2) (Ioi r) ∧ (m₂ s r).1 =
      -∫ t in Ioi r, Complex.exp (2 * (laxPhase (y₂ s) (6 * y₂ s ^ 2 - x s) (stokesU k (y₂ s)
        ((s : ℂ) + (r : ℂ) * stokesDir k)) ((s : ℂ) + (r : ℂ) * stokesDir k) - laxPhase (y₂ s)
        (6 * y₂ s ^ 2 - x s) (stokesU k (y₂ s) ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) +
        (t : ℂ) * stokesDir k))) * (stokesDir k * laxQPlus (y₂ s) (yp₂ s) (6 * y₂ s ^ 2 - x s)
        (stokesU k (y₂ s) ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) *
        (m₂ s t).2)
    (hm₁_int2 : ∀ᶠ s in atTop, ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦ (stokesDir k *
      laxQMinus (y₁ s) (yp₁ s) (6 * y₁ s ^ 2 - x s) (stokesU k (y₁ s) ((s : ℂ) + (t : ℂ) *
        stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₁ s t).1) (Ioi r) ∧ (m₁ s r).2 =
      1 - ∫ t in Ioi r, (stokesDir k * laxQMinus (y₁ s) (yp₁ s) (6 * y₁ s ^ 2 - x s)
        (stokesU k (y₁ s) ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) *
        (m₁ s t).1)
    (hm₂_int2 : ∀ᶠ s in atTop, ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦ (stokesDir k *
      laxQMinus (y₂ s) (yp₂ s) (6 * y₂ s ^ 2 - x s) (stokesU k (y₂ s) ((s : ℂ) + (t : ℂ) *
        stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₂ s t).1) (Ioi r) ∧ (m₂ s r).2 =
      1 - ∫ t in Ioi r, (stokesDir k * laxQMinus (y₂ s) (yp₂ s) (6 * y₂ s ^ 2 - x s)
        (stokesU k (y₂ s) ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) *
        (m₂ s t).1)
    (hm_bds : ∃ C₁ Cε M₂bd : ℝ, ∀ᶠ s in atTop, ∀ r : ℝ, 0 ≤ r →
      ‖(m₁ s r).1‖ ≤ (C₁ / s) * saddleKernelMajorant s r ∧
      ‖(m₁ s r).2 - 1‖ ≤ Cε / Real.sqrt s ∧ ‖(m₁ s r).2‖ ≤ M₂bd ∧ ‖(m₂ s r).2‖ ≤ M₂bd) :
    let D : ℝ → ℝ := fun s ↦ ‖y₁ s - y₂ s‖ + ‖yp₁ s - yp₂ s‖ / Real.sqrt s
    (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ᶠ s in atTop, ∀ r : ℝ, 0 ≤ r →
      ‖(m₁ s r).2 - (m₂ s r).2‖ ≤ (C₂ / s ^ (3 / 4 : ℝ)) * D s) ∧
    (fun s : ℝ ↦ ((m₁ s 0).1 - (m₂ s 0).1) - (if k = 0 then (1 : ℂ) else -1) *
        ((Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) *
        (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ s - y₂ s) - (yp₁ s - yp₂ s))) =o[atTop] D := by
  obtain ⟨Cy₁, hy₁_ev⟩ := isBigO_iff.mp hy₁; obtain ⟨Cy₂, hy₂_ev⟩ := isBigO_iff.mp hy₂
  obtain ⟨Cyp₁, hyp₁_ev⟩ := isBigO_iff.mp hyp₁; obtain ⟨Cyp₂, hyp₂_ev⟩ := isBigO_iff.mp hyp₂
  obtain ⟨Cypp₁, hypp₁_ev⟩ := isBigO_iff.mp hypp₁; obtain ⟨Cypp₂, hypp₂_ev⟩ := isBigO_iff.mp hypp₂
  obtain ⟨C₁₀, Cε₀, M₂₀, hm_ev⟩ := hm_bds
  let Cy := max (max Cy₁ Cy₂) 0; let Cyp := max (max Cyp₁ Cyp₂) 0
  let Cypp := max (max Cypp₁ Cypp₂) 0; let C₁ := max C₁₀ 0; let Cε := max Cε₀ 0
  let M₂bd := max M₂₀ 0; let K_Q := Cyp + 3 / 2 * Cypp + 5 / 4; let K_ηφ := 3 * Cypp + 108 * Cy
  let K_Kq := 20 + 18 * Cy + 90 * Cypp + 25 / 2; let K_ηq := 378 * Cy + 90 * Cypp + 25 / 2
  let K_H := 40 + 96 * Cy + 3 * Cypp
  let C₂ := 340 * (K_Kq * C₁ + K_Q * (24 * K_ηφ * K_Q + 3 * K_Kq) * M₂bd)
  let K_m1 := (24 * K_ηφ * K_Q * M₂bd + 3 * K_Q * C₂ + 3 * K_Kq * Cε + 3 * K_ηq) * 10 +
    10800 + 10 * K_H + 32000
  have h_inv_le (C ε : ℝ) (hε : 0 < ε) : ∀ᶠ s : ℝ in atTop, C / s ≤ ε :=
    (show Tendsto (fun s : ℝ ↦ C * s⁻¹) atTop (𝓝 0) from by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C).eventually
      (Iic_mem_nhds hε) |>.mono fun _ hs ↦ by simpa [div_eq_mul_inv] using hs
  have h_ev6 : ∀ᶠ s : ℝ in atTop, K_H * s ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    (show Tendsto (fun s : ℝ ↦ K_H * s ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) from by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num)).const_mul K_H).eventually
      (Iic_mem_nhds (by norm_num))
  have h_main_ev : ∀ᶠ s : ℝ in atTop, (∀ r : ℝ, 0 ≤ r → ‖(m₁ s r).2 - (m₂ s r).2‖ ≤
        (C₂ / s ^ (3 / 4 : ℝ)) * (‖y₁ s - y₂ s‖ + ‖yp₁ s - yp₂ s‖ / Real.sqrt s)) ∧
      ‖((m₁ s 0).1 - (m₂ s 0).1) - (if k = 0 then (1 : ℂ) else -1) *
          ((Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) *
          (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ s - y₂ s) - (yp₁ s - yp₂ s))‖ ≤
        (K_m1 * s ^ (-(1 / 8 : ℝ))) * (‖y₁ s - y₂ s‖ + ‖yp₁ s - yp₂ s‖ / Real.sqrt s) := by
    filter_upwards [hy₁_ev, hy₂_ev, hyp₁_ev, hyp₂_ev, hypp₁_ev, hypp₂_ev, hm₁_int1, hm₂_int1,
      hm₁_int2, hm₂_int2, hm_ev, eventually_ge_atTop (100 : ℝ),
      h_inv_le Cy (1 / 80) (by norm_num), h_inv_le (8 * K_ηφ * Cy) 1 (by norm_num),
      h_inv_le (8 * Cy + 3 / 2 * Cypp) (1 / 2) (by norm_num),
      h_inv_le (510 * K_Q ^ 2) (1 / 2) (by norm_num), h_ev6] with s
      h1 h2 hp1 h_p2 hpp1 hpp2 i11 i21 i12 i22 hmb hs100 hCy_le hΔ_le hc₀_le hct_le hH_le
    have hs_pos : 0 < s := by linarith only [hs100]
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have h_s2 : ‖s ^ (-(2 : ℝ))‖ = 1 / s ^ 2 := by rw [Real.norm_of_nonneg
      (Real.rpow_nonneg hs_pos.le _), Real.rpow_neg hs_pos.le, ← Real.rpow_natCast s 2]; simp
    have h_sinv : ‖s⁻¹‖ = 1 / s := by rw [Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), one_div]
    rw [h_s2] at h1 h2; rw [h_sinv] at hp1 h_p2 hpp1 hpp2
    have hmul {x A d : ℝ} (B : ℝ) (hd : 0 ≤ d) (hB : A ≤ B) (hx : x ≤ A * (1 / d)) :
        x ≤ B / d := (hx.trans (mul_le_mul_of_nonneg_right hB (by positivity))).trans_eq (by ring)
    exact saddleRay_volterra_diff_step hk hs100 (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      (hmul Cy (sq_nonneg s) (le_trans (le_max_left _ _) (le_max_left _ _)) h1)
      (hmul Cy (sq_nonneg s) (le_trans (le_max_right _ _) (le_max_left _ _)) h2)
      (hmul Cyp hs_pos.le (le_trans (le_max_left _ _) (le_max_left _ _)) hp1)
      (hmul Cyp hs_pos.le (le_trans (le_max_right _ _) (le_max_left _ _)) h_p2)
      (hmul Cypp hs_pos.le (le_trans (le_max_left _ _) (le_max_left _ _)) hpp1)
      (hmul Cypp hs_pos.le (le_trans (le_max_right _ _) (le_max_left _ _)) hpp2) i11 i21 i12 i22
      (fun r hr ↦ le_trans (hmb r hr).1 (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_max_left _ _) hs_pos.le) (saddleKernelMajorant_nonneg hs_pos hr)))
      (fun r hr ↦ ⟨le_trans (hmb r hr).2.1 (div_le_div_of_nonneg_right (le_max_left _ _)
        hsq_pos.le), le_trans (hmb r hr).2.2.1 (le_max_left _ _), le_trans (hmb r hr).2.2.2
        (le_max_left _ _)⟩) hCy_le hc₀_le hΔ_le hct_le hH_le
  dsimp only; refine ⟨⟨C₂, by positivity, h_main_ev.mono fun s hs r hr ↦ hs.1 r hr⟩, ?_⟩
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [h_main_ev, (show Tendsto (fun s : ℝ ↦ K_m1 * s ^ (-(1 / 8 : ℝ))) atTop (𝓝 0)
    from by simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num)).const_mul K_m1
    ).eventually (Iic_mem_nhds hc)] with s hs hKm1
  rw [Real.norm_of_nonneg (by positivity)]
  exact le_trans hs.2 (mul_le_mul_of_nonneg_right hKm1 (by positivity))
end PaperLib.Analysis.ODE.PainleveI
