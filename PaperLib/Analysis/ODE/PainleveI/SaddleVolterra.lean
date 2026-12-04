/-
Copyright (c) 2026 PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Formalization Team
-/
module

public import PaperLib.Analysis.ODE.PainleveI.SaddleGeometry
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Saddle-Point Volterra Representation for $\psi_0$ and $\psi_2$

Using the saddle-point identities and straight-ray geometry from `SaddleGeometry`, this module
establishes:

1. **Shifted-ray identification**: the canonical Stokes solution $\psi_2$ satisfies the standard
   asymptotic normalization $(0, 1)$ along the shifted ray $s + r e_2$ as $r \to +\infty$, proved
   via horizontal transport along $R e_2 + t$ ($t \in [0, s]$) where $\mathrm{Re}\,\Phi_2' < 0$.
2. **Volterra representation from the saddle**: for large $s \ge 1000^8$, `stokesSolution k x y yp`
   ($k \in \{0, 2\}$) admits a continuous Volterra representation $m_k$ along
   $\gamma_k(r) = s + r e_k$ with exact integral equations and quantitative bounds for both
   components.

## References

- A. A. Kapaev, *Asymptotic behavior of the solutions of the Painlevé equation of the first kind*,
  Differ. Uravn. **24** (1988), 1684–1695.
- A. A. Kapaev, *Quasi-linear Stokes phenomenon for the Painlevé first equation*,
  J. Phys. A: Math. Gen. **37** (2004), 11149–11167.
- A. S. Fokas, A. R. Its, A. A. Kapaev, and V. Yu. Novokshenov,
  *Painlevé Transcendents: The Riemann–Hilbert Approach*, Math. Surveys Monogr. **128**,
  AMS, 2006.
-/

open MeasureTheory Set Filter Topology

namespace PaperLib.Analysis.PainleveI

public section

/-! ### 1. Shifted-Ray Asymptotic Identification for $\psi_2$ -/

section ShiftRayAsymp

/-- Along the shifted ray $\lambda(r) = s + r e_2$ ($s > 0$), the canonical Stokes solution
$\psi_2$ retains the standard asymptotic normalization $(0, 1)$ as $r \to +\infty$. -/
theorem stokesSolution_two_shift_tendsto {s : ℝ} (hs : 0 < s) (x y yp : ℂ) :
    Tendsto (fun r : ℝ ↦
      let ζ : ℂ := (s : ℂ) + (r : ℂ) * stokesDir 2
      Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU 2 y ζ) ζ) •
        laxGaugeTInv (stokesU 2 y ζ) (stokesSolution 2 x y yp ζ)) atTop (𝓝 (0, 1)) := by
  set e := stokesDir 2
  set ypp := 6 * y ^ 2 - x
  set ψ₂ := stokesSolution 2 x y yp
  set Q : ℝ := ‖yp‖ + ‖ypp‖ + 1
  have hQ_pos : 0 < Q := by positivity
  -- Gauge vector along the unshifted ray `R * e` tends to `(0, 1)` as `R → ∞`
  have hlim0 : Tendsto (fun R : ℝ ↦
      Complex.exp (laxPhase y ypp (stokesU 2 y ((R : ℂ) * e)) ((R : ℂ) * e)) •
        laxGaugeTInv (stokesU 2 y ((R : ℂ) * e)) (ψ₂ ((R : ℂ) * e))) atTop (𝓝 (0, 1)) := by
    have h := (stokesSolution_tendsto 2 x y yp).comp
      (tendsto_atTop_add_const_right atTop (-stokesRadius x y yp) tendsto_id)
    refine h.congr fun R ↦ ?_
    simp only [Function.comp_def, id_eq, show stokesRadius x y yp + (R + -stokesRadius x y yp) = R
      by ring, ypp, e, ψ₂]
  -- Threshold R₀ large enough for horizontal transport from `R * e` to `s + R * e`
  set R₀ : ℝ := max (max 100 (8 * (s + 2 * ‖y‖ + 1)))
    ((4 * (Q + s * Q ^ 2) + 1) ^ (2 / 3 : ℝ) + 1)
  have hR₀_ge : 100 ≤ R₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  -- Main transport estimate for a single large R
  have hstep : ∀ R ≥ R₀,
      let m0 := Complex.exp (laxPhase y ypp (stokesU 2 y ((R : ℂ) * e)) ((R : ℂ) * e)) •
        laxGaugeTInv (stokesU 2 y ((R : ℂ) * e)) (ψ₂ ((R : ℂ) * e))
      let ms := Complex.exp (laxPhase y ypp (stokesU 2 y ((s : ℂ) + (R : ℂ) * e))
          ((s : ℂ) + (R : ℂ) * e)) •
        laxGaugeTInv (stokesU 2 y ((s : ℂ) + (R : ℂ) * e)) (ψ₂ ((s : ℂ) + (R : ℂ) * e))
      ‖m0.1‖ ≤ 1 / (s * Q + 1) → ‖m0.2‖ ≤ 2 →
      ‖ms.1‖ ≤ ‖m0.1‖ + 4 * Q / R ^ (3 / 2 : ℝ) ∧
      ‖ms.2 - m0.2‖ ≤ s * Q * ‖m0.1‖ + 4 * s * Q ^ 2 / R ^ (3 / 2 : ℝ) := by
    intro R hR
    dsimp only
    intro hm01_hyp hm02_hyp
    have hR100 : 100 ≤ R := le_trans hR₀_ge hR
    have hR_pos : 0 < R := by linarith
    have hR_big : 8 * (s + 2 * ‖y‖ + 1) ≤ R :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
    have hR32_big : 4 * (Q + s * Q ^ 2) ≤ R ^ (3 / 2 : ℝ) := by
      have h1 : (4 * (Q + s * Q ^ 2) + 1) ^ (2 / 3 : ℝ) ≤ R := by
        have := le_trans (le_max_right _ _) hR; linarith
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
        Real.rpow_one] at h2
      linarith
    let η : ℝ → ℂ := fun t ↦ (t : ℂ) + (R : ℂ) * e
    let u : ℝ → ℂ := fun t ↦ stokesU 2 y (η t)
    let φ : ℝ → ℂ := fun t ↦ laxPhase y ypp (u t) (η t)
    let q₁ : ℝ → ℂ := fun t ↦ laxQPlus y yp ypp (u t) (η t)
    let q₂ : ℝ → ℂ := fun t ↦ laxQMinus y yp ypp (u t) (η t)
    let m : ℝ → ℂ × ℂ := fun t ↦ Complex.exp (φ t) • laxGaugeTInv (u t) (ψ₂ (η t))
    have hη_d : ∀ t : ℝ, HasDerivAt η 1 t := fun t ↦ by
      simpa [η] using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((R : ℂ) * e)
    -- Geometry along the horizontal segment `t ∈ [0, s]`
    have hw_est : ∀ t ∈ Icc (0 : ℝ) s,
        ‖e⁻¹ * (η t + 2 * y) - (R : ℂ)‖ ≤ R / 8 ∧
        e⁻¹ * (η t + 2 * y) ∈ Complex.slitPlane ∧
        R / 2 ≤ ‖η t + 2 * y‖ := fun t ht ↦ by
      have h1 : e⁻¹ * (η t + 2 * y) - (R : ℂ) = e⁻¹ * ((t : ℂ) + 2 * y) := by
        dsimp [η]
        have hmul : e⁻¹ * ((R : ℂ) * e) = (R : ℂ) := by
          rw [← mul_assoc, mul_comm e⁻¹ (R : ℂ), mul_assoc,
            inv_mul_cancel₀ (stokesDir_ne_zero 2), mul_one]
        calc e⁻¹ * ((t : ℂ) + (R : ℂ) * e + 2 * y) - (R : ℂ)
          _ = e⁻¹ * ((R : ℂ) * e) + e⁻¹ * ((t : ℂ) + 2 * y) - (R : ℂ) := by ring
          _ = e⁻¹ * ((t : ℂ) + 2 * y) := by rw [hmul]; ring
      have hsub : ‖e⁻¹ * (η t + 2 * y) - (R : ℂ)‖ ≤ R / 8 := by
        rw [h1, norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul]
        calc ‖(t : ℂ) + 2 * y‖ ≤ ‖(t : ℂ)‖ + ‖2 * y‖ := norm_add_le _ _
          _ = t + 2 * ‖y‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg ht.1, norm_mul, Complex.norm_ofNat]
          _ ≤ s + 2 * ‖y‖ := by linarith [ht.2]
          _ ≤ R / 8 := by linarith
      have hre : (7 / 8 : ℝ) * R ≤ (e⁻¹ * (η t + 2 * y)).re := by
        have h := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hsub)).1
        rw [Complex.sub_re, Complex.ofReal_re] at h; linarith
      have hnorm : R / 2 ≤ ‖η t + 2 * y‖ := by
        have h2 : (7 / 8 : ℝ) * R ≤ ‖e⁻¹ * (η t + 2 * y)‖ :=
          le_trans hre (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
        rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul] at h2; linarith
      exact ⟨hsub, Or.inl (by linarith), hnorm⟩
    have hη2y_ne : ∀ t ∈ Icc (0 : ℝ) s, η t + 2 * y ≠ 0 := fun t ht h0 ↦ by
      have h := (hw_est t ht).2.2; rw [h0, norm_zero] at h; linarith
    have hu_ne : ∀ t ∈ Icc (0 : ℝ) s, u t ≠ 0 := fun t ht ↦ stokesU_ne_zero 2 (hη2y_ne t ht)
    have hu4 : ∀ t ∈ Icc (0 : ℝ) s, (u t) ^ 4 = η t + 2 * y := fun t ht ↦
      stokesU_pow_four 2 (hη2y_ne t ht)
    have hu_d : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt u (1 * u t / (4 * (η t + 2 * y))) t := fun t ht ↦
      hasDerivAt_stokesU_comp 2 y (hη_d t) (hw_est t ht).2.1
    have hφ_d : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt φ (1 * laxPhaseDeriv y ypp (u t) (η t)) t :=
      fun t ht ↦
        hasDerivAt_laxPhase_lambda (ypp := ypp) (hu_ne t ht) (hu4 t ht) (hη_d t) (hu_d t ht)
    -- Show `Re(φ'(t)) ≤ -(1/2) * R^(3/2)` on `[0, s]`
    have hφ_re_le : ∀ t ∈ Icc (0 : ℝ) s,
        (laxPhaseDeriv y ypp (u t) (η t)).re ≤ -(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ) := fun t ht ↦ by
      set w := e⁻¹ * (η t + 2 * y)
      have hw_sub := (hw_est t ht).1
      have hw_slit := (hw_est t ht).2.1
      have hw_re_pos : (7 / 8 : ℝ) * R ≤ w.re := by
        have h := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hw_sub)).1
        rw [Complex.sub_re, Complex.ofReal_re] at h; linarith
      have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
      have hξ_sub : ‖w ^ (1 / 2 : ℂ) - ((Real.sqrt R : ℝ) : ℂ)‖ ≤ (1 / 8 : ℝ) * Real.sqrt R := by
        set ξ := w ^ (1 / 2 : ℂ)
        have hξ_sq : ξ ^ 2 = w := by dsimp [ξ]; rw [← Complex.cpow_nat_mul]; norm_num
        have hξ_pos : 0 < ξ.re := cpow_half_re_pos_of_slit hw_slit
        have hsum_ge : Real.sqrt R ≤ ‖ξ + ((Real.sqrt R : ℝ) : ℂ)‖ := by
          have h1 : Real.sqrt R ≤ (ξ + ((Real.sqrt R : ℝ) : ℂ)).re := by
            rw [Complex.add_re, Complex.ofReal_re]; linarith
          exact le_trans h1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
        have hdiff_sq : (ξ - ((Real.sqrt R : ℝ) : ℂ)) * (ξ + ((Real.sqrt R : ℝ) : ℂ)) =
            w - (R : ℂ) := by
          calc (ξ - ((Real.sqrt R : ℝ) : ℂ)) * (ξ + ((Real.sqrt R : ℝ) : ℂ))
            _ = ξ ^ 2 - ((Real.sqrt R : ℝ) : ℂ) ^ 2 := by ring
            _ = w - (R : ℂ) := by rw [hξ_sq, ← Complex.ofReal_pow, Real.sq_sqrt hR_pos.le]
        have hprod : ‖ξ - ((Real.sqrt R : ℝ) : ℂ)‖ * Real.sqrt R ≤ R / 8 := by
          calc ‖ξ - ((Real.sqrt R : ℝ) : ℂ)‖ * Real.sqrt R
            _ ≤ ‖ξ - ((Real.sqrt R : ℝ) : ℂ)‖ * ‖ξ + ((Real.sqrt R : ℝ) : ℂ)‖ :=
                mul_le_mul_of_nonneg_left hsum_ge (norm_nonneg _)
            _ = ‖w - (R : ℂ)‖ := by rw [← norm_mul, hdiff_sq]
            _ ≤ R / 8 := hw_sub
        have hR_eq : R / 8 = ((1 / 8 : ℝ) * Real.sqrt R) * Real.sqrt R := by
          rw [mul_assoc, Real.mul_self_sqrt hR_pos.le]; ring
        rw [hR_eq] at hprod
        exact le_of_mul_le_mul_right hprod (Real.sqrt_pos.mpr hR_pos)
      have hu2_eq : (u t) ^ 2 = (stokesUPref 2) ^ 2 * w ^ (1 / 2 : ℂ) := by
        dsimp [u, w]
        rw [stokesU_def, mul_pow, ← Complex.cpow_nat_mul,
          show ((2 : ℕ) : ℂ) * (1 / 4 : ℂ) = 1 / 2 by push_cast; ring]
      have hpref_e : (stokesUPref 2) ^ 2 * e = e⁻¹ := by
        have h := stokesUPref_sq_mul_stokesDir_sq 2
        have he_ne := stokesDir_ne_zero 2
        calc (stokesUPref 2) ^ 2 * e = ((stokesUPref 2) ^ 2 * e ^ 2) * e⁻¹ := by
              field_simp [he_ne]
          _ = e⁻¹ := by rw [h, one_mul]
      have hmain_split : 2 * (u t) ^ 2 * (η t - y) =
          2 * (R : ℂ) * ((Real.sqrt R : ℝ) : ℂ) * e⁻¹ +
          2 * (R : ℂ) * (w ^ (1 / 2 : ℂ) - ((Real.sqrt R : ℝ) : ℂ)) * e⁻¹ +
          2 * (u t) ^ 2 * ((t : ℂ) - y) := by
        rw [hu2_eq, show η t - y = (R : ℂ) * e + ((t : ℂ) - y) by dsimp [η]; ring]
        calc 2 * ((stokesUPref 2) ^ 2 * w ^ (1 / 2 : ℂ)) * ((R : ℂ) * e + ((t : ℂ) - y))
          _ = 2 * (R : ℂ) * w ^ (1 / 2 : ℂ) * ((stokesUPref 2) ^ 2 * e) +
              2 * ((stokesUPref 2) ^ 2 * w ^ (1 / 2 : ℂ)) * ((t : ℂ) - y) := by ring
          _ = 2 * (R : ℂ) * w ^ (1 / 2 : ℂ) * e⁻¹ +
              2 * ((stokesUPref 2) ^ 2 * w ^ (1 / 2 : ℂ)) * ((t : ℂ) - y) := by rw [hpref_e]
          _ = 2 * (R : ℂ) * ((Real.sqrt R : ℝ) : ℂ) * e⁻¹ +
              2 * (R : ℂ) * (w ^ (1 / 2 : ℂ) - ((Real.sqrt R : ℝ) : ℂ)) * e⁻¹ +
              2 * ((stokesUPref 2) ^ 2 * w ^ (1 / 2 : ℂ)) * ((t : ℂ) - y) := by ring
      have hR32 : R * Real.sqrt R = R ^ (3 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hR_pos, Real.rpow_one,
          Real.sqrt_eq_rpow]
      have hlead_re : (2 * (R : ℂ) * ((Real.sqrt R : ℝ) : ℂ) * e⁻¹).re ≤
          -(8 / 5 : ℝ) * R ^ (3 / 2 : ℝ) := by
        rw [show (2 : ℂ) * (R : ℂ) * ((Real.sqrt R : ℝ) : ℂ) =
            ((2 * (R * Real.sqrt R) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
          stokesDir_two_inv_re_im.1, hR32]
        nlinarith [cos_pi_div_five_bounds.1, Real.rpow_nonneg hR_pos.le (3 / 2 : ℝ)]
      have he_err1 : ‖2 * (R : ℂ) * (w ^ (1 / 2 : ℂ) - ((Real.sqrt R : ℝ) : ℂ)) * e⁻¹‖ ≤
          (1 / 4 : ℝ) * R ^ (3 / 2 : ℝ) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hR_pos.le, norm_inv, norm_stokesDir, inv_one, mul_one, ← hR32]
        nlinarith [hξ_sub]
      have hu2_le : ‖(u t) ^ 2‖ ≤ 2 * Real.sqrt R := by
        rw [hu2_eq, norm_mul, norm_pow, norm_stokesUPref, one_pow, one_mul]
        have h1 := norm_add_le (w ^ (1 / 2 : ℂ) - ((Real.sqrt R : ℝ) : ℂ)) ((Real.sqrt R : ℝ) : ℂ)
        rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg R)] at h1
        linarith [hξ_sub, Real.sqrt_nonneg R]
      have he_err2 : ‖2 * (u t) ^ 2 * ((t : ℂ) - y)‖ ≤ (1 / 2 : ℝ) * R ^ (3 / 2 : ℝ) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, ← hR32]
        have hty : ‖(t : ℂ) - y‖ ≤ R / 8 := by
          calc ‖(t : ℂ) - y‖ ≤ ‖(t : ℂ)‖ + ‖y‖ := norm_sub_le _ _
            _ = t + ‖y‖ := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
            _ ≤ s + 2 * ‖y‖ := by linarith [ht.2, norm_nonneg y]
            _ ≤ R / 8 := by linarith
        have := mul_le_mul hu2_le hty (norm_nonneg _) (by positivity)
        nlinarith
      have he_err3 : ‖ypp / (2 * (u t) ^ 2)‖ ≤ (1 / 4 : ℝ) * R ^ (3 / 2 : ℝ) := by
        have hu2_ge : (1 / 2 : ℝ) * Real.sqrt R ≤ ‖(u t) ^ 2‖ := by
          rw [norm_pow, norm_stokesU, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
            show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
          have h1 : Real.sqrt (R / 2) ≤ Real.sqrt ‖η t + 2 * y‖ :=
            Real.sqrt_le_sqrt (hw_est t ht).2.2
          have h2 : (1 / 2 : ℝ) * Real.sqrt R ≤ Real.sqrt (R / 2) := by
            rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt hR_pos.le]
            linarith
          linarith
        rw [norm_div, norm_mul, Complex.norm_ofNat]
        calc ‖ypp‖ / (2 * ‖(u t) ^ 2‖)
          _ ≤ Q / (2 * ((1 / 2 : ℝ) * Real.sqrt R)) :=
              div_le_div₀ (by positivity) (by dsimp [Q]; linarith [norm_nonneg yp]) (by positivity)
                (by linarith)
          _ = Q / Real.sqrt R := by ring
          _ ≤ Q := div_le_self hQ_pos.le (by rw [Real.le_sqrt (by norm_num) hR_pos.le]; linarith)
          _ ≤ (1 / 4 : ℝ) * R ^ (3 / 2 : ℝ) := by
              have : 0 ≤ s * Q ^ 2 := by positivity
              linarith
      rw [laxPhaseDeriv_def, hmain_split, Complex.add_re, Complex.add_re, Complex.add_re]
      have h1 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) he_err1)).2
      have h2 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) he_err2)).2
      have h3 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) he_err3)).2
      have hR32_nn : 0 ≤ R ^ (3 / 2 : ℝ) := Real.rpow_nonneg hR_pos.le _
      linarith
    -- Phase monotonicity: for `0 ≤ τ ≤ t ≤ s`, `2 * ((φ t).re - (φ τ).re) ≤ -R^(3/2) * (t - τ)`
    have hφ_sub : ∀ {τ t : ℝ}, 0 ≤ τ → τ ≤ t → t ≤ s →
        2 * ((φ t).re - (φ τ).re) ≤ -(R ^ (3 / 2 : ℝ)) * (t - τ) := by
      intro τ t hτ hτt hts
      let g : ℝ → ℝ := fun ξ ↦ (φ ξ).re + (1 / 2 : ℝ) * R ^ (3 / 2 : ℝ) * ξ
      have hg_anti : AntitoneOn g (Icc τ t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc τ t)
          (fun ξ hξ ↦ ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ
            (hφ_d ξ ⟨le_trans hτ hξ.1, le_trans hξ.2 hts⟩)).add
            ((hasDerivAt_id ξ).const_mul _)).continuousAt.continuousWithinAt)
          (fun ξ hξ ↦ by
            rw [interior_Icc] at hξ
            exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ
              (hφ_d ξ ⟨le_trans hτ hξ.1.le, le_trans hξ.2.le hts⟩)).add
              ((hasDerivAt_id ξ).const_mul _)).differentiableAt.differentiableWithinAt)
          (fun ξ hξ ↦ ?_)
        rw [interior_Icc] at hξ
        have hξ_mem : ξ ∈ Icc (0 : ℝ) s := ⟨le_trans hτ hξ.1.le, le_trans hξ.2.le hts⟩
        have hd : HasDerivAt g
            ((laxPhaseDeriv y ypp (u ξ) (η ξ)).re + (1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) ξ := by
          have h1 : HasDerivAt g
              ((1 * laxPhaseDeriv y ypp (u ξ) (η ξ)).re +
                (1 / 2 : ℝ) * R ^ (3 / 2 : ℝ) * 1) ξ :=
            (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ (hφ_d ξ hξ_mem)).add
              ((hasDerivAt_id ξ).const_mul ((1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)))
          exact h1.congr_deriv (by rw [one_mul, mul_one])
        rw [hd.deriv]; linarith [hφ_re_le ξ hξ_mem]
      have hle := hg_anti (left_mem_Icc.mpr hτt) (right_mem_Icc.mpr hτt) hτt
      dsimp [g] at hle; linarith
    -- Bounds `‖q₁ t‖ ≤ Q` and `‖q₂ t‖ ≤ Q` on `[0, s]`
    have hq_bd : ∀ t ∈ Icc (0 : ℝ) s, ‖q₁ t‖ ≤ Q ∧ ‖q₂ t‖ ≤ Q := fun t ht ↦ by
      have hu2_ge : (1 : ℝ) ≤ ‖(u t) ^ 2‖ := by
        rw [norm_pow, norm_stokesU, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
          show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        rw [Real.le_sqrt zero_le_one (norm_nonneg _)]; linarith [(hw_est t ht).2.2]
      have hterm1 : ‖ypp / (2 * (u t) ^ 2)‖ ≤ ‖ypp‖ := by
        rw [norm_div, norm_mul, Complex.norm_ofNat]
        exact div_le_self (norm_nonneg _) (by linarith)
      have hterm2 : ‖(1 : ℂ) / (4 * (η t + 2 * y))‖ ≤ 1 := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
        exact div_le_one_of_le₀ (by linarith [(hw_est t ht).2.2]) (by positivity)
      refine ⟨?_, ?_⟩
      · dsimp [q₁]; rw [laxQPlus_def]
        calc ‖yp - ypp / (2 * (u t) ^ 2) - 1 / (4 * (η t + 2 * y))‖
          _ ≤ ‖yp - ypp / (2 * (u t) ^ 2)‖ + ‖(1 : ℂ) / (4 * (η t + 2 * y))‖ := norm_sub_le _ _
          _ ≤ ‖yp‖ + ‖ypp / (2 * (u t) ^ 2)‖ + 1 := by
              linarith [norm_sub_le yp (ypp / (2 * (u t) ^ 2))]
          _ ≤ Q := by dsimp [Q]; linarith
      · dsimp [q₂]; rw [laxQMinus_def]
        calc ‖yp + ypp / (2 * (u t) ^ 2) - 1 / (4 * (η t + 2 * y))‖
          _ ≤ ‖yp + ypp / (2 * (u t) ^ 2)‖ + ‖(1 : ℂ) / (4 * (η t + 2 * y))‖ := norm_sub_le _ _
          _ ≤ ‖yp‖ + ‖ypp / (2 * (u t) ^ 2)‖ + 1 := by
              linarith [norm_add_le yp (ypp / (2 * (u t) ^ 2))]
          _ ≤ Q := by dsimp [Q]; linarith
    -- ODE for `m` along `[0, s]` via `hasDerivAt_lax_gauge_ode_inv`
    have hm_ode : ∀ t ∈ Icc (0 : ℝ) s,
        HasDerivAt (fun τ ↦ (m τ).1) (2 * laxPhaseDeriv y ypp (u t) (η t) * (m t).1 +
          q₁ t * (m t).2) t ∧
        HasDerivAt (fun τ ↦ (m τ).2) (q₂ t * (m t).1) t := fun t ht ↦ by
      have hψ_d : HasDerivAt (fun τ ↦ ψ₂ (η τ)) ((1 : ℂ) • laxA x y yp (η t) (ψ₂ (η t))) t := by
        have h :=
          ((hasDerivAt_stokesSolution 2 x y yp (η t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
            t (hη_d t)
        simpa [Function.comp_def, smul_eq_mul] using h
      have hinv := hasDerivAt_lax_gauge_ode_inv (rfl : ypp = 6 * y ^ 2 - x) (hu_ne t ht) (hu4 t ht)
        (hu_d t ht) (hφ_d t ht) hψ_d
      simpa [m, q₁, q₂] using hinv
    have hm_cont : ContinuousOn m (Icc 0 s) := fun t ht ↦
      ((hm_ode t ht).1.continuousAt.prodMk (hm_ode t ht).2.continuousAt).continuousWithinAt
    -- Maximum of `‖m t‖` on the compact interval `[0, s]`
    obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hs.le⟩ hm_cont.norm
    set M : ℝ := ‖m t_max‖
    have hm_le_M : ∀ t ∈ Icc (0 : ℝ) s, ‖m t‖ ≤ M := fun t ht ↦ ht_max ht
    -- Integral estimate for `(m t).1` and `(m t).2 - (m 0).2` on `[0, s]`
    have hm1_est : ∀ t ∈ Icc (0 : ℝ) s, ‖(m t).1‖ ≤ ‖(m 0).1‖ + Q * M / R ^ (3 / 2 : ℝ) := by
      intro t ht
      let F : ℝ → ℂ := fun τ ↦ Complex.exp (-2 * φ τ) * (m τ).1
      have hF_d : ∀ τ ∈ Icc (0 : ℝ) t,
          HasDerivAt F (Complex.exp (-2 * φ τ) * q₁ τ * (m τ).2) τ := fun τ hτ ↦ by
        have hτs : τ ∈ Icc (0 : ℝ) s := ⟨hτ.1, le_trans hτ.2 ht.2⟩
        have hexp_d : HasDerivAt (fun ξ ↦ Complex.exp (-2 * φ ξ))
            (Complex.exp (-2 * φ τ) * (-2 * laxPhaseDeriv y ypp (u τ) (η τ))) τ := by
          have h1 := ((hφ_d τ hτs).const_mul (-2 : ℂ)).cexp
          exact h1.congr_deriv (by ring)
        refine (hexp_d.mul (hm_ode τ hτs).1).congr_deriv ?_; ring
      have hF_cont : ContinuousOn (fun τ ↦ Complex.exp (-2 * φ τ) * q₁ τ * (m τ).2) (Icc 0 t) := by
        have hφ_c : ContinuousOn φ (Icc 0 s) :=
          fun τ hτ ↦ (hφ_d τ hτ).continuousAt.continuousWithinAt
        have hu_c : ContinuousOn u (Icc 0 s) :=
          fun τ hτ ↦ (hu_d τ hτ).continuousAt.continuousWithinAt
        have hη_c : ContinuousOn η (Icc 0 s) := fun τ _ ↦ (hη_d τ).continuousAt.continuousWithinAt
        have hq₁_c : ContinuousOn q₁ (Icc 0 s) := by
          have heq : q₁ = fun τ ↦ yp - ypp / (2 * (u τ) ^ 2) - 1 / (4 * (η τ + 2 * y)) := by
            funext τ; exact laxQPlus_def _ _ _ _ _
          rw [heq]
          exact (continuousOn_const.sub (continuousOn_const.div
            (continuousOn_const.mul (hu_c.pow 2)) fun τ hτ ↦
              mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu_ne τ hτ)))).sub
            (continuousOn_const.div (continuousOn_const.mul (hη_c.add continuousOn_const))
              fun τ hτ ↦ mul_ne_zero (by norm_num) (hη2y_ne τ hτ))
        exact (((Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hφ_c)).mul hq₁_c).mul
          (continuous_snd.comp_continuousOn hm_cont)).mono (Icc_subset_Icc_right ht.2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ hF_d τ (by rwa [uIcc_of_le ht.1] at hτ))
        (hF_cont.intervalIntegrable_of_Icc ht.1)
      have hm1_eq : (m t).1 = Complex.exp (2 * (φ t - φ 0)) * (m 0).1 +
          ∫ τ in (0 : ℝ)..t, Complex.exp (2 * (φ t - φ τ)) * q₁ τ * (m τ).2 := by
        have h1 : Complex.exp (2 * φ t) * (F t - F 0) =
            (m t).1 - Complex.exp (2 * (φ t - φ 0)) * (m 0).1 := by
          dsimp [F]
          calc Complex.exp (2 * φ t) * (Complex.exp (-2 * φ t) * (m t).1 -
                Complex.exp (-2 * φ 0) * (m 0).1)
            _ = (Complex.exp (2 * φ t) * Complex.exp (-2 * φ t)) * (m t).1 -
                (Complex.exp (2 * φ t) * Complex.exp (-2 * φ 0)) * (m 0).1 := by ring
            _ = (m t).1 - Complex.exp (2 * (φ t - φ 0)) * (m 0).1 := by
                rw [← Complex.exp_add, ← Complex.exp_add, show 2 * φ t + -2 * φ t = 0 by ring,
                  Complex.exp_zero, one_mul, show 2 * φ t + -2 * φ 0 = 2 * (φ t - φ 0) by ring]
        have h2 : Complex.exp (2 * φ t) *
            ∫ τ in (0 : ℝ)..t, Complex.exp (-2 * φ τ) * q₁ τ * (m τ).2 =
            ∫ τ in (0 : ℝ)..t, Complex.exp (2 * (φ t - φ τ)) * q₁ τ * (m τ).2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
          congr 3; ring
        rw [← hftc, h2] at h1
        exact eq_add_of_sub_eq' h1.symm
      rw [hm1_eq]
      have hterm1 : ‖Complex.exp (2 * (φ t - φ 0)) * (m 0).1‖ ≤ ‖(m 0).1‖ := by
        rw [norm_mul, Complex.norm_exp, show (2 * (φ t - φ 0)).re = 2 * ((φ t).re - (φ 0).re) by
          simp [Complex.mul_re]]
        have hexp : Real.exp (2 * ((φ t).re - (φ 0).re)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have h := hφ_sub le_rfl ht.1 ht.2
          have : 0 ≤ R ^ (3 / 2 : ℝ) * (t - 0) :=
            mul_nonneg (Real.rpow_nonneg hR_pos.le _) (sub_nonneg.mpr ht.1)
          linarith
        exact le_trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)) (by rw [one_mul])
      have hterm2 : ‖∫ τ in (0 : ℝ)..t, Complex.exp (2 * (φ t - φ τ)) * q₁ τ * (m τ).2‖ ≤
          Q * M / R ^ (3 / 2 : ℝ) := by
        have hdom_int : IntervalIntegrable
            (fun τ : ℝ ↦ Real.exp (-(R ^ (3 / 2 : ℝ)) * (t - τ)) * (Q * M)) volume 0 t :=
          (Continuous.intervalIntegrable (by fun_prop) 0 t)
        have hbd : ∀ τ ∈ Ioc (0 : ℝ) t,
            ‖Complex.exp (2 * (φ t - φ τ)) * q₁ τ * (m τ).2‖ ≤
              Real.exp (-(R ^ (3 / 2 : ℝ)) * (t - τ)) * (Q * M) := fun τ hτ ↦ by
          have hτs : τ ∈ Icc (0 : ℝ) s := ⟨hτ.1.le, le_trans hτ.2 ht.2⟩
          rw [norm_mul, norm_mul, Complex.norm_exp,
            show (2 * (φ t - φ τ)).re = 2 * ((φ t).re - (φ τ).re) by simp [Complex.mul_re],
            mul_assoc]
          exact mul_le_mul (Real.exp_le_exp.mpr (hφ_sub hτ.1.le hτ.2 ht.2))
            (mul_le_mul (hq_bd τ hτs).1 (le_trans (le_max_right _ _) (hm_le_M τ hτs))
              (norm_nonneg _) hQ_pos.le)
            (by positivity) (Real.exp_pos _).le
        have hle := intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ hbd) hdom_int
        refine le_trans hle ?_
        rw [intervalIntegral.integral_mul_const]
        set c : ℝ := R ^ (3 / 2 : ℝ)
        have hc_pos : 0 < c := Real.rpow_pos_of_pos hR_pos _
        have hanti : ∀ τ ∈ uIcc (0 : ℝ) t,
            HasDerivAt (fun ξ ↦ Real.exp (-c * (t - ξ)) / c) (Real.exp (-c * (t - τ))) τ :=
          fun τ _ ↦ by
            have h1 : HasDerivAt (fun ξ : ℝ ↦ -c * (t - ξ)) c τ := by
              simpa using ((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).const_mul (-c)
            have h2 := (h1.exp).div_const c
            exact h2.congr_deriv (by field_simp [hc_pos.ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          sub_self, mul_zero, Real.exp_zero]
        have hsub : (1 / c - Real.exp (-c * (t - 0)) / c) * (Q * M) ≤ Q * M / c := by
          have hpos : 0 ≤ Real.exp (-c * (t - 0)) / c := by positivity
          have hM_nn : 0 ≤ M := norm_nonneg _
          have h1 : 1 / c - Real.exp (-c * (t - 0)) / c ≤ 1 / c := by linarith
          calc (1 / c - Real.exp (-c * (t - 0)) / c) * (Q * M)
            _ ≤ (1 / c) * (Q * M) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = Q * M / c := by ring
        exact hsub
      exact le_trans (norm_add_le _ _) (add_le_add hterm1 hterm2)
    have hm2_est : ∀ t ∈ Icc (0 : ℝ) s,
        ‖(m t).2 - (m 0).2‖ ≤ s * Q * ‖(m 0).1‖ + s * Q ^ 2 * M / R ^ (3 / 2 : ℝ) := by
      intro t ht
      have hq₂_c : ContinuousOn (fun τ ↦ q₂ τ * (m τ).1) (Icc 0 t) := by
        have hu_c : ContinuousOn u (Icc 0 s) :=
          fun τ hτ ↦ (hu_d τ hτ).continuousAt.continuousWithinAt
        have hη_c : ContinuousOn η (Icc 0 s) := fun τ _ ↦ (hη_d τ).continuousAt.continuousWithinAt
        have hq₂ : ContinuousOn q₂ (Icc 0 s) := by
          have heq : q₂ = fun τ ↦ yp + ypp / (2 * (u τ) ^ 2) - 1 / (4 * (η τ + 2 * y)) := by
            funext τ; exact laxQMinus_def _ _ _ _ _
          rw [heq]
          exact (continuousOn_const.add (continuousOn_const.div
            (continuousOn_const.mul (hu_c.pow 2)) fun τ hτ ↦
              mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu_ne τ hτ)))).sub
            (continuousOn_const.div (continuousOn_const.mul (hη_c.add continuousOn_const))
              fun τ hτ ↦ mul_ne_zero (by norm_num) (hη2y_ne τ hτ))
        exact (hq₂.mul (continuous_fst.comp_continuousOn hm_cont)).mono (Icc_subset_Icc_right ht.2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ (hm_ode τ (by
          rw [uIcc_of_le ht.1] at hτ; exact ⟨hτ.1, le_trans hτ.2 ht.2⟩)).2)
        (hq₂_c.intervalIntegrable_of_Icc ht.1)
      rw [← hftc]
      have hbd : ∀ τ ∈ uIoc (0 : ℝ) t,
          ‖q₂ τ * (m τ).1‖ ≤ Q * (‖(m 0).1‖ + Q * M / R ^ (3 / 2 : ℝ)) := fun τ hτ ↦ by
        rw [uIoc_of_le ht.1] at hτ
        have hτs : τ ∈ Icc (0 : ℝ) s := ⟨hτ.1.le, le_trans hτ.2 ht.2⟩
        rw [norm_mul]
        exact mul_le_mul (hq_bd τ hτs).2 (hm1_est τ hτs) (norm_nonneg _) hQ_pos.le
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1), sub_zero] at hle
      have hM_nn : 0 ≤ M := norm_nonneg _
      have hnonneg : 0 ≤ Q * (‖(m 0).1‖ + Q * M / R ^ (3 / 2 : ℝ)) := by positivity
      calc ‖∫ τ in (0 : ℝ)..t, q₂ τ * (m τ).1‖
        _ ≤ Q * (‖(m 0).1‖ + Q * M / R ^ (3 / 2 : ℝ)) * t := hle
        _ ≤ Q * (‖(m 0).1‖ + Q * M / R ^ (3 / 2 : ℝ)) * s :=
            mul_le_mul_of_nonneg_left ht.2 hnonneg
        _ = s * Q * ‖(m 0).1‖ + s * Q ^ 2 * M / R ^ (3 / 2 : ℝ) := by ring
    -- Bound M ≤ 4 using the maximizer `t_max ∈ [0, s]`
    have hm0_eq : m 0 = Complex.exp (laxPhase y ypp (stokesU 2 y ((R : ℂ) * e)) ((R : ℂ) * e)) •
        laxGaugeTInv (stokesU 2 y ((R : ℂ) * e)) (ψ₂ ((R : ℂ) * e)) := by
      simp [m, φ, u, η]
    have hms_eq : m s = Complex.exp (laxPhase y ypp (stokesU 2 y ((s : ℂ) + (R : ℂ) * e))
        ((s : ℂ) + (R : ℂ) * e)) •
        laxGaugeTInv (stokesU 2 y ((s : ℂ) + (R : ℂ) * e)) (ψ₂ ((s : ℂ) + (R : ℂ) * e)) := rfl
    have hM_le : M ≤ 4 := by
      have h1 := hm1_est t_max ht_max_mem
      have h2 := hm2_est t_max ht_max_mem
      have hm2_le : ‖(m t_max).2‖ ≤ ‖(m 0).2‖ + s * Q * ‖(m 0).1‖ +
          s * Q ^ 2 * M / R ^ (3 / 2 : ℝ) := by
        have h := norm_add_le ((m t_max).2 - (m 0).2) (m 0).2
        rw [sub_add_cancel] at h; linarith
      have hm01 : ‖(m 0).1‖ ≤ 1 / (s * Q + 1) := by rw [hm0_eq]; exact hm01_hyp
      have hm02 : ‖(m 0).2‖ ≤ 2 := by rw [hm0_eq]; exact hm02_hyp
      have hsq1_pos : 0 < s * Q + 1 := by positivity
      have hm01_le1 : ‖(m 0).1‖ ≤ 1 :=
        le_trans hm01 (div_le_one_of_le₀ (by linarith [show 0 ≤ s * Q by positivity]) hsq1_pos.le)
      have hsQm01 : s * Q * ‖(m 0).1‖ ≤ 1 := by
        calc s * Q * ‖(m 0).1‖ ≤ s * Q * (1 / (s * Q + 1)) :=
              mul_le_mul_of_nonneg_left hm01 (by positivity)
          _ = s * Q / (s * Q + 1) := by ring
          _ ≤ 1 := div_le_one_of_le₀ (by linarith) hsq1_pos.le
      have hcoeff : (Q + s * Q ^ 2) / R ^ (3 / 2 : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hR_pos _) (by norm_num)]; linarith
      have hM_nn : 0 ≤ M := norm_nonneg _
      have hcoeff_M : (Q + s * Q ^ 2) / R ^ (3 / 2 : ℝ) * M ≤ (1 / 4 : ℝ) * M :=
        mul_le_mul_of_nonneg_right hcoeff hM_nn
      have hM_bd1 : ‖(m t_max).1‖ ≤ 3 + (1 / 4 : ℝ) * M := by
        have h1_mul : Q * M / R ^ (3 / 2 : ℝ) ≤ (Q + s * Q ^ 2) / R ^ (3 / 2 : ℝ) * M := by
          calc Q * M / R ^ (3 / 2 : ℝ)
            _ ≤ (Q + s * Q ^ 2) * M / R ^ (3 / 2 : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith only [show 0 ≤ s * Q ^ 2 by positivity])
                    hM_nn)
                  (Real.rpow_nonneg hR_pos.le _)
            _ = (Q + s * Q ^ 2) / R ^ (3 / 2 : ℝ) * M := by ring
        linarith only [h1, hm01_le1, h1_mul, hcoeff_M]
      have hM_bd2 : ‖(m t_max).2‖ ≤ 3 + (1 / 4 : ℝ) * M := by
        have h1_mul : s * Q ^ 2 * M / R ^ (3 / 2 : ℝ) ≤ (Q + s * Q ^ 2) / R ^ (3 / 2 : ℝ) * M := by
          calc s * Q ^ 2 * M / R ^ (3 / 2 : ℝ)
            _ ≤ (Q + s * Q ^ 2) * M / R ^ (3 / 2 : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith only [hQ_pos]) hM_nn)
                  (Real.rpow_nonneg hR_pos.le _)
            _ = (Q + s * Q ^ 2) / R ^ (3 / 2 : ℝ) * M := by ring
        linarith only [hm2_le, hm02, hsQm01, h1_mul, hcoeff_M]
      have hmax : M ≤ 3 + (1 / 4 : ℝ) * M := by
        have hMeq : M = max ‖(m t_max).1‖ ‖(m t_max).2‖ := Prod.norm_def _
        rw [hMeq]; exact max_le hM_bd1 hM_bd2
      linarith only [hmax]
    have hs_mem : s ∈ Icc (0 : ℝ) s := right_mem_Icc.mpr hs.le
    have h1 := hm1_est s hs_mem
    have h2 := hm2_est s hs_mem
    rw [hm0_eq, hms_eq] at h1 h2
    refine ⟨?_, ?_⟩
    · have hmul : Q * M / R ^ (3 / 2 : ℝ) ≤ 4 * Q / R ^ (3 / 2 : ℝ) := by
        calc Q * M / R ^ (3 / 2 : ℝ)
          _ ≤ Q * 4 / R ^ (3 / 2 : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le hQ_pos.le)
                (Real.rpow_nonneg hR_pos.le _)
          _ = 4 * Q / R ^ (3 / 2 : ℝ) := by ring
      linarith only [h1, hmul]
    · have hmul : s * Q ^ 2 * M / R ^ (3 / 2 : ℝ) ≤ 4 * s * Q ^ 2 / R ^ (3 / 2 : ℝ) := by
        calc s * Q ^ 2 * M / R ^ (3 / 2 : ℝ)
          _ ≤ s * Q ^ 2 * 4 / R ^ (3 / 2 : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hM_le (by positivity))
                (Real.rpow_nonneg hR_pos.le _)
          _ = 4 * s * Q ^ 2 / R ^ (3 / 2 : ℝ) := by ring
      linarith only [h2, hmul]
  -- Conclude `Tendsto ms atTop (𝓝 (0, 1))` from `hlim0` and `hstep`
  have hlim0_1 : Tendsto (fun R : ℝ ↦
      (Complex.exp (laxPhase y ypp (stokesU 2 y ((R : ℂ) * e)) ((R : ℂ) * e)) •
        laxGaugeTInv (stokesU 2 y ((R : ℂ) * e)) (ψ₂ ((R : ℂ) * e))).1) atTop (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.comp hlim0
  have hlim0_2 : Tendsto (fun R : ℝ ↦
      (Complex.exp (laxPhase y ypp (stokesU 2 y ((R : ℂ) * e)) ((R : ℂ) * e)) •
        laxGaugeTInv (stokesU 2 y ((R : ℂ) * e)) (ψ₂ ((R : ℂ) * e))).2) atTop (𝓝 1) :=
    continuous_snd.continuousAt.tendsto.comp hlim0
  have hinv_rpow : Tendsto (fun R : ℝ ↦ (R ^ (3 / 2 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2))
  have hev_m01 : ∀ᶠ R : ℝ in atTop, ‖(Complex.exp (laxPhase y ypp (stokesU 2 y ((R : ℂ) * e))
      ((R : ℂ) * e)) • laxGaugeTInv (stokesU 2 y ((R : ℂ) * e)) (ψ₂ ((R : ℂ) * e))).1‖ ≤
      1 / (s * Q + 1) := by
    have hnorm := hlim0_1.norm
    rw [norm_zero] at hnorm
    exact (hnorm.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (s * Q + 1)))).mono
      fun _ h ↦ le_of_lt h
  have hev_m02 : ∀ᶠ R : ℝ in atTop, ‖(Complex.exp (laxPhase y ypp (stokesU 2 y ((R : ℂ) * e))
      ((R : ℂ) * e)) • laxGaugeTInv (stokesU 2 y ((R : ℂ) * e)) (ψ₂ ((R : ℂ) * e))).2‖ ≤ 2 := by
    have hnorm := hlim0_2.norm
    rw [norm_one] at hnorm
    exact (hnorm.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h ↦ le_of_lt h
  have hms1 : Tendsto (fun R : ℝ ↦
      (Complex.exp (laxPhase y ypp (stokesU 2 y ((s : ℂ) + (R : ℂ) * e))
          ((s : ℂ) + (R : ℂ) * e)) •
        laxGaugeTInv (stokesU 2 y ((s : ℂ) + (R : ℂ) * e)) (ψ₂ ((s : ℂ) + (R : ℂ) * e))).1)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h := hlim0_1.norm.add (hinv_rpow.const_mul (4 * Q))
      rw [norm_zero, mul_zero, add_zero] at h
      exact h.congr fun R ↦ by rw [← div_eq_mul_inv])
    filter_upwards [eventually_ge_atTop R₀, hev_m01, hev_m02] with R hR h1 h2
    exact (hstep R hR h1 h2).1
  have hms2_diff : Tendsto (fun R : ℝ ↦
      (Complex.exp (laxPhase y ypp (stokesU 2 y ((s : ℂ) + (R : ℂ) * e))
          ((s : ℂ) + (R : ℂ) * e)) •
        laxGaugeTInv (stokesU 2 y ((s : ℂ) + (R : ℂ) * e)) (ψ₂ ((s : ℂ) + (R : ℂ) * e))).2 -
      (Complex.exp (laxPhase y ypp (stokesU 2 y ((R : ℂ) * e)) ((R : ℂ) * e)) •
        laxGaugeTInv (stokesU 2 y ((R : ℂ) * e)) (ψ₂ ((R : ℂ) * e))).2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h := (hlim0_1.norm.const_mul (s * Q)).add (hinv_rpow.const_mul (4 * s * Q ^ 2))
      rw [norm_zero, mul_zero, mul_zero, add_zero] at h
      exact h.congr fun R ↦ by rw [← div_eq_mul_inv])
    filter_upwards [eventually_ge_atTop R₀, hev_m01, hev_m02] with R hR h1 h2
    exact (hstep R hR h1 h2).2
  have hms2 : Tendsto (fun R : ℝ ↦
      (Complex.exp (laxPhase y ypp (stokesU 2 y ((s : ℂ) + (R : ℂ) * e))
          ((s : ℂ) + (R : ℂ) * e)) •
        laxGaugeTInv (stokesU 2 y ((s : ℂ) + (R : ℂ) * e)) (ψ₂ ((s : ℂ) + (R : ℂ) * e))).2)
      atTop (𝓝 1) := by
    have h := hms2_diff.add hlim0_2
    rw [zero_add] at h
    exact h.congr fun R ↦ sub_add_cancel _ _
  exact hms1.prodMk_nhds hms2

/-- Asymptotic uniqueness along the shifted ray $\lambda(r) = s + r e_k$ for $k \in \{0, 2\}$:
any entire Lax ODE solution whose gauge-transformed vector tends to $(0, 1)$ along $s + r e_k$
equals `stokesSolution k x y yp`. -/
theorem stokesSolution_eq_of_shift_asymp {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ} (hs : 0 < s)
    {x y yp : ℂ} {ψ : ℂ → ℂ × ℂ}
    (hode : ∀ ζ : ℂ, HasDerivAt ψ (laxA x y yp ζ (ψ ζ)) ζ)
    (hlim : Tendsto (fun r : ℝ ↦
      let ζ : ℂ := (s : ℂ) + (r : ℂ) * stokesDir k
      Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU k y ζ) ζ) •
        laxGaugeTInv (stokesU k y ζ) (ψ ζ)) atTop (𝓝 (0, 1))) :
    ψ = stokesSolution k x y yp := by
  rcases hk with rfl | rfl
  · refine stokesSolution_eq_of_asymp 0 (R := s) hode ?_
    refine hlim.congr fun r ↦ ?_
    simp only [stokesDir_zero, mul_one, Complex.ofReal_add]
  · set e := stokesDir 2
    set ypp := 6 * y ^ 2 - x
    set ψ₂ := stokesSolution 2 x y yp
    have hlim₂ := stokesSolution_two_shift_tendsto hs x y yp
    -- Show `laxDet (ψ 0) (ψ₂ 0) = 0` by evaluating along `s + r * e` as `r → ∞`
    have hdet_zero : laxDet (ψ 0) (ψ₂ 0) = 0 := by
      have hconst : ∀ r : ℝ, laxDet (ψ 0) (ψ₂ 0) =
          laxDet (ψ ((s : ℂ) + (r : ℂ) * e)) (ψ₂ ((s : ℂ) + (r : ℂ) * e)) := fun r ↦
        laxDet_const_of_lax_ode hode (hasDerivAt_stokesSolution 2 x y yp) 0 _
      have hdet_lim : Tendsto (fun r : ℝ ↦
          laxDet (ψ ((s : ℂ) + (r : ℂ) * e)) (ψ₂ ((s : ℂ) + (r : ℂ) * e))) atTop (𝓝 0) := by
        -- Rewrite in gauge coordinates for large r where `s + r * e + 2 * y ≠ 0` and `Re φ → +∞`
        have hdet_m : Tendsto (fun r : ℝ ↦
            let ζ : ℂ := (s : ℂ) + (r : ℂ) * e
            let m₁ := Complex.exp (laxPhase y ypp (stokesU 2 y ζ) ζ) •
              laxGaugeTInv (stokesU 2 y ζ) (ψ ζ)
            let m₂ := Complex.exp (laxPhase y ypp (stokesU 2 y ζ) ζ) •
              laxGaugeTInv (stokesU 2 y ζ) (ψ₂ ζ)
            laxDet m₁ m₂) atTop (𝓝 0) := by
          have h := ((continuous_fst.continuousAt.tendsto.comp hlim).mul
            (continuous_snd.continuousAt.tendsto.comp hlim₂)).sub
            ((continuous_snd.continuousAt.tendsto.comp hlim).mul
              (continuous_fst.continuousAt.tendsto.comp hlim₂))
          rw [show (0 : ℂ) * 1 - 1 * 0 = 0 by ring] at h
          refine h.congr fun r ↦ ?_
          dsimp only [Function.comp_apply, e, ypp, ψ₂]; rw [laxDet_def]
        -- Also `Re (laxPhase y ypp (stokesU 2 y (s + r * e)) (s + r * e)) ≥ 0` for large r
        have hφ_ge : ∀ᶠ r : ℝ in atTop,
            0 ≤ (laxPhase y ypp (stokesU 2 y ((s : ℂ) + (r : ℂ) * e))
              ((s : ℂ) + (r : ℂ) * e)).re ∧
            ((s : ℂ) + (r : ℂ) * e) + 2 * y ≠ 0 := by
          set R₁ : ℝ := max 100 (100 * (s + 2 * ‖y‖ + ‖ypp‖ + 1))
          filter_upwards [eventually_ge_atTop R₁] with r hr
          have hr100 : 100 ≤ r := le_trans (le_max_left _ _) hr
          have hr_big : 100 * (s + 2 * ‖y‖ + ‖ypp‖ + 1) ≤ r := le_trans (le_max_right _ _) hr
          set ζ := (s : ℂ) + (r : ℂ) * e
          set w := e⁻¹ * (ζ + 2 * y)
          have hw_sub : ‖w - (r : ℂ)‖ ≤ r / 10 := by
            have h1 : w - (r : ℂ) = e⁻¹ * ((s : ℂ) + 2 * y) := by
              dsimp [w, ζ]
              have hmul : e⁻¹ * ((r : ℂ) * e) = (r : ℂ) := by
                rw [← mul_assoc, mul_comm e⁻¹ (r : ℂ), mul_assoc,
                  inv_mul_cancel₀ (stokesDir_ne_zero 2), mul_one]
              calc e⁻¹ * ((s : ℂ) + (r : ℂ) * e + 2 * y) - (r : ℂ)
                _ = e⁻¹ * ((r : ℂ) * e) + e⁻¹ * ((s : ℂ) + 2 * y) - (r : ℂ) := by ring
                _ = e⁻¹ * ((s : ℂ) + 2 * y) := by rw [hmul]; ring
            rw [h1, norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul]
            calc ‖(s : ℂ) + 2 * y‖ ≤ ‖(s : ℂ)‖ + ‖2 * y‖ := norm_add_le _ _
              _ = s + 2 * ‖y‖ := by
                  rw [Complex.norm_real, Real.norm_of_nonneg hs.le, norm_mul, Complex.norm_ofNat]
              _ ≤ r / 10 := by linarith [norm_nonneg ypp]
          have hw_re : (9 / 10 : ℝ) * r ≤ w.re := by
            have h := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hw_sub)).1
            rw [Complex.sub_re, Complex.ofReal_re] at h; linarith
          have hζ2y_ne : ζ + 2 * y ≠ 0 := by
            intro h0; have : w = 0 := by dsimp [w]; rw [h0, mul_zero]
            rw [this, Complex.zero_re] at hw_re; linarith
          refine ⟨?_, hζ2y_ne⟩
          have hw_slit : w ∈ Complex.slitPlane := Or.inl (by linarith)
          set ξ := w ^ (1 / 2 : ℂ)
          have hξ_sq : ξ ^ 2 = w := by dsimp [ξ]; rw [← Complex.cpow_nat_mul]; norm_num
          have hξ_pos : 0 < ξ.re := cpow_half_re_pos_of_slit hw_slit
          have hξ_sub : ‖ξ - ((Real.sqrt r : ℝ) : ℂ)‖ ≤ (1 / 10 : ℝ) * Real.sqrt r := by
            have hsum_ge : Real.sqrt r ≤ ‖ξ + ((Real.sqrt r : ℝ) : ℂ)‖ := by
              have h1 : Real.sqrt r ≤ (ξ + ((Real.sqrt r : ℝ) : ℂ)).re := by
                rw [Complex.add_re, Complex.ofReal_re]; linarith
              exact le_trans h1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
            have hdiff_sq : (ξ - ((Real.sqrt r : ℝ) : ℂ)) * (ξ + ((Real.sqrt r : ℝ) : ℂ)) =
                w - (r : ℂ) := by
              calc (ξ - ((Real.sqrt r : ℝ) : ℂ)) * (ξ + ((Real.sqrt r : ℝ) : ℂ))
                _ = ξ ^ 2 - ((Real.sqrt r : ℝ) : ℂ) ^ 2 := by ring
                _ = w - (r : ℂ) := by rw [hξ_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
            have hprod : ‖ξ - ((Real.sqrt r : ℝ) : ℂ)‖ * Real.sqrt r ≤ r / 10 := by
              calc ‖ξ - ((Real.sqrt r : ℝ) : ℂ)‖ * Real.sqrt r
                _ ≤ ‖ξ - ((Real.sqrt r : ℝ) : ℂ)‖ * ‖ξ + ((Real.sqrt r : ℝ) : ℂ)‖ :=
                    mul_le_mul_of_nonneg_left hsum_ge (norm_nonneg _)
                _ = ‖w - (r : ℂ)‖ := by rw [← norm_mul, hdiff_sq]
                _ ≤ r / 10 := hw_sub
            have hr_eq : r / 10 = ((1 / 10 : ℝ) * Real.sqrt r) * Real.sqrt r := by
              rw [mul_assoc, Real.mul_self_sqrt (by linarith)]; ring
            rw [hr_eq] at hprod
            exact le_of_mul_le_mul_right hprod (Real.sqrt_pos.mpr (by linarith))
          have hφ_eq : laxPhase y ypp (stokesU 2 y ζ) ζ =
              (4 / 5 : ℂ) * ξ * w ^ 2 + (stokesUPref 2) ^ 2 * ξ * (-4 * y * (ζ + 2 * y) + ypp) := by
            rw [laxPhase_def, stokesU_def, mul_pow, ← Complex.cpow_nat_mul,
              show ((2 : ℕ) : ℂ) * (1 / 4 : ℂ) = 1 / 2 by push_cast; ring]
            have hζw : ζ + 2 * y = e * w := by
              dsimp [w]; rw [← mul_assoc, mul_inv_cancel₀ (stokesDir_ne_zero 2), one_mul]
            have hpref := stokesUPref_sq_mul_stokesDir_sq 2
            calc (stokesUPref 2) ^ 2 * ξ * ((4 / 5 : ℂ) * (ζ + 2 * y) ^ 2 -
                  4 * y * (ζ + 2 * y) + ypp)
              _ = (4 / 5 : ℂ) * ((stokesUPref 2) ^ 2 * e ^ 2) * ξ * w ^ 2 +
                  (stokesUPref 2) ^ 2 * ξ * (-4 * y * (ζ + 2 * y) + ypp) := by
                  conv_lhs => rw [show (ζ + 2 * y) ^ 2 = e ^ 2 * w ^ 2 by rw [hζw]; ring]
                  ring
              _ = (4 / 5 : ℂ) * ξ * w ^ 2 +
                  (stokesUPref 2) ^ 2 * ξ * (-4 * y * (ζ + 2 * y) + ypp) := by rw [hpref, mul_one]
          rw [hφ_eq, Complex.add_re]
          have hξ_norm : ‖ξ‖ ≤ 2 * Real.sqrt r := by
            have h1 := norm_add_le (ξ - ((Real.sqrt r : ℝ) : ℂ)) ((Real.sqrt r : ℝ) : ℂ)
            rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r)] at h1
            linarith [Real.sqrt_nonneg r]
          have hw_norm : ‖w‖ ≤ 2 * r := by
            have h1 := norm_add_le (w - (r : ℂ)) (r : ℂ)
            rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
            linarith
          have hw2_sub : ‖w ^ 2 - ((r ^ 2 : ℝ) : ℂ)‖ ≤ (3 / 10 : ℝ) * r ^ 2 := by
            have hfac : w ^ 2 - ((r ^ 2 : ℝ) : ℂ) = (w - (r : ℂ)) * (w + (r : ℂ)) := by
              push_cast; ring
            rw [hfac, norm_mul]
            have hadd : ‖w + (r : ℂ)‖ ≤ 3 * r := by
              calc ‖w + (r : ℂ)‖ ≤ ‖w‖ + ‖(r : ℂ)‖ := norm_add_le _ _
                _ ≤ 2 * r + r := by
                    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
                _ = 3 * r := by ring
            have := mul_le_mul hw_sub hadd (norm_nonneg _) (by positivity)
            linarith
          have hlead_sub : ‖ξ * w ^ 2 - ((Real.sqrt r * r ^ 2 : ℝ) : ℂ)‖ ≤
              (7 / 10 : ℝ) * Real.sqrt r * r ^ 2 := by
            have hsplit : ξ * w ^ 2 - ((Real.sqrt r * r ^ 2 : ℝ) : ℂ) =
                ξ * (w ^ 2 - ((r ^ 2 : ℝ) : ℂ)) +
                (ξ - ((Real.sqrt r : ℝ) : ℂ)) * ((r ^ 2 : ℝ) : ℂ) := by push_cast; ring
            rw [hsplit]
            calc ‖ξ * (w ^ 2 - ((r ^ 2 : ℝ) : ℂ)) +
                  (ξ - ((Real.sqrt r : ℝ) : ℂ)) * ((r ^ 2 : ℝ) : ℂ)‖
              _ ≤ ‖ξ‖ * ‖w ^ 2 - ((r ^ 2 : ℝ) : ℂ)‖ +
                  ‖ξ - ((Real.sqrt r : ℝ) : ℂ)‖ * ‖((r ^ 2 : ℝ) : ℂ)‖ := by
                  rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
              _ ≤ (2 * Real.sqrt r) * ((3 / 10 : ℝ) * r ^ 2) +
                  ((1 / 10 : ℝ) * Real.sqrt r) * r ^ 2 := by
                  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]
                  have h1 := mul_le_mul hξ_norm hw2_sub (norm_nonneg _) (by positivity)
                  have h2 := mul_le_mul_of_nonneg_right hξ_sub (sq_nonneg r)
                  linarith
              _ = (7 / 10 : ℝ) * Real.sqrt r * r ^ 2 := by ring
          have hlead_re : (1 / 5 : ℝ) * Real.sqrt r * r ^ 2 ≤ ((4 / 5 : ℂ) * ξ * w ^ 2).re := by
            have h1 : ((4 / 5 : ℂ) * ξ * w ^ 2).re = (4 / 5 : ℝ) * (ξ * w ^ 2).re := by
              rw [mul_assoc, show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by push_cast; ring,
                Complex.re_ofReal_mul]
            rw [h1]
            have h2 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hlead_sub)).1
            rw [Complex.sub_re, Complex.ofReal_re] at h2
            nlinarith [Real.sqrt_nonneg r, sq_nonneg r]
          have hrem : ‖(stokesUPref 2) ^ 2 * ξ * (-4 * y * (ζ + 2 * y) + ypp)‖ ≤
              (1 / 5 : ℝ) * Real.sqrt r * r ^ 2 := by
            rw [norm_mul, norm_mul, norm_pow, norm_stokesUPref, one_pow, one_mul]
            have hζ2y_norm : ‖ζ + 2 * y‖ ≤ 2 * r := by
              have : ‖ζ + 2 * y‖ = ‖w‖ := by
                dsimp [w]; rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul]
              rw [this]; exact hw_norm
            have hpoly : ‖-4 * y * (ζ + 2 * y) + ypp‖ ≤ (1 / 10 : ℝ) * r ^ 2 := by
              calc ‖-4 * y * (ζ + 2 * y) + ypp‖
                _ ≤ ‖-4 * y * (ζ + 2 * y)‖ + ‖ypp‖ := norm_add_le _ _
                _ = 4 * ‖y‖ * ‖ζ + 2 * y‖ + ‖ypp‖ := by
                    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
                _ ≤ 4 * ‖y‖ * (2 * r) + ‖ypp‖ := by
                    have := mul_le_mul_of_nonneg_left hζ2y_norm (by positivity : 0 ≤ 4 * ‖y‖)
                    linarith
                _ ≤ (1 / 10 : ℝ) * r ^ 2 := by nlinarith [norm_nonneg y, norm_nonneg ypp]
            have := mul_le_mul hξ_norm hpoly (norm_nonneg _) (by positivity)
            linarith
          have hrem_re := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hrem)).1
          linarith
        refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hdet_m.norm)
        filter_upwards [hφ_ge] with r ⟨hφ_nn, hζ2y_ne⟩
        set ζ := (s : ℂ) + (r : ℂ) * e
        set u := stokesU 2 y ζ
        set φ := laxPhase y ypp u ζ
        have hu_ne : u ≠ 0 := stokesU_ne_zero 2 hζ2y_ne
        set m₁ := Complex.exp φ • laxGaugeTInv u (ψ ζ)
        set m₂ := Complex.exp φ • laxGaugeTInv u (ψ₂ ζ)
        have hψ₁ : ψ ζ = Complex.exp (-φ) • laxGaugeT u m₁ := by
          dsimp [m₁]; rw [← laxGaugeT_smul, smul_smul, ← Complex.exp_add, neg_add_cancel,
            Complex.exp_zero, one_smul, laxGaugeT_inv_right hu_ne]
        have hψ₂ : ψ₂ ζ = Complex.exp (-φ) • laxGaugeT u m₂ := by
          dsimp [m₂]; rw [← laxGaugeT_smul, smul_smul, ← Complex.exp_add, neg_add_cancel,
            Complex.exp_zero, one_smul, laxGaugeT_inv_right hu_ne]
        rw [hψ₁, hψ₂, laxDet_smul_left, laxDet_smul_right, laxDet_laxGaugeT hu_ne,
          norm_mul, norm_mul, norm_neg, Complex.norm_exp, Complex.neg_re]
        have hexp : Real.exp (-φ.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h1 : Real.exp (-φ.re) * Real.exp (-φ.re) ≤ 1 := by nlinarith [Real.exp_pos (-φ.re)]
        calc Real.exp (-φ.re) * (Real.exp (-φ.re) * ‖laxDet m₁ m₂‖)
          _ = (Real.exp (-φ.re) * Real.exp (-φ.re)) * ‖laxDet m₁ m₂‖ := by ring
          _ ≤ 1 * ‖laxDet m₁ m₂‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖laxDet m₁ m₂‖ := one_mul _
      exact tendsto_nhds_unique (tendsto_const_nhds.congr hconst) hdet_lim
    -- Nonvanishing of `ψ₂ 0`
    have hψ₂_ne : ψ₂ 0 ≠ 0 := by
      intro h0
      have hψ₂_zero : ψ₂ = fun _ ↦ 0 := by
        have h1 := laxFlow_unique (x := x) (y := y) (yp := yp) (ζ₀ := 0) (v₀ := 0)
          h0 (hasDerivAt_stokesSolution 2 x y yp)
        have h2 := laxFlow_unique (x := x) (y := y) (yp := yp) (ζ₀ := 0) (v₀ := (0 : ℂ × ℂ))
          (ψ := fun _ : ℂ ↦ (0 : ℂ × ℂ)) rfl (fun ζ ↦ by
            have h0d : HasDerivAt (fun _ : ℂ ↦ (0 : ℂ × ℂ)) (0 : ℂ × ℂ) ζ :=
              hasDerivAt_const ζ (0 : ℂ × ℂ)
            convert h0d using 1
            simp [laxA_def])
        exact h1.trans h2.symm
      have hlim_zero : Tendsto (fun r : ℝ ↦
          let ζ : ℂ := (s : ℂ) + (r : ℂ) * e
          Complex.exp (laxPhase y ypp (stokesU 2 y ζ) ζ) •
            laxGaugeTInv (stokesU 2 y ζ) (ψ₂ ζ)) atTop (𝓝 (0, 0)) := by
        refine tendsto_const_nhds.congr fun r ↦ ?_
        dsimp only; rw [hψ₂_zero, laxGaugeTInv_def]; simp
      have h01 := tendsto_nhds_unique hlim_zero hlim₂
      exact zero_ne_one (congr_arg Prod.snd h01)
    obtain ⟨α, hα⟩ := eq_smul_of_laxDet_eq_zero hode (hasDerivAt_stokesSolution 2 x y yp)
      hψ₂_ne hdet_zero
    have hα_lim : Tendsto (fun r : ℝ ↦
        let ζ : ℂ := (s : ℂ) + (r : ℂ) * e
        Complex.exp (laxPhase y ypp (stokesU 2 y ζ) ζ) •
          laxGaugeTInv (stokesU 2 y ζ) (ψ ζ)) atTop (𝓝 (α • ((0 : ℂ), (1 : ℂ)))) := by
      refine (hlim₂.const_smul α).congr fun r ↦ ?_
      dsimp only
      rw [hα]
      have hT_smul : ∀ (u c : ℂ) (v : ℂ × ℂ), laxGaugeTInv u (c • v) = c • laxGaugeTInv u v :=
        fun u c v ↦ by rw [laxGaugeTInv_def, laxGaugeTInv_def]; ext <;> simp <;> ring
      rw [hT_smul, smul_comm]
    have hα_eq : α = 1 := by
      have h := tendsto_nhds_unique hlim hα_lim
      have h2 := congr_arg Prod.snd h
      simpa using h2.symm
    funext ζ; rw [hα ζ, hα_eq, one_smul]

end ShiftRayAsymp

/-! ### 2. Volterra Representation Along the Saddle Rays $\gamma_0$ and $\gamma_2$ -/

section SaddleVolterraRep

/-- Volterra integral representation of the canonical Stokes solution $\psi_k$ ($k \in \{0, 2\}$)
along the saddle ray $\gamma_k(r) = s + r e_k$ ($r \ge 0$) for large $s \ge 1000^8$, together
with exact integral equations and quantitative bounds on both components of $m_k(r)$. -/
theorem exists_saddleRay_volterra {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ}
    (hs : (1000 : ℝ) ^ 8 ≤ s) {x y yp : ℂ}
    (hy : ‖y - (s : ℂ)‖ ≤ 1 / s ^ 2) (hyp : ‖yp‖ ≤ 1 / s)
    (hypp : ‖6 * y ^ 2 - x‖ ≤ 1 / s) :
    let e := stokesDir k
    let γ : ℝ → ℂ := fun r ↦ (s : ℂ) + (r : ℂ) * e
    let u : ℝ → ℂ := fun r ↦ stokesU k y (γ r)
    let φ : ℝ → ℂ := fun r ↦ laxPhase y (6 * y ^ 2 - x) (u r) (γ r)
    let q₁ : ℝ → ℂ := fun r ↦ e * laxQPlus y yp (6 * y ^ 2 - x) (u r) (γ r)
    let q₂ : ℝ → ℂ := fun r ↦ e * laxQMinus y yp (6 * y ^ 2 - x) (u r) (γ r)
    ∃ m : ℝ → ℂ × ℂ,
      ContinuousOn m (Ici 0) ∧
      (∀ r ≥ 0, stokesSolution k x y yp (γ r) =
        Complex.exp (-φ r) • laxGaugeT (u r) (m r)) ∧
      (∀ r ≥ 0,
        IntegrableOn (fun t ↦ Complex.exp (2 * (φ r - φ t)) * q₁ t * (m t).2) (Ioi r) ∧
        (m r).1 = -∫ t in Ioi r, Complex.exp (2 * (φ r - φ t)) * q₁ t * (m t).2) ∧
      (∀ r ≥ 0,
        IntegrableOn (fun t ↦ q₂ t * (m t).1) (Ioi r) ∧
        (m r).2 = 1 - ∫ t in Ioi r, q₂ t * (m t).1) ∧
      (∀ r ≥ 0, ‖(m r).1‖ ≤ (24 / s) * saddleKernelMajorant s r) ∧
      (∀ r ≥ 0, ‖(m r).2 - 1‖ ≤ 64 / s ^ (9 / 8 : ℝ) ∧ ‖(m r).2‖ ≤ 2) := by
  dsimp only
  set e := stokesDir k
  set ypp : ℂ := 6 * y ^ 2 - x
  let γ : ℝ → ℂ := fun r ↦ (s : ℂ) + (r : ℂ) * e
  let u : ℝ → ℂ := fun r ↦ stokesU k y (γ r)
  let φ : ℝ → ℂ := fun r ↦ laxPhase y ypp (u r) (γ r)
  let q₁ : ℝ → ℂ := fun r ↦ e * laxQPlus y yp ypp (u r) (γ r)
  let q₂ : ℝ → ℂ := fun r ↦ e * laxQMinus y yp ypp (u r) (γ r)
  let w : ℝ → ℝ := fun r ↦ (s + r) ^ (9 / 8 : ℝ)
  have hs1000 : (1000 : ℝ) ≤ s := by
    have : (1000 : ℝ) ≤ (1000 : ℝ) ^ 8 := by norm_num
    linarith
  have hs100 : (100 : ℝ) ≤ s := by linarith
  have hs2 : (2 : ℝ) ≤ s := by linarith
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hs_18 : (1000 : ℝ) ≤ s ^ (1 / 8 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast (1000 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have hy1 : ‖y - (s : ℂ)‖ ≤ 1 := le_trans hy (by rw [div_le_one (by positivity)]; nlinarith)
  have hγ_d : ∀ r : ℝ, HasDerivAt γ e r := fun r ↦ by
    simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const e).const_add (s : ℂ)
  have hw_ray : ∀ r ≥ 0,
      (1 / 5 : ℝ) * (s + r) ≤ ‖γ r + 2 * y‖ ∧
      e⁻¹ * (γ r + 2 * y) ∈ Complex.slitPlane := fun r hr ↦ by
    have h := saddleRay_w_bounds hk hs100 hy1 hr
    have hnorm : ‖e⁻¹ * (γ r + 2 * y)‖ = ‖γ r + 2 * y‖ := by
      rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul]
    have h1 := h.1
    rw [show e⁻¹ * ((s : ℂ) + (r : ℂ) * e + 2 * y) = e⁻¹ * (γ r + 2 * y) by rfl, hnorm] at h1
    exact ⟨h1, h.2.2.1⟩
  have hγ2y_ne : ∀ r ≥ 0, γ r + 2 * y ≠ 0 := fun r hr h0 ↦ by
    have h := (hw_ray r hr).1; rw [h0, norm_zero] at h; linarith
  have hu_ne : ∀ r ≥ 0, u r ≠ 0 := fun r hr ↦ stokesU_ne_zero k (hγ2y_ne r hr)
  have hu4 : ∀ r ≥ 0, (u r) ^ 4 = γ r + 2 * y := fun r hr ↦ stokesU_pow_four k (hγ2y_ne r hr)
  have hu_d : ∀ r ≥ 0, HasDerivAt u (e * u r / (4 * (γ r + 2 * y))) r := fun r hr ↦
    hasDerivAt_stokesU_comp k y (hγ_d r) (hw_ray r hr).2
  have hφ_d : ∀ r ≥ 0, HasDerivAt φ (e * laxPhaseDeriv y ypp (u r) (γ r)) r := fun r hr ↦
    hasDerivAt_laxPhase_lambda (y := y) (ypp := ypp) (γ := γ) (u := u)
      (hu_ne r hr) (hu4 r hr) (hγ_d r) (hu_d r hr)
  have hu_cont : ContinuousOn u (Ici 0) := fun r hr ↦ (hu_d r hr).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Ici 0) := fun r hr ↦ (hφ_d r hr).continuousAt.continuousWithinAt
  have hγ_cont : ContinuousOn γ (Ici 0) := fun r _ ↦ (hγ_d r).continuousAt.continuousWithinAt
  have hq₁_cont : ContinuousOn q₁ (Ici 0) := by
    have heq : q₁ = fun r ↦ e * (yp - ypp / (2 * (u r) ^ 2) - 1 / (4 * (γ r + 2 * y))) := by
      funext r; dsimp [q₁]; rw [laxQPlus_def]
    rw [heq]
    exact continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.mul (hu_cont.pow 2)) fun r hr ↦
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu_ne r hr)))).sub
      (continuousOn_const.div (continuousOn_const.mul (hγ_cont.add continuousOn_const))
        fun r hr ↦ mul_ne_zero (by norm_num) (hγ2y_ne r hr)))
  have hq₂_cont : ContinuousOn q₂ (Ici 0) := by
    have heq : q₂ = fun r ↦ e * (yp + ypp / (2 * (u r) ^ 2) - 1 / (4 * (γ r + 2 * y))) := by
      funext r; dsimp [q₂]; rw [laxQMinus_def]
    rw [heq]
    exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.div
      (continuousOn_const.mul (hu_cont.pow 2)) fun r hr ↦
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu_ne r hr)))).sub
      (continuousOn_const.div (continuousOn_const.mul (hγ_cont.add continuousOn_const))
        fun r hr ↦ mul_ne_zero (by norm_num) (hγ2y_ne r hr)))
  have hw_cont : ContinuousOn w (Ici 0) := fun r hr ↦
    ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (ne_of_gt (by linarith [mem_Ici.mp hr] : 0 < s + r)))
      : ContinuousAt w r).continuousWithinAt
  have hw_pos : ∀ r ≥ 0, 0 < w r := fun r hr ↦ Real.rpow_pos_of_pos (by linarith) _
  -- Pointwise bounds `‖q₁ r‖ ≤ 4 / s` and `‖q₂ r‖ ≤ 4 / s`
  have hq_bd : ∀ r ≥ 0, ‖q₁ r‖ ≤ 4 / s ∧ ‖q₂ r‖ ≤ 4 / s := fun r hr ↦ by
    have hlo : (1 / 5 : ℝ) * (s + r) ≤ ‖γ r + 2 * y‖ := (hw_ray r hr).1
    have hu2_ge : (1 : ℝ) ≤ ‖(u r) ^ 2‖ := by
      have hsq : ‖(u r) ^ 2‖ ^ 2 = ‖γ r + 2 * y‖ := by
        rw [← norm_pow, ← pow_mul, hu4 r hr]
      nlinarith [norm_nonneg ((u r) ^ 2)]
    have hypp_div : ‖ypp / (2 * (u r) ^ 2)‖ ≤ 1 / s := by
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      calc ‖ypp‖ / (2 * ‖(u r) ^ 2‖) ≤ (1 / s) / 1 :=
            div_le_div₀ (by positivity) hypp zero_lt_one (by linarith)
        _ = 1 / s := div_one _
    have hinv_div : ‖(1 : ℂ) / (4 * (γ r + 2 * y))‖ ≤ 2 / s := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
      have hden : (4 / 5 : ℝ) * s ≤ 4 * ‖γ r + 2 * y‖ := by linarith
      calc 1 / (4 * ‖γ r + 2 * y‖) ≤ 1 / ((4 / 5 : ℝ) * s) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hden
        _ ≤ 2 / s := by rw [div_le_div_iff₀ (by positivity) hs_pos]; linarith
    have h4s : 1 / s + 1 / s + 2 / s = 4 / s := by ring
    refine ⟨?_, ?_⟩
    · dsimp [q₁]; rw [norm_mul, norm_stokesDir, one_mul, laxQPlus_def]
      calc ‖yp - ypp / (2 * (u r) ^ 2) - 1 / (4 * (γ r + 2 * y))‖
        _ ≤ ‖yp - ypp / (2 * (u r) ^ 2)‖ + ‖(1 : ℂ) / (4 * (γ r + 2 * y))‖ := norm_sub_le _ _
        _ ≤ (‖yp‖ + ‖ypp / (2 * (u r) ^ 2)‖) + 2 / s := by
            linarith [norm_sub_le yp (ypp / (2 * (u r) ^ 2))]
        _ ≤ 4 / s := by linarith
    · dsimp [q₂]; rw [norm_mul, norm_stokesDir, one_mul, laxQMinus_def]
      calc ‖yp + ypp / (2 * (u r) ^ 2) - 1 / (4 * (γ r + 2 * y))‖
        _ ≤ ‖yp + ypp / (2 * (u r) ^ 2)‖ + ‖(1 : ℂ) / (4 * (γ r + 2 * y))‖ := norm_sub_le _ _
        _ ≤ (‖yp‖ + ‖ypp / (2 * (u r) ^ 2)‖) + 2 / s := by
            linarith [norm_add_le yp (ypp / (2 * (u r) ^ 2))]
        _ ≤ 4 / s := by linarith
  -- Phase exponential decay bound via `saddleRay_phase_re_sub_le`
  have hexp1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hφ_exp_le : ∀ r ≥ 0, ∀ t ≥ r,
      Real.exp (2 * ((φ r).re - (φ t).re)) ≤
        3 * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) := fun r hr t hrt ↦ by
    have hre := saddleRay_phase_re_sub_le hk hs100 hy hypp hr hrt
    have h1 := Real.exp_le_exp.mpr hre
    rw [show 1 - (1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2) =
        1 + -(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2) by ring, Real.exp_add] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le)
  -- Integrability and `C₁ = 1/2` bound for K₁
  have hK₁_int : IntegrableOn (fun t ↦ Complex.exp (-2 * φ t) * q₁ t) (Ioi 0) := by
    have hdom := (saddleKernel_bound_gauss hs1 le_rfl).1.const_mul
      (Real.exp (-2 * (φ 0).re) * 3 * (4 / s))
    refine hdom.mono'
      (((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_cont)).mul
        hq₁_cont).mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * φ t).re = -2 * (φ 0).re + 2 * ((φ 0).re - (φ t).re) := by
      simp [Complex.mul_re]; ring
    rw [hre, Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_left (hφ_exp_le 0 le_rfl t ht0)
      (Real.exp_pos (-2 * (φ 0).re)).le
    have h2 := mul_le_mul h1 (hq_bd t ht0).1 (norm_nonneg _) (by positivity)
    linarith
  have hC₁_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hC₂_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hK₁_bd : ∀ r ≥ 0,
      w r * ∫ t in Ioi r, Real.exp (2 * ((φ r).re - (φ t).re)) * ‖q₁ t‖ ≤ 1 / 2 := by
    intro r hr
    have hgauss := saddleKernel_bound_gauss hs1 hr
    have hlhs_int :
        IntegrableOn (fun t ↦ Real.exp (2 * ((φ r).re - (φ t).re)) * ‖q₁ t‖) (Ioi r) := by
      have hdom := hgauss.1.const_mul (12 / s)
      refine hdom.mono'
        (((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (continuousOn_const.sub (Complex.continuous_re.comp_continuousOn hφ_cont)))).mul
            hq₁_cont.norm).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hr))
          |>.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hrt : r ≤ t := (mem_Ioi.mp ht).le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      have h1 := mul_le_mul (hφ_exp_le r hr t hrt) (hq_bd t (le_trans hr hrt)).1
        (norm_nonneg _) (by positivity)
      have h12 : 3 * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) * (4 / s) =
          12 / s * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) := by ring
      linarith
    have hint_le : ∫ t in Ioi r, Real.exp (2 * ((φ r).re - (φ t).re)) * ‖q₁ t‖ ≤
        (12 / s) *
          ∫ t in Ioi r, Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hlhs_int (hgauss.1.const_mul (12 / s)) measurableSet_Ioi
        fun t ht ↦ ?_
      have hrt : r ≤ t := (mem_Ioi.mp ht).le
      have h1 := mul_le_mul (hφ_exp_le r hr t hrt) (hq_bd t (le_trans hr hrt)).1
        (norm_nonneg _) (by positivity)
      have h12 : 3 * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) * (4 / s) =
          12 / s * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) := by ring
      linarith
    have hstep1 := mul_le_mul_of_nonneg_left hint_le (hw_pos r hr).le
    rcases le_or_gt r s with hle | hgt
    · have hw_le : w r ≤ 4 * s ^ (9 / 8 : ℝ) := by
        dsimp [w]
        calc (s + r) ^ (9 / 8 : ℝ) ≤ (2 * s) ^ (9 / 8 : ℝ) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
          _ = 2 ^ (9 / 8 : ℝ) * s ^ (9 / 8 : ℝ) := Real.mul_rpow (by norm_num) hs_pos.le
          _ ≤ 4 * s ^ (9 / 8 : ℝ) := by
              have h2 : (2 : ℝ) ^ (9 / 8 : ℝ) ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              norm_num at h2
              exact mul_le_mul_of_nonneg_right h2 (by positivity)
      have hker : ∫ t in Ioi r, Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) ≤
          10 / s ^ (1 / 4 : ℝ) :=
        le_trans hgauss.2 (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hs_pos _)
          (Real.rpow_le_rpow hs_pos.le (by linarith) (by norm_num)))
      have hprod : (4 * s ^ (9 / 8 : ℝ)) * ((12 / s) * (10 / s ^ (1 / 4 : ℝ))) =
          480 / s ^ (1 / 8 : ℝ) := by
        have hpow : s ^ (9 / 8 : ℝ) = s * s ^ (1 / 8 : ℝ) := by
          rw [mul_comm, ← Real.rpow_add_one hs_pos.ne']; norm_num
        have h14 : s ^ (1 / 4 : ℝ) = s ^ (1 / 8 : ℝ) * s ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hs_pos]; norm_num
        rw [hpow, h14]
        field_simp [hs_pos.ne', (Real.rpow_pos_of_pos hs_pos (1 / 8 : ℝ)).ne']; ring
      have hmul : w r * ((12 / s) *
          ∫ t in Ioi r, Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2))) ≤
          480 / s ^ (1 / 8 : ℝ) := by
        rw [← hprod]
        exact mul_le_mul hw_le (mul_le_mul_of_nonneg_left hker (by positivity))
          (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)) (by positivity)
      have hle_half : 480 / s ^ (1 / 8 : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hs_pos _) (by norm_num)]; linarith
      linarith
    · have hker : ∫ t in Ioi r, Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) ≤
          40 / (s + r) ^ (3 / 2 : ℝ) := saddleKernel_bound_tail hs1 hgt.le
      have hprod : w r * ((12 / s) * (40 / (s + r) ^ (3 / 2 : ℝ))) =
          480 / (s * (s + r) ^ (3 / 8 : ℝ)) := by
        dsimp [w]
        have h32 : (s + r) ^ (3 / 2 : ℝ) = (s + r) ^ (9 / 8 : ℝ) * (s + r) ^ (3 / 8 : ℝ) := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        rw [h32]
        field_simp [hs_pos.ne', (Real.rpow_pos_of_pos (by linarith : 0 < s + r) (9 / 8 : ℝ)).ne',
          (Real.rpow_pos_of_pos (by linarith : 0 < s + r) (3 / 8 : ℝ)).ne']
        ring
      have hmul : w r * ((12 / s) *
          ∫ t in Ioi r, Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2))) ≤
          480 / (s * (s + r) ^ (3 / 8 : ℝ)) := by
        rw [← hprod]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hker (by positivity))
          (hw_pos r hr).le
      have hsr_ge1 : (1 : ℝ) ≤ (s + r) ^ (3 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hle_half : 480 / (s * (s + r) ^ (3 / 8 : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
  -- Integrability and `C₂ = 1/2` bound for K₂
  have hpow98 := integral_Ioi_add_rpow_neg (a := s) (p := 9 / 8) hs_pos (by norm_num)
  have hK₂_int : IntegrableOn (fun t ↦ (w t : ℂ)⁻¹ * q₂ t) (Ioi 0) := by
    refine (hpow98.1.const_mul (4 / s)).mono'
      (((((Complex.continuous_ofReal.comp_continuousOn hw_cont).inv₀ fun t ht ↦
        Complex.ofReal_ne_zero.mpr (hw_pos t ht).ne').mul hq₂_cont).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw_pos t ht0).le]
    dsimp [w]; rw [← Real.rpow_neg (by linarith)]
    calc (s + t) ^ (-(9 / 8 : ℝ)) * ‖q₂ t‖
      _ ≤ (s + t) ^ (-(9 / 8 : ℝ)) * (4 / s) :=
          mul_le_mul_of_nonneg_left (hq_bd t ht0).2 (Real.rpow_nonneg (by linarith) _)
      _ = (4 / s) * (s + t) ^ (-(9 / 8 : ℝ)) := mul_comm _ _
  have hK₂_int_le : ∫ t in Ioi (0 : ℝ), (w t)⁻¹ * ‖q₂ t‖ ≤ 32 / s ^ (9 / 8 : ℝ) := by
    have hint_lhs : IntegrableOn (fun t ↦ (w t)⁻¹ * ‖q₂ t‖) (Ioi 0) :=
      IntegrableOn.congr_fun hK₂_int.norm (fun t ht ↦ by
        rw [norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (hw_pos t (mem_Ioi.mp ht).le).le]) measurableSet_Ioi
    have hle : ∫ t in Ioi (0 : ℝ), (w t)⁻¹ * ‖q₂ t‖ ≤
        ∫ t in Ioi (0 : ℝ), (4 / s) * (s + t) ^ (-(9 / 8 : ℝ)) := by
      refine setIntegral_mono_on hint_lhs (hpow98.1.const_mul (4 / s)) measurableSet_Ioi
        fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      dsimp [w]; rw [← Real.rpow_neg (by linarith)]
      calc (s + t) ^ (-(9 / 8 : ℝ)) * ‖q₂ t‖
        _ ≤ (s + t) ^ (-(9 / 8 : ℝ)) * (4 / s) :=
            mul_le_mul_of_nonneg_left (hq_bd t ht0).2 (Real.rpow_nonneg (by linarith) _)
        _ = (4 / s) * (s + t) ^ (-(9 / 8 : ℝ)) := mul_comm _ _
    rw [integral_const_mul, hpow98.2] at hle
    have hval : (4 / s) * (s ^ (1 - 9 / 8 : ℝ) / (9 / 8 - 1)) = 32 / s ^ (9 / 8 : ℝ) := by
      rw [show (1 - 9 / 8 : ℝ) = -(1 / 8 : ℝ) by norm_num,
        show (9 / 8 - 1 : ℝ) = 1 / 8 by norm_num, Real.rpow_neg hs_pos.le]
      have h98 : s ^ (9 / 8 : ℝ) = s * s ^ (1 / 8 : ℝ) := by
        rw [mul_comm, ← Real.rpow_add_one hs_pos.ne']; norm_num
      rw [h98]; field_simp [hs_pos.ne', (Real.rpow_pos_of_pos hs_pos (1 / 8 : ℝ)).ne']; ring
    rwa [hval] at hle
  have hK₂_bd : ∫ t in Ioi (0 : ℝ), (w t)⁻¹ * ‖q₂ t‖ ≤ 1 / 2 := by
    refine le_trans hK₂_int_le ?_
    have hs98 : (1000 : ℝ) ≤ s ^ (9 / 8 : ℝ) :=
      le_trans hs_18 (Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num))
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hs_pos _) (by norm_num)]; linarith
  -- Construct Volterra fixed point `g` and unweighted `m`
  let K : RaySpace →L[ℂ] RaySpace :=
    rayVolterraOp w φ q₁ q₂ hw_cont hw_pos hφ_cont hq₁_cont hq₂_cont
      hK₁_int hK₂_int (1 / 2) (1 / 2) hC₁_nn hC₂_nn hK₁_bd hK₂_bd
  have hK : ‖K‖ ≤ 1 / 2 := by
    simpa only [max_self] using norm_rayVolterraOp_le (hw_cont := hw_cont) (hw_pos := hw_pos)
      (hφ_cont := hφ_cont) (hq₁_cont := hq₁_cont) (hq₂_cont := hq₂_cont)
      (hf₁ := hK₁_int) (hh := hK₂_int) (hC₁_nn := hC₁_nn) (hC₂_nn := hC₂_nn)
      (hC₁ := hK₁_bd) (hC₂ := hK₂_bd)
  let g : RaySpace := linResolvent K hK rayConstOne
  have hg_eq : g = rayConstOne + K g := linResolvent_eq K hK rayConstOne
  have hg_norm : ‖g‖ ≤ 2 := by
    calc ‖g‖ ≤ 2 * ‖rayConstOne‖ := norm_linResolvent_le K hK rayConstOne
      _ = 2 := by rw [norm_rayConstOne, mul_one]
  let m : ℝ → ℂ × ℂ := fun r ↦ ((w r : ℂ)⁻¹ * (g (clampNonneg r)).1, (g (clampNonneg r)).2)
  have hm1_cont : ContinuousOn (fun r ↦ (m r).1) (Ici 0) :=
    ((Complex.continuous_ofReal.comp_continuousOn hw_cont).inv₀ fun r hr ↦
      Complex.ofReal_ne_zero.mpr (hw_pos r hr).ne').mul
      (continuous_fst.comp (g.continuous.comp continuous_clampNonneg)).continuousOn
  have hm2_cont : ContinuousOn (fun r ↦ (m r).2) (Ici 0) :=
    (continuous_snd.comp (g.continuous.comp continuous_clampNonneg)).continuousOn
  have hm_cont : ContinuousOn m (Ici 0) := hm1_cont.prodMk hm2_cont
  have hm_d1 : ∀ r > 0, HasDerivAt (fun t ↦ (m t).1)
      (2 * (e * laxPhaseDeriv y ypp (u r) (γ r)) * (m r).1 + q₁ r * (m r).2) r := fun r hr ↦
    rayVolterra_hasDerivAt_fst (hw_cont := hw_cont) (hw_pos := hw_pos) (hφ_cont := hφ_cont)
      (hq₁_cont := hq₁_cont) (hq₂_cont := hq₂_cont) (hf₁ := hK₁_int) (hh := hK₂_int)
      (hC₁_nn := hC₁_nn) (hC₂_nn := hC₂_nn) (hC₁ := hK₁_bd) (hC₂ := hK₂_bd)
      hg_eq hr (hφ_d r hr.le)
  have hm_d2 : ∀ r > 0, HasDerivAt (fun t ↦ (m t).2) (q₂ r * (m r).1) r := fun r hr ↦
    rayVolterra_hasDerivAt_snd (hw_cont := hw_cont) (hw_pos := hw_pos) (hφ_cont := hφ_cont)
      (hq₁_cont := hq₁_cont) (hq₂_cont := hq₂_cont) (hf₁ := hK₁_int) (hh := hK₂_int)
      (hC₁_nn := hC₁_nn) (hC₂_nn := hC₂_nn) (hC₁ := hK₁_bd) (hC₂ := hK₂_bd)
      hg_eq hr
  -- Identify `Φ_vec r = stokesSolution k x y yp (γ r)` for all `r ≥ 0`
  let Φ_vec : ℝ → ℂ × ℂ := fun r ↦ Complex.exp (-φ r) • laxGaugeT (u r) (m r)
  let ψ : ℂ → ℂ × ℂ := laxFlow x y yp (γ 1) (Φ_vec 1)
  have hψ_ode : ∀ ζ : ℂ, HasDerivAt ψ (laxA x y yp ζ (ψ ζ)) ζ := hasDerivAt_laxFlow x y yp (γ 1) _
  have hΦ_cont : ContinuousOn Φ_vec (Ici 0) := by
    refine (Complex.continuous_exp.comp_continuousOn hφ_cont.neg).smul ?_
    have hT : (fun r ↦ laxGaugeT (u r) (m r)) = fun r ↦
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u r * ((m r).1 + (m r).2),
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u r)⁻¹ * ((m r).1 - (m r).2)) := by
      funext r; exact laxGaugeT_def _ _
    rw [hT]
    exact ((continuousOn_const.mul hu_cont).mul (hm1_cont.add hm2_cont)).prodMk
      ((continuousOn_const.mul (hu_cont.inv₀ hu_ne)).mul (hm1_cont.sub hm2_cont))
  have hΦ_ode : ∀ r > 0, HasDerivAt Φ_vec (e • laxA x y yp (γ r) (Φ_vec r)) r := fun r hr ↦
    hasDerivAt_lax_gauge_ode (rfl : ypp = 6 * y ^ 2 - x) (hu_ne r hr.le) (hu4 r hr.le)
      (hu_d r hr.le) (hφ_d r hr.le)
      ((hm_d1 r hr).congr_deriv (by dsimp [q₁]; ring))
      ((hm_d2 r hr).congr_deriv (by dsimp [q₂]; ring))
  have hψ_eq_ray : ∀ r > 0, ψ (γ r) = Φ_vec r := by
    intro r hr_pos
    let seg : ℝ → ℝ := fun t ↦ 1 + t * (r - 1)
    have hseg_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < seg t := fun t ht ↦ by
      dsimp [seg]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · have : 0 < t * r := mul_pos ht_pos hr_pos; linarith [ht.2]
    have hseg_γ : ∀ t : ℝ, γ (seg t) = γ 1 + (t : ℂ) * (γ r - γ 1) := fun t ↦ by
      dsimp [γ, seg]; push_cast; ring
    have hseg_d : ∀ t : ℝ, HasDerivAt seg (r - 1) t := fun t ↦ by
      simpa [seg] using ((hasDerivAt_id t).mul_const (r - 1)).const_add 1
    have hγ_seg_d : ∀ t : ℝ, HasDerivAt (fun τ ↦ γ (seg τ)) (γ r - γ 1) t := fun t ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ γ 1 + (τ : ℂ) * (γ r - γ 1)) (γ r - γ 1) t := by
        simpa using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (γ r - γ 1)).const_add (γ 1)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall hseg_γ)
    have hlhs_d : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ ψ (γ (seg τ))) ((γ r - γ 1) • laxA x y yp (γ (seg t)) (ψ (γ (seg t))))
          t := fun t _ ↦ by
      have h := ((hψ_ode (γ (seg t))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ_seg_d t)
      simpa [Function.comp_def, smul_eq_mul] using h
    have hrhs_d : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ Φ_vec (seg τ)) ((γ r - γ 1) • laxA x y yp (γ (seg t)) (Φ_vec (seg t)))
          t := fun t ht ↦ by
      have h := (hΦ_ode (seg t) (hseg_pos t ht)).scomp t (hseg_d t)
      refine h.congr_deriv ?_
      dsimp [γ]; ext <;> simp [smul_eq_mul] <;> ring
    have huniq := lax_ode_unique_segment (x := x) (y := y) (yp := yp) (ζ₀ := γ 1) (ζ₁ := γ r)
      (fun t ht ↦ (hlhs_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hrhs_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by simpa [hseg_γ] using (hlhs_d t ht).hasDerivWithinAt)
      (fun t ht ↦ by simpa [hseg_γ] using (hrhs_d t ht).hasDerivWithinAt)
      (by dsimp [seg]; simp [ψ, laxFlow_eval_self])
    have h1 := huniq 1 (right_mem_Icc.mpr zero_le_one)
    simpa [seg] using h1
  have hψ_eq_nonneg : ∀ r ≥ 0, ψ (γ r) = Φ_vec r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have h1 : Tendsto (fun t : ℝ ↦ ψ (γ t)) (𝓝[>] 0) (𝓝 (ψ (γ 0))) := by
        have hc : ContinuousAt (fun t : ℝ ↦ ψ (γ t)) 0 :=
          (hψ_ode (γ 0)).continuousAt.comp (hγ_d 0).continuousAt
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto Φ_vec (𝓝[>] 0) (𝓝 (Φ_vec 0)) :=
        (hΦ_cont 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      exact tendsto_nhds_unique h1 (h2.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
        (hψ_eq_ray t ht).symm))
    · exact hψ_eq_ray r hr_pos
  have hψ_eq_stokes : ψ = stokesSolution k x y yp := by
    refine stokesSolution_eq_of_shift_asymp hk hs_pos hψ_ode ?_
    have hw_top : Tendsto w atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 8)).comp
        (tendsto_atTop_add_const_left atTop s tendsto_id)
    have hlim_m : Tendsto m atTop (𝓝 (0, 1)) :=
      (rayVolterra_tendsto_fst hw_pos hw_top g).prodMk_nhds
        (rayVolterra_tendsto_snd (hw_cont := hw_cont) (hw_pos := hw_pos) (hφ_cont := hφ_cont)
          (hq₁_cont := hq₁_cont) (hq₂_cont := hq₂_cont) (hf₁ := hK₁_int) (hh := hK₂_int)
          (hC₁_nn := hC₁_nn) (hC₂_nn := hC₂_nn) (hC₁ := hK₁_bd) (hC₂ := hK₂_bd) hg_eq)
    refine hlim_m.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp only
    rw [show (s : ℂ) + (r : ℂ) * stokesDir k = γ r by rfl, hψ_eq_ray r hr]
    dsimp [Φ_vec]
    rw [← laxGaugeT_smul, laxGaugeT_inv_left (hu_ne r hr.le), smul_smul, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_smul]
  -- Extract exact integral equations and quantitative bounds
  have hm2_le2 : ∀ r ≥ 0, ‖(m r).2‖ ≤ 2 := fun r _ ↦
    le_trans (le_max_right _ _) (le_trans (g.norm_coe_le_norm (clampNonneg r)) hg_norm)
  have hm1_eq : ∀ r ≥ 0,
      IntegrableOn (fun t ↦ Complex.exp (2 * (φ r - φ t)) * q₁ t * (m t).2) (Ioi r) ∧
      (m r).1 = -∫ t in Ioi r, Complex.exp (2 * (φ r - φ t)) * q₁ t * (m t).2 := by
    intro r hr
    have hfg_int : IntegrableOn (fun t ↦ Complex.exp (-2 * φ t) * q₁ t * (m t).2) (Ioi r) := by
      have h1 : IntegrableOn (fun t ↦ Complex.exp (-2 * φ t) * q₁ t) (Ioi r) :=
        hK₁_int.mono_set (Ioi_subset_Ioi hr)
      refine (h1.norm.const_mul 2).mono'
        ((((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_cont)).mul
          hq₁_cont).mul hm2_cont).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hr))
          |>.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul]
      calc ‖Complex.exp (-2 * φ t) * q₁ t‖ * ‖(m t).2‖
        _ ≤ ‖Complex.exp (-2 * φ t) * q₁ t‖ * 2 :=
            mul_le_mul_of_nonneg_left (hm2_le2 t (le_trans hr (mem_Ioi.mp ht).le)) (norm_nonneg _)
        _ = 2 * ‖Complex.exp (-2 * φ t) * q₁ t‖ := mul_comm _ _
    have heq_f : (fun t ↦ Complex.exp (2 * (φ r - φ t)) * q₁ t * (m t).2) =
        fun t ↦ Complex.exp (2 * φ r) * (Complex.exp (-2 * φ t) * q₁ t * (m t).2) := by
      funext t
      rw [show 2 * (φ r - φ t) = 2 * φ r + -2 * φ t by ring, Complex.exp_add]; ring
    refine ⟨by rw [heq_f]; exact hfg_int.const_mul _, ?_⟩
    have hg1 := congr_arg (fun f : RaySpace ↦ (f (clampNonneg r)).1) hg_eq
    have hK1 := rayVolterraOp_apply_fst (hw_cont := hw_cont) (hw_pos := hw_pos)
      (hφ_cont := hφ_cont) (hq₁_cont := hq₁_cont) (hq₂_cont := hq₂_cont)
      (hf₁ := hK₁_int) (hh := hK₂_int) (hC₁_nn := hC₁_nn) (hC₂_nn := hC₂_nn)
      (hC₁ := hK₁_bd) (hC₂ := hK₂_bd) g (clampNonneg r)
    have hcoe : (clampNonneg r : ℝ) = r := clampNonneg_coe_of_nonneg hr
    rw [hcoe] at hK1
    change (g (clampNonneg r)).1 = (rayConstOne (clampNonneg r)).1 + (K g (clampNonneg r)).1 at hg1
    rw [rayConstOne_apply, zero_add] at hg1
    dsimp [m]
    rw [hg1, hK1, heq_f, integral_const_mul]
    have hw_ne : (w r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos r hr).ne'
    field_simp [hw_ne]
    rfl
  have hm2_eq : ∀ r ≥ 0,
      IntegrableOn (fun t ↦ q₂ t * (m t).1) (Ioi r) ∧
      (m r).2 = 1 - ∫ t in Ioi r, q₂ t * (m t).1 := by
    intro r hr
    have hint : IntegrableOn (fun t ↦ q₂ t * (m t).1) (Ioi r) := by
      have h1 : IntegrableOn (fun t ↦ (w t : ℂ)⁻¹ * q₂ t) (Ioi r) :=
        hK₂_int.mono_set (Ioi_subset_Ioi hr)
      refine (h1.norm.const_mul 2).mono'
        ((hq₂_cont.mul hm1_cont).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hr))
          |>.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hg1 : ‖(g (clampNonneg t)).1‖ ≤ 2 :=
        le_trans (le_max_left _ _) (le_trans (g.norm_coe_le_norm (clampNonneg t)) hg_norm)
      dsimp [m]
      rw [show q₂ t * ((w t : ℂ)⁻¹ * (g (clampNonneg t)).1) =
        ((w t : ℂ)⁻¹ * q₂ t) * (g (clampNonneg t)).1 by ring, norm_mul]
      calc ‖(w t : ℂ)⁻¹ * q₂ t‖ * ‖(g (clampNonneg t)).1‖
        _ ≤ ‖(w t : ℂ)⁻¹ * q₂ t‖ * 2 := mul_le_mul_of_nonneg_left hg1 (norm_nonneg _)
        _ = 2 * ‖(w t : ℂ)⁻¹ * q₂ t‖ := mul_comm _ _
    refine ⟨hint, ?_⟩
    have hg2 := congr_arg (fun f : RaySpace ↦ (f (clampNonneg r)).2) hg_eq
    have hK2 := rayVolterraOp_apply_snd (hw_cont := hw_cont) (hw_pos := hw_pos)
      (hφ_cont := hφ_cont) (hq₁_cont := hq₁_cont) (hq₂_cont := hq₂_cont)
      (hf₁ := hK₁_int) (hh := hK₂_int) (hC₁_nn := hC₁_nn) (hC₂_nn := hC₂_nn)
      (hC₁ := hK₁_bd) (hC₂ := hK₂_bd) g (clampNonneg r)
    rw [clampNonneg_coe_of_nonneg hr] at hK2
    change (g (clampNonneg r)).2 = (rayConstOne (clampNonneg r)).2 + (K g (clampNonneg r)).2 at hg2
    rw [rayConstOne_apply] at hg2
    dsimp [m]
    rw [hg2, hK2, sub_eq_add_neg]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  have hm1_bd : ∀ r ≥ 0, ‖(m r).1‖ ≤ (24 / s) * saddleKernelMajorant s r := by
    intro r hr
    rw [(hm1_eq r hr).2, norm_neg]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hgauss := saddleKernel_bound_gauss hs1 hr
    have hle : ∫ t in Ioi r, ‖Complex.exp (2 * (φ r - φ t)) * q₁ t * (m t).2‖ ≤
        ∫ t in Ioi r, (24 / s) *
          Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) := by
      refine setIntegral_mono_on (hm1_eq r hr).1.norm (hgauss.1.const_mul (24 / s))
        measurableSet_Ioi fun t ht ↦ ?_
      have hrt : r ≤ t := (mem_Ioi.mp ht).le
      have ht0 : 0 ≤ t := le_trans hr hrt
      rw [norm_mul, norm_mul, Complex.norm_exp]
      have hre : (2 * (φ r - φ t)).re = 2 * ((φ r).re - (φ t).re) := by simp [Complex.mul_re]
      rw [hre]
      have h1 := mul_le_mul (hφ_exp_le r hr t hrt) (hq_bd t ht0).1 (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 (hm2_le2 t ht0) (norm_nonneg _) (by positivity)
      have h24 : 3 * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) * (4 / s) * 2 =
          24 / s * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) := by ring
      linarith
    rw [integral_const_mul] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left ((saddleKernelMajorant_spec hs2).1 r hr)
      (by positivity))
  have hm2_sub_bd : ∀ r ≥ 0, ‖(m r).2 - 1‖ ≤ 64 / s ^ (9 / 8 : ℝ) := by
    intro r hr
    rw [(hm2_eq r hr).2, sub_sub_cancel_left, norm_neg]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hint_all : IntegrableOn (fun t ↦ 2 * ((w t)⁻¹ * ‖q₂ t‖)) (Ioi 0) :=
      (IntegrableOn.congr_fun hK₂_int.norm (fun t ht ↦ by
        rw [norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (hw_pos t (mem_Ioi.mp ht).le).le]) measurableSet_Ioi).const_mul 2
    have hle1 : ∫ t in Ioi r, ‖q₂ t * (m t).1‖ ≤ ∫ t in Ioi r, 2 * ((w t)⁻¹ * ‖q₂ t‖) := by
      refine setIntegral_mono_on (hm2_eq r hr).1.norm (hint_all.mono_set (Ioi_subset_Ioi hr))
        measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 ≤ t := le_trans hr (mem_Ioi.mp ht).le
      have hg1 : ‖(g (clampNonneg t)).1‖ ≤ 2 :=
        le_trans (le_max_left _ _) (le_trans (g.norm_coe_le_norm (clampNonneg t)) hg_norm)
      have hnorm_m1 : ‖(m t).1‖ ≤ (w t)⁻¹ * 2 := by
        dsimp [m]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw_pos t ht0).le]
        exact mul_le_mul_of_nonneg_left hg1 (inv_nonneg.mpr (hw_pos t ht0).le)
      rw [norm_mul]
      have hmul := mul_le_mul_of_nonneg_left hnorm_m1 (norm_nonneg (q₂ t))
      linarith
    have hle2 : ∫ t in Ioi r, 2 * ((w t)⁻¹ * ‖q₂ t‖) ≤
        ∫ t in Ioi (0 : ℝ), 2 * ((w t)⁻¹ * ‖q₂ t‖) :=
      setIntegral_mono_set hint_all
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg zero_le_two (mul_nonneg
            (inv_nonneg.mpr (hw_pos t (mem_Ioi.mp ht).le).le) (norm_nonneg _)))
        (Eventually.of_forall (Ioi_subset_Ioi hr))
    rw [integral_const_mul] at hle2
    rw [integral_const_mul] at hle2
    rw [integral_const_mul] at hle1
    have h64 : (64 : ℝ) / s ^ (9 / 8 : ℝ) = 2 * (32 / s ^ (9 / 8 : ℝ)) := by ring
    linarith
  exact ⟨m, hm_cont, fun r hr ↦ by rw [← hψ_eq_stokes]; exact hψ_eq_nonneg r hr,
    hm1_eq, hm2_eq, hm1_bd, fun r hr ↦ ⟨hm2_sub_bd r hr, hm2_le2 r hr⟩⟩

end SaddleVolterraRep

end

end PaperLib.Analysis.PainleveI

