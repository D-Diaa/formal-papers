module

public import PaperLib.Dynamics.DifferenceEquation.PolarRescalingBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.Dynamics.DifferenceEquation.PolarLiftEstimates
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Radial Contractivity and Annulus Invariance for Rescaled Normal-Form Polar Maps

This module establishes the radial Lipschitz contractivity bound `1 - ε` and closed-interval
self-mapping invariance on `[r_star - s, r_star + s]` (`r_star = √((-q.re)⁻¹)`) for the
rescaled polar radial map `Dynamics.nfRad` under standard Lean axioms.

## Main declarations

- `Dynamics.nfRad_lip_rho`: uniform radial contractivity
  `|nfRad q lam E ε σ θ ρ₁ - nfRad q lam E ε σ θ ρ₂| ≤ (1 - ε) * |ρ₁ - ρ₂|` on the annulus
  `[r_star - r_star / 8, r_star + r_star / 8]` when `0 < ε < (sqrtEps0 R₀ M α_min α_max D₁) ^ 2`.
- `Dynamics.nfRad_maps_Icc`: self-mapping property of `nfRad q lam E ε σ θ` on every centered
  annulus `[r_star - s, r_star + s]` with `r_star / 16 ≤ s ≤ r_star / 8`.
-/

public section

open Filter Metric Set Topology

namespace Dynamics

section PolarRadialContractivity

private lemma nfRad_approx {R₀ M α_min α_max D₁ : ℝ} {q lam : ℂ} {E : ℂ → ℂ} {ε σ : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hα : 0 < α_min) (hα_le : α_min ≤ α_max) (hD₁ : α_max ≤ D₁)
    (hε : 0 < ε) (hε_lt : ε < (sqrtEps0 R₀ M α_min α_max D₁) ^ 2) (hσ : σ = Real.sqrt ε)
    (hlam : ‖lam‖ = 1 + ε) (hq : ‖q‖ ≤ D₁)
    (hE : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖E w‖ ≤ M * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4))
    {θ ρ : ℝ} (hρ : ρ ∈ Set.Icc (cIn α_max) (cOut α_min)) :
    |nfRad q lam E ε σ θ ρ - (ρ + ε * ρ * (1 - (-q.re) * ρ ^ 2))| ≤
      constCRadErr M α_min D₁ * (ε * σ) := by
  have hα_max : 0 < α_max := lt_of_lt_of_le hα hα_le
  have hcIn := cIn_pos hα_max
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hcIn hρ.1
  have hspec := sqrtEps0_spec hR₀ hM hα hα_le hD₁ hε hε_lt
  rw [← hσ] at hspec
  rcases hspec with ⟨_, hε_q, hεσ, hσR, hεD, hCH, _⟩
  set u := (ρ : ℂ) * rotUnit θ
  have hu_norm : ‖u‖ = ρ := by rw [norm_mul_rotUnit, abs_of_pos hρ_pos]
  have hcOut_nn : 0 ≤ cOut α_min := (cOut_pos hα).le
  have hD₁_nn : 0 ≤ D₁ := (norm_nonneg q).trans hq
  have hqre : |q.re| ≤ D₁ := (Complex.abs_re_le_norm q).trans hq
  set α := -q.re
  have hα_abs : |α| ≤ D₁ := by simpa [α] using hqre
  let a : ℝ := 2 * ε * q.re * ρ ^ 2
  let b : ℝ := ε ^ 2 * ‖q‖ ^ 2 * ρ ^ 4
  have hZ0_sq : ‖nfZ₀ q ε ρ‖ ^ 2 = 1 + a + b := by
    rw [nfZ₀_def, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, zero_add]
    have hnq : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [a, b, hnq]; ring
  have hZ0_sqrt : ‖nfZ₀ q ε ρ‖ = Real.sqrt (1 + a + b) := by
    rw [← hZ0_sq, Real.sqrt_sq (norm_nonneg _)]
  have ha_le : |a| ≤ 1 / 4 := by
    have ha1 : |a| = 2 * ε * |q.re| * ρ ^ 2 := by
      simp only [a, abs_mul, abs_of_pos hε, abs_of_nonneg (sq_nonneg ρ)]; norm_num
    rw [ha1]
    have hρsq : ρ ^ 2 ≤ cOut α_min ^ 2 := by gcongr; exact hρ.2
    calc 2 * ε * |q.re| * ρ ^ 2 ≤ 2 * ε * D₁ * cOut α_min ^ 2 := by gcongr
      _ ≤ 2 * (1 / 8) := by linarith
      _ = 1 / 4 := by norm_num
  have hb_nn : 0 ≤ b := by positivity
  have hsqrt := sqrt_one_add_sq_norm_diff_bound ha_le hb_nn
  rw [← hZ0_sqrt] at hsqrt
  have h1a : 1 + a / 2 = 1 - ε * α * ρ ^ 2 := by simp only [a, α]; ring
  rw [h1a] at hsqrt
  have hba_bound : b + a ^ 2 ≤ 5 * D₁ ^ 2 * cOut α_min ^ 4 * ε ^ 2 := by
    have hq_sq : ‖q‖ ^ 2 ≤ D₁ ^ 2 := by gcongr
    have hqre_sq : q.re ^ 2 ≤ D₁ ^ 2 := by nlinarith [abs_le.mp hqre]
    have hρ4 : ρ ^ 4 ≤ cOut α_min ^ 4 := by gcongr; exact hρ.2
    have hb_le : b ≤ D₁ ^ 2 * cOut α_min ^ 4 * ε ^ 2 := by
      calc b = ε ^ 2 * ‖q‖ ^ 2 * ρ ^ 4 := rfl
        _ ≤ ε ^ 2 * D₁ ^ 2 * cOut α_min ^ 4 := by gcongr
        _ = D₁ ^ 2 * cOut α_min ^ 4 * ε ^ 2 := by ring
    have ha2_le : a ^ 2 ≤ 4 * D₁ ^ 2 * cOut α_min ^ 4 * ε ^ 2 := by
      have heq : a ^ 2 = 4 * ε ^ 2 * q.re ^ 2 * ρ ^ 4 := by simp only [a]; ring
      rw [heq]
      calc 4 * ε ^ 2 * q.re ^ 2 * ρ ^ 4 ≤ 4 * ε ^ 2 * D₁ ^ 2 * cOut α_min ^ 4 := by gcongr
        _ = 4 * D₁ ^ 2 * cOut α_min ^ 4 * ε ^ 2 := by ring
    linarith
  have h1ρ : (1 + ε) * ρ ≤ 2 * cOut α_min := by nlinarith [hρ.2]
  have hR0_err : |(1 + ε) * ρ * ‖nfZ₀ q ε ρ‖ - (ρ + ε * ρ * (1 - α * ρ ^ 2))| ≤
      constCR0 α_min D₁ * (ε * σ) := by
    have heq : (1 + ε) * ρ * ‖nfZ₀ q ε ρ‖ - (ρ + ε * ρ * (1 - α * ρ ^ 2)) =
        (1 + ε) * ρ * (‖nfZ₀ q ε ρ‖ - (1 - ε * α * ρ ^ 2)) - ε ^ 2 * α * ρ ^ 3 := by ring
    rw [heq]
    have htri := abs_sub_le ((1 + ε) * ρ * (‖nfZ₀ q ε ρ‖ - (1 - ε * α * ρ ^ 2)))
      0 (ε ^ 2 * α * ρ ^ 3)
    rw [sub_zero, zero_sub, abs_neg] at htri
    have ht1 : |(1 + ε) * ρ * (‖nfZ₀ q ε ρ‖ - (1 - ε * α * ρ ^ 2))| ≤
        10 * D₁ ^ 2 * cOut α_min ^ 5 * ε ^ 2 := by
      rw [abs_mul, abs_of_pos (mul_pos (by linarith) hρ_pos)]
      calc (1 + ε) * ρ * |‖nfZ₀ q ε ρ‖ - (1 - ε * α * ρ ^ 2)|
          ≤ (2 * cOut α_min) * (b + a ^ 2) :=
            mul_le_mul h1ρ hsqrt (abs_nonneg _) (by positivity)
        _ ≤ (2 * cOut α_min) * (5 * D₁ ^ 2 * cOut α_min ^ 4 * ε ^ 2) := by gcongr
        _ = 10 * D₁ ^ 2 * cOut α_min ^ 5 * ε ^ 2 := by ring
    have ht2 : |ε ^ 2 * α * ρ ^ 3| ≤ D₁ * cOut α_min ^ 3 * ε ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg (pow_nonneg hρ_pos.le 3)]
      have hρ3 : ρ ^ 3 ≤ cOut α_min ^ 3 := by gcongr; exact hρ.2
      calc ε ^ 2 * |α| * ρ ^ 3 ≤ ε ^ 2 * D₁ * cOut α_min ^ 3 := by gcongr
        _ = D₁ * cOut α_min ^ 3 * ε ^ 2 := by ring
    have hCR0 := constCR0_nonneg hα hD₁_nn
    calc |(1 + ε) * ρ * (‖nfZ₀ q ε ρ‖ - (1 - ε * α * ρ ^ 2)) - ε ^ 2 * α * ρ ^ 3|
        ≤ constCR0 α_min D₁ * ε ^ 2 := by rw [constCR0_def]; linarith
      _ = constCR0 α_min D₁ * (ε * ε) := by ring
      _ ≤ constCR0 α_min D₁ * (ε * σ) := by gcongr
  have hH_norm : ‖nfH lam E σ u‖ ≤ constCH M α_min * (ε * σ) := by
    have h1 := nfH_norm hM hε hσ hσR hlam hcIn (hu_norm ▸ hρ.1) (hu_norm ▸ hρ.2) hE
    exact h1.trans_eq (by rw [constCH_def])
  have hP_err : |nfRad q lam E ε σ θ ρ - (1 + ε) * ρ * ‖nfZ₀ q ε ρ‖| ≤
      2 * cOut α_min * constCH M α_min * (ε * σ) := by
    have heq : nfRad q lam E ε σ θ ρ - (1 + ε) * ρ * ‖nfZ₀ q ε ρ‖ =
        (1 + ε) * ρ * (‖nfZ₀ q ε ρ + nfH lam E σ u‖ - ‖nfZ₀ q ε ρ‖) := by
      simp only [nfRad_def, nfZ_def, u, hu_norm]; ring
    rw [heq, abs_mul, abs_of_pos (mul_pos (by linarith) hρ_pos)]
    have hnorm : |‖nfZ₀ q ε ρ + nfH lam E σ u‖ - ‖nfZ₀ q ε ρ‖| ≤ ‖nfH lam E σ u‖ := by
      simpa using abs_norm_sub_norm_le (nfZ₀ q ε ρ + nfH lam E σ u) (nfZ₀ q ε ρ)
    calc (1 + ε) * ρ * |‖nfZ₀ q ε ρ + nfH lam E σ u‖ - ‖nfZ₀ q ε ρ‖|
        ≤ (2 * cOut α_min) * ‖nfH lam E σ u‖ :=
          mul_le_mul h1ρ hnorm (abs_nonneg _) (by positivity)
      _ ≤ (2 * cOut α_min) * (constCH M α_min * (ε * σ)) := by gcongr
      _ = 2 * cOut α_min * constCH M α_min * (ε * σ) := by ring
  have htri := abs_sub_le (nfRad q lam E ε σ θ ρ) ((1 + ε) * ρ * ‖nfZ₀ q ε ρ‖)
    (ρ + ε * ρ * (1 - α * ρ ^ 2))
  rw [constCRadErr_def]
  linarith

private lemma nfR0_sub_cubic_lip {R₀ M α_min α_max D₁ : ℝ} {q : ℂ} {ε : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hα : 0 < α_min) (hα_le : α_min ≤ α_max) (hD₁ : α_max ≤ D₁)
    (hε : 0 < ε) (hε_lt : ε < (sqrtEps0 R₀ M α_min α_max D₁) ^ 2)
    (hq_hi : q.re ≤ -α_min) (hq : ‖q‖ ≤ D₁)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Set.Icc (cIn α_max) (cOut α_min))
    (hρ₂ : ρ₂ ∈ Set.Icc (cIn α_max) (cOut α_min)) :
    let α := -q.re
    let R₀_fn := fun ρ : ℝ ↦ (1 + ε) * ρ * ‖nfZ₀ q ε ρ‖
    let g := fun ρ : ℝ ↦ ρ + ε * ρ * (1 - α * ρ ^ 2)
    |(R₀_fn ρ₁ - g ρ₁) - (R₀_fn ρ₂ - g ρ₂)| ≤
      constCR0Lip α_min D₁ * ε ^ 2 * |ρ₁ - ρ₂| := by
  intro α R₀_fn g
  have hα_max : 0 < α_max := lt_of_lt_of_le hα hα_le
  have hcIn := cIn_pos hα_max
  have hcOut_nn : 0 ≤ cOut α_min := (cOut_pos hα).le
  have hD₁_nn : 0 ≤ D₁ := (norm_nonneg q).trans hq
  have hρ₁_nn : 0 ≤ ρ₁ := hcIn.le.trans hρ₁.1
  have hρ₂_nn : 0 ≤ ρ₂ := hcIn.le.trans hρ₂.1
  have hspec := sqrtEps0_spec hR₀ hM hα hα_le hD₁ hε hε_lt
  rcases hspec with ⟨_, hε_q, _, _, hεD, _⟩
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_le_D₁ : α ≤ D₁ := by
    have hre : |q.re| ≤ D₁ := (Complex.abs_re_le_norm q).trans hq
    dsimp [α]; linarith [abs_le.mp hre]
  let N : ℝ → ℝ := fun ρ ↦ ‖nfZ₀ q ε ρ‖
  let L : ℝ → ℝ := fun ρ ↦ 1 - ε * α * ρ ^ 2
  let D : ℝ → ℝ := fun ρ ↦ N ρ + L ρ
  have hL_lb : ∀ ρ ∈ Set.Icc (cIn α_max) (cOut α_min), 7 / 8 < L ρ := fun ρ hρ ↦ by
    have hρ_nn : 0 ≤ ρ := hcIn.le.trans hρ.1
    have h1 : ε * α * ρ ^ 2 ≤ ε * D₁ * cOut α_min ^ 2 := by gcongr; exact hρ.2
    dsimp [L]; linarith
  have hN_lb : ∀ ρ ∈ Set.Icc (cIn α_max) (cOut α_min), 7 / 8 < N ρ := fun ρ hρ ↦ by
    have hρ_nn : 0 ≤ ρ := hcIn.le.trans hρ.1
    have htri : ‖(1 : ℂ)‖ - N ρ ≤ ‖(1 : ℂ) - nfZ₀ q ε ρ‖ := norm_sub_norm_le 1 _
    rw [norm_one, norm_sub_rev] at htri
    have h1 := (nfZ₀_sub_one_norm hε.le hρ_nn hρ.2 hq).trans_lt hεD
    linarith
  have hD_lb : ∀ ρ ∈ Set.Icc (cIn α_max) (cOut α_min), 7 / 4 < D ρ := fun ρ hρ ↦ by
    dsimp [D]; linarith [hN_lb ρ hρ, hL_lb ρ hρ]
  have hdiff_NL : ∀ ρ ∈ Set.Icc (cIn α_max) (cOut α_min),
      N ρ - L ρ = ε ^ 2 * q.im ^ 2 * ρ ^ 4 / D ρ := fun ρ hρ ↦ by
    have hD_ne : D ρ ≠ 0 := (by linarith [hD_lb ρ hρ] : 0 < D ρ).ne'
    refine (eq_div_iff hD_ne).mpr ?_
    have hN_sq : N ρ ^ 2 = L ρ ^ 2 + (ε * q.im * ρ ^ 2) ^ 2 := by
      dsimp [N, L, α]
      rw [nfZ₀_def, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, zero_add]
      ring
    dsimp [D]; linarith
  have hRg : ∀ ρ ∈ Set.Icc (cIn α_max) (cOut α_min),
      R₀_fn ρ - g ρ = (1 + ε) * ε ^ 2 * q.im ^ 2 * (ρ ^ 5 / D ρ) - ε ^ 2 * α * ρ ^ 3 := by
    intro ρ hρ
    have hD_ne : D ρ ≠ 0 := (by linarith [hD_lb ρ hρ] : 0 < D ρ).ne'
    have hsplit : R₀_fn ρ - g ρ = (1 + ε) * ρ * (N ρ - L ρ) - ε ^ 2 * α * ρ ^ 3 := by
      dsimp [R₀_fn, g, N, L]; ring
    rw [hsplit, hdiff_NL ρ hρ]
    field_simp [hD_ne]
  have hD_diff : |D ρ₂ - D ρ₁| ≤ 4 * D₁ * cOut α_min * ε * |ρ₁ - ρ₂| := by
    have hN_d : |N ρ₂ - N ρ₁| ≤ 2 * D₁ * cOut α_min * ε * |ρ₁ - ρ₂| := by
      have h1 := (abs_norm_sub_norm_le (nfZ₀ q ε ρ₂) (nfZ₀ q ε ρ₁)).trans
        (nfZ₀_diff_norm hε.le hρ₂_nn hρ₂.2 hρ₁_nn hρ₁.2 hq)
      rwa [abs_sub_comm ρ₂ ρ₁] at h1
    have hL_d : |L ρ₂ - L ρ₁| ≤ 2 * D₁ * cOut α_min * ε * |ρ₁ - ρ₂| := by
      have heq : L ρ₂ - L ρ₁ = ε * α * (ρ₁ + ρ₂) * (ρ₁ - ρ₂) := by dsimp [L]; ring
      rw [heq, abs_mul, abs_mul, abs_mul, abs_of_pos hε, abs_of_pos hα_pos,
        abs_of_nonneg (add_nonneg hρ₁_nn hρ₂_nn)]
      have hsum : ρ₁ + ρ₂ ≤ 2 * cOut α_min := by linarith [hρ₁.2, hρ₂.2]
      calc ε * α * (ρ₁ + ρ₂) * |ρ₁ - ρ₂|
          ≤ ε * D₁ * (2 * cOut α_min) * |ρ₁ - ρ₂| := by gcongr
        _ = 2 * D₁ * cOut α_min * ε * |ρ₁ - ρ₂| := by ring
    have heqD : D ρ₂ - D ρ₁ = (N ρ₂ - N ρ₁) + (L ρ₂ - L ρ₁) := by dsimp [D]; ring
    rw [heqD]
    exact (abs_add_le _ _).trans (by linarith)
  have hfrac_diff : |ρ₁ ^ 5 / D ρ₁ - ρ₂ ^ 5 / D ρ₂| ≤ 4 * cOut α_min ^ 4 * |ρ₁ - ρ₂| := by
    have hD₁_pos : 0 < D ρ₁ := by linarith [hD_lb ρ₁ hρ₁]
    have hD₂_pos : 0 < D ρ₂ := by linarith [hD_lb ρ₂ hρ₂]
    have heq : ρ₁ ^ 5 / D ρ₁ - ρ₂ ^ 5 / D ρ₂ =
        (ρ₁ ^ 5 - ρ₂ ^ 5) / D ρ₁ + ρ₂ ^ 5 * (D ρ₂ - D ρ₁) / (D ρ₁ * D ρ₂) := by
      field_simp [hD₁_pos.ne', hD₂_pos.ne']; ring
    have h5 : |ρ₁ ^ 5 - ρ₂ ^ 5| ≤ 5 * cOut α_min ^ 4 * |ρ₁ - ρ₂| := by
      have hfac : ρ₁ ^ 5 - ρ₂ ^ 5 =
          (ρ₁ - ρ₂) * (ρ₁ ^ 4 + ρ₁ ^ 3 * ρ₂ + ρ₁ ^ 2 * ρ₂ ^ 2 + ρ₁ * ρ₂ ^ 3 + ρ₂ ^ 4) := by ring
      have hpoly_nn : 0 ≤ ρ₁ ^ 4 + ρ₁ ^ 3 * ρ₂ + ρ₁ ^ 2 * ρ₂ ^ 2 + ρ₁ * ρ₂ ^ 3 + ρ₂ ^ 4 := by
        positivity
      rw [hfac, abs_mul, abs_of_nonneg hpoly_nn]
      have hpoly : ρ₁ ^ 4 + ρ₁ ^ 3 * ρ₂ + ρ₁ ^ 2 * ρ₂ ^ 2 + ρ₁ * ρ₂ ^ 3 + ρ₂ ^ 4 ≤
          5 * cOut α_min ^ 4 := by
        have hp1 : ρ₁ ^ 4 ≤ cOut α_min ^ 4 := by gcongr; exact hρ₁.2
        have hp2 : ρ₁ ^ 3 * ρ₂ ≤ cOut α_min ^ 4 := by
          calc ρ₁ ^ 3 * ρ₂ ≤ cOut α_min ^ 3 * cOut α_min :=
                mul_le_mul (pow_le_pow_left₀ hρ₁_nn hρ₁.2 3) hρ₂.2 hρ₂_nn (by positivity)
            _ = cOut α_min ^ 4 := by ring
        have hp3 : ρ₁ ^ 2 * ρ₂ ^ 2 ≤ cOut α_min ^ 4 := by
          calc ρ₁ ^ 2 * ρ₂ ^ 2 ≤ cOut α_min ^ 2 * cOut α_min ^ 2 :=
                mul_le_mul (pow_le_pow_left₀ hρ₁_nn hρ₁.2 2)
                  (pow_le_pow_left₀ hρ₂_nn hρ₂.2 2) (by positivity) (by positivity)
            _ = cOut α_min ^ 4 := by ring
        have hp4 : ρ₁ * ρ₂ ^ 3 ≤ cOut α_min ^ 4 := by
          calc ρ₁ * ρ₂ ^ 3 ≤ cOut α_min * cOut α_min ^ 3 :=
                mul_le_mul hρ₁.2 (pow_le_pow_left₀ hρ₂_nn hρ₂.2 3) (by positivity) hcOut_nn
            _ = cOut α_min ^ 4 := by ring
        have hp5 : ρ₂ ^ 4 ≤ cOut α_min ^ 4 := by gcongr; exact hρ₂.2
        linarith
      calc |ρ₁ - ρ₂| * (ρ₁ ^ 4 + ρ₁ ^ 3 * ρ₂ + ρ₁ ^ 2 * ρ₂ ^ 2 + ρ₁ * ρ₂ ^ 3 + ρ₂ ^ 4)
          ≤ |ρ₁ - ρ₂| * (5 * cOut α_min ^ 4) := by gcongr
        _ = 5 * cOut α_min ^ 4 * |ρ₁ - ρ₂| := by ring
    have htA : |(ρ₁ ^ 5 - ρ₂ ^ 5) / D ρ₁| ≤ (20 / 7 : ℝ) * cOut α_min ^ 4 * |ρ₁ - ρ₂| := by
      rw [abs_div, abs_of_pos hD₁_pos]
      have hD1 : 7 / 4 ≤ D ρ₁ := (hD_lb ρ₁ hρ₁).le
      calc |ρ₁ ^ 5 - ρ₂ ^ 5| / D ρ₁
          ≤ (5 * cOut α_min ^ 4 * |ρ₁ - ρ₂|) / (7 / 4) :=
            div_le_div₀ (by positivity) h5 (by norm_num) hD1
        _ = (20 / 7 : ℝ) * cOut α_min ^ 4 * |ρ₁ - ρ₂| := by ring
    have htB : |ρ₂ ^ 5 * (D ρ₂ - D ρ₁) / (D ρ₁ * D ρ₂)| ≤
        (8 / 49 : ℝ) * cOut α_min ^ 4 * |ρ₁ - ρ₂| := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hD₁_pos hD₂_pos),
        abs_of_nonneg (pow_nonneg hρ₂_nn 5)]
      have hD12 : 49 / 16 ≤ D ρ₁ * D ρ₂ := by
        have h1 : (7 / 4 : ℝ) ≤ D ρ₁ := (hD_lb ρ₁ hρ₁).le
        have h2 : (7 / 4 : ℝ) ≤ D ρ₂ := (hD_lb ρ₂ hρ₂).le
        calc (49 / 16 : ℝ) = (7 / 4) * (7 / 4) := by norm_num
          _ ≤ D ρ₁ * D ρ₂ := mul_le_mul h1 h2 (by norm_num) hD₁_pos.le
      have hρ25 : ρ₂ ^ 5 ≤ cOut α_min ^ 5 := by gcongr; exact hρ₂.2
      calc ρ₂ ^ 5 * |D ρ₂ - D ρ₁| / (D ρ₁ * D ρ₂)
          ≤ cOut α_min ^ 5 * (4 * D₁ * cOut α_min * ε * |ρ₁ - ρ₂|) / (49 / 16) :=
            div_le_div₀ (by positivity) (mul_le_mul hρ25 hD_diff (abs_nonneg _) (by positivity))
              (by norm_num) hD12
        _ = (64 / 49 : ℝ) * (ε * D₁ * cOut α_min ^ 2) * cOut α_min ^ 4 * |ρ₁ - ρ₂| := by ring
        _ ≤ (64 / 49 : ℝ) * (1 / 8 : ℝ) * cOut α_min ^ 4 * |ρ₁ - ρ₂| := by gcongr
        _ = (8 / 49 : ℝ) * cOut α_min ^ 4 * |ρ₁ - ρ₂| := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    have hcoeff : (20 / 7 : ℝ) + 8 / 49 ≤ 4 := by norm_num
    have hnn : 0 ≤ cOut α_min ^ 4 * |ρ₁ - ρ₂| := by positivity
    calc |(ρ₁ ^ 5 - ρ₂ ^ 5) / D ρ₁| + |ρ₂ ^ 5 * (D ρ₂ - D ρ₁) / (D ρ₁ * D ρ₂)|
        ≤ (20 / 7 : ℝ) * (cOut α_min ^ 4 * |ρ₁ - ρ₂|) +
            (8 / 49 : ℝ) * (cOut α_min ^ 4 * |ρ₁ - ρ₂|) := by linarith [htA, htB]
      _ = ((20 / 7 : ℝ) + 8 / 49) * (cOut α_min ^ 4 * |ρ₁ - ρ₂|) := by ring
      _ ≤ 4 * (cOut α_min ^ 4 * |ρ₁ - ρ₂|) := mul_le_mul_of_nonneg_right hcoeff hnn
      _ = 4 * cOut α_min ^ 4 * |ρ₁ - ρ₂| := by ring
  have h3 : |ρ₁ ^ 3 - ρ₂ ^ 3| ≤ 3 * cOut α_min ^ 2 * |ρ₁ - ρ₂| := by
    have hfac : ρ₁ ^ 3 - ρ₂ ^ 3 = (ρ₁ - ρ₂) * (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) := by ring
    have hpoly3_nn : 0 ≤ ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2 := by positivity
    rw [hfac, abs_mul, abs_of_nonneg hpoly3_nn]
    have hp1 : ρ₁ ^ 2 ≤ cOut α_min ^ 2 := by gcongr; exact hρ₁.2
    have hp2 : ρ₁ * ρ₂ ≤ cOut α_min ^ 2 := by
      calc ρ₁ * ρ₂ ≤ cOut α_min * cOut α_min := mul_le_mul hρ₁.2 hρ₂.2 hρ₂_nn hcOut_nn
        _ = cOut α_min ^ 2 := by ring
    have hp3 : ρ₂ ^ 2 ≤ cOut α_min ^ 2 := by gcongr; exact hρ₂.2
    calc |ρ₁ - ρ₂| * (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2)
        ≤ |ρ₁ - ρ₂| * (3 * cOut α_min ^ 2) := by gcongr; linarith
      _ = 3 * cOut α_min ^ 2 * |ρ₁ - ρ₂| := by ring
  rw [hRg ρ₁ hρ₁, hRg ρ₂ hρ₂]
  have hsplit : ((1 + ε) * ε ^ 2 * q.im ^ 2 * (ρ₁ ^ 5 / D ρ₁) - ε ^ 2 * α * ρ₁ ^ 3) -
      ((1 + ε) * ε ^ 2 * q.im ^ 2 * (ρ₂ ^ 5 / D ρ₂) - ε ^ 2 * α * ρ₂ ^ 3) =
      (1 + ε) * ε ^ 2 * q.im ^ 2 * (ρ₁ ^ 5 / D ρ₁ - ρ₂ ^ 5 / D ρ₂) -
        ε ^ 2 * α * (ρ₁ ^ 3 - ρ₂ ^ 3) := by ring
  rw [hsplit]
  have htri := abs_sub ((1 + ε) * ε ^ 2 * q.im ^ 2 * (ρ₁ ^ 5 / D ρ₁ - ρ₂ ^ 5 / D ρ₂))
    (ε ^ 2 * α * (ρ₁ ^ 3 - ρ₂ ^ 3))
  have hqim : q.im ^ 2 ≤ D₁ ^ 2 := by
    have him : |q.im| ≤ D₁ := (Complex.abs_im_le_norm q).trans hq
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg q.im) him 2
  have hA : |(1 + ε) * ε ^ 2 * q.im ^ 2 * (ρ₁ ^ 5 / D ρ₁ - ρ₂ ^ 5 / D ρ₂)| ≤
      8 * D₁ ^ 2 * cOut α_min ^ 4 * ε ^ 2 * |ρ₁ - ρ₂| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_nonneg (sq_nonneg ε),
      abs_of_nonneg (sq_nonneg q.im)]
    calc (1 + ε) * ε ^ 2 * q.im ^ 2 * |ρ₁ ^ 5 / D ρ₁ - ρ₂ ^ 5 / D ρ₂|
        ≤ 2 * ε ^ 2 * D₁ ^ 2 * (4 * cOut α_min ^ 4 * |ρ₁ - ρ₂|) := by gcongr; linarith
      _ = 8 * D₁ ^ 2 * cOut α_min ^ 4 * ε ^ 2 * |ρ₁ - ρ₂| := by ring
  have hB : |ε ^ 2 * α * (ρ₁ ^ 3 - ρ₂ ^ 3)| ≤ 3 * D₁ * cOut α_min ^ 2 * ε ^ 2 * |ρ₁ - ρ₂| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_pos hα_pos]
    calc ε ^ 2 * α * |ρ₁ ^ 3 - ρ₂ ^ 3|
        ≤ ε ^ 2 * D₁ * (3 * cOut α_min ^ 2 * |ρ₁ - ρ₂|) := by gcongr
      _ = 3 * D₁ * cOut α_min ^ 2 * ε ^ 2 * |ρ₁ - ρ₂| := by ring
  calc |(1 + ε) * ε ^ 2 * q.im ^ 2 * (ρ₁ ^ 5 / D ρ₁ - ρ₂ ^ 5 / D ρ₂) -
        ε ^ 2 * α * (ρ₁ ^ 3 - ρ₂ ^ 3)|
      ≤ |(1 + ε) * ε ^ 2 * q.im ^ 2 * (ρ₁ ^ 5 / D ρ₁ - ρ₂ ^ 5 / D ρ₂)| +
          |ε ^ 2 * α * (ρ₁ ^ 3 - ρ₂ ^ 3)| := htri
    _ ≤ 8 * D₁ ^ 2 * cOut α_min ^ 4 * ε ^ 2 * |ρ₁ - ρ₂| +
          3 * D₁ * cOut α_min ^ 2 * ε ^ 2 * |ρ₁ - ρ₂| := add_le_add hA hB
    _ = (8 * D₁ ^ 2 * cOut α_min ^ 4 + 3 * D₁ * cOut α_min ^ 2) * ε ^ 2 * |ρ₁ - ρ₂| := by ring
    _ ≤ (22 * D₁ ^ 2 * cOut α_min ^ 4 + 3 * D₁ * cOut α_min ^ 2) * ε ^ 2 * |ρ₁ - ρ₂| := by
        gcongr; norm_num
    _ = constCR0Lip α_min D₁ * ε ^ 2 * |ρ₁ - ρ₂| := by rw [constCR0Lip_def]

private lemma nfP_lip {R₀ M α_min α_max D₁ : ℝ} {q lam : ℂ} {E : ℂ → ℂ} {ε σ : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hα : 0 < α_min) (hα_le : α_min ≤ α_max) (hD₁ : α_max ≤ D₁)
    (hε : 0 < ε) (hε_lt : ε < (sqrtEps0 R₀ M α_min α_max D₁) ^ 2) (hσ : σ = Real.sqrt ε)
    (hlam : ‖lam‖ = 1 + ε) (hq : ‖q‖ ≤ D₁)
    (hE : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖E w‖ ≤ M * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4))
    (hELip : ∀ r ∈ Set.Icc (0 : ℝ) R₀, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
      ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r,
        ‖E w₁ - E w₂‖ ≤ M * (ε * r + r ^ 3) * ‖w₁ - w₂‖)
    (θ : ℝ) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : ρ₁ ∈ Set.Icc (cIn α_max) (cOut α_min))
    (hρ₂ : ρ₂ ∈ Set.Icc (cIn α_max) (cOut α_min)) :
    let P : ℝ → ℝ := fun ρ ↦
      (1 + ε) * ρ * (‖nfZ₀ q ε ρ + nfH lam E σ ((ρ : ℂ) * rotUnit θ)‖ - ‖nfZ₀ q ε ρ‖)
    |P ρ₁ - P ρ₂| ≤ constCPLip M α_min α_max D₁ * (ε * σ) * |ρ₁ - ρ₂| := by
  intro P
  have hα_max : 0 < α_max := lt_of_lt_of_le hα hα_le
  have hcIn := cIn_pos hα_max
  have hcOut_nn : 0 ≤ cOut α_min := (cOut_pos hα).le
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le hcIn hρ₁.1
  have hρ₂_pos : 0 < ρ₂ := lt_of_lt_of_le hcIn hρ₂.1
  have hσ_pos : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.mpr hε
  have hspec := sqrtEps0_spec hR₀ hM hα hα_le hD₁ hε hε_lt
  rw [← hσ] at hspec
  rcases hspec with ⟨_, hε_q, _, hσR, _⟩
  set u₁ := (ρ₁ : ℂ) * rotUnit θ
  set u₂ := (ρ₂ : ℂ) * rotUnit θ
  set z₁ := nfZ₀ q ε ρ₁
  set z₂ := nfZ₀ q ε ρ₂
  set h₁ := nfH lam E σ u₁
  set h₂ := nfH lam E σ u₂
  have hu₁ : ‖u₁‖ = ρ₁ := by rw [norm_mul_rotUnit, abs_of_pos hρ₁_pos]
  have hu₂ : ‖u₂‖ = ρ₂ := by rw [norm_mul_rotUnit, abs_of_pos hρ₂_pos]
  have hm₁ := nfZ_mem_ball (θ := θ) hR₀ hM hα hα_le hD₁ hε hε_lt hσ hlam hq hρ₁.1 hρ₁.2 hE
  have hm₂ := nfZ_mem_ball (θ := θ) hR₀ hM hα hα_le hD₁ hε hε_lt hσ hlam hq hρ₂.1 hρ₂.2 hE
  have hpert := norm_pert_diff_bound hm₁.1 hm₂.1 hm₁.2.1 hm₂.2.1
  have hh₁_n : ‖h₁‖ ≤ constCH M α_min * (ε * σ) :=
    (nfH_norm hM hε hσ hσR hlam hcIn (hu₁ ▸ hρ₁.1) (hu₁ ▸ hρ₁.2) hE).trans_eq
      (by rw [constCH_def])
  have hh₂_n : ‖h₂‖ ≤ constCH M α_min * (ε * σ) :=
    (nfH_norm hM hε hσ hσR hlam hcIn (hu₂ ▸ hρ₂.1) (hu₂ ▸ hρ₂.2) hE).trans_eq
      (by rw [constCH_def])
  have hh_diff : ‖h₁ - h₂‖ ≤ constCHLip M α_min α_max * (ε * σ) * |ρ₁ - ρ₂| := by
    have h1 := nfH_diff_norm hM hε hσ hσR hlam hcIn
      (hu₁ ▸ hρ₁.1) (hu₁ ▸ hρ₁.2) (hu₂ ▸ hρ₂.1) (hu₂ ▸ hρ₂.2) hE hELip
    have hu_diff : ‖u₁ - u₂‖ = |ρ₁ - ρ₂| := by
      have heq : u₁ - u₂ = ((ρ₁ - ρ₂ : ℝ) : ℂ) * rotUnit θ := by dsimp [u₁, u₂]; push_cast; ring
      rw [heq, norm_mul_rotUnit]
    rw [hu_diff, ← constCHLip_def] at h1
    exact h1
  have hz_diff : ‖z₁ - z₂‖ ≤ 2 * D₁ * cOut α_min * |ρ₁ - ρ₂| := by
    have h1 := nfZ₀_diff_norm hε.le hρ₁_pos.le hρ₁.2 hρ₂_pos.le hρ₂.2 hq
    have hD₁_nn : 0 ≤ D₁ := (norm_nonneg q).trans hq
    calc ‖z₁ - z₂‖ ≤ 2 * D₁ * cOut α_min * ε * |ρ₁ - ρ₂| := h1
      _ ≤ 2 * D₁ * cOut α_min * 1 * |ρ₁ - ρ₂| := by gcongr; linarith
      _ = 2 * D₁ * cOut α_min * |ρ₁ - ρ₂| := by ring
  have hsplit : P ρ₁ - P ρ₂ =
      (1 + ε) * (ρ₁ - ρ₂) * (‖z₁ + h₁‖ - ‖z₁‖) +
        (1 + ε) * ρ₂ * ((‖z₁ + h₁‖ - ‖z₁‖) - (‖z₂ + h₂‖ - ‖z₂‖)) := by
    dsimp [P, z₁, z₂, h₁, h₂, u₁, u₂]; ring
  have hT1 : |(1 + ε) * (ρ₁ - ρ₂) * (‖z₁ + h₁‖ - ‖z₁‖)| ≤
      2 * constCH M α_min * (ε * σ) * |ρ₁ - ρ₂| := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + ε)]
    have hnorm : |‖z₁ + h₁‖ - ‖z₁‖| ≤ ‖h₁‖ := by simpa using abs_norm_sub_norm_le (z₁ + h₁) z₁
    have h1ε : 1 + ε ≤ 2 := by linarith
    calc (1 + ε) * |ρ₁ - ρ₂| * |‖z₁ + h₁‖ - ‖z₁‖|
        ≤ 2 * |ρ₁ - ρ₂| * (constCH M α_min * (ε * σ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1ε (abs_nonneg _)) (hnorm.trans hh₁_n)
            (abs_nonneg _) (by positivity)
      _ = 2 * constCH M α_min * (ε * σ) * |ρ₁ - ρ₂| := by ring
  have hT2 : |(1 + ε) * ρ₂ * ((‖z₁ + h₁‖ - ‖z₁‖) - (‖z₂ + h₂‖ - ‖z₂‖))| ≤
      6 * cOut α_min * (constCHLip M α_min α_max + 4 * constCH M α_min * D₁ * cOut α_min) *
        (ε * σ) * |ρ₁ - ρ₂| := by
    rw [abs_mul, abs_of_pos (mul_pos (by linarith) hρ₂_pos)]
    have h1ρ : (1 + ε) * ρ₂ ≤ 2 * cOut α_min := by nlinarith [hρ₂.2]
    have hinner : 3 * (‖h₁ - h₂‖ + (‖h₁‖ + ‖h₂‖) * ‖z₁ - z₂‖) ≤
        3 * (constCHLip M α_min α_max + 4 * constCH M α_min * D₁ * cOut α_min) *
          (ε * σ) * |ρ₁ - ρ₂| := by
      have hD₁_nn : 0 ≤ D₁ := (norm_nonneg q).trans hq
      have hCH := constCH_nonneg hM hα
      have hprod : (‖h₁‖ + ‖h₂‖) * ‖z₁ - z₂‖ ≤
          (2 * constCH M α_min * (ε * σ)) * (2 * D₁ * cOut α_min * |ρ₁ - ρ₂|) :=
        mul_le_mul (by linarith) hz_diff (norm_nonneg _) (by positivity)
      linarith
    calc (1 + ε) * ρ₂ * |(‖z₁ + h₁‖ - ‖z₁‖) - (‖z₂ + h₂‖ - ‖z₂‖)|
        ≤ (2 * cOut α_min) * (3 * (constCHLip M α_min α_max +
            4 * constCH M α_min * D₁ * cOut α_min) * (ε * σ) * |ρ₁ - ρ₂|) :=
          mul_le_mul h1ρ (hpert.trans hinner) (abs_nonneg _) (by positivity)
      _ = 6 * cOut α_min * (constCHLip M α_min α_max + 4 * constCH M α_min * D₁ * cOut α_min) *
            (ε * σ) * |ρ₁ - ρ₂| := by ring
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add hT1 hT2)).trans_eq (by rw [constCPLip_def]; ring)

private lemma cubic_lip_on_annulus {α r_star ε ρ₁ ρ₂ : ℝ}
    (hα : 0 < α) (hr : 0 < r_star) (hsq : α * r_star ^ 2 = 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hρ₁ : ρ₁ ∈ Set.Icc (r_star - r_star / 8) (r_star + r_star / 8))
    (hρ₂ : ρ₂ ∈ Set.Icc (r_star - r_star / 8) (r_star + r_star / 8)) :
    |(ρ₁ + ε * ρ₁ * (1 - α * ρ₁ ^ 2)) - (ρ₂ + ε * ρ₂ * (1 - α * ρ₂ ^ 2))| ≤
      (1 - (5 / 4 : ℝ) * ε) * |ρ₁ - ρ₂| := by
  have hlo1 : (7 / 8 : ℝ) * r_star ≤ ρ₁ := by linarith [hρ₁.1]
  have hhi1 : ρ₁ ≤ (9 / 8 : ℝ) * r_star := by linarith [hρ₁.2]
  have hlo2 : (7 / 8 : ℝ) * r_star ≤ ρ₂ := by linarith [hρ₂.1]
  have hhi2 : ρ₂ ≤ (9 / 8 : ℝ) * r_star := by linarith [hρ₂.2]
  have hρ₁_nn : 0 ≤ ρ₁ := by linarith
  have hρ₂_nn : 0 ≤ ρ₂ := by linarith
  have hq_lo : (147 / 64 : ℝ) * r_star ^ 2 ≤ ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2 := by
    nlinarith [mul_le_mul hlo1 hlo2 (by positivity) (by positivity)]
  have hq_hi : ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2 ≤ (243 / 64 : ℝ) * r_star ^ 2 := by
    nlinarith [mul_le_mul hhi1 hhi2 (by positivity) (by positivity)]
  have hα_lo : 147 / 64 ≤ α * (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) := by
    calc (147 / 64 : ℝ) = (147 / 64 : ℝ) * (α * r_star ^ 2) := by rw [hsq, mul_one]
      _ = α * ((147 / 64 : ℝ) * r_star ^ 2) := by ring
      _ ≤ α * (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) := by gcongr
  have hα_hi : α * (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) ≤ 243 / 64 := by
    calc α * (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) ≤ α * ((243 / 64 : ℝ) * r_star ^ 2) := by gcongr
      _ = (243 / 64 : ℝ) * (α * r_star ^ 2) := by ring
      _ = 243 / 64 := by rw [hsq, mul_one]
  have hK_nn : 0 ≤ 1 + ε - ε * α * (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) := by nlinarith
  have hK_ub : 1 + ε - ε * α * (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) ≤ 1 - (5 / 4 : ℝ) * ε := by nlinarith
  have heq : (ρ₁ + ε * ρ₁ * (1 - α * ρ₁ ^ 2)) - (ρ₂ + ε * ρ₂ * (1 - α * ρ₂ ^ 2)) =
      (ρ₁ - ρ₂) * (1 + ε - ε * α * (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2)) := by ring
  rw [heq, abs_mul, abs_of_nonneg hK_nn, mul_comm]
  exact mul_le_mul_of_nonneg_right hK_ub (abs_nonneg _)

/-- Uniform radial Lipschitz contractivity `1 - ε` for `nfRad` on
`[r_star - r_star / 8, r_star + r_star / 8]`, where `r_star = √((-q.re)⁻¹)`. -/
theorem nfRad_lip_rho {R₀ M α_min α_max D₁ : ℝ} {q lam : ℂ} {E : ℂ → ℂ} {ε σ : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hα : 0 < α_min) (hα_le : α_min ≤ α_max) (hD₁ : α_max ≤ D₁)
    (hε : 0 < ε) (hε_lt : ε < (sqrtEps0 R₀ M α_min α_max D₁) ^ 2) (hσ : σ = Real.sqrt ε)
    (hlam : ‖lam‖ = 1 + ε) (hq_lo : -α_max ≤ q.re) (hq_hi : q.re ≤ -α_min) (hq : ‖q‖ ≤ D₁)
    (hE : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖E w‖ ≤ M * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4))
    (hELip : ∀ r ∈ Set.Icc (0 : ℝ) R₀, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
      ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r,
        ‖E w₁ - E w₂‖ ≤ M * (ε * r + r ^ 3) * ‖w₁ - w₂‖)
    {θ ρ₁ ρ₂ : ℝ}
    (hρ₁ : ρ₁ ∈ Set.Icc (Real.sqrt (-q.re)⁻¹ - Real.sqrt (-q.re)⁻¹ / 8)
      (Real.sqrt (-q.re)⁻¹ + Real.sqrt (-q.re)⁻¹ / 8))
    (hρ₂ : ρ₂ ∈ Set.Icc (Real.sqrt (-q.re)⁻¹ - Real.sqrt (-q.re)⁻¹ / 8)
      (Real.sqrt (-q.re)⁻¹ + Real.sqrt (-q.re)⁻¹ / 8)) :
    |nfRad q lam E ε σ θ ρ₁ - nfRad q lam E ε σ θ ρ₂| ≤ (1 - ε) * |ρ₁ - ρ₂| := by
  have hα_max : 0 < α_max := lt_of_lt_of_le hα hα_le
  rcases rStar_bounds hα hq_lo hq_hi with
    ⟨_, _, hα_pos, _, _, hr_pos, _, hsq, _, _, hsub⟩
  set α := -q.re
  set r_star := Real.sqrt α⁻¹
  have hρ₁' := hsub hρ₁
  have hρ₂' := hsub hρ₂
  have hcIn := cIn_pos hα_max
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le hcIn hρ₁'.1
  have hρ₂_pos : 0 < ρ₂ := lt_of_lt_of_le hcIn hρ₂'.1
  have hspec := sqrtEps0_spec hR₀ hM hα hα_le hD₁ hε hε_lt
  rw [← hσ] at hspec
  rcases hspec with ⟨_, hε_q, _, _, _, _, _, _, _, hCR0L, hCPL⟩
  let g : ℝ → ℝ := fun ρ ↦ ρ + ε * ρ * (1 - α * ρ ^ 2)
  let R₀_fn : ℝ → ℝ := fun ρ ↦ (1 + ε) * ρ * ‖nfZ₀ q ε ρ‖
  let P : ℝ → ℝ := fun ρ ↦
    (1 + ε) * ρ * (‖nfZ₀ q ε ρ + nfH lam E σ ((ρ : ℂ) * rotUnit θ)‖ - ‖nfZ₀ q ε ρ‖)
  have hdecomp : ∀ ρ : ℝ, 0 < ρ → nfRad q lam E ε σ θ ρ = R₀_fn ρ + P ρ := by
    intro ρ hρ
    have hu : ‖(ρ : ℂ) * rotUnit θ‖ = ρ := by rw [norm_mul_rotUnit, abs_of_pos hρ]
    simp only [nfRad_def, nfZ_def, hu, R₀_fn, P]; ring
  have hg_lip := cubic_lip_on_annulus hα_pos hr_pos hsq hε hε_q hρ₁ hρ₂
  have hR0_lip := nfR0_sub_cubic_lip hR₀ hM hα hα_le hD₁ hε hε_lt hq_hi hq hρ₁' hρ₂'
  have hP_lip := nfP_lip hR₀ hM hα hα_le hD₁ hε hε_lt hσ hlam hq hE hELip θ hρ₁' hρ₂'
  have hR0_eps : constCR0Lip α_min D₁ * ε ^ 2 * |ρ₁ - ρ₂| ≤ (1 / 8 : ℝ) * ε * |ρ₁ - ρ₂| := by
    calc constCR0Lip α_min D₁ * ε ^ 2 * |ρ₁ - ρ₂|
        = (constCR0Lip α_min D₁ * ε) * ε * |ρ₁ - ρ₂| := by ring
      _ ≤ (1 / 8 : ℝ) * ε * |ρ₁ - ρ₂| := by gcongr
  have hP_eps : constCPLip M α_min α_max D₁ * (ε * σ) * |ρ₁ - ρ₂| ≤
      (1 / 8 : ℝ) * ε * |ρ₁ - ρ₂| := by
    calc constCPLip M α_min α_max D₁ * (ε * σ) * |ρ₁ - ρ₂|
        = (constCPLip M α_min α_max D₁ * σ) * ε * |ρ₁ - ρ₂| := by ring
      _ ≤ (1 / 8 : ℝ) * ε * |ρ₁ - ρ₂| := by gcongr
  rw [hdecomp ρ₁ hρ₁_pos, hdecomp ρ₂ hρ₂_pos]
  have hsplit : (R₀_fn ρ₁ + P ρ₁) - (R₀_fn ρ₂ + P ρ₂) =
      (g ρ₁ - g ρ₂) + ((R₀_fn ρ₁ - g ρ₁) - (R₀_fn ρ₂ - g ρ₂)) + (P ρ₁ - P ρ₂) := by ring
  rw [hsplit]
  have htri : |(g ρ₁ - g ρ₂) + ((R₀_fn ρ₁ - g ρ₁) - (R₀_fn ρ₂ - g ρ₂)) + (P ρ₁ - P ρ₂)| ≤
      |g ρ₁ - g ρ₂| + |(R₀_fn ρ₁ - g ρ₁) - (R₀_fn ρ₂ - g ρ₂)| + |P ρ₁ - P ρ₂| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  exact (htri.trans (add_le_add (add_le_add hg_lip (hR0_lip.trans hR0_eps))
    (hP_lip.trans hP_eps))).trans_eq (by ring)

/-- Self-mapping invariance of `[r_star - s, r_star + s]` under `nfRad q lam E ε σ θ` when
`r_star / 16 ≤ s ≤ r_star / 8`. -/
theorem nfRad_maps_Icc {R₀ M α_min α_max D₁ : ℝ} {q lam : ℂ} {E : ℂ → ℂ} {ε σ : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hα : 0 < α_min) (hα_le : α_min ≤ α_max) (hD₁ : α_max ≤ D₁)
    (hε : 0 < ε) (hε_lt : ε < (sqrtEps0 R₀ M α_min α_max D₁) ^ 2) (hσ : σ = Real.sqrt ε)
    (hlam : ‖lam‖ = 1 + ε) (hq_lo : -α_max ≤ q.re) (hq_hi : q.re ≤ -α_min) (hq : ‖q‖ ≤ D₁)
    (hE : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖E w‖ ≤ M * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4))
    (hELip : ∀ r ∈ Set.Icc (0 : ℝ) R₀, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
      ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r,
        ‖E w₁ - E w₂‖ ≤ M * (ε * r + r ^ 3) * ‖w₁ - w₂‖)
    {s θ ρ : ℝ}
    (hs_lo : Real.sqrt (-q.re)⁻¹ / 8 / 2 ≤ s) (hs_hi : s ≤ Real.sqrt (-q.re)⁻¹ / 8)
    (hρ : ρ ∈ Set.Icc (Real.sqrt (-q.re)⁻¹ - s) (Real.sqrt (-q.re)⁻¹ + s)) :
    nfRad q lam E ε σ θ ρ ∈ Set.Icc (Real.sqrt (-q.re)⁻¹ - s) (Real.sqrt (-q.re)⁻¹ + s) := by
  rcases rStar_bounds hα hq_lo hq_hi with
    ⟨_, _, _, hlo, _, _, hδ_pos, hsq, _, _, hsub⟩
  set α := -q.re
  set r_star := Real.sqrt α⁻¹
  set δ₀ := r_star / 8
  have hspec := sqrtEps0_spec hR₀ hM hα hα_le hD₁ hε hε_lt
  rw [← hσ] at hspec
  rcases hspec with ⟨_, hε_q, _, _, _, _, _, _, hCRad, _⟩
  have hr_mem : r_star ∈ Set.Icc (r_star - δ₀) (r_star + δ₀) := ⟨by linarith, by linarith⟩
  have hρ_mem : ρ ∈ Set.Icc (r_star - δ₀) (r_star + δ₀) :=
    ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hcenter : |nfRad q lam E ε σ θ r_star - r_star| ≤ ε * s := by
    have h1 := nfRad_approx (θ := θ) hR₀ hM hα hα_le hD₁ hε hε_lt hσ hlam hq hE (hsub hr_mem)
    have hroot : r_star + ε * r_star * (1 - α * r_star ^ 2) = r_star := by
      rw [hsq, sub_self, mul_zero, add_zero]
    rw [hroot] at h1
    have hs_r : r_star / 16 ≤ s := by dsimp only [δ₀] at hs_lo; dsimp [r_star, α] at *; linarith
    calc |nfRad q lam E ε σ θ r_star - r_star|
        ≤ constCRadErr M α_min D₁ * (ε * σ) := h1
      _ = ε * (constCRadErr M α_min D₁ * σ) := by ring
      _ ≤ ε * (rLo α_max / 16) := by gcongr
      _ ≤ ε * (r_star / 16) := by gcongr
      _ ≤ ε * s := by gcongr
  have hdiff : |nfRad q lam E ε σ θ ρ - nfRad q lam E ε σ θ r_star| ≤ (1 - ε) * s := by
    have h1 := nfRad_lip_rho hR₀ hM hα hα_le hD₁ hε hε_lt hσ hlam hq_lo hq_hi hq hE hELip
      (θ := θ) hρ_mem hr_mem
    have hρ_dist : |ρ - r_star| ≤ s := abs_le.mpr ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    calc |nfRad q lam E ε σ θ ρ - nfRad q lam E ε σ θ r_star|
        ≤ (1 - ε) * |ρ - r_star| := h1
      _ ≤ (1 - ε) * s := by gcongr; linarith
  have hdist : |nfRad q lam E ε σ θ ρ - r_star| ≤ s := by
    have htri := abs_sub_le (nfRad q lam E ε σ θ ρ) (nfRad q lam E ε σ θ r_star) r_star
    linarith
  exact abs_le.mp hdist |> fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩

end PolarRadialContractivity

end Dynamics
