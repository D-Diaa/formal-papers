module

public import PaperLib.Analysis.CompressibleNavierStokes.SlabTools

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Slab Admissibility Propagation for 1D Compressible Navier–Stokes

This module proves that any smooth bounded slab solution (`IsSmoothSlabSolution`) of the 1D
compressible Navier–Stokes system on $[t_0, t_1] \times \mathbb{R}$ preserves half-line $L^2$
end-state matching (`MatchesHalfLineLp 2`) and all-order spatial $L^2(\mathbb{R})$ regularity
throughout $[t_0, t_1]$.

The proof uses a unified $\chi_R^2$-weighted cutoff energy estimate (`cutoff_energy_l2_propagation`)
applied first to the perturbation $(v - V_{\mathrm{ref}}, u - U_{\mathrm{ref}})$ and then by
strong induction to all spatial derivatives $(\partial_x^k v, \partial_x^k u)$ ($k \ge 1$).
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti
open scoped ContDiff ENNReal

section CutoffEnergyPropagation

private lemma cutoff_energy_pointwise {lam M_a M_wz M_f2 C_w χ dχ a w z zx f₁ f₂ f₃ g₂ : ℝ}
    (hlam : 0 < lam) (_hMa : 0 ≤ M_a) (hMwz : 0 ≤ M_wz) (_hMf2 : 0 ≤ M_f2) (_hCw : 0 ≤ C_w)
    (ha_lo : lam ≤ a) (ha_hi : |a| ≤ M_a) (_hw_hi : |w| ≤ M_wz) (hz_hi : |z| ≤ M_wz)
    (hf2_hi : |f₂| ≤ M_f2) (hf2_l : |f₂| ≤ C_w * |w| + g₂)
    (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    χ ^ 2 * (2 * w * (zx + f₁) + 2 * z * f₃) -
      (4 * χ * dχ * z + 2 * χ ^ 2 * zx) * (a * zx + f₂) ≤
    (2 / lam + 4 * C_w ^ 2 / lam + 1) * (χ ^ 2 * (w ^ 2 + z ^ 2)) +
      (f₁ ^ 2 + f₃ ^ 2 + (4 / lam) * g₂ ^ 2) +
      ((4 * M_a ^ 2 * M_wz ^ 2 / lam) * dχ ^ 2 + 4 * M_wz * M_f2 * |dχ|) := by
  have hχ2_le1 : χ ^ 2 ≤ 1 := by
    calc χ ^ 2 = χ * χ := sq χ
      _ ≤ 1 * 1 := mul_le_mul hχ1 hχ1 hχ0 zero_le_one
      _ = 1 := one_mul 1
  have h1 : 2 * χ ^ 2 * w * zx ≤ (lam / 2) * χ ^ 2 * zx ^ 2 + (2 / lam) * χ ^ 2 * w ^ 2 := by
    have h := two_mul_le_weighted_sq (half_pos hlam) (χ * zx) (χ * w)
    have hinv : 1 / (lam / 2) = 2 / lam := by field_simp [hlam.ne']
    rw [hinv] at h
    have hr1 : 2 * (χ * zx) * (χ * w) = 2 * χ ^ 2 * w * zx := by ring
    have hr2 : lam / 2 * (χ * zx) ^ 2 + 2 / lam * (χ * w) ^ 2 =
        lam / 2 * χ ^ 2 * zx ^ 2 + 2 / lam * χ ^ 2 * w ^ 2 := by ring
    linarith
  have h2 : -2 * χ ^ 2 * zx * f₂ ≤
      (lam / 2) * χ ^ 2 * zx ^ 2 + (2 / lam) * χ ^ 2 * f₂ ^ 2 := by
    have h := two_mul_le_weighted_sq (half_pos hlam) (χ * zx) (-(χ * f₂))
    have hinv : 1 / (lam / 2) = 2 / lam := by field_simp [hlam.ne']
    rw [hinv] at h
    have hr1 : 2 * (χ * zx) * -(χ * f₂) = -2 * χ ^ 2 * zx * f₂ := by ring
    have hr2 : lam / 2 * (χ * zx) ^ 2 + 2 / lam * (-(χ * f₂)) ^ 2 =
        lam / 2 * χ ^ 2 * zx ^ 2 + 2 / lam * χ ^ 2 * f₂ ^ 2 := by ring
    linarith
  have hf2_sq : f₂ ^ 2 ≤ 2 * C_w ^ 2 * w ^ 2 + 2 * g₂ ^ 2 := by
    have hsq1 : f₂ ^ 2 ≤ (C_w * |w| + g₂) ^ 2 := by
      rw [← sq_abs f₂]
      exact pow_le_pow_left₀ (abs_nonneg _) hf2_l 2
    have hr : (C_w * |w| + g₂) ^ 2 + (C_w * |w| - g₂) ^ 2 =
        2 * C_w ^ 2 * |w| ^ 2 + 2 * g₂ ^ 2 := by ring
    rw [sq_abs w] at hr
    linarith [sq_nonneg (C_w * |w| - g₂)]
  have h2' : -2 * χ ^ 2 * zx * f₂ ≤
      (lam / 2) * χ ^ 2 * zx ^ 2 + (4 * C_w ^ 2 / lam) * χ ^ 2 * w ^ 2 + (4 / lam) * g₂ ^ 2 := by
    have hmul : (2 / lam) * χ ^ 2 * f₂ ^ 2 ≤
        (2 / lam) * χ ^ 2 * (2 * C_w ^ 2 * w ^ 2 + 2 * g₂ ^ 2) :=
      mul_le_mul_of_nonneg_left hf2_sq (by positivity)
    have hr1 : (2 / lam) * χ ^ 2 * (2 * C_w ^ 2 * w ^ 2 + 2 * g₂ ^ 2) =
        (4 * C_w ^ 2 / lam) * χ ^ 2 * w ^ 2 + (4 / lam) * χ ^ 2 * g₂ ^ 2 := by ring
    have hg2_le : (4 / lam) * χ ^ 2 * g₂ ^ 2 ≤ (4 / lam) * g₂ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hχ2_le1 (sq_nonneg g₂)) (show 0 ≤ 4 / lam by positivity)
      have hr2 : (4 / lam) * (χ ^ 2 * g₂ ^ 2) = (4 / lam) * χ ^ 2 * g₂ ^ 2 := by ring
      have hr3 : (4 / lam) * (1 * g₂ ^ 2) = (4 / lam) * g₂ ^ 2 := by ring
      linarith
    linarith
  have h3 : -4 * χ * dχ * z * (a * zx) ≤
      lam * χ ^ 2 * zx ^ 2 + (4 * M_a ^ 2 * M_wz ^ 2 / lam) * dχ ^ 2 := by
    have h := two_mul_le_weighted_sq hlam (χ * zx) (-(2 * dχ * z * a))
    have hza : (dχ * z * a) ^ 2 ≤ M_a ^ 2 * M_wz ^ 2 * dχ ^ 2 := by
      have hzs : z ^ 2 ≤ M_wz ^ 2 := by
        rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg _) hz_hi 2
      have has : a ^ 2 ≤ M_a ^ 2 := by
        rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha_hi 2
      have hmul : z ^ 2 * a ^ 2 ≤ M_wz ^ 2 * M_a ^ 2 :=
        mul_le_mul hzs has (sq_nonneg _) (sq_nonneg _)
      calc (dχ * z * a) ^ 2 = dχ ^ 2 * (z ^ 2 * a ^ 2) := by ring
        _ ≤ dχ ^ 2 * (M_wz ^ 2 * M_a ^ 2) := mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
        _ = M_a ^ 2 * M_wz ^ 2 * dχ ^ 2 := by ring
    have hdiv : (1 / lam) * (-(2 * dχ * z * a)) ^ 2 ≤ (4 * M_a ^ 2 * M_wz ^ 2 / lam) * dχ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hza (show 0 ≤ 4 / lam by positivity)
      have hr1 : (1 / lam) * (-(2 * dχ * z * a)) ^ 2 = (4 / lam) * (dχ * z * a) ^ 2 := by ring
      have hr2 : (4 / lam) * (M_a ^ 2 * M_wz ^ 2 * dχ ^ 2) =
          (4 * M_a ^ 2 * M_wz ^ 2 / lam) * dχ ^ 2 := by ring
      linarith
    have hr3 : 2 * (χ * zx) * -(2 * dχ * z * a) = -4 * χ * dχ * z * (a * zx) := by ring
    have hr4 : lam * (χ * zx) ^ 2 = lam * χ ^ 2 * zx ^ 2 := by ring
    linarith
  have h4 : -4 * χ * dχ * z * f₂ ≤ 4 * M_wz * M_f2 * |dχ| := by
    have hle1 : -4 * χ * dχ * z * f₂ ≤ |-4 * χ * dχ * z * f₂| := le_abs_self _
    have habs : |-4 * χ * dχ * z * f₂| = 4 * χ * |dχ| * |z| * |f₂| := by
      simp only [abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 4 by norm_num), abs_of_nonneg hχ0]
    have h1' : 4 * χ * |dχ| ≤ 4 * 1 * |dχ| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ1 (by norm_num)) (abs_nonneg _)
    have h2'' : 4 * χ * |dχ| * |z| ≤ 4 * 1 * |dχ| * M_wz :=
      mul_le_mul h1' hz_hi (abs_nonneg _) (by positivity)
    have h3' : 4 * χ * |dχ| * |z| * |f₂| ≤ 4 * 1 * |dχ| * M_wz * M_f2 :=
      mul_le_mul h2'' hf2_hi (abs_nonneg _) (by positivity)
    linarith
  have h5 : 2 * χ ^ 2 * w * f₁ ≤ χ ^ 2 * w ^ 2 + f₁ ^ 2 := by
    have h1' : 2 * w * f₁ ≤ w ^ 2 + f₁ ^ 2 := by
      have hr : 2 * w * f₁ + (w - f₁) ^ 2 = w ^ 2 + f₁ ^ 2 := by ring
      linarith [sq_nonneg (w - f₁)]
    have h2'' : χ ^ 2 * (2 * w * f₁) ≤ χ ^ 2 * (w ^ 2 + f₁ ^ 2) :=
      mul_le_mul_of_nonneg_left h1' (sq_nonneg _)
    have h3' : χ ^ 2 * f₁ ^ 2 ≤ f₁ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hχ2_le1 (sq_nonneg f₁)
    linarith
  have h6 : 2 * χ ^ 2 * z * f₃ ≤ χ ^ 2 * z ^ 2 + f₃ ^ 2 := by
    have h1' : 2 * z * f₃ ≤ z ^ 2 + f₃ ^ 2 := by
      have hr : 2 * z * f₃ + (z - f₃) ^ 2 = z ^ 2 + f₃ ^ 2 := by ring
      linarith [sq_nonneg (z - f₃)]
    have h2'' : χ ^ 2 * (2 * z * f₃) ≤ χ ^ 2 * (z ^ 2 + f₃ ^ 2) :=
      mul_le_mul_of_nonneg_left h1' (sq_nonneg _)
    have h3' : χ ^ 2 * f₃ ^ 2 ≤ f₃ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hχ2_le1 (sq_nonneg f₃)
    linarith
  have hdiss : -2 * χ ^ 2 * a * zx ^ 2 ≤ -2 * lam * χ ^ 2 * zx ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right ha_lo (show 0 ≤ 2 * χ ^ 2 * zx ^ 2 by positivity)
    have hr1 : lam * (2 * χ ^ 2 * zx ^ 2) = 2 * lam * χ ^ 2 * zx ^ 2 := by ring
    have hr2 : a * (2 * χ ^ 2 * zx ^ 2) = 2 * χ ^ 2 * a * zx ^ 2 := by ring
    linarith
  have hnonneg_extra : 0 ≤ (2 / lam + 4 * C_w ^ 2 / lam) * χ ^ 2 * z ^ 2 := by positivity
  have hlhs : χ ^ 2 * (2 * w * (zx + f₁) + 2 * z * f₃) -
      (4 * χ * dχ * z + 2 * χ ^ 2 * zx) * (a * zx + f₂) =
      2 * χ ^ 2 * w * zx + (-2 * χ ^ 2 * zx * f₂) + (-4 * χ * dχ * z * (a * zx)) +
        (-4 * χ * dχ * z * f₂) + 2 * χ ^ 2 * w * f₁ + 2 * χ ^ 2 * z * f₃ +
        (-2 * χ ^ 2 * a * zx ^ 2) := by ring
  have hrhs : (2 / lam + 4 * C_w ^ 2 / lam + 1) * (χ ^ 2 * (w ^ 2 + z ^ 2)) +
      (f₁ ^ 2 + f₃ ^ 2 + (4 / lam) * g₂ ^ 2) +
      ((4 * M_a ^ 2 * M_wz ^ 2 / lam) * dχ ^ 2 + 4 * M_wz * M_f2 * |dχ|) =
      ((lam / 2) * χ ^ 2 * zx ^ 2 + (2 / lam) * χ ^ 2 * w ^ 2) +
      ((lam / 2) * χ ^ 2 * zx ^ 2 + (4 * C_w ^ 2 / lam) * χ ^ 2 * w ^ 2 + (4 / lam) * g₂ ^ 2) +
      (lam * χ ^ 2 * zx ^ 2 + (4 * M_a ^ 2 * M_wz ^ 2 / lam) * dχ ^ 2) +
      (4 * M_wz * M_f2 * |dχ|) + (χ ^ 2 * w ^ 2 + f₁ ^ 2) + (χ ^ 2 * z ^ 2 + f₃ ^ 2) +
      (-2 * lam * χ ^ 2 * zx ^ 2) + (2 / lam + 4 * C_w ^ 2 / lam) * χ ^ 2 * z ^ 2 := by ring
  linarith

/-- Unified `χ_R²`-weighted cutoff energy estimate propagating $L^2(\mathbb{R})$ membership on a
closed slab `[t₀, t₁] × ℝ` for any smooth bounded system of the form
`∂_t w = ∂_x z + f₁`, `∂_t z = ∂_x (a ∂_x z + f₂) + f₃` with `a ≥ λ > 0` and
`|f₂| ≤ C_w |w| + g₂`. -/
theorem cutoff_energy_l2_propagation
    {t₀ t₁ lam M_a M_wz M_f2 C_w B_f1 B_f3 B_g2 : ℝ}
    (ht : t₀ < t₁) (hlam : 0 < lam) (hMa : 0 ≤ M_a) (hMwz : 0 ≤ M_wz)
    (hMf2 : 0 ≤ M_f2) (hCw : 0 ≤ C_w) (hBf1 : 0 ≤ B_f1) (hBf3 : 0 ≤ B_f3) (hBg2 : 0 ≤ B_g2)
    {w z a f₁ f₂ f₃ g₂ : ℝ × ℝ → ℝ}
    (hw_cd : ContDiffOn ℝ ∞ w (Icc t₀ t₁ ×ˢ univ))
    (hz_cd : ContDiffOn ℝ ∞ z (Icc t₀ t₁ ×ˢ univ))
    (ha_cd : ContDiffOn ℝ ∞ a (Icc t₀ t₁ ×ˢ univ))
    (hf₁_cd : ContDiffOn ℝ ∞ f₁ (Icc t₀ t₁ ×ˢ univ))
    (hf₂_cd : ContDiffOn ℝ ∞ f₂ (Icc t₀ t₁ ×ˢ univ))
    (hf₃_cd : ContDiffOn ℝ ∞ f₃ (Icc t₀ t₁ ×ˢ univ))
    (hdt_w : ∀ t ∈ Icc t₀ t₁, ∀ x,
      HasDerivWithinAt (fun s ↦ w (s, x))
        (deriv (fun y ↦ z (t, y)) x + f₁ (t, x)) (Icc t₀ t₁) t)
    (hdt_z : ∀ t ∈ Icc t₀ t₁, ∀ x,
      HasDerivWithinAt (fun s ↦ z (s, x))
        (deriv (fun y ↦ a (t, y) * deriv (fun q ↦ z (t, q)) y + f₂ (t, y)) x + f₃ (t, x))
        (Icc t₀ t₁) t)
    (ha_bd : ∀ t ∈ Icc t₀ t₁, ∀ x, lam ≤ a (t, x) ∧ |a (t, x)| ≤ M_a)
    (hwz_bd : ∀ t ∈ Icc t₀ t₁, ∀ x, |w (t, x)| ≤ M_wz ∧ |z (t, x)| ≤ M_wz)
    (hf₂_sup : ∀ t ∈ Icc t₀ t₁, ∀ x, |f₂ (t, x)| ≤ M_f2)
    (hf₂_lin : ∀ t ∈ Icc t₀ t₁, ∀ x, |f₂ (t, x)| ≤ C_w * |w (t, x)| + g₂ (t, x))
    (hf₁_l2 : ∀ t ∈ Icc t₀ t₁, MemLp (fun x ↦ f₁ (t, x)) 2 volume ∧
      (∫ x : ℝ, f₁ (t, x) ^ 2) ≤ B_f1)
    (hf₃_l2 : ∀ t ∈ Icc t₀ t₁, MemLp (fun x ↦ f₃ (t, x)) 2 volume ∧
      (∫ x : ℝ, f₃ (t, x) ^ 2) ≤ B_f3)
    (hg₂_l2 : ∀ t ∈ Icc t₀ t₁, MemLp (fun x ↦ g₂ (t, x)) 2 volume ∧
      (∫ x : ℝ, g₂ (t, x) ^ 2) ≤ B_g2)
    (hinit_w : MemLp (fun x ↦ w (t₀, x)) 2 volume)
    (hinit_z : MemLp (fun x ↦ z (t₀, x)) 2 volume) :
    ∃ K ≥ 0, ∀ t ∈ Icc t₀ t₁,
      MemLp (fun x ↦ w (t, x)) 2 volume ∧
      MemLp (fun x ↦ z (t, x)) 2 volume ∧
      (∫ x : ℝ, w (t, x) ^ 2 + z (t, x) ^ 2) ≤ K := by
  obtain ⟨C_cut, hCcut_nn, hCcut_bd⟩ := exists_abs_deriv_spatialCutoff_le
  let E₀ : ℝ := ∫ x : ℝ, (w (t₀, x) ^ 2 + z (t₀, x) ^ 2)
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun _ ↦ by positivity
  let A : ℝ := 2 / lam + 4 * C_w ^ 2 / lam + 1
  have hA_nn : 0 ≤ A := by positivity
  let B : ℝ := B_f1 + B_f3 + (4 / lam) * B_g2 +
    (16 * M_a ^ 2 * M_wz ^ 2 * C_cut ^ 2 / lam) + 16 * M_wz * M_f2 * C_cut
  have hB_nn : 0 ≤ B := by positivity
  let K : ℝ := (E₀ + B * (t₁ - t₀)) * Real.exp (A * (t₁ - t₀))
  have hK_nn : 0 ≤ K := by
    have ht0 : 0 ≤ t₁ - t₀ := sub_nonneg.2 ht.le
    positivity
  have hcut_bound : ∀ {R : ℝ}, 1 ≤ R → ∀ t ∈ Icc t₀ t₁,
      (∫ x : ℝ, spatialCutoff R x ^ 2 * (w (t, x) ^ 2 + z (t, x) ^ 2)) ≤ K := by
    intro R hR
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
    let χ : ℝ → ℝ := spatialCutoff R
    have hχ_cd : ContDiff ℝ ∞ χ := contDiff_spatialCutoff R
    have hχ_cs : HasCompactSupport χ := hasCompactSupport_spatialCutoff hR_pos
    have hχ2_cs : HasCompactSupport (fun x ↦ χ x ^ 2) := hasCompactSupport_sq hχ_cs
    let e : ℝ × ℝ → ℝ := fun p ↦ χ p.2 ^ 2 * (w p ^ 2 + z p ^ 2)
    let zx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ z (p.1, y)) p.2
    let F : ℝ × ℝ → ℝ := fun p ↦ a p * zx p + f₂ p
    let Fx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ F (p.1, y)) p.2
    let et : ℝ × ℝ → ℝ := fun p ↦
      χ p.2 ^ 2 * (2 * w p * (zx p + f₁ p) + 2 * z p * (Fx p + f₃ p))
    have hzx_cd : ContDiffOn ℝ ∞ zx (Icc t₀ t₁ ×ˢ univ) := by
      simpa only [zx, iteratedDeriv_one] using contDiffOn_iteratedDeriv_snd_of_contDiffOn ht hz_cd 1
    have hF_cd : ContDiffOn ℝ ∞ F (Icc t₀ t₁ ×ˢ univ) := (ha_cd.mul hzx_cd).add hf₂_cd
    have hFx_cd : ContDiffOn ℝ ∞ Fx (Icc t₀ t₁ ×ˢ univ) := by
      simpa only [Fx, iteratedDeriv_one] using contDiffOn_iteratedDeriv_snd_of_contDiffOn ht hF_cd 1
    have hχ_slab : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ χ p.2) (Icc t₀ t₁ ×ˢ univ) :=
      hχ_cd.contDiffOn.comp contDiff_snd.contDiffOn (fun _ _ ↦ mem_univ _)
    have he_cont : ContinuousOn e (Icc t₀ t₁ ×ˢ univ) :=
      ((hχ_slab.pow 2).mul ((hw_cd.pow 2).add (hz_cd.pow 2))).continuousOn
    have het_cont : ContinuousOn et (Icc t₀ t₁ ×ˢ univ) :=
      ((hχ_slab.pow 2).mul (((contDiffOn_const.mul hw_cd).mul (hzx_cd.add hf₁_cd)).add
        ((contDiffOn_const.mul hz_cd).mul (hFx_cd.add hf₃_cd)))).continuousOn
    have hdt_e : ∀ t ∈ Icc t₀ t₁, ∀ x,
        HasDerivWithinAt (fun s ↦ e (s, x)) (et (t, x)) (Icc t₀ t₁) t := by
      intro t ht_m x
      have hdw := (hdt_w t ht_m x).pow 2
      have hdz := (hdt_z t ht_m x).pow 2
      have hsum := (hdw.add hdz).const_mul (χ x ^ 2)
      refine hsum.congr_deriv ?_
      dsimp only [et, zx, F, Fx]
      ring
    have hcs_e : ∀ t ∈ Icc t₀ t₁, Integrable (fun x ↦ e (t, x)) volume := fun t ht_m ↦ by
      have hc : Continuous (fun x ↦ e (t, x)) :=
        he_cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht_m, mem_univ _⟩)
      exact hc.integrable_of_hasCompactSupport hχ2_cs.mul_right
    have hcs_et : ∀ t ∈ Icc t₀ t₁, Integrable (fun x ↦ et (t, x)) volume := fun t ht_m ↦ by
      have hc : Continuous (fun x ↦ et (t, x)) :=
        het_cont.comp_continuous (continuous_const.prodMk continuous_id)
          (fun _ ↦ ⟨ht_m, mem_univ _⟩)
      exact hc.integrable_of_hasCompactSupport hχ2_cs.mul_right
    have het_bd : ∃ M ≥ 0, ∀ t ∈ Icc t₀ t₁, (∫ x : ℝ, |et (t, x)|) ≤ M := by
      have hK_cpt : IsCompact (Icc t₀ t₁ ×ˢ Icc (-(2 * R)) (2 * R)) :=
        isCompact_Icc.prod isCompact_Icc
      have hsub : Icc t₀ t₁ ×ˢ Icc (-(2 * R)) (2 * R) ⊆ Icc t₀ t₁ ×ˢ univ :=
        prod_mono Subset.rfl (subset_univ _)
      obtain ⟨M₁, hM₁⟩ := hK_cpt.exists_bound_of_continuousOn (het_cont.mono hsub)
      let M' := max M₁ 0
      refine ⟨M' * (4 * R), by positivity, fun t ht_m ↦ ?_⟩
      have hzero : ∀ x, x ∉ Icc (-(2 * R)) (2 * R) → |et (t, x)| = 0 := fun x hx ↦ by
        have hge : 2 * R ≤ |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with h | h
          · exact le_abs.2 (Or.inr (by linarith))
          · exact le_abs.2 (Or.inl h.le)
        simp [et, χ, spatialCutoff_eq_zero_of_two_mul_le_abs hR_pos hge]
      calc (∫ x : ℝ, |et (t, x)|)
        _ = ∫ x in Icc (-(2 * R)) (2 * R), |et (t, x)| := by
            rw [← integral_indicator measurableSet_Icc]
            congr 1; ext x
            by_cases hx : x ∈ Icc (-(2 * R)) (2 * R)
            · rw [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx, hzero x hx]
        _ ≤ ∫ _ in Icc (-(2 * R)) (2 * R), M' := by
            refine setIntegral_mono_on (hcs_et t ht_m).norm.integrableOn
              (integrableOn_const (by simp)) measurableSet_Icc fun x hx ↦ ?_
            have h := hM₁ (t, x) ⟨ht_m, hx⟩
            rw [Real.norm_eq_abs] at h
            exact h.trans (le_max_left _ _)
        _ = M' * (4 * R) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
            ring
    obtain ⟨hE_cont, hEt_int, hE_eq⟩ := integral_sub_eq_integral_time_deriv ht he_cont het_cont
      hdt_e hcs_e hcs_et het_bd
    have hdt_bound : ∀ s ∈ Icc t₀ t₁, (∫ x : ℝ, et (s, x)) ≤ A * (∫ x : ℝ, e (s, x)) + B := by
      intro s hs
      have hterm1_int : Integrable (fun x ↦ χ x ^ 2 * (2 * w (s, x) * (zx (s, x) + f₁ (s, x)) +
          2 * z (s, x) * f₃ (s, x))) volume := by
        have hc : Continuous (fun x ↦ χ x ^ 2 * (2 * w (s, x) * (zx (s, x) + f₁ (s, x)) +
            2 * z (s, x) * f₃ (s, x))) := by
          have hw_c := (contDiff_snd_slice_slab hw_cd hs).continuous
          have hz_c := (contDiff_snd_slice_slab hz_cd hs).continuous
          have hzx_c := (contDiff_snd_slice_slab hzx_cd hs).continuous
          have hf1_c := (contDiff_snd_slice_slab hf₁_cd hs).continuous
          have hf3_c := (contDiff_snd_slice_slab hf₃_cd hs).continuous
          exact (hχ_cd.continuous.pow 2).mul
            (((continuous_const.mul hw_c).mul (hzx_c.add hf1_c)).add
              ((continuous_const.mul hz_c).mul hf3_c))
        exact hc.integrable_of_hasCompactSupport hχ2_cs.mul_right
      have hterm2_int : Integrable (fun x ↦ (2 * χ x ^ 2 * z (s, x)) * Fx (s, x)) volume := by
        have hc : Continuous (fun x ↦ (2 * χ x ^ 2 * z (s, x)) * Fx (s, x)) :=
          ((continuous_const.mul (hχ_cd.continuous.pow 2)).mul
            (contDiff_snd_slice_slab hz_cd hs).continuous).mul
            (contDiff_snd_slice_slab hFx_cd hs).continuous
        have hcs : HasCompactSupport (fun x ↦ (2 * χ x ^ 2 * z (s, x)) * Fx (s, x)) :=
          ((hχ2_cs.mul_left).mul_right).mul_right
        exact hc.integrable_of_hasCompactSupport hcs
      have hsplit : (fun x ↦ et (s, x)) =
          fun x ↦ χ x ^ 2 * (2 * w (s, x) * (zx (s, x) + f₁ (s, x)) +
            2 * z (s, x) * f₃ (s, x)) + (2 * χ x ^ 2 * z (s, x)) * Fx (s, x) := by
        ext x; dsimp only [et]; ring
      have hibp : (∫ x : ℝ, (2 * χ x ^ 2 * z (s, x)) * Fx (s, x)) =
          -∫ x : ℝ, deriv (fun y ↦ 2 * χ y ^ 2 * z (s, y)) x * F (s, x) := by
        have hw_diff : Differentiable ℝ (fun y ↦ 2 * χ y ^ 2 * z (s, y)) :=
          ((contDiff_const.mul (hχ_cd.pow 2)).mul (contDiff_snd_slice_slab hz_cd hs)).differentiable
            (by simp)
        have hF_diff : Differentiable ℝ (fun y ↦ F (s, y)) :=
          (contDiff_snd_slice_slab hF_cd hs).differentiable (by simp)
        have hwF_int : Integrable (fun x ↦ (2 * χ x ^ 2 * z (s, x)) * F (s, x)) volume :=
          (hw_diff.continuous.mul hF_diff.continuous).integrable_of_hasCompactSupport
            (((hχ2_cs.mul_left).mul_right).mul_right)
        have hdwF_int : Integrable
            (fun x ↦ deriv (fun y ↦ 2 * χ y ^ 2 * z (s, y)) x * F (s, x)) volume := by
          have hcd_w : ContDiff ℝ ∞ (fun y ↦ 2 * χ y ^ 2 * z (s, y)) :=
            (contDiff_const.mul (hχ_cd.pow 2)).mul (contDiff_snd_slice_slab hz_cd hs)
          have hc : Continuous (fun x ↦ deriv (fun y ↦ 2 * χ y ^ 2 * z (s, y)) x * F (s, x)) :=
            ((contDiff_infty_iff_deriv.1 hcd_w).2).continuous.mul hF_diff.continuous
          have hcs_w : HasCompactSupport (fun y ↦ 2 * χ y ^ 2 * z (s, y)) :=
            (hχ2_cs.mul_left).mul_right
          exact hc.integrable_of_hasCompactSupport (hcs_w.deriv.mul_right)
        exact integral_mul_deriv_eq_neg_integral_deriv_mul hw_diff hF_diff hwF_int hdwF_int
          hterm2_int
      have hdw_eq : ∀ x, deriv (fun y ↦ 2 * χ y ^ 2 * z (s, y)) x =
          4 * χ x * deriv χ x * z (s, x) + 2 * χ x ^ 2 * zx (s, x) := fun x ↦ by
        have hd1 : HasDerivAt (fun y ↦ 2 * χ y ^ 2) (4 * χ x * deriv χ x) x := by
          have h := ((hχ_cd.differentiable (by simp) x).hasDerivAt.pow 2).const_mul 2
          exact h.congr_deriv (by ring)
        have hd2 : HasDerivAt (fun y ↦ z (s, y)) (zx (s, x)) x :=
          ((contDiff_snd_slice_slab hz_cd hs).differentiable (by simp) x).hasDerivAt
        exact (hd1.fun_mul hd2).deriv
      have hneg_int : Integrable (fun x ↦
          -(deriv (fun y ↦ 2 * χ y ^ 2 * z (s, y)) x * F (s, x))) volume := by
        have hcd_w : ContDiff ℝ ∞ (fun y ↦ 2 * χ y ^ 2 * z (s, y)) :=
          (contDiff_const.mul (hχ_cd.pow 2)).mul (contDiff_snd_slice_slab hz_cd hs)
        have hc : Continuous (fun x ↦ -(deriv (fun y ↦ 2 * χ y ^ 2 * z (s, y)) x * F (s, x))) :=
          (((contDiff_infty_iff_deriv.1 hcd_w).2).continuous.mul
            (contDiff_snd_slice_slab hF_cd hs).continuous).neg
        have hcs_w : HasCompactSupport (fun y ↦ 2 * χ y ^ 2 * z (s, y)) :=
          (hχ2_cs.mul_left).mul_right
        exact hc.integrable_of_hasCompactSupport ((hcs_w.deriv.mul_right).neg)
      have hlhs_eq : (∫ x : ℝ, et (s, x)) =
          ∫ x : ℝ, (χ x ^ 2 * (2 * w (s, x) * (zx (s, x) + f₁ (s, x)) +
              2 * z (s, x) * f₃ (s, x)) -
            (4 * χ x * deriv χ x * z (s, x) + 2 * χ x ^ 2 * zx (s, x)) * F (s, x)) := by
        rw [hsplit, integral_add hterm1_int hterm2_int, hibp, ← integral_neg,
          ← integral_add hterm1_int hneg_int]
        congr 1; ext x; rw [hdw_eq x]; ring
      let rhs : ℝ → ℝ := fun x ↦
        A * e (s, x) + (f₁ (s, x) ^ 2 + f₃ (s, x) ^ 2 + (4 / lam) * g₂ (s, x) ^ 2) +
          ((4 * M_a ^ 2 * M_wz ^ 2 / lam) * deriv χ x ^ 2 + 4 * M_wz * M_f2 * |deriv χ x|)
      have hχ'_cs : HasCompactSupport (deriv χ) := hχ_cs.deriv
      have hχ'_cont : Continuous (deriv χ) := ((contDiff_infty_iff_deriv.1 hχ_cd).2).continuous
      have hχ'_sq_int : Integrable (fun x ↦ deriv χ x ^ 2) volume :=
        (hχ'_cont.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hχ'_cs)
      have hχ'_abs_int : Integrable (fun x ↦ |deriv χ x|) volume :=
        hχ'_cont.abs.integrable_of_hasCompactSupport hχ'_cs.norm
      have hrhs_int : Integrable rhs volume :=
        (((hcs_e s hs).const_mul A).add
          (((hf₁_l2 s hs).1.integrable_sq.add (hf₃_l2 s hs).1.integrable_sq).add
            ((hg₂_l2 s hs).1.integrable_sq.const_mul (4 / lam)))).add
          ((hχ'_sq_int.const_mul _).add (hχ'_abs_int.const_mul _))
      have hpt : ∀ x : ℝ,
          χ x ^ 2 * (2 * w (s, x) * (zx (s, x) + f₁ (s, x)) + 2 * z (s, x) * f₃ (s, x)) -
            (4 * χ x * deriv χ x * z (s, x) + 2 * χ x ^ 2 * zx (s, x)) * F (s, x) ≤ rhs x :=
        fun x ↦ cutoff_energy_pointwise hlam hMa hMwz hMf2 hCw (ha_bd s hs x).1 (ha_bd s hs x).2
          (hwz_bd s hs x).1 (hwz_bd s hs x).2 (hf₂_sup s hs x) (hf₂_lin s hs x)
          (spatialCutoff_nonneg R x) (spatialCutoff_le_one R x)
      have hint_dχ_sq : (∫ x : ℝ, deriv χ x ^ 2) ≤ 4 * C_cut ^ 2 := by
        have hzero : ∀ x, x ∉ Icc (-(2 * R)) (2 * R) → deriv χ x ^ 2 = 0 := fun x hx ↦ by
          have hgt : 2 * R < |x| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with h | h
            · exact lt_abs.2 (Or.inr (by linarith))
            · exact lt_abs.2 (Or.inl h)
          have hev : χ =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y hy
            exact spatialCutoff_eq_zero_of_two_mul_le_abs hR_pos hy.le
          rw [hev.deriv_eq, Pi.zero_def, deriv_const, zero_pow two_ne_zero]
        calc (∫ x : ℝ, deriv χ x ^ 2)
          _ = ∫ x in Icc (-(2 * R)) (2 * R), deriv χ x ^ 2 := by
              rw [← integral_indicator measurableSet_Icc]
              congr 1; ext x
              by_cases hx : x ∈ Icc (-(2 * R)) (2 * R)
              · rw [Set.indicator_of_mem hx]
              · rw [Set.indicator_of_notMem hx, hzero x hx]
          _ ≤ ∫ _ in Icc (-(2 * R)) (2 * R), (C_cut / R) ^ 2 := by
              refine setIntegral_mono_on hχ'_sq_int.integrableOn (integrableOn_const (by simp))
                measurableSet_Icc fun x _ ↦ ?_
              rw [← sq_abs (deriv χ x)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hCcut_bd hR_pos x) 2
          _ = (C_cut / R) ^ 2 * (4 * R) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
          _ = 4 * C_cut ^ 2 / R := by field_simp [hR_pos.ne']
          _ ≤ 4 * C_cut ^ 2 := div_le_self (by positivity) hR
      have hint_dχ_abs : (∫ x : ℝ, |deriv χ x|) ≤ 4 * C_cut := by
        have hzero : ∀ x, x ∉ Icc (-(2 * R)) (2 * R) → |deriv χ x| = 0 := fun x hx ↦ by
          have hgt : 2 * R < |x| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with h | h
            · exact lt_abs.2 (Or.inr (by linarith))
            · exact lt_abs.2 (Or.inl h)
          have hev : χ =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y hy
            exact spatialCutoff_eq_zero_of_two_mul_le_abs hR_pos hy.le
          rw [hev.deriv_eq, Pi.zero_def, deriv_const, abs_zero]
        calc (∫ x : ℝ, |deriv χ x|)
          _ = ∫ x in Icc (-(2 * R)) (2 * R), |deriv χ x| := by
              rw [← integral_indicator measurableSet_Icc]
              congr 1; ext x
              by_cases hx : x ∈ Icc (-(2 * R)) (2 * R)
              · rw [Set.indicator_of_mem hx]
              · rw [Set.indicator_of_notMem hx, hzero x hx]
          _ ≤ ∫ _ in Icc (-(2 * R)) (2 * R), C_cut / R :=
              setIntegral_mono_on hχ'_abs_int.integrableOn (integrableOn_const (by simp))
                measurableSet_Icc fun x _ ↦ hCcut_bd hR_pos x
          _ = (C_cut / R) * (4 * R) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
          _ = 4 * C_cut := by field_simp [hR_pos.ne']
      calc (∫ x : ℝ, et (s, x))
        _ ≤ ∫ x : ℝ, rhs x := by
            rw [hlhs_eq]
            refine integral_mono ?_ hrhs_int hpt
            refine (hterm1_int.add hneg_int).congr (Eventually.of_forall fun x ↦ ?_)
            simp only [Pi.add_apply, hdw_eq x]; ring
        _ = A * (∫ x : ℝ, e (s, x)) +
            ((∫ x : ℝ, f₁ (s, x) ^ 2) + (∫ x : ℝ, f₃ (s, x) ^ 2) +
              (4 / lam) * (∫ x : ℝ, g₂ (s, x) ^ 2)) +
            ((4 * M_a ^ 2 * M_wz ^ 2 / lam) * (∫ x : ℝ, deriv χ x ^ 2) +
              4 * M_wz * M_f2 * (∫ x : ℝ, |deriv χ x|)) := by
            dsimp only [rhs]
            have hi1 : Integrable (fun x ↦ A * e (s, x)) volume := (hcs_e s hs).const_mul A
            have hi2 : Integrable (fun x ↦ f₁ (s, x) ^ 2) volume := (hf₁_l2 s hs).1.integrable_sq
            have hi3 : Integrable (fun x ↦ f₃ (s, x) ^ 2) volume := (hf₃_l2 s hs).1.integrable_sq
            have hi4 : Integrable (fun x ↦ (4 / lam) * g₂ (s, x) ^ 2) volume :=
              (hg₂_l2 s hs).1.integrable_sq.const_mul (4 / lam)
            have hi5 : Integrable (fun x ↦ (4 * M_a ^ 2 * M_wz ^ 2 / lam) * deriv χ x ^ 2) volume :=
              hχ'_sq_int.const_mul (4 * M_a ^ 2 * M_wz ^ 2 / lam)
            have hi6 : Integrable (fun x ↦ 4 * M_wz * M_f2 * |deriv χ x|) volume :=
              hχ'_abs_int.const_mul (4 * M_wz * M_f2)
            have hi23 : Integrable (fun x ↦ f₁ (s, x) ^ 2 + f₃ (s, x) ^ 2) volume := hi2.add hi3
            have hi234 : Integrable (fun x ↦ f₁ (s, x) ^ 2 + f₃ (s, x) ^ 2 +
                (4 / lam) * g₂ (s, x) ^ 2) volume := hi23.add hi4
            have hi1234 : Integrable (fun x ↦ A * e (s, x) +
                (f₁ (s, x) ^ 2 + f₃ (s, x) ^ 2 + (4 / lam) * g₂ (s, x) ^ 2)) volume := hi1.add hi234
            have hi56 : Integrable (fun x ↦ (4 * M_a ^ 2 * M_wz ^ 2 / lam) * deriv χ x ^ 2 +
                4 * M_wz * M_f2 * |deriv χ x|) volume := hi5.add hi6
            rw [integral_add hi1234 hi56, integral_add hi1 hi234, integral_add hi23 hi4,
              integral_add hi2 hi3, integral_add hi5 hi6,
              integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        _ ≤ A * (∫ x : ℝ, e (s, x)) + B := by
            dsimp only [B]
            have h1 := (hf₁_l2 s hs).2
            have h2 := (hf₃_l2 s hs).2
            have h3 : (4 / lam) * (∫ x : ℝ, g₂ (s, x) ^ 2) ≤ (4 / lam) * B_g2 :=
              mul_le_mul_of_nonneg_left (hg₂_l2 s hs).2 (by positivity)
            have h4 : (4 * M_a ^ 2 * M_wz ^ 2 / lam) * (∫ x : ℝ, deriv χ x ^ 2) ≤
                16 * M_a ^ 2 * M_wz ^ 2 * C_cut ^ 2 / lam := by
              calc (4 * M_a ^ 2 * M_wz ^ 2 / lam) * (∫ x : ℝ, deriv χ x ^ 2)
                _ ≤ (4 * M_a ^ 2 * M_wz ^ 2 / lam) * (4 * C_cut ^ 2) :=
                    mul_le_mul_of_nonneg_left hint_dχ_sq (by positivity)
                _ = 16 * M_a ^ 2 * M_wz ^ 2 * C_cut ^ 2 / lam := by ring
            have h5 : 4 * M_wz * M_f2 * (∫ x : ℝ, |deriv χ x|) ≤ 16 * M_wz * M_f2 * C_cut := by
              calc 4 * M_wz * M_f2 * (∫ x : ℝ, |deriv χ x|)
                _ ≤ 4 * M_wz * M_f2 * (4 * C_cut) :=
                    mul_le_mul_of_nonneg_left hint_dχ_abs (by positivity)
                _ = 16 * M_wz * M_f2 * C_cut := by ring
            linarith
    have hE_init : (∫ x : ℝ, e (t₀, x)) ≤ E₀ := by
      refine integral_mono (hcs_e t₀ (left_mem_Icc.2 ht.le))
        (hinit_w.integrable_sq.add hinit_z.integrable_sq) fun x ↦ ?_
      dsimp only [e]
      have hχ2 : χ x ^ 2 ≤ 1 := by
        nlinarith [spatialCutoff_nonneg R x, spatialCutoff_le_one R x]
      simpa using mul_le_mul_of_nonneg_right hχ2 (by positivity : 0 ≤ w (t₀, x) ^ 2 + z (t₀, x) ^ 2)
    have hgron_hyp : ∀ t ∈ Icc t₀ t₁,
        (∫ x : ℝ, e (t, x)) ≤ (E₀ + B * (t₁ - t₀)) + A * ∫ s in t₀..t, ∫ x : ℝ, e (s, x) := by
      intro t ht_m
      have hint_et : IntervalIntegrable (fun s ↦ ∫ x : ℝ, et (s, x)) volume t₀ t := by
        have h := hEt_int.mono_set (Icc_subset_Icc_right ht_m.2)
        rw [← uIcc_of_le ht_m.1] at h
        exact h.intervalIntegrable
      have hint_rhs : IntervalIntegrable (fun s ↦ A * (∫ x : ℝ, e (s, x)) + B) volume t₀ t :=
        ContinuousOn.intervalIntegrable_of_Icc ht_m.1
          (((hE_cont.mono (Icc_subset_Icc_right ht_m.2)).const_mul A).add continuousOn_const)
      have hmono := intervalIntegral.integral_mono_on ht_m.1 hint_et hint_rhs
        fun s hs ↦ hdt_bound s ⟨hs.1, hs.2.trans ht_m.2⟩
      rw [intervalIntegral.integral_add
        (ContinuousOn.intervalIntegrable_of_Icc ht_m.1
          ((hE_cont.mono (Icc_subset_Icc_right ht_m.2)).const_mul A))
        intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hB_le : (t - t₀) * B ≤ B * (t₁ - t₀) := by nlinarith [ht_m.2]
      linarith [hE_eq t ht_m]
    intro t ht_m
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hE_cont hA_nn hgron_hyp t ht_m
    refine hgr.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht_m.2]) hA_nn))
      (by linarith [mul_nonneg hB_nn (sub_nonneg.2 ht.le)])
  refine ⟨K, hK_nn, fun t ht_m ↦ ?_⟩
  have hw_cont : Continuous (fun x ↦ w (t, x)) := (contDiff_snd_slice_slab hw_cd ht_m).continuous
  have hz_cont : Continuous (fun x ↦ z (t, x)) := (contDiff_snd_slice_slab hz_cd ht_m).continuous
  have hw_cut : ∀ n : ℕ, (∫ x : ℝ, spatialCutoff ((n : ℝ) + 1) x ^ 2 * w (t, x) ^ 2) ≤ K := by
    intro n
    have hR1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hR_pos : (0 : ℝ) < (n : ℝ) + 1 := lt_of_lt_of_le zero_lt_one hR1
    have hcs1 : Integrable (fun x ↦ spatialCutoff ((n : ℝ) + 1) x ^ 2 * w (t, x) ^ 2) volume :=
      (((contDiff_spatialCutoff _).continuous.pow 2).mul
        (hw_cont.pow 2)).integrable_of_hasCompactSupport
        ((hasCompactSupport_sq (hasCompactSupport_spatialCutoff hR_pos)).mul_right)
    have hcs2 : Integrable (fun x ↦ spatialCutoff ((n : ℝ) + 1) x ^ 2 *
        (w (t, x) ^ 2 + z (t, x) ^ 2)) volume :=
      (((contDiff_spatialCutoff _).continuous.pow 2).mul
        ((hw_cont.pow 2).add (hz_cont.pow 2))).integrable_of_hasCompactSupport
        ((hasCompactSupport_sq (hasCompactSupport_spatialCutoff hR_pos)).mul_right)
    exact (integral_mono hcs1 hcs2 fun x ↦ mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)).trans (hcut_bound hR1 t ht_m)
  have hz_cut : ∀ n : ℕ, (∫ x : ℝ, spatialCutoff ((n : ℝ) + 1) x ^ 2 * z (t, x) ^ 2) ≤ K := by
    intro n
    have hR1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hR_pos : (0 : ℝ) < (n : ℝ) + 1 := lt_of_lt_of_le zero_lt_one hR1
    have hcs1 : Integrable (fun x ↦ spatialCutoff ((n : ℝ) + 1) x ^ 2 * z (t, x) ^ 2) volume :=
      (((contDiff_spatialCutoff _).continuous.pow 2).mul
        (hz_cont.pow 2)).integrable_of_hasCompactSupport
        ((hasCompactSupport_sq (hasCompactSupport_spatialCutoff hR_pos)).mul_right)
    have hcs2 : Integrable (fun x ↦ spatialCutoff ((n : ℝ) + 1) x ^ 2 *
        (w (t, x) ^ 2 + z (t, x) ^ 2)) volume :=
      (((contDiff_spatialCutoff _).continuous.pow 2).mul
        ((hw_cont.pow 2).add (hz_cont.pow 2))).integrable_of_hasCompactSupport
        ((hasCompactSupport_sq (hasCompactSupport_spatialCutoff hR_pos)).mul_right)
    exact (integral_mono hcs1 hcs2 fun x ↦ mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)).trans (hcut_bound hR1 t ht_m)
  have hw_l2 := (memLp_two_of_cutoff_integral_sq_le hw_cont hK_nn hw_cut).1
  have hz_l2 := (memLp_two_of_cutoff_integral_sq_le hz_cont hK_nn hz_cut).1
  have hsq : ∀ x : ℝ, Real.sqrt (w (t, x) ^ 2 + z (t, x) ^ 2) ^ 2 =
      w (t, x) ^ 2 + z (t, x) ^ 2 := fun x ↦ Real.sq_sqrt (by positivity)
  have hsum_cut : ∀ n : ℕ, (∫ x : ℝ, spatialCutoff ((n : ℝ) + 1) x ^ 2 *
      Real.sqrt (w (t, x) ^ 2 + z (t, x) ^ 2) ^ 2) ≤ K := fun n ↦ by
    have hR1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa only [hsq] using hcut_bound hR1 t ht_m
  have hsqrt_cont : Continuous (fun x ↦ Real.sqrt (w (t, x) ^ 2 + z (t, x) ^ 2)) :=
    ((hw_cont.pow 2).add (hz_cont.pow 2)).sqrt
  have hsum_le := (memLp_two_of_cutoff_integral_sq_le hsqrt_cont hK_nn hsum_cut).2
  simp only [hsq] at hsum_le
  exact ⟨hw_l2, hz_l2, hsum_le⟩

/-- Bundled spatial $L^2$ admissibility of a slab solution `(v, u)` on `[t₀, t₁] × ℝ`: uniform
half-line $L^2$ end-state matching and uniform all-order $L^2(\mathbb{R})$ derivative bounds. -/
@[expose] def SlabAdmissible (v_minus u_minus v_plus u_plus t₀ t₁ : ℝ)
    (v u : ℝ × ℝ → ℝ) : Prop :=
  (∃ K₀ ≥ 0, ∀ t ∈ Icc t₀ t₁,
    MatchesHalfLineLp 2 v_minus v_plus (fun x ↦ v (t, x)) ∧
    MatchesHalfLineLp 2 u_minus u_plus (fun x ↦ u (t, x)) ∧
    MemLp (fun x ↦ v (t, x) - transitionProfile v_minus v_plus x) 2 volume ∧
    MemLp (fun x ↦ u (t, x) - transitionProfile u_minus u_plus x) 2 volume ∧
    (∫ x : ℝ, (v (t, x) - transitionProfile v_minus v_plus x) ^ 2 +
      (u (t, x) - transitionProfile u_minus u_plus x) ^ 2) ≤ K₀) ∧
  (∀ k : ℕ, 1 ≤ k → ∃ K ≥ 0, ∀ t ∈ Icc t₀ t₁,
    MemLp (iteratedDeriv k (fun y ↦ v (t, y))) 2 volume ∧
    MemLp (iteratedDeriv k (fun y ↦ u (t, y))) 2 volume ∧
    (∫ x : ℝ, iteratedDeriv k (fun y ↦ v (t, y)) x ^ 2 +
      iteratedDeriv k (fun y ↦ u (t, y)) x ^ 2) ≤ K)

/-- Propagation of half-line $L^2$ end-state matching and all-order $L^2(\mathbb{R})$ spatial
derivatives across any smooth slab solution `[t₀, t₁] × ℝ`. -/
theorem propagate_slab_admissibility {γ α v_minus u_minus v_plus u_plus t₀ t₁ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hv_m : 0 < v_minus) (hv_p : 0 < v_plus) (ht : t₀ < t₁)
    {v u : ℝ × ℝ → ℝ} (hsol : IsSmoothSlabSolution γ α t₀ t₁ v u)
    (hv_init : MatchesHalfLineLp 2 v_minus v_plus (fun x ↦ v (t₀, x)))
    (hu_init : MatchesHalfLineLp 2 u_minus u_plus (fun x ↦ u (t₀, x)))
    (hd_init : ∀ k : ℕ, 1 ≤ k →
      MemLp (iteratedDeriv k (fun y ↦ v (t₀, y))) 2 volume ∧
      MemLp (iteratedDeriv k (fun y ↦ u (t₀, y))) 2 volume) :
    SlabAdmissible v_minus u_minus v_plus u_plus t₀ t₁ v u := by
  rcases hsol with ⟨hv_cd, hu_cd, ⟨c, hc_pos, C, hC_pos, hv_bd⟩, hM, hmass, hmom⟩
  have hv_pos : ∀ p ∈ Icc t₀ t₁ ×ˢ univ, 0 < v p := fun p hp ↦
    hc_pos.trans_le (hv_bd p.1 hp.1 p.2).1
  let a : ℝ × ℝ → ℝ := fun p ↦ γ * v p ^ (-α - 1)
  have ha_cd : ContDiffOn ℝ ∞ a (Icc t₀ t₁ ×ˢ univ) :=
    contDiffOn_const.mul (contDiffOn_rpow_of_pos hv_cd hv_pos (-α - 1))
  let lam : ℝ := γ * C ^ (-α - 1)
  let M_a : ℝ := γ * c ^ (-α - 1)
  have hlam_pos : 0 < lam := mul_pos hγ (Real.rpow_pos_of_pos hC_pos _)
  have hMa_nn : 0 ≤ M_a := by positivity
  have ha_bd : ∀ t ∈ Icc t₀ t₁, ∀ x, lam ≤ a (t, x) ∧ |a (t, x)| ≤ M_a := fun t ht_m x ↦ by
    have hvx := hv_bd t ht_m x
    have hvx_pos : 0 < v (t, x) := hc_pos.trans_le hvx.1
    have hpos : 0 < a (t, x) := mul_pos hγ (Real.rpow_pos_of_pos hvx_pos _)
    refine ⟨mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hvx_pos hvx.2 (by linarith)) hγ.le, ?_⟩
    rw [abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hc_pos hvx.1 (by linarith)) hγ.le
  have hmom_a : ∀ t ∈ Icc t₀ t₁, ∀ x,
      derivWithin (fun s ↦ u (s, x)) (Icc t₀ t₁) t =
        deriv (fun y ↦ a (t, y) * deriv (fun q ↦ u (t, q)) y -
          polytropicPressure γ (v (t, y))) x := fun t ht_m x ↦ by
    have hm := hmom t ht_m x
    have hfun : (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
        deriv (fun q ↦ u (t, q)) y) = fun y ↦ a (t, y) * deriv (fun q ↦ u (t, q)) y := by
      ext y; rw [polytropicViscosity_div_self γ α (hv_pos (t, y) ⟨ht_m, mem_univ y⟩)]
    have hcd1 : ContDiff ℝ ∞ (fun y ↦ a (t, y) * deriv (fun q ↦ u (t, q)) y) :=
      (contDiff_snd_slice_slab ha_cd ht_m).mul
        ((contDiff_infty_iff_deriv.1 (contDiff_snd_slice_slab hu_cd ht_m)).2)
    have hcd2 : ContDiff ℝ ∞ (fun y ↦ polytropicPressure γ (v (t, y))) :=
      contDiff_snd_slice_slab (contDiffOn_rpow_of_pos hv_cd hv_pos (-γ)) ht_m
    rw [hfun] at hm
    rw [deriv_fun_sub (hcd1.differentiable (by simp) x) (hcd2.differentiable (by simp) x)]
    linarith
  have hbase : ∃ K₀ ≥ 0, ∀ t ∈ Icc t₀ t₁,
      MatchesHalfLineLp 2 v_minus v_plus (fun x ↦ v (t, x)) ∧
      MatchesHalfLineLp 2 u_minus u_plus (fun x ↦ u (t, x)) ∧
      MemLp (fun x ↦ v (t, x) - transitionProfile v_minus v_plus x) 2 volume ∧
      MemLp (fun x ↦ u (t, x) - transitionProfile u_minus u_plus x) 2 volume ∧
      (∫ x : ℝ, (v (t, x) - transitionProfile v_minus v_plus x) ^ 2 +
        (u (t, x) - transitionProfile u_minus u_plus x) ^ 2) ≤ K₀ := by
    let V_ref := transitionProfile v_minus v_plus
    let U_ref := transitionProfile u_minus u_plus
    have hV_cd : ContDiff ℝ ∞ V_ref := contDiff_transitionProfile v_minus v_plus
    have hU_cd : ContDiff ℝ ∞ U_ref := contDiff_transitionProfile u_minus u_plus
    let w : ℝ × ℝ → ℝ := fun p ↦ v p - V_ref p.2
    let z : ℝ × ℝ → ℝ := fun p ↦ u p - U_ref p.2
    have hV_slab : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ V_ref p.2) (Icc t₀ t₁ ×ˢ univ) :=
      hV_cd.contDiffOn.comp contDiff_snd.contDiffOn (fun _ _ ↦ mem_univ _)
    have hU_slab : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ U_ref p.2) (Icc t₀ t₁ ×ˢ univ) :=
      hU_cd.contDiffOn.comp contDiff_snd.contDiffOn (fun _ _ ↦ mem_univ _)
    have hw_cd : ContDiffOn ℝ ∞ w (Icc t₀ t₁ ×ˢ univ) := hv_cd.sub hV_slab
    have hz_cd : ContDiffOn ℝ ∞ z (Icc t₀ t₁ ×ˢ univ) := hu_cd.sub hU_slab
    let f₁ : ℝ × ℝ → ℝ := fun p ↦ deriv U_ref p.2
    let f₂ : ℝ × ℝ → ℝ := fun p ↦
      a p * deriv U_ref p.2 - (polytropicPressure γ (v p) - polytropicPressure γ (V_ref p.2))
    let f₃ : ℝ × ℝ → ℝ := fun p ↦ -deriv (fun y ↦ polytropicPressure γ (V_ref y)) p.2
    have hV_pos : ∀ x, 0 < V_ref x := fun x ↦
      (lt_min hv_m hv_p).trans_le (transitionProfile_mem_Icc v_minus v_plus x).1
    have hVp_cd : ContDiff ℝ ∞ (fun y ↦ polytropicPressure γ (V_ref y)) :=
      contDiffOn_univ.1 (contDiffOn_rpow_of_pos hV_cd.contDiffOn (fun y _ ↦ hV_pos y) (-γ))
    have hf₁_cd : ContDiffOn ℝ ∞ f₁ (Icc t₀ t₁ ×ˢ univ) :=
      ((contDiff_infty_iff_deriv.1 hU_cd).2).contDiffOn.comp contDiff_snd.contDiffOn
        (fun _ _ ↦ mem_univ _)
    have hf₂_cd : ContDiffOn ℝ ∞ f₂ (Icc t₀ t₁ ×ˢ univ) :=
      (ha_cd.mul hf₁_cd).sub
        ((contDiffOn_rpow_of_pos hv_cd hv_pos (-γ)).sub
          (hVp_cd.contDiffOn.comp contDiff_snd.contDiffOn (fun _ _ ↦ mem_univ _)))
    have hf₃_cd : ContDiffOn ℝ ∞ f₃ (Icc t₀ t₁ ×ˢ univ) :=
      (((contDiff_infty_iff_deriv.1 hVp_cd).2).neg).contDiffOn.comp contDiff_snd.contDiffOn
        (fun _ _ ↦ mem_univ _)
    have hdt_w : ∀ t ∈ Icc t₀ t₁, ∀ x,
        HasDerivWithinAt (fun s ↦ w (s, x)) (deriv (fun y ↦ z (t, y)) x + f₁ (t, x))
          (Icc t₀ t₁) t := by
      intro t ht_m x
      have hdv := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn ht hv_cd 0 t ht_m x
      simp only [iteratedDeriv_zero] at hdv
      rw [hmass t ht_m x] at hdv
      have hsub := hdv.sub (hasDerivWithinAt_const t (Icc t₀ t₁) (V_ref x))
      refine hsub.congr_deriv ?_
      have hdz : deriv (fun y ↦ z (t, y)) x = deriv (fun y ↦ u (t, y)) x - deriv U_ref x :=
        deriv_fun_sub ((contDiff_snd_slice_slab hu_cd ht_m).differentiable (by simp) x)
          (hU_cd.differentiable (by simp) x)
      dsimp only [f₁]; linarith
    have hdt_z : ∀ t ∈ Icc t₀ t₁, ∀ x,
        HasDerivWithinAt (fun s ↦ z (s, x))
          (deriv (fun y ↦ a (t, y) * deriv (fun q ↦ z (t, q)) y + f₂ (t, y)) x + f₃ (t, x))
          (Icc t₀ t₁) t := by
      intro t ht_m x
      have hdu := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn ht hu_cd 0 t ht_m x
      simp only [iteratedDeriv_zero] at hdu
      rw [hmom_a t ht_m x] at hdu
      have hsub := hdu.sub (hasDerivWithinAt_const t (Icc t₀ t₁) (U_ref x))
      refine hsub.congr_deriv ?_
      have hfun : (fun y ↦ a (t, y) * deriv (fun q ↦ z (t, q)) y + f₂ (t, y)) =
          fun y ↦ (a (t, y) * deriv (fun q ↦ u (t, q)) y - polytropicPressure γ (v (t, y))) +
            polytropicPressure γ (V_ref y) := by
        ext y
        have hdz : deriv (fun q ↦ z (t, q)) y = deriv (fun q ↦ u (t, q)) y - deriv U_ref y :=
          deriv_fun_sub ((contDiff_snd_slice_slab hu_cd ht_m).differentiable (by simp) y)
            (hU_cd.differentiable (by simp) y)
        dsimp only [f₂]; rw [hdz]; ring
      have hcd_flux : ContDiff ℝ ∞
          (fun y ↦ a (t, y) * deriv (fun q ↦ u (t, q)) y - polytropicPressure γ (v (t, y))) :=
        ((contDiff_snd_slice_slab ha_cd ht_m).mul
          ((contDiff_infty_iff_deriv.1 (contDiff_snd_slice_slab hu_cd ht_m)).2)).sub
          (contDiff_snd_slice_slab (contDiffOn_rpow_of_pos hv_cd hv_pos (-γ)) ht_m)
      rw [hfun, deriv_fun_add (hcd_flux.differentiable (by simp) x)
        (hVp_cd.differentiable (by simp) x)]
      dsimp only [f₃]; ring
    obtain ⟨M₀, hM₀_nn, hM₀_bd⟩ := hM 0
    let M_ref := max (max |v_minus| |v_plus|) (max |u_minus| |u_plus|)
    let M_wz := M₀ + M_ref
    have hMwz_nn : 0 ≤ M_wz := by positivity
    have hwz_bd : ∀ t ∈ Icc t₀ t₁, ∀ x, |w (t, x)| ≤ M_wz ∧ |z (t, x)| ≤ M_wz := fun t ht_m x ↦ by
      have h0 := hM₀_bd t ht_m x
      simp only [iteratedDeriv_zero] at h0
      have hV_abs : |V_ref x| ≤ M_ref :=
        (abs_transitionProfile_le v_minus v_plus x).trans (le_max_left _ _)
      have hU_abs : |U_ref x| ≤ M_ref :=
        (abs_transitionProfile_le u_minus u_plus x).trans (le_max_right _ _)
      exact ⟨(abs_sub _ _).trans (add_le_add h0.1 hV_abs),
        (abs_sub _ _).trans (add_le_add h0.2 hU_abs)⟩
    obtain ⟨M_dU, hMdU_nn, hMdU_bd⟩ := exists_abs_deriv_transitionProfile_le u_minus u_plus
    let c_min := min c (min v_minus v_plus)
    have hc_min_pos : 0 < c_min := lt_min hc_pos (lt_min hv_m hv_p)
    let C_w := γ * c_min ^ (-γ - 1)
    have hCw_nn : 0 ≤ C_w := by positivity
    let g₂ : ℝ × ℝ → ℝ := fun p ↦ M_a * |deriv U_ref p.2|
    let M_f2 := M_a * M_dU + C_w * M_wz
    have hMf2_nn : 0 ≤ M_f2 := by positivity
    have hf₂_lin : ∀ t ∈ Icc t₀ t₁, ∀ x, |f₂ (t, x)| ≤ C_w * |w (t, x)| + g₂ (t, x) :=
      fun t ht_m x ↦ by
        have hp_lip := abs_polytropicPressure_sub_le_of_ge hγ hc_min_pos
          ((min_le_left _ _).trans (hv_bd t ht_m x).1)
          ((min_le_right _ _).trans (transitionProfile_mem_Icc v_minus v_plus x).1)
        have h1 : |a (t, x) * deriv U_ref x| ≤ g₂ (t, x) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha_bd t ht_m x).2 (abs_nonneg _)
        calc |f₂ (t, x)|
          _ ≤ |a (t, x) * deriv U_ref x| +
              |polytropicPressure γ (v (t, x)) - polytropicPressure γ (V_ref x)| := abs_sub _ _
          _ ≤ g₂ (t, x) + C_w * |w (t, x)| := add_le_add h1 hp_lip
          _ = C_w * |w (t, x)| + g₂ (t, x) := add_comm _ _
    have hf₂_sup : ∀ t ∈ Icc t₀ t₁, ∀ x, |f₂ (t, x)| ≤ M_f2 := fun t ht_m x ↦ by
      have h1 := hf₂_lin t ht_m x
      have h2 : g₂ (t, x) ≤ M_a * M_dU := mul_le_mul_of_nonneg_left (hMdU_bd x) hMa_nn
      have h3 : C_w * |w (t, x)| ≤ C_w * M_wz :=
        mul_le_mul_of_nonneg_left (hwz_bd t ht_m x).1 hCw_nn
      dsimp only [M_f2]; linarith
    have hf₁_m : MemLp (deriv U_ref) 2 volume :=
      (((contDiff_infty_iff_deriv.1 hU_cd).2).continuous).memLp_of_hasCompactSupport
        (hasCompactSupport_deriv_transitionProfile u_minus u_plus)
    have hf₃_cs :
        HasCompactSupport (fun x ↦ -deriv (fun y ↦ polytropicPressure γ (V_ref y)) x) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
        fun x hx ↦ ?_
      by_contra hnot
      have hgt : 1 < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h | h
        · exact lt_abs.2 (Or.inr (by linarith))
        · exact lt_abs.2 (Or.inl h)
      have hev : (fun y ↦ polytropicPressure γ (V_ref y)) =ᶠ[𝓝 x]
          fun _ ↦ polytropicPressure γ (V_ref x) := by
        rcases lt_abs.1 hgt with h | h
        · filter_upwards [lt_mem_nhds h] with y hy
          rw [show V_ref y = v_plus from transitionProfile_of_one_le v_minus v_plus hy.le,
            show V_ref x = v_plus from transitionProfile_of_one_le v_minus v_plus h.le]
        · filter_upwards [gt_mem_nhds (by linarith : x < -1)] with y hy
          rw [show V_ref y = v_minus from transitionProfile_of_le_neg_one v_minus v_plus hy.le,
            show V_ref x = v_minus from
              transitionProfile_of_le_neg_one v_minus v_plus (by linarith)]
      rw [Function.mem_support, hev.deriv_eq, deriv_const, neg_zero] at hx
      exact hx rfl
    have hf₃_m : MemLp (fun x ↦ -deriv (fun y ↦ polytropicPressure γ (V_ref y)) x) 2 volume :=
      (((contDiff_infty_iff_deriv.1 hVp_cd).2).continuous.neg).memLp_of_hasCompactSupport hf₃_cs
    have hg₂_m : MemLp (fun x ↦ M_a * |deriv U_ref x|) 2 volume :=
      hf₁_m.norm.const_mul M_a
    let B₁ : ℝ := ∫ x : ℝ, deriv U_ref x ^ 2
    let B₃ : ℝ := ∫ x : ℝ, (-deriv (fun y ↦ polytropicPressure γ (V_ref y)) x) ^ 2
    let B₂ : ℝ := ∫ x : ℝ, (M_a * |deriv U_ref x|) ^ 2
    obtain ⟨K₀, hK₀_nn, hK₀_bd⟩ := cutoff_energy_l2_propagation ht hlam_pos hMa_nn hMwz_nn hMf2_nn
      hCw_nn (show 0 ≤ B₁ from integral_nonneg fun _ ↦ sq_nonneg _)
      (show 0 ≤ B₃ from integral_nonneg fun _ ↦ sq_nonneg _)
      (show 0 ≤ B₂ from integral_nonneg fun _ ↦ sq_nonneg _)
      hw_cd hz_cd ha_cd hf₁_cd hf₂_cd hf₃_cd hdt_w hdt_z
      ha_bd hwz_bd hf₂_sup hf₂_lin
      (fun _ _ ↦ ⟨hf₁_m, le_rfl⟩) (fun _ _ ↦ ⟨hf₃_m, le_rfl⟩) (fun _ _ ↦ ⟨hg₂_m, le_rfl⟩)
      (matchesHalfLineLp_two_iff_memLp_sub_transitionProfile.1 hv_init)
      (matchesHalfLineLp_two_iff_memLp_sub_transitionProfile.1 hu_init)
    exact ⟨K₀, hK₀_nn, fun t ht_m ↦
      let ⟨hw2, hz2, hle⟩ := hK₀_bd t ht_m
      ⟨matchesHalfLineLp_two_iff_memLp_sub_transitionProfile.2 hw2,
       matchesHalfLineLp_two_iff_memLp_sub_transitionProfile.2 hz2, hw2, hz2, hle⟩⟩
  refine ⟨hbase, fun k hk ↦ ?_⟩
  revert hk
  refine Nat.strongRecOn k fun k ih hk ↦ ?_
  let w : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv k (fun y ↦ v (p.1, y)) p.2
  let z : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv k (fun y ↦ u (p.1, y)) p.2
  have hw_cd : ContDiffOn ℝ ∞ w (Icc t₀ t₁ ×ˢ univ) :=
    contDiffOn_iteratedDeriv_snd_of_contDiffOn ht hv_cd k
  have hz_cd : ContDiffOn ℝ ∞ z (Icc t₀ t₁ ×ˢ univ) :=
    contDiffOn_iteratedDeriv_snd_of_contDiffOn ht hu_cd k
  let G : ℝ × ℝ → ℝ := fun p ↦
    a p * deriv (fun q ↦ u (p.1, q)) p.2 - polytropicPressure γ (v p)
  have hG_cd : ContDiffOn ℝ ∞ G (Icc t₀ t₁ ×ˢ univ) :=
    (ha_cd.mul (by simpa only [iteratedDeriv_one] using
      contDiffOn_iteratedDeriv_snd_of_contDiffOn ht hu_cd 1)).sub
      (contDiffOn_rpow_of_pos hv_cd hv_pos (-γ))
  let f₂ : ℝ × ℝ → ℝ := fun p ↦
    iteratedDeriv k (fun y ↦ G (p.1, y)) p.2 - a p * deriv (fun y ↦ z (p.1, y)) p.2
  have hf₂_cd : ContDiffOn ℝ ∞ f₂ (Icc t₀ t₁ ×ˢ univ) :=
    (contDiffOn_iteratedDeriv_snd_of_contDiffOn ht hG_cd k).sub
      (ha_cd.mul (by simpa only [iteratedDeriv_one] using
        contDiffOn_iteratedDeriv_snd_of_contDiffOn ht hz_cd 1))
  have hdt_w : ∀ t ∈ Icc t₀ t₁, ∀ x,
      HasDerivWithinAt (fun s ↦ w (s, x)) (deriv (fun y ↦ z (t, y)) x + 0) (Icc t₀ t₁) t := by
    intro t ht_m x
    have hd := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn ht hv_cd k t ht_m x
    have hf : (fun y ↦ derivWithin (fun s ↦ v (s, y)) (Icc t₀ t₁) t) =
        deriv (fun y ↦ u (t, y)) := funext (hmass t ht_m)
    rw [hf, ← iteratedDeriv_succ', iteratedDeriv_succ] at hd
    simpa only [add_zero, w, z] using hd
  have hdt_z : ∀ t ∈ Icc t₀ t₁, ∀ x,
      HasDerivWithinAt (fun s ↦ z (s, x))
        (deriv (fun y ↦ a (t, y) * deriv (fun q ↦ z (t, q)) y + f₂ (t, y)) x + 0)
        (Icc t₀ t₁) t := by
    intro t ht_m x
    have hd := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn ht hu_cd k t ht_m x
    have hf : (fun y ↦ derivWithin (fun s ↦ u (s, y)) (Icc t₀ t₁) t) =
        deriv (fun y ↦ G (t, y)) := funext (hmom_a t ht_m)
    rw [hf, ← iteratedDeriv_succ', iteratedDeriv_succ] at hd
    refine hd.congr_deriv ?_
    have hfun : (fun y ↦ a (t, y) * deriv (fun q ↦ z (t, q)) y + f₂ (t, y)) =
        fun y ↦ iteratedDeriv k (fun q ↦ G (t, q)) y := by
      ext y; dsimp only [f₂]; ring
    rw [hfun, add_zero]
  obtain ⟨M_k, hMk_nn, hMk_bd⟩ := hM k
  have hM_all : ∃ M_up ≥ 0, ∀ m ≤ k, ∀ t ∈ Icc t₀ t₁, ∀ x,
      |iteratedDeriv m (fun y ↦ v (t, y)) x| ≤ M_up ∧
      |iteratedDeriv m (fun y ↦ u (t, y)) x| ≤ M_up := by
    choose Mm hMm_nn hMm_bd using hM
    refine ⟨∑ m ∈ Finset.range (k + 1), Mm m,
      Finset.sum_nonneg fun m _ ↦ hMm_nn m, fun m hm t ht_m x ↦ ?_⟩
    have hmem : m ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hm)
    have hle : Mm m ≤ ∑ r ∈ Finset.range (k + 1), Mm r :=
      Finset.single_le_sum (f := Mm) (fun r _ ↦ hMm_nn r) hmem
    exact ⟨(hMm_bd m t ht_m x).1.trans hle, (hMm_bd m t ht_m x).2.trans hle⟩
  obtain ⟨M_up, hMup_nn, hMup_bd⟩ := hM_all
  obtain ⟨_, hpow_p⟩ := exists_iteratedDeriv_rpow_bounds k (-γ) c C M_up hc_pos hMup_nn
  obtain ⟨K_p, hKp_nn, hKp_bd⟩ := hpow_p hk
  have hpow_a : ∀ i : Fin k, ∃ K_i ≥ 0, ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
      (∀ x, c ≤ f x ∧ f x ≤ C) →
      (∀ m < i.1 + 1, ∀ x, |iteratedDeriv m f x| ≤ M_up) →
      ∀ x, |iteratedDeriv (i.1 + 1) (fun y ↦ f y ^ (-α - 1)) x| ≤
        K_i * ∑ m ∈ Finset.Icc 1 (i.1 + 1), |iteratedDeriv m f x| := fun i ↦
    (exists_iteratedDeriv_rpow_bounds (i.1 + 1) (-α - 1) c C M_up hc_pos hMup_nn).2
      (Nat.succ_pos _)
  choose K_ai hKai_nn hKai_bd using hpow_a
  let C_tot : ℝ := K_p + ∑ i : Fin k, (k.choose (i.1 + 1) : ℝ) * γ * K_ai i * M_up
  have hCtot_nn : 0 ≤ C_tot :=
    add_nonneg hKp_nn (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ.le) (hKai_nn i)) hMup_nn)
  have hf₂_sum_le : ∀ t ∈ Icc t₀ t₁, ∀ x,
      |f₂ (t, x)| ≤ C_tot * ∑ m ∈ Finset.Icc 1 k, |iteratedDeriv m (fun y ↦ v (t, y)) x| := by
    intro t ht_m x
    have hv_sl := contDiff_snd_slice_slab hv_cd ht_m
    have hu_sl := contDiff_snd_slice_slab hu_cd ht_m
    have ha_sl := contDiff_snd_slice_slab ha_cd ht_m
    have hdu_sl : ContDiff ℝ ∞ (deriv (fun q ↦ u (t, q))) := (contDiff_infty_iff_deriv.1 hu_sl).2
    have hp_sl : ContDiff ℝ ∞ (fun y ↦ polytropicPressure γ (v (t, y))) :=
      contDiff_snd_slice_slab (contDiffOn_rpow_of_pos hv_cd hv_pos (-γ)) ht_m
    have hG_eq : iteratedDeriv k (fun y ↦ G (t, y)) x =
        iteratedDeriv k (fun y ↦ a (t, y) * deriv (fun q ↦ u (t, q)) y) x -
          iteratedDeriv k (fun y ↦ polytropicPressure γ (v (t, y))) x :=
      iteratedDeriv_fun_sub ((ha_sl.mul hdu_sl).of_le (by simp)).contDiffAt
        (hp_sl.of_le (by simp)).contDiffAt
    have hmul_eq : iteratedDeriv k (fun y ↦ a (t, y) * deriv (fun q ↦ u (t, q)) y) x =
        a (t, x) * deriv (fun y ↦ z (t, y)) x +
        ∑ i : Fin k, (k.choose (i.1 + 1) : ℝ) *
          iteratedDeriv (i.1 + 1) (fun y ↦ a (t, y)) x *
          iteratedDeriv (k - (i.1 + 1)) (deriv (fun q ↦ u (t, q))) x := by
      rw [iteratedDeriv_fun_mul (ha_sl.of_le (by simp)).contDiffAt
        (hdu_sl.of_le (by simp)).contDiffAt, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
      rw [add_comm]
      congr 1
      · rw [← iteratedDeriv_succ', iteratedDeriv_succ]
      · exact (Fin.sum_univ_eq_sum_range _ _).symm
    have hf₂_eq : f₂ (t, x) =
        (∑ i : Fin k, (k.choose (i.1 + 1) : ℝ) *
          iteratedDeriv (i.1 + 1) (fun y ↦ a (t, y)) x *
          iteratedDeriv (k - (i.1 + 1)) (deriv (fun q ↦ u (t, q))) x) -
        iteratedDeriv k (fun y ↦ polytropicPressure γ (v (t, y))) x := by
      dsimp only [f₂]; rw [hG_eq, hmul_eq]; ring
    rw [hf₂_eq]
    have hterm_p : |iteratedDeriv k (fun y ↦ polytropicPressure γ (v (t, y))) x| ≤
        K_p * ∑ m ∈ Finset.Icc 1 k, |iteratedDeriv m (fun y ↦ v (t, y)) x| :=
      hKp_bd (fun y ↦ v (t, y)) hv_sl (hv_bd t ht_m)
        (fun m hm y ↦ (hMup_bd m hm.le t ht_m y).1) x
    have hterm_a : |∑ i : Fin k, (k.choose (i.1 + 1) : ℝ) *
        iteratedDeriv (i.1 + 1) (fun y ↦ a (t, y)) x *
        iteratedDeriv (k - (i.1 + 1)) (deriv (fun q ↦ u (t, q))) x| ≤
        (∑ i : Fin k, (k.choose (i.1 + 1) : ℝ) * γ * K_ai i * M_up) *
          ∑ m ∈ Finset.Icc 1 k, |iteratedDeriv m (fun y ↦ v (t, y)) x| := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hderiv_a : iteratedDeriv (i.1 + 1) (fun y ↦ a (t, y)) x =
          γ * iteratedDeriv (i.1 + 1) (fun y ↦ v (t, y) ^ (-α - 1)) x :=
        iteratedDeriv_const_mul_field (f := fun y ↦ v (t, y) ^ (-α - 1)) γ
      rw [hderiv_a, ← iteratedDeriv_succ', abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hγ]
      have hai := hKai_bd i (fun y ↦ v (t, y)) hv_sl (hv_bd t ht_m)
        (fun m hm y ↦ (hMup_bd m (by omega) t ht_m y).1) x
      have hsub_sum : ∑ m ∈ Finset.Icc 1 (i.1 + 1), |iteratedDeriv m (fun y ↦ v (t, y)) x| ≤
          ∑ m ∈ Finset.Icc 1 k, |iteratedDeriv m (fun y ↦ v (t, y)) x| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right i.2)
          (fun _ _ _ ↦ abs_nonneg _)
      have hu_bd : |iteratedDeriv (k - (i.1 + 1) + 1) (fun y ↦ u (t, y)) x| ≤ M_up :=
        (hMup_bd (k - (i.1 + 1) + 1) (by omega) t ht_m x).2
      have h1 : |iteratedDeriv (i.1 + 1) (fun y ↦ v (t, y) ^ (-α - 1)) x| ≤
          K_ai i * ∑ m ∈ Finset.Icc 1 k, |iteratedDeriv m (fun y ↦ v (t, y)) x| :=
        hai.trans (mul_le_mul_of_nonneg_left hsub_sum (hKai_nn i))
      have hnn1 : 0 ≤ (k.choose (i.1 + 1) : ℝ) * (γ * (K_ai i *
          ∑ m ∈ Finset.Icc 1 k, |iteratedDeriv m (fun y ↦ v (t, y)) x|)) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hγ.le
          (mul_nonneg (hKai_nn i) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
      calc (k.choose (i.1 + 1) : ℝ) *
            (γ * |iteratedDeriv (i.1 + 1) (fun y ↦ v (t, y) ^ (-α - 1)) x|) *
            |iteratedDeriv (k - (i.1 + 1) + 1) (fun y ↦ u (t, y)) x|
        _ ≤ (k.choose (i.1 + 1) : ℝ) * (γ * (K_ai i *
              ∑ m ∈ Finset.Icc 1 k, |iteratedDeriv m (fun y ↦ v (t, y)) x|)) * M_up :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1 hγ.le) (Nat.cast_nonneg _)) hu_bd
              (abs_nonneg _) hnn1
        _ = (k.choose (i.1 + 1) : ℝ) * γ * K_ai i * M_up *
            ∑ m ∈ Finset.Icc 1 k, |iteratedDeriv m (fun y ↦ v (t, y)) x| := by ring
    calc |(∑ i : Fin k, _) - iteratedDeriv k (fun y ↦ polytropicPressure γ (v (t, y))) x|
      _ ≤ |∑ i : Fin k, _| + |iteratedDeriv k (fun y ↦ polytropicPressure γ (v (t, y))) x| :=
          abs_sub _ _
      _ ≤ _ := add_le_add hterm_a hterm_p
      _ = C_tot * ∑ m ∈ Finset.Icc 1 k, |iteratedDeriv m (fun y ↦ v (t, y)) x| := by
          dsimp only [C_tot]; ring
  let g₂ : ℝ × ℝ → ℝ := fun p ↦
    C_tot * ∑ m ∈ Finset.Icc 1 (k - 1), |iteratedDeriv m (fun y ↦ v (p.1, y)) p.2|
  have hf₂_lin : ∀ t ∈ Icc t₀ t₁, ∀ x, |f₂ (t, x)| ≤ C_tot * |w (t, x)| + g₂ (t, x) := by
    intro t ht_m x
    have hsplit : ∑ m ∈ Finset.Icc 1 k, |iteratedDeriv m (fun y ↦ v (t, y)) x| =
        (∑ m ∈ Finset.Icc 1 (k - 1), |iteratedDeriv m (fun y ↦ v (t, y)) x|) + |w (t, x)| := by
      have hset : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert hnotmem, add_comm]
    have h := hf₂_sum_le t ht_m x
    rw [hsplit] at h
    dsimp only [g₂]; linarith
  let M_f2 : ℝ := C_tot * (k * M_up)
  have hf₂_sup : ∀ t ∈ Icc t₀ t₁, ∀ x, |f₂ (t, x)| ≤ M_f2 := fun t ht_m x ↦ by
    refine (hf₂_sum_le t ht_m x).trans (mul_le_mul_of_nonneg_left ?_ hCtot_nn)
    calc ∑ m ∈ Finset.Icc 1 k, |iteratedDeriv m (fun y ↦ v (t, y)) x|
      _ ≤ ∑ _m ∈ Finset.Icc 1 k, M_up :=
          Finset.sum_le_sum fun m hm ↦ (hMup_bd m (Finset.mem_Icc.1 hm).2 t ht_m x).1
      _ = (Finset.Icc 1 k).card * M_up := by simp
      _ = k * M_up := by simp
  have hprev_l2 : ∀ m : ℕ, m ∈ Finset.Icc 1 (k - 1) →
      ∃ Km ≥ 0, ∀ t ∈ Icc t₀ t₁, MemLp (iteratedDeriv m (fun y ↦ v (t, y))) 2 volume ∧
        (∫ x : ℝ, iteratedDeriv m (fun y ↦ v (t, y)) x ^ 2) ≤ Km := by
    intro m hm
    have hm_ge : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    have hm_lt : m < k := by have := (Finset.mem_Icc.1 hm).2; omega
    obtain ⟨Km, hKm_nn, hKm_bd⟩ := ih m hm_lt hm_ge
    refine ⟨Km, hKm_nn, fun t ht_m ↦ ?_⟩
    obtain ⟨hv2, hu2, hle⟩ := hKm_bd t ht_m
    refine ⟨hv2, (integral_mono hv2.integrable_sq
      (hv2.integrable_sq.add hu2.integrable_sq) fun _ ↦
        le_add_of_nonneg_right (sq_nonneg _)).trans hle⟩
  have hg₂_l2 : ∃ B_g2 ≥ 0, ∀ t ∈ Icc t₀ t₁,
      MemLp (fun x ↦ g₂ (t, x)) 2 volume ∧ (∫ x : ℝ, g₂ (t, x) ^ 2) ≤ B_g2 := by
    have haux : ∀ m : Fin (k - 1), ∃ Km ≥ 0, ∀ t ∈ Icc t₀ t₁,
        MemLp (iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y))) 2 volume ∧
        (∫ x : ℝ, iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x ^ 2) ≤ Km := fun m ↦
      hprev_l2 (m.1 + 1) (Finset.mem_Icc.2 ⟨Nat.succ_pos _, by omega⟩)
    choose Km hKm_nn hKm_bd using haux
    let B_g2 : ℝ := C_tot ^ 2 * (k - 1 : ℕ) * ∑ m : Fin (k - 1), Km m
    have hBg2_nn : 0 ≤ B_g2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun m _ ↦ hKm_nn m)
    refine ⟨B_g2, hBg2_nn, fun t ht_m ↦ ?_⟩
    have hmem_fin : ∀ s : Finset (Fin (k - 1)),
        MemLp (fun x ↦ ∑ m ∈ s, |iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x|) 2 volume := by
      intro s
      refine Finset.induction_on s ?_ fun a s' ha ihs ↦ ?_
      · simp
      · have heq : (fun x ↦ ∑ m ∈ insert a s', |iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x|) =
            fun x ↦ |iteratedDeriv (a.1 + 1) (fun y ↦ v (t, y)) x| +
              ∑ m ∈ s', |iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x| := by
          ext x; exact Finset.sum_insert ha
        rw [heq]
        exact (hKm_bd a t ht_m).1.norm.add ihs
    have hmem_sum := hmem_fin Finset.univ
    have hg₂_eq : (fun x ↦ g₂ (t, x)) =
        fun x ↦ C_tot * ∑ m : Fin (k - 1), |iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x| := by
      ext x; dsimp only [g₂]; congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ |iteratedDeriv (i + 1) (fun y ↦ v (t, y)) x|) (k - 1)]
      refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro b hb
        simp only [Finset.mem_range] at hb
        exact ⟨b + 1, Finset.mem_Icc.2 ⟨Nat.succ_pos _, by omega⟩, by omega⟩
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1]
    have hg₂_mem : MemLp (fun x ↦ g₂ (t, x)) 2 volume := by
      rw [hg₂_eq]; exact hmem_sum.const_mul C_tot
    refine ⟨hg₂_mem, ?_⟩
    have hcs_gen : ∀ (s : Finset (Fin (k - 1))) (f : Fin (k - 1) → ℝ),
        (∑ m ∈ s, f m) ^ 2 ≤ (s.card : ℝ) * ∑ m ∈ s, f m ^ 2 := by
      intro s f
      refine Finset.induction_on s (by simp) fun a s' ha ihs ↦ ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
        Nat.cast_add, Nat.cast_one]
      have hcross : 2 * f a * ∑ m ∈ s', f m ≤ (s'.card : ℝ) * f a ^ 2 + ∑ m ∈ s', f m ^ 2 := by
        calc 2 * f a * ∑ m ∈ s', f m
          _ = ∑ m ∈ s', 2 * f a * f m := by rw [Finset.mul_sum]
          _ ≤ ∑ m ∈ s', (f a ^ 2 + f m ^ 2) := Finset.sum_le_sum fun m _ ↦ by
              have hr : 2 * f a * f m + (f a - f m) ^ 2 = f a ^ 2 + f m ^ 2 := by ring
              linarith [sq_nonneg (f a - f m)]
          _ = (s'.card : ℝ) * f a ^ 2 + ∑ m ∈ s', f m ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hr1 : (f a + ∑ m ∈ s', f m) ^ 2 = f a ^ 2 + 2 * f a * (∑ m ∈ s', f m) +
          (∑ m ∈ s', f m) ^ 2 := by ring
      have hr2 : ((s'.card : ℝ) + 1) * (f a ^ 2 + ∑ m ∈ s', f m ^ 2) =
          f a ^ 2 + ((s'.card : ℝ) * f a ^ 2 + ∑ m ∈ s', f m ^ 2) +
            (s'.card : ℝ) * ∑ m ∈ s', f m ^ 2 := by ring
      linarith
    have hcs_fin : ∀ x : ℝ, g₂ (t, x) ^ 2 ≤
        C_tot ^ 2 * (k - 1 : ℕ) * ∑ m : Fin (k - 1),
          iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x ^ 2 := by
      intro x
      rw [congrFun hg₂_eq x, mul_pow]
      have hsq := hcs_gen Finset.univ
        (fun m : Fin (k - 1) ↦ |iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg C_tot)
      linarith
    have hint_fin : ∀ s : Finset (Fin (k - 1)),
        Integrable (fun x ↦ ∑ m ∈ s, iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x ^ 2) volume ∧
        (∫ x : ℝ, ∑ m ∈ s, iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x ^ 2) =
          ∑ m ∈ s, ∫ x : ℝ, iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x ^ 2 := by
      intro s
      refine Finset.induction_on s (by simp) fun a s' ha ihs ↦ ?_
      have heq : (fun x ↦ ∑ m ∈ insert a s', iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x ^ 2) =
          fun x ↦ iteratedDeriv (a.1 + 1) (fun y ↦ v (t, y)) x ^ 2 +
            ∑ m ∈ s', iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x ^ 2 := by
        ext x; exact Finset.sum_insert ha
      have ha_int : Integrable (fun x ↦ iteratedDeriv (a.1 + 1) (fun y ↦ v (t, y)) x ^ 2) volume :=
        (hKm_bd a t ht_m).1.integrable_sq
      refine ⟨heq ▸ ha_int.add ihs.1, ?_⟩
      rw [heq, integral_add ha_int ihs.1, ihs.2, Finset.sum_insert ha]
    have hint_rhs : Integrable (fun x ↦ C_tot ^ 2 * (k - 1 : ℕ) * ∑ m : Fin (k - 1),
        iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x ^ 2) volume :=
      (hint_fin Finset.univ).1.const_mul _
    calc (∫ x : ℝ, g₂ (t, x) ^ 2)
      _ ≤ ∫ x : ℝ, C_tot ^ 2 * (k - 1 : ℕ) * ∑ m : Fin (k - 1),
            iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x ^ 2 :=
          integral_mono hg₂_mem.integrable_sq hint_rhs hcs_fin
      _ = C_tot ^ 2 * (k - 1 : ℕ) * ∑ m : Fin (k - 1),
            ∫ x : ℝ, iteratedDeriv (m.1 + 1) (fun y ↦ v (t, y)) x ^ 2 := by
          rw [integral_const_mul, (hint_fin Finset.univ).2]
      _ ≤ B_g2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ ↦ (hKm_bd m t ht_m).2) (by positivity)
  obtain ⟨B_g2, hBg2_nn, hBg2_bd⟩ := hg₂_l2
  exact cutoff_energy_l2_propagation ht hlam_pos hMa_nn hMk_nn (by positivity) hCtot_nn
    le_rfl le_rfl hBg2_nn hw_cd hz_cd ha_cd contDiffOn_const hf₂_cd contDiffOn_const
    hdt_w hdt_z ha_bd hMk_bd hf₂_sup hf₂_lin
    (fun _ _ ↦ ⟨MemLp.zero, by simp⟩) (fun _ _ ↦ ⟨MemLp.zero, by simp⟩) hBg2_bd
    (hd_init k hk).1 (hd_init k hk).2

end CutoffEnergyPropagation

end CompressibleNavierStokes

end
