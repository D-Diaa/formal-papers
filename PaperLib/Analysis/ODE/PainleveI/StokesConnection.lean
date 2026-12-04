/-
Copyright (c) 2026 PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Formalization Team
-/
module

public import PaperLib.Analysis.PainleveI.Defs
import PaperLib.Analysis.ODE.PainleveI.SaddlePerturbation
import PaperLib.Analysis.ODE.PainleveI.SaddleVolterra
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Saddle-Point Stokes Connection Formula and Exact Evaluation of $c_{\mathrm{PI}}$

Combining the keyhole Cauchy dispersion relation (`exists_tritronquee_dispersion`), the exact
Wronskian jump along the positive real axis (`tritronquee_wronskian_jump`), and the saddle-ray
Volterra perturbation formula (`PaperLib.Analysis.ODE.PainleveI.saddleRay_volterra_diff_eval`),
this module evaluates the Stokes
jump amplitude $c$ of Boutroux's tritronquée solution of Painlevé I via steepest-descent
perturbation theory at the turning point $\lambda = s = \sqrt{x/6}$:
$$2 \cdot 24^{1/8} \sqrt{\pi}\, c = -i,$$
and deduces the exact Takei–Joshi–Kitaev–Kapaev constant
$$\mathrm{ODE.painleveIStokesConst} = \frac{\sqrt{15}}{20 \pi^2}.$$

## References

- A. A. Kapaev, *Quasi-linear Stokes phenomenon for the Painlevé first equation*,
  J. Phys. A: Math. Gen. **37** (2004), no. 46, 11149–11167,
  DOI: `10.1088/0305-4470/37/46/005`.
- N. Joshi and A. V. Kitaev, *On Boutroux's tritronquée solutions of the first Painlevé equation*,
  Stud. Appl. Math. **107** (2001), no. 3, 253–291,
  DOI: `10.1111/1467-9590.00187` (MR1854431).
- Y. Takei, *On the connection formula for the first Painlevé equation — from the viewpoint of the
  exact WKB analysis*, Sūrikaisekikenkyūsho Kōkyūroku **931** (1995), 70–99.
- S. Garoufalidis, A. Its, A. Kapaev, and M. Mariño, *Asymptotics of the instantons of
  Painlevé I*, Int. Math. Res. Not. IMRN **2012** (2012), no. 3, 561–606,
  DOI: `10.1093/imrn/rnr029`.
-/

public section

namespace PaperLib.Analysis.PainleveI

open Filter Topology MeasureTheory Set

section ExactConstant

/-- Asymptotic limits of the leading saddle-point combination `L_of` and the scaled perturbation
radius `e^(ξ(x)) * D_of x` along the positive real axis. -/
private lemma stokesConnection_L_D_tendsto {y₁ y₂ yp₁ yp₂ : ℝ → ℂ} {c : ℂ}
    (hc_lim : Tendsto (fun x : ℝ ↦ ((x ^ (1 / 8 : ℝ) : ℝ) : ℂ) *
        Complex.exp (ODE.boutrouxVar x : ℂ) * (y₁ x - y₂ x)) atTop (𝓝 c))
    (hcd_lim : Tendsto (fun x : ℝ ↦ ((x ^ (-(1 / 8 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (ODE.boutrouxVar x : ℂ) * (yp₁ x - yp₂ x))
        atTop (𝓝 (-(ODE.boutrouxScale : ℂ) * c))) :
    Tendsto (fun x : ℝ ↦
        ((Real.exp (ODE.boutrouxVar x) * Real.sqrt Real.pi /
          (12 * Real.sqrt (x / 6)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          (((2 * Real.sqrt (3 * Real.sqrt (x / 6)) : ℝ) : ℂ) * (y₁ x - y₂ x) - (yp₁ x - yp₂ x)))
      atTop (𝓝 (((2 * (24 : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt Real.pi : ℝ) : ℂ) * c)) ∧
    Tendsto (fun x : ℝ ↦ Real.exp (ODE.boutrouxVar x) *
        (‖y₁ x - y₂ x‖ + ‖yp₁ x - yp₂ x‖ / Real.sqrt (Real.sqrt (x / 6))))
      atTop (𝓝 0) := by
  let s_of : ℝ → ℝ := fun x ↦ Real.sqrt (x / 6)
  constructor
  · have h1 := hc_lim.const_mul ((Real.sqrt Real.pi * (24 : ℝ) ^ (1 / 8 : ℝ) : ℝ) : ℂ)
    have h2 := hcd_lim.const_mul ((Real.sqrt Real.pi / (24 : ℝ) ^ (1 / 8 : ℝ) : ℝ) : ℂ)
    have hsub := h1.sub h2
    have hlim_eq : ((Real.sqrt Real.pi * (24 : ℝ) ^ (1 / 8 : ℝ) : ℝ) : ℂ) * c -
        ((Real.sqrt Real.pi / (24 : ℝ) ^ (1 / 8 : ℝ) : ℝ) : ℂ) *
          (-(ODE.boutrouxScale : ℂ) * c) =
        ((2 * (24 : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt Real.pi : ℝ) : ℂ) * c := by
      rw [ODE.boutrouxScale_def]
      have hreal : Real.sqrt Real.pi * (24 : ℝ) ^ (1 / 8 : ℝ) +
          Real.sqrt Real.pi / (24 : ℝ) ^ (1 / 8 : ℝ) * (24 : ℝ) ^ (1 / 4 : ℝ) =
          2 * (24 : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt Real.pi := by
        have h24 : (24 : ℝ) ^ (1 / 4 : ℝ) =
            (24 : ℝ) ^ (1 / 8 : ℝ) * (24 : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add (by norm_num)]; norm_num
        rw [h24]
        field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 24) _).ne']
        ring
      have hc_eq : ((Real.sqrt Real.pi * (24 : ℝ) ^ (1 / 8 : ℝ) : ℝ) : ℂ) * c -
          ((Real.sqrt Real.pi / (24 : ℝ) ^ (1 / 8 : ℝ) : ℝ) : ℂ) *
            (-(((24 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * c) =
          (((Real.sqrt Real.pi * (24 : ℝ) ^ (1 / 8 : ℝ) +
            Real.sqrt Real.pi / (24 : ℝ) ^ (1 / 8 : ℝ) *
              (24 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) * c := by
        push_cast; ring
      rw [hc_eq, hreal]
    rw [hlim_eq] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h12s_eq : (12 * s_of x) ^ (1 / 4 : ℝ) =
        (24 : ℝ) ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) := by
      have h12 : 12 * s_of x = (24 * x) ^ (1 / 2 : ℝ) := by
        dsimp [s_of]
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 12 * Real.sqrt (x / 6))]
        congr 1; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [h12, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num, Real.mul_rpow (by norm_num) hx.le]
    have h2sq_eq : 2 * Real.sqrt (3 * s_of x) =
        (24 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      have h1 : 2 * Real.sqrt (3 * s_of x) = (12 * s_of x) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow,
          ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (3 * s_of x))]
        congr 1; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h2 : (12 * s_of x) ^ (1 / 2 : ℝ) = ((12 * s_of x) ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [h1, h2, h12s_eq, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    have hcoef1 : Real.sqrt Real.pi * (24 : ℝ) ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) =
        Real.sqrt Real.pi / (12 * s_of x) ^ (1 / 4 : ℝ) * (2 * Real.sqrt (3 * s_of x)) := by
      rw [h12s_eq, h2sq_eq]
      have h24 : (24 : ℝ) ^ (1 / 4 : ℝ) =
          (24 : ℝ) ^ (1 / 8 : ℝ) * (24 : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      have hx14 : x ^ (1 / 4 : ℝ) = x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hx]; norm_num
      rw [h24, hx14]
      field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 24) _).ne',
        (Real.rpow_pos_of_pos hx _).ne']
    have hcoef2 : Real.sqrt Real.pi / (24 : ℝ) ^ (1 / 8 : ℝ) * x ^ (-(1 / 8 : ℝ)) =
        Real.sqrt Real.pi / (12 * s_of x) ^ (1 / 4 : ℝ) := by
      rw [h12s_eq, Real.rpow_neg hx.le]; ring
    rw [← Complex.ofReal_exp]
    have hsplit_c :
        (((Real.exp (ODE.boutrouxVar x) * Real.sqrt Real.pi /
            (12 * s_of x) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
          (((2 * Real.sqrt (3 * s_of x) : ℝ) : ℂ) * (y₁ x - y₂ x) - (yp₁ x - yp₂ x)) =
        (((Real.exp (ODE.boutrouxVar x) *
            (Real.sqrt Real.pi / (12 * s_of x) ^ (1 / 4 : ℝ) *
              (2 * Real.sqrt (3 * s_of x))) : ℝ) : ℂ)) * (y₁ x - y₂ x) -
        (((Real.exp (ODE.boutrouxVar x) *
            (Real.sqrt Real.pi / (12 * s_of x) ^ (1 / 4 : ℝ)) : ℝ) : ℂ)) * (yp₁ x - yp₂ x) := by
      push_cast; ring
    change _ = (((Real.exp (ODE.boutrouxVar x) * Real.sqrt Real.pi /
        (12 * s_of x) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
      (((2 * Real.sqrt (3 * s_of x) : ℝ) : ℂ) * (y₁ x - y₂ x) - (yp₁ x - yp₂ x))
    rw [hsplit_c, ← hcoef1, ← hcoef2]
    push_cast; ring
  · have hinv18 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)
    have ht1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 8 : ℝ)) *
        ‖((x ^ (1 / 8 : ℝ) : ℝ) : ℂ) * Complex.exp (ODE.boutrouxVar x : ℂ) *
          (y₁ x - y₂ x)‖) atTop (𝓝 0) := by
      simpa using hinv18.mul hc_lim.norm
    have ht2 : Tendsto (fun x : ℝ ↦ ((6 : ℝ) ^ (1 / 4 : ℝ) * x ^ (-(1 / 8 : ℝ))) *
        ‖((x ^ (-(1 / 8 : ℝ)) : ℝ) : ℂ) * Complex.exp (ODE.boutrouxVar x : ℂ) *
          (yp₁ x - yp₂ x)‖) atTop (𝓝 0) := by
      simpa using (hinv18.const_mul ((6 : ℝ) ^ (1 / 4 : ℝ))).mul hcd_lim.norm
    have hsum := ht1.add ht2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hnorm_e : ‖Complex.exp (ODE.boutrouxVar x : ℂ)‖ = Real.exp (ODE.boutrouxVar x) := by
      rw [Complex.norm_exp, Complex.ofReal_re]
    have h1 : x ^ (-(1 / 8 : ℝ)) *
        ‖((x ^ (1 / 8 : ℝ) : ℝ) : ℂ) * Complex.exp (ODE.boutrouxVar x : ℂ) * (y₁ x - y₂ x)‖ =
        Real.exp (ODE.boutrouxVar x) * ‖y₁ x - y₂ x‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hnorm_e,
        ← mul_assoc, ← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]
    have hsq_s : Real.sqrt (s_of x) = x ^ (1 / 4 : ℝ) / (6 : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [s_of]
      rw [Real.sqrt_div hx.le, Real.sqrt_div (by positivity), Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : ((6 : ℝ) ^ (1 / 4 : ℝ) * x ^ (-(1 / 8 : ℝ))) *
        ‖((x ^ (-(1 / 8 : ℝ)) : ℝ) : ℂ) * Complex.exp (ODE.boutrouxVar x : ℂ) *
          (yp₁ x - yp₂ x)‖ =
        Real.exp (ODE.boutrouxVar x) * (‖yp₁ x - yp₂ x‖ / Real.sqrt (s_of x)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hnorm_e,
        hsq_s]
      have hx14 : x ^ (-(1 / 8 : ℝ)) * x ^ (-(1 / 8 : ℝ)) = (x ^ (1 / 4 : ℝ))⁻¹ := by
        rw [← Real.rpow_add hx, show -(1 / 8 : ℝ) + -(1 / 8) = -(1 / 4) by norm_num,
          Real.rpow_neg hx.le]
      calc (6 : ℝ) ^ (1 / 4 : ℝ) * x ^ (-(1 / 8 : ℝ)) *
            (x ^ (-(1 / 8 : ℝ)) * Real.exp (ODE.boutrouxVar x) * ‖yp₁ x - yp₂ x‖)
        _ = Real.exp (ODE.boutrouxVar x) * ‖yp₁ x - yp₂ x‖ *
              ((6 : ℝ) ^ (1 / 4 : ℝ) * (x ^ (-(1 / 8 : ℝ)) * x ^ (-(1 / 8 : ℝ)))) := by ring
        _ = Real.exp (ODE.boutrouxVar x) * ‖yp₁ x - yp₂ x‖ *
              ((6 : ℝ) ^ (1 / 4 : ℝ) * (x ^ (1 / 4 : ℝ))⁻¹) := by rw [hx14]
        _ = Real.exp (ODE.boutrouxVar x) *
              (‖yp₁ x - yp₂ x‖ / (x ^ (1 / 4 : ℝ) / (6 : ℝ) ^ (1 / 4 : ℝ))) := by
            field_simp [(Real.rpow_pos_of_pos hx _).ne',
              (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) _).ne']
    change _ = Real.exp (ODE.boutrouxVar x) * (‖y₁ x - y₂ x‖ + ‖yp₁ x - yp₂ x‖ / Real.sqrt (s_of x))
    rw [h1, h2]; ring

/-- Scalar Volterra perturbation bounds at $s \ge 1000^8$ with cutoff $R = s^{-1/8}$. -/
private lemma stokesConnection_volterra_constants {s : ℝ} (hs_ge : (1000 : ℝ) ^ 8 ≤ s) :
    let R : ℝ := s ^ (-(1 / 8 : ℝ))
    1 / s ^ 2 ≤ 1 / 80 ∧
    (4 * Real.sqrt (2 * s) * (1 / s ^ 2) + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s) ^ 2 ≤
      (1 / 40 : ℝ) * Real.sqrt s ∧
    8 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) * (1 / s ^ 2) ≤ 1 ∧
    3 * (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) ^ 2 *
      (170 / s ^ (1 / 4 : ℝ)) ≤ 1 / 2 ∧
    R * (40 * R ^ 2 / Real.sqrt s +
      (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * (1 / s ^ 2) +
      3 * (1 / s) / Real.sqrt s) ≤ 1 ∧
    340 * ((20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
      90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (24 / s) +
      (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
        (24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
          (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) +
        3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
          90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2))) * 2) / s ^ (1 / 4 : ℝ) ≤
      500000 / s ^ (3 / 4 : ℝ) ∧
    (24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
        (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) * 2 +
      3 * (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
        (340 * ((20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
          90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (24 / s) +
          (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
            (24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
              (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) +
            3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
              90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2))) * 2) / s ^ (1 / 4 : ℝ)) +
      3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
        90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (64 / s ^ (9 / 8 : ℝ)) +
      3 * (378 * (1 / s ^ 2) / Real.sqrt s + 90 * (1 / s) / s ^ (3 / 2 : ℝ) +
        25 / (2 * s ^ 2))) * (10 / s ^ (1 / 4 : ℝ)) + 10800 / s +
      10 * Real.sqrt s * R ^ 2 * (40 * R ^ 2 / Real.sqrt s +
        (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * (1 / s ^ 2) + 3 * (1 / s) / Real.sqrt s) +
      32000 / (Real.sqrt s * R ^ 3) ≤ 40 := by
  dsimp only
  set R : ℝ := s ^ (-(1 / 8 : ℝ))
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
  have hs1 : 1 ≤ s := le_trans (by norm_num) hs_ge
  have hs_num : (1000000000000000000000000 : ℝ) ≤ s := by norm_num at hs_ge; exact hs_ge
  have hs18 : (1000 : ℝ) ≤ s ^ (1 / 8 : ℝ) := by
    have h1 : ((1000 : ℝ) ^ 8) ^ (1 / 8 : ℝ) ≤ s ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hs_ge (by positivity)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h1
  have hs14_ge : (1000 : ℝ) ≤ s ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hs1 (show (1 / 8 : ℝ) ≤ 1 / 4 by norm_num)
    linarith only [hs18, h]
  have hs100 : (100 : ℝ) ≤ s := le_trans (by norm_num) hs_ge
  have hs2_ge : s ≤ s ^ 2 := by nlinarith only [hs1]
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hsq_ge : (10 : ℝ) ≤ Real.sqrt s :=
    (Real.le_sqrt (by norm_num) hs_pos.le).mpr (by linarith only [hs100])
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt s := by linarith only [hsq_ge]
  have hsq_le : Real.sqrt s ≤ s := (Real.sqrt_le_left hs_pos.le).mpr (by nlinarith only [hs1])
  have hsq_div : Real.sqrt s / s = 1 / Real.sqrt s := by
    rw [div_eq_div_iff hs_pos.ne' hsq_pos.ne', one_mul, Real.mul_self_sqrt hs_pos.le]
  have h2s_le : Real.sqrt (2 * s) ≤ 2 * Real.sqrt s := by
    rw [Real.sqrt_mul (by norm_num)]
    nlinarith only [(Real.sqrt_le_left (by norm_num)).mpr (by norm_num : (2 : ℝ) ≤ 2 ^ 2),
      hsq_pos]
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hs_pos _
  have hR_le_th : R ≤ 1 / 1000 := by
    dsimp [R]; rw [Real.rpow_neg hs_pos.le]
    exact (inv_anti₀ (by norm_num) hs18).trans_eq (one_div _).symm
  have hR_le1 : R ≤ 1 := le_trans hR_le_th (by norm_num)
  have hρy_le : 1 / s ^ 2 ≤ 1 / 80 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hs_num, hs2_ge]
  have h4s_le : 4 * Real.sqrt (2 * s) * (1 / s ^ 2) ≤ 8 / s := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h2s_le.trans (mul_le_mul_of_nonneg_left hsq_le (by norm_num)))
      (by norm_num : (0 : ℝ) ≤ 4)) (by positivity : 0 ≤ 1 / s ^ 2)
    exact h1.trans_eq (by field_simp [hs_pos.ne']; ring)
  have h1s_sq : (1 / s : ℝ) / Real.sqrt s ≤ 1 / s := div_le_self (by positivity) hsq_ge1
  have h32_ypp : (3 / 2 : ℝ) * (1 / s) / Real.sqrt s ≤ (3 / 2 : ℝ) / s := by
    rw [show (3 / 2 : ℝ) * (1 / s) / Real.sqrt s = (3 / 2 : ℝ) * ((1 / s) / Real.sqrt s) by ring]
    exact (mul_le_mul_of_nonneg_left h1s_sq (by norm_num)).trans_eq (by ring)
  have hc₀ : (4 * Real.sqrt (2 * s) * (1 / s ^ 2) + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s) ^ 2 ≤
      (1 / 40 : ℝ) * Real.sqrt s := by
    have h19 : (19 : ℝ) / (2 * s) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hs_num]
    have hval : 4 * Real.sqrt (2 * s) * (1 / s ^ 2) + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s ≤
        1 / 2 := by
      linarith only [h4s_le, h32_ypp, h19,
        (show (19 : ℝ) / (2 * s) = 8 / s + (3 / 2 : ℝ) / s by ring)]
    nlinarith only [hval, hsq_ge, show 0 ≤ 4 * Real.sqrt (2 * s) * (1 / s ^ 2) +
      (3 / 2 : ℝ) * (1 / s) / Real.sqrt s by positivity]
  have hηφ_le : 3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2) ≤ 111 / s := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le
      (by norm_num : (0 : ℝ) ≤ 108)) (by positivity : 0 ≤ 1 / s ^ 2)
    rw [show 108 * s * (1 / s ^ 2) = 108 / s by field_simp [hs_pos.ne']] at h1
    have h2 : 3 * (1 / s) / Real.sqrt s ≤ 3 / s := by
      rw [show 3 * (1 / s) / Real.sqrt s = 3 * ((1 / s) / Real.sqrt s) by ring]
      exact (mul_le_mul_of_nonneg_left h1s_sq (by norm_num)).trans_eq (by ring)
    linarith only [h1, h2, show (111 : ℝ) / s = 3 / s + 108 / s by ring]
  have hΔ : 8 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) * (1 / s ^ 2) ≤
      1 := by
    have h1 : 1 / s ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hs1]
    have h2 : 8 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) * (1 / s ^ 2) ≤
        888 / s := (mul_le_mul (mul_le_mul_of_nonneg_left hηφ_le (by norm_num : (0 : ℝ) ≤ 8)) h1
      (by positivity) (by positivity)).trans_eq (by ring)
    exact le_trans h2 (by rw [div_le_one hs_pos]; linarith only [hs_num])
  have hQ₀_le : 1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s) ≤ 4 / s := by
    linarith only [h32_ypp, show 4 / s - (1 / s + (3 / 2 : ℝ) / s + 5 / (4 * s)) = 1 / (4 * s) by
      ring, show (0 : ℝ) ≤ 1 / (4 * s) by positivity]
  have hcontr : 3 * (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) ^ 2 *
      (170 / s ^ (1 / 4 : ℝ)) ≤ 1 / 2 := by
    have hs14_1 : 1 ≤ s ^ (1 / 4 : ℝ) := by linarith only [hs14_ge]
    have h1 : 3 * (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) ^ 2 *
        (170 / s ^ (1 / 4 : ℝ)) ≤ 8160 / s ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQ₀_le 2)
        (by norm_num : (0 : ℝ) ≤ 3)) (div_le_self (by norm_num) hs14_1) (by positivity)
        (by positivity)).trans_eq (by ring)
    have h2 : 8160 / s ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hs_num, hs2_ge]
    exact le_trans h1 h2
  have hR2 : R ^ 2 = s ^ (-(1 / 4 : ℝ)) := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
  have hR3 : R ^ 3 = s ^ (-(3 / 8 : ℝ)) := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
  have hRsq_le : 80 * R / Real.sqrt s * (1 / s ^ 2) + 8 * Real.sqrt (2 * s) * (1 / s ^ 2) +
      3 * (1 / s) / Real.sqrt s ≤ 100 / s := by
    have h1 : 80 * R / Real.sqrt s * (1 / s ^ 2) ≤ 80 / s := by
      have hRsq : R / Real.sqrt s ≤ 1 := by
        rw [div_le_one hsq_pos]; linarith only [hR_le1, hsq_ge1]
      have h1s : 1 / s ^ 2 ≤ 1 / s := div_le_div_of_nonneg_left (by norm_num) hs_pos hs2_ge
      rw [show 80 * R / Real.sqrt s * (1 / s ^ 2) = 80 * (R / Real.sqrt s) * (1 / s ^ 2) by ring]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hRsq (by norm_num)) h1s (by positivity)
        (by positivity)).trans_eq (by ring)
    have h2 : 8 * Real.sqrt (2 * s) * (1 / s ^ 2) ≤ 16 / s :=
      (show 8 * Real.sqrt (2 * s) * (1 / s ^ 2) = 2 * (4 * Real.sqrt (2 * s) * (1 / s ^ 2)) by
        ring).trans_le ((mul_le_mul_of_nonneg_left h4s_le (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
          (by ring))
    have h3 : 3 * (1 / s) / Real.sqrt s ≤ 3 / s := by
      rw [show 3 * (1 / s) / Real.sqrt s = 3 * ((1 / s) / Real.sqrt s) by ring]
      exact (mul_le_mul_of_nonneg_left h1s_sq (by norm_num)).trans_eq (by ring)
    linarith only [h1, h2, h3, show (100 : ℝ) / s - (80 / s + 16 / s + 3 / s) = 1 / s by ring,
      show (0 : ℝ) ≤ 1 / s by positivity]
  have hH_inner : 40 * R ^ 2 / Real.sqrt s +
      (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * (1 / s ^ 2) +
      3 * (1 / s) / Real.sqrt s ≤ 1 := by
    have hsq160 : (160 : ℝ) ≤ Real.sqrt s :=
      (Real.le_sqrt (by norm_num) hs_pos.le).mpr (by linarith only [hs_num])
    have ha : 40 * R ^ 2 / Real.sqrt s ≤ 1 / 2 := by
      have h1 : 40 * R ^ 2 / Real.sqrt s ≤ 40 / Real.sqrt s := by
        gcongr; nlinarith only [hR_le1, hR_pos]
      have h2 : 40 / Real.sqrt s ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hsq_pos (by norm_num)]; linarith only [hsq160]
      exact le_trans h1 h2
    have hb : 100 / s ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith only [hs_num]
    linarith only [ha, hb, hRsq_le]
  have hH : R * (40 * R ^ 2 / Real.sqrt s +
      (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * (1 / s ^ 2) +
      3 * (1 / s) / Real.sqrt s) ≤ 1 :=
    (mul_le_mul hR_le1 hH_inner (by positivity) (by norm_num)).trans_eq (one_mul 1)
  have hs32_ge1 : (1 : ℝ) ≤ s ^ (3 / 2 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
  have hKq_le : 20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
      90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2) ≤ 21 * Real.sqrt s := by
    have h1 : 18 * (1 / s ^ 2) / Real.sqrt s ≤ 1 / 3 := by
      have ha : 18 * (1 / s ^ 2) / Real.sqrt s ≤ 18 / s ^ 2 :=
        (div_le_self (by positivity) hsq_ge1).trans_eq (by ring)
      have hb : 18 / s ^ 2 ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hs_num, hs2_ge]
      exact le_trans ha hb
    have h2 : 90 * (1 / s) / s ^ (3 / 2 : ℝ) ≤ 1 / 3 := by
      have ha : 90 * (1 / s) / s ^ (3 / 2 : ℝ) ≤ 90 / s :=
        (div_le_self (by positivity) hs32_ge1).trans_eq (by ring)
      have hb : 90 / s ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith only [hs_num]
      exact le_trans ha hb
    have h3 : 25 / (2 * s ^ 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hs_num, hs2_ge]
    linarith only [h1, h2, h3, hsq_ge1]
  have h24_le : 24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
      (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) ≤ Real.sqrt s := by
    have h1 : 24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
        (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) ≤ 10656 / s ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hηφ_le (by norm_num : (0 : ℝ) ≤ 24))
        hQ₀_le (by positivity) (by positivity)).trans_eq (by ring)
    have h2 : 10656 / s ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [hs_num, hs2_ge]
    linarith only [h1, h2, hsq_ge1]
  have hCm2_le : 340 * ((20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
      90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (24 / s) +
      (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
        (24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
          (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) +
        3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
          90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2))) * 2) / s ^ (1 / 4 : ℝ) ≤
      500000 / s ^ (3 / 4 : ℝ) := by
    have ht1 : (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
        90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (24 / s) ≤
        504 / Real.sqrt s := by
      have h1 := mul_le_mul_of_nonneg_right hKq_le (by positivity : 0 ≤ 24 / s)
      rw [show 21 * Real.sqrt s * (24 / s) = 504 * (Real.sqrt s / s) by ring, hsq_div] at h1
      exact h1.trans_eq (by ring)
    have ht2 : (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
        (24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
          (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) +
        3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
          90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2))) * 2 ≤ 512 / Real.sqrt s := by
      have ha : 24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
          (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) +
          3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
            90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) ≤ 64 * Real.sqrt s := by
        linarith only [h24_le, hKq_le]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hQ₀_le ha (by positivity) (by positivity))
        (by norm_num : (0 : ℝ) ≤ 2)
      rw [show (4 / s) * (64 * Real.sqrt s) * 2 = 512 * (Real.sqrt s / s) by ring, hsq_div] at h1
      exact h1.trans_eq (by ring)
    have hs34 : Real.sqrt s * s ^ (1 / 4 : ℝ) = s ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos]; norm_num
    have hsum := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2)
      (by norm_num : (0 : ℝ) ≤ 340)) (by positivity : 0 ≤ s ^ (1 / 4 : ℝ))
    rw [show 340 * (504 / Real.sqrt s + 512 / Real.sqrt s) / s ^ (1 / 4 : ℝ) =
      345440 / (Real.sqrt s * s ^ (1 / 4 : ℝ)) by ring, hs34] at hsum
    exact le_trans hsum (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hCm1_le : (24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
        (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) * 2 +
      3 * (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
        (340 * ((20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
          90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (24 / s) +
          (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
            (24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
              (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) +
            3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
              90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2))) * 2) / s ^ (1 / 4 : ℝ)) +
      3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
        90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (64 / s ^ (9 / 8 : ℝ)) +
      3 * (378 * (1 / s ^ 2) / Real.sqrt s + 90 * (1 / s) / s ^ (3 / 2 : ℝ) +
        25 / (2 * s ^ 2))) * (10 / s ^ (1 / 4 : ℝ)) + 10800 / s +
      10 * Real.sqrt s * R ^ 2 * (40 * R ^ 2 / Real.sqrt s +
        (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * (1 / s ^ 2) + 3 * (1 / s) / Real.sqrt s) +
      32000 / (Real.sqrt s * R ^ 3) ≤ 40 := by
    have h_a1_1 : 24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
        (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) * 2 ≤ 1 := by
      have h1 : 24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
          (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) * 2 ≤ 21312 / s ^ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hηφ_le
          (by norm_num : (0 : ℝ) ≤ 24)) hQ₀_le (by positivity) (by positivity))
          (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
      exact le_trans h1 (by rw [div_le_one (by positivity)]; linarith only [hs_num, hs2_ge])
    have h_a2 : 3 * (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
        (340 * ((20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
          90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (24 / s) +
          (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
            (24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
              (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) +
            3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
              90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2))) * 2) / s ^ (1 / 4 : ℝ)) ≤ 1 := by
      have hs34_1 : (1 : ℝ) ≤ s ^ (3 / 4 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
      have h1 : 3 * (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
          (340 * ((20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
            90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (24 / s) +
            (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
              (24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
                (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) +
              3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
                90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2))) * 2) /
            s ^ (1 / 4 : ℝ)) ≤ 6000000 / (s * s ^ (3 / 4 : ℝ)) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hQ₀_le (by norm_num : (0 : ℝ) ≤ 3))
          hCm2_le (by positivity) (by positivity)).trans_eq (by ring)
      have h2 : 6000000 / (s * s ^ (3 / 4 : ℝ)) ≤ 6000000 / s :=
        div_le_div_of_nonneg_left (by norm_num) hs_pos (le_mul_of_one_le_right hs_pos.le hs34_1)
      exact le_trans h1 (le_trans h2 (by rw [div_le_one hs_pos]; linarith only [hs_num]))
    have h_a3 : 3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
        90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (64 / s ^ (9 / 8 : ℝ)) ≤ 1 := by
      have hs98 : s ≤ s ^ (9 / 8 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one s]
        exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
      have h64 : 64 / s ^ (9 / 8 : ℝ) ≤ 64 / s :=
        div_le_div_of_nonneg_left (by norm_num) hs_pos hs98
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hKq_le (by norm_num : (0 : ℝ) ≤ 3)) h64
        (by positivity) (by positivity)
      rw [show 3 * (21 * Real.sqrt s) * (64 / s) = 4032 * (Real.sqrt s / s) by ring, hsq_div] at h1
      have h2 : 4032 * (1 / Real.sqrt s) ≤ 1 := by
        rw [mul_one_div, div_le_one hsq_pos]
        exact (Real.le_sqrt (by norm_num) hs_pos.le).mpr (by linarith only [hs_num])
      exact le_trans h1 h2
    have h_a4 : 3 * (378 * (1 / s ^ 2) / Real.sqrt s + 90 * (1 / s) / s ^ (3 / 2 : ℝ) +
        25 / (2 * s ^ 2)) ≤ 1 := by
      have h1 : 378 * (1 / s ^ 2) / Real.sqrt s ≤ 378 / s :=
        (div_le_self (by positivity) hsq_ge1).trans ((mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by norm_num) hs_pos hs2_ge)
          (by norm_num : (0 : ℝ) ≤ 378)).trans_eq (by ring))
      have h2 : 90 * (1 / s) / s ^ (3 / 2 : ℝ) ≤ 90 / s :=
        (div_le_self (by positivity) hs32_ge1).trans_eq (by ring)
      have h3 : 25 / (2 * s ^ 2) ≤ 13 / s := by
        have ha : 25 / (2 * s ^ 2) ≤ 25 / (2 * s) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hs2_ge])
        linarith only [ha, show 13 / s - 25 / (2 * s) = 1 / (2 * s) by ring,
          show (0 : ℝ) ≤ 1 / (2 * s) by positivity]
      have h4 : 3 * (378 / s + 90 / s + 13 / s) ≤ 1 := by
        rw [show 3 * (378 / s + 90 / s + 13 / s) = 1443 / s by ring, div_le_one hs_pos]
        linarith only [hs_num]
      linarith only [h1, h2, h3, h4]
    have h_part1 : (24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
          (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) * 2 +
        3 * (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
          (340 * ((20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
            90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (24 / s) +
            (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
              (24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
                (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) +
              3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
                90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2))) * 2) / s ^ (1 / 4 : ℝ)) +
        3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
          90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (64 / s ^ (9 / 8 : ℝ)) +
        3 * (378 * (1 / s ^ 2) / Real.sqrt s + 90 * (1 / s) / s ^ (3 / 2 : ℝ) +
          25 / (2 * s ^ 2))) * (10 / s ^ (1 / 4 : ℝ)) ≤ 1 := by
      have hsum4 : 24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
            (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) * 2 +
          3 * (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
            (340 * ((20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
              90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (24 / s) +
              (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) *
                (24 * (3 * (1 / s) / Real.sqrt s + 108 * Real.sqrt s * (1 / s ^ 2)) *
                  (1 / s + (3 / 2 : ℝ) * (1 / s) / Real.sqrt s + 5 / (4 * s)) +
                3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
                  90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2))) * 2) /
              s ^ (1 / 4 : ℝ)) +
          3 * (20 * Real.sqrt s + 18 * (1 / s ^ 2) / Real.sqrt s +
            90 * (1 / s) / s ^ (3 / 2 : ℝ) + 25 / (2 * s ^ 2)) * (64 / s ^ (9 / 8 : ℝ)) +
          3 * (378 * (1 / s ^ 2) / Real.sqrt s + 90 * (1 / s) / s ^ (3 / 2 : ℝ) +
            25 / (2 * s ^ 2)) ≤ 4 := by
        linarith only [h_a1_1, h_a2, h_a3, h_a4]
      have h10 : 10 / s ^ (1 / 4 : ℝ) ≤ 10 / 1000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs14_ge
      exact le_trans (mul_le_mul hsum4 h10 (by positivity) (by norm_num)) (by norm_num)
    have h_part2 : 10800 / s ≤ 1 := by rw [div_le_one hs_pos]; linarith only [hs_num]
    have h_part3 : 10 * Real.sqrt s * R ^ 2 * (40 * R ^ 2 / Real.sqrt s +
        (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * (1 / s ^ 2) +
        3 * (1 / s) / Real.sqrt s) ≤ 1 := by
      have ha : 10 * Real.sqrt s * R ^ 2 * (40 * R ^ 2 / Real.sqrt s) ≤ 1 / 2 := by
        have heq : 10 * Real.sqrt s * R ^ 2 * (40 * R ^ 2 / Real.sqrt s) =
            400 * R * (R ^ 3) := by field_simp [hsq_pos.ne']; ring
        have hR3_1 : R ^ 3 ≤ 1 := pow_le_one₀ hR_pos.le hR_le1
        rw [heq]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hR_le_th (by norm_num)) hR3_1
          (by positivity) (by norm_num)).trans (by norm_num)
      have hb : 10 * Real.sqrt s * R ^ 2 * ((80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) *
          (1 / s ^ 2) + 3 * (1 / s) / Real.sqrt s) ≤ 1 / 2 := by
        have h1 : (80 * R / Real.sqrt s + 8 * Real.sqrt (2 * s)) * (1 / s ^ 2) +
            3 * (1 / s) / Real.sqrt s ≤ 100 / s := by linarith only [hRsq_le]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 10 * Real.sqrt s * R ^ 2)
        have hR2_1 : R ^ 2 ≤ 1 := pow_le_one₀ hR_pos.le hR_le1
        have h3 : 10 * Real.sqrt s * R ^ 2 * (100 / s) ≤ 1000 / Real.sqrt s := by
          have ha1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2_1
            (by positivity : 0 ≤ 10 * Real.sqrt s)) (by positivity : 0 ≤ 100 / s)
          rw [mul_one, show 10 * Real.sqrt s * (100 / s) = 1000 * (Real.sqrt s / s) by ring,
            hsq_div] at ha1
          exact ha1.trans_eq (by ring)
        have h4 : 1000 / Real.sqrt s ≤ 1 / 2 := by
          have h2000 : (2000 : ℝ) ≤ Real.sqrt s :=
            (Real.le_sqrt (by norm_num) hs_pos.le).mpr (by linarith only [hs_num])
          rw [div_le_div_iff₀ hsq_pos (by norm_num)]; linarith only [h2000]
        exact le_trans h2 (le_trans h3 h4)
      rw [mul_add]; linarith only [ha, hb]
    have h_part4 : 32000 / (Real.sqrt s * R ^ 3) ≤ 32 := by
      have hsr : Real.sqrt s * R ^ 3 = s ^ (1 / 8 : ℝ) := by
        rw [hR3, Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos]; norm_num
      rw [hsr]
      exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hs18).trans_eq (by norm_num)
    linarith only [h_part1, h_part2, h_part3, h_part4]
  exact ⟨hρy_le, hc₀, hΔ, hcontr, hH, hCm2_le, hCm1_le⟩

private lemma stokesConnection_volterra_diff_k {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ}
    (hs_ge : (1000 : ℝ) ^ 8 ≤ s) {y₁ y₂ yp₁ yp₂ : ℂ} {m₁ m₂ : ℝ → ℂ × ℂ}
    (hy₁ : ‖y₁ - (s : ℂ)‖ ≤ 1 / s ^ 2) (hy₂ : ‖y₂ - (s : ℂ)‖ ≤ 1 / s ^ 2)
    (hyp₁ : ‖yp₁‖ ≤ 1 / s) (hyp₂ : ‖yp₂‖ ≤ 1 / s)
    (hypp₁ : ‖6 * y₁ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ)‖ ≤ 1 / s)
    (hypp₂ : ‖6 * y₂ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ)‖ ≤ 1 / s)
    (hm₁_i1 : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦ Complex.exp (2 * (laxPhase y₁
      (6 * y₁ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ)) (stokesU k y₁ ((s : ℂ) + (r : ℂ) * stokesDir k))
      ((s : ℂ) + (r : ℂ) * stokesDir k) - laxPhase y₁ (6 * y₁ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ))
      (stokesU k y₁ ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k))) *
      (stokesDir k * laxQPlus y₁ yp₁ (6 * y₁ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ))
        (stokesU k y₁ ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) *
      (m₁ t).2) (Ioi r) ∧ (m₁ r).1 = -∫ t in Ioi r, Complex.exp (2 * (laxPhase y₁
      (6 * y₁ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ)) (stokesU k y₁ ((s : ℂ) + (r : ℂ) * stokesDir k))
      ((s : ℂ) + (r : ℂ) * stokesDir k) - laxPhase y₁ (6 * y₁ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ))
      (stokesU k y₁ ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k))) *
      (stokesDir k * laxQPlus y₁ yp₁ (6 * y₁ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ))
        (stokesU k y₁ ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) *
      (m₁ t).2)
    (hm₂_i1 : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦ Complex.exp (2 * (laxPhase y₂
      (6 * y₂ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ)) (stokesU k y₂ ((s : ℂ) + (r : ℂ) * stokesDir k))
      ((s : ℂ) + (r : ℂ) * stokesDir k) - laxPhase y₂ (6 * y₂ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ))
      (stokesU k y₂ ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k))) *
      (stokesDir k * laxQPlus y₂ yp₂ (6 * y₂ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ))
        (stokesU k y₂ ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) *
      (m₂ t).2) (Ioi r) ∧ (m₂ r).1 = -∫ t in Ioi r, Complex.exp (2 * (laxPhase y₂
      (6 * y₂ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ)) (stokesU k y₂ ((s : ℂ) + (r : ℂ) * stokesDir k))
      ((s : ℂ) + (r : ℂ) * stokesDir k) - laxPhase y₂ (6 * y₂ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ))
      (stokesU k y₂ ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k))) *
      (stokesDir k * laxQPlus y₂ yp₂ (6 * y₂ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ))
        (stokesU k y₂ ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) *
      (m₂ t).2)
    (hm₁_i2 : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦ (stokesDir k * laxQMinus y₁ yp₁
      (6 * y₁ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ)) (stokesU k y₁ ((s : ℂ) + (t : ℂ) * stokesDir k))
      ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₁ t).1) (Ioi r) ∧ (m₁ r).2 = 1 - ∫ t in Ioi r,
      (stokesDir k * laxQMinus y₁ yp₁ (6 * y₁ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ))
        (stokesU k y₁ ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) *
      (m₁ t).1)
    (hm₂_i2 : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t : ℝ ↦ (stokesDir k * laxQMinus y₂ yp₂
      (6 * y₂ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ)) (stokesU k y₂ ((s : ℂ) + (t : ℂ) * stokesDir k))
      ((s : ℂ) + (t : ℂ) * stokesDir k)) * (m₂ t).1) (Ioi r) ∧ (m₂ r).2 = 1 - ∫ t in Ioi r,
      (stokesDir k * laxQMinus y₂ yp₂ (6 * y₂ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ))
        (stokesU k y₂ ((s : ℂ) + (t : ℂ) * stokesDir k)) ((s : ℂ) + (t : ℂ) * stokesDir k)) *
      (m₂ t).1)
    (hm₁_b1 : ∀ r : ℝ, 0 ≤ r → ‖(m₁ r).1‖ ≤ (24 / s) * saddleKernelMajorant s r)
    (hm₁_b2 : ∀ r : ℝ, 0 ≤ r → ‖(m₁ r).2 - 1‖ ≤ 64 / s ^ (9 / 8 : ℝ) ∧ ‖(m₁ r).2‖ ≤ 2)
    (hm₂_b2 : ∀ r : ℝ, 0 ≤ r → ‖(m₂ r).2‖ ≤ 2) :
    (∀ r : ℝ, 0 ≤ r → ‖(m₁ r).2 - (m₂ r).2‖ ≤
      (500000 / s ^ (3 / 4 : ℝ)) * (‖y₁ - y₂‖ + ‖yp₁ - yp₂‖ / Real.sqrt s)) ∧
    ‖(m₁ 0).1 - (m₂ 0).1 - (if k = 0 then (1 : ℂ) else -1) *
        ((Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) *
        (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) - (yp₁ - yp₂))‖ ≤
      40 * (‖y₁ - y₂‖ + ‖yp₁ - yp₂‖ / Real.sqrt s) := by
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
  have hs1 : 1 ≤ s := le_trans (by norm_num) hs_ge
  have hs100 : (100 : ℝ) ≤ s := le_trans (by norm_num) hs_ge
  set R : ℝ := s ^ (-(1 / 8 : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hs_pos _
  have hR_le : R ≤ s := le_trans ((Real.rpow_le_rpow_of_exponent_le hs1
    (by norm_num : -(1 / 8 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero s)) hs1
  obtain ⟨hρy_le, hc₀, hΔ, hcontr, hH, hCm2_le, hCm1_le⟩ :=
    stokesConnection_volterra_constants hs_ge
  have hraw := _root_.PaperLib.Analysis.ODE.PainleveI.saddleRay_volterra_diff_eval
    hk hs100 (x := ((6 * s ^ 2 : ℝ) : ℂ)) (y₁ := y₁) (y₂ := y₂) (yp₁ := yp₁)
    (yp₂ := yp₂) (ρy := 1 / s ^ 2) (ρyp := 1 / s) (ρypp := 1 / s) (C₁ := 24 / s)
    (ε₂ := 64 / s ^ (9 / 8 : ℝ)) (M₂bd := 2) (R := R) (by positivity) hρy_le (by positivity)
    (by positivity) (by positivity) (by positivity) (by norm_num) hR_pos hR_le hc₀ hy₁ hy₂ hyp₁
    hyp₂ hypp₁ hypp₂ hΔ hcontr hH hm₁_i1 hm₂_i1 hm₁_i2 hm₂_i2 hm₁_b1 hm₁_b2 hm₂_b2
  dsimp only at hraw
  have hD_nn : 0 ≤ ‖y₁ - y₂‖ + ‖yp₁ - yp₂‖ / Real.sqrt s := by positivity
  exact ⟨fun r hr ↦ le_trans (hraw.1 r hr) (mul_le_mul_of_nonneg_right hCm2_le hD_nn),
    le_trans hraw.2 (mul_le_mul_of_nonneg_right hCm1_le hD_nn)⟩

/-- Pointwise saddle-point comparison at $x = 6s^2$: given two pairs `(y₁, yp₁)` and `(y₂, yp₂)`
in the saddle neighborhood with unit Wronskian jump `-Complex.I` at $\lambda = s$, the leading
Gaussian linear combination `L` differs from `-Complex.I` by at most `200 * e^(ξ(x)) * D`. -/
private lemma stokesConnection_pointwise_bound {x : ℝ} {y₁ y₂ yp₁ yp₂ : ℂ}
    (hs_ge : (1000 : ℝ) ^ 8 ≤ Real.sqrt (x / 6))
    (hy₁ : ‖y₁ - (Real.sqrt (x / 6) : ℂ)‖ ≤ 1 / (Real.sqrt (x / 6)) ^ 2)
    (hy₂ : ‖y₂ - (Real.sqrt (x / 6) : ℂ)‖ ≤ 1 / (Real.sqrt (x / 6)) ^ 2)
    (hyp₁ : ‖yp₁‖ ≤ 1 / Real.sqrt (x / 6))
    (hyp₂ : ‖yp₂‖ ≤ 1 / Real.sqrt (x / 6))
    (hypp₁ : ‖6 * y₁ ^ 2 - (x : ℂ)‖ ≤ 1 / Real.sqrt (x / 6))
    (hypp₂ : ‖6 * y₂ ^ 2 - (x : ℂ)‖ ≤ 1 / Real.sqrt (x / 6))
    (hjump_s : laxDet (stokesSolution 0 (x : ℂ) y₁ yp₁ (Real.sqrt (x / 6) : ℂ))
        (stokesSolution 2 (x : ℂ) y₁ yp₁ (Real.sqrt (x / 6) : ℂ)) -
      laxDet (stokesSolution 0 (x : ℂ) y₂ yp₂ (Real.sqrt (x / 6) : ℂ))
        (stokesSolution 2 (x : ℂ) y₂ yp₂ (Real.sqrt (x / 6) : ℂ)) = -Complex.I) :
    let s : ℝ := Real.sqrt (x / 6)
    let D : ℝ := ‖y₁ - y₂‖ + ‖yp₁ - yp₂‖ / Real.sqrt s
    let L : ℂ := ((Real.exp (ODE.boutrouxVar x) * Real.sqrt Real.pi /
      (12 * s) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) - (yp₁ - yp₂))
    ‖(-Complex.I) - L‖ ≤ 200 * (Real.exp (ODE.boutrouxVar x) * D) := by
  dsimp only
  set s : ℝ := Real.sqrt (x / 6)
  set D : ℝ := ‖y₁ - y₂‖ + ‖yp₁ - yp₂‖ / Real.sqrt s
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
  have hs1 : 1 ≤ s := le_trans (by norm_num) hs_ge
  have hs_num : (1000000000000000000000000 : ℝ) ≤ s := by norm_num at hs_ge; exact hs_ge
  have hx_nonneg : 0 ≤ x / 6 := by
    by_contra hlt
    push Not at hlt
    have : s = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
    linarith
  have hs_sq : s ^ 2 = x / 6 := Real.sq_sqrt hx_nonneg
  have hx_eq_real : x = 6 * s ^ 2 := by linarith
  have hx_pos : 0 < x := by rw [hx_eq_real]; positivity
  have hx1 : 1 ≤ x := by rw [hx_eq_real]; nlinarith
  have hx_eq : (x : ℂ) = ((6 * s ^ 2 : ℝ) : ℂ) := by exact_mod_cast hx_eq_real
  have hs14_ge : (1000 : ℝ) ≤ s ^ (1 / 4 : ℝ) := by
    have h1 : ((1000 : ℝ) ^ 8) ^ (1 / 8 : ℝ) ≤ s ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hs_ge (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num))
  have hs78_ge : (1000 : ℝ) ^ 7 ≤ s ^ (7 / 8 : ℝ) := by
    have h1 : ((1000 : ℝ) ^ 8) ^ (7 / 8 : ℝ) ≤ s ^ (7 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hs_ge (by positivity)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((8 : ℕ) : ℝ) * (7 / 8) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  rw [hx_eq] at hypp₁ hypp₂ hjump_s
  obtain ⟨m10, _, h10_sol, h10_i1, h10_i2, h10_b1, h10_b2⟩ :=
    exists_saddleRay_volterra (Or.inl rfl) hs_ge hy₁ hyp₁ hypp₁
  obtain ⟨m20, _, h20_sol, h20_i1, h20_i2, h20_b1, h20_b2⟩ :=
    exists_saddleRay_volterra (Or.inl rfl) hs_ge hy₂ hyp₂ hypp₂
  obtain ⟨m12, _, h12_sol, h12_i1, h12_i2, h12_b1, h12_b2⟩ :=
    exists_saddleRay_volterra (Or.inr rfl) hs_ge hy₁ hyp₁ hypp₁
  obtain ⟨m22, _, h22_sol, h22_i1, h22_i2, h22_b1, h22_b2⟩ :=
    exists_saddleRay_volterra (Or.inr rfl) hs_ge hy₂ hyp₂ hypp₂
  have hdiff0 := stokesConnection_volterra_diff_k (Or.inl rfl) hs_ge hy₁ hy₂ hyp₁ hyp₂ hypp₁ hypp₂
    h10_i1 h20_i1 h10_i2 h20_i2 h10_b1 h10_b2 (fun r hr ↦ (h20_b2 r hr).2)
  have hdiff2 := stokesConnection_volterra_diff_k (Or.inr rfl) hs_ge hy₁ hy₂ hyp₁ hyp₂ hypp₁ hypp₂
    h12_i1 h22_i1 h12_i2 h22_i2 h12_b1 h12_b2 (fun r hr ↦ (h22_b2 r hr).2)
  have hy1_s4 : ‖y₁ - (s : ℂ)‖ ≤ s / 4 :=
    le_trans hy₁ (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hy2_s4 : ‖y₂ - (s : ℂ)‖ ≤ s / 4 :=
    le_trans hy₂ (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hdet1 := laxDet_stokes_saddle hs_pos hy1_s4
    (by simpa using h10_sol 0 le_rfl) (by simpa using h12_sol 0 le_rfl)
  have hdet2 := laxDet_stokes_saddle hs_pos hy2_s4
    (by simpa using h20_sol 0 le_rfl) (by simpa using h22_sol 0 le_rfl)
  have h10_2_0 := h10_b2 0 le_rfl
  have h12_2_0 := h12_b2 0 le_rfl
  have h20_2_0 := h20_b2 0 le_rfl
  have h22_2_0 := h22_b2 0 le_rfl
  have h20_1_raw := h20_b1 0 le_rfl
  have h22_1_raw := h22_b1 0 le_rfl
  have hdiff0_2 := hdiff0.1 0 le_rfl
  have hdiff0_1 := hdiff0.2
  have hdiff2_2 := hdiff2.1 0 le_rfl
  have hdiff2_1 := hdiff2.2
  clear h10_sol h10_i1 h10_i2 h10_b1 h10_b2 h20_sol h20_i1 h20_i2 h20_b1 h20_b2
    h12_sol h12_i1 h12_i2 h12_b1 h12_b2 h22_sol h22_i1 h22_i2 h22_b1 h22_b2 hdiff0 hdiff2
  set Φ₁ : ℂ := laxPhase y₁ (6 * y₁ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ)) (stokesU 0 y₁ (s : ℂ)) (s : ℂ)
  set Φ₂ : ℂ := laxPhase y₂ (6 * y₂ ^ 2 - ((6 * s ^ 2 : ℝ) : ℂ)) (stokesU 0 y₂ (s : ℂ)) (s : ℂ)
  set Eξ : ℂ := ((Real.exp (ODE.boutrouxVar x) : ℝ) : ℂ)
  have hEξ_norm : ‖Eξ‖ = Real.exp (ODE.boutrouxVar x) := by
    dsimp [Eξ]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hΦ_s := laxPhase_saddle_at_s hx_pos
  have hEξ_eq : Complex.exp (-2 * laxPhase (s : ℂ) 0 (stokesU 0 (s : ℂ) (s : ℂ)) (s : ℂ)) =
      Eξ := by
    rw [hΦ_s, show -2 * -(((1 / 2 : ℝ) * ODE.boutrouxVar x : ℝ) : ℂ) =
      ((ODE.boutrouxVar x : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  have hΦ₁_sub : ‖Φ₁ - laxPhase (s : ℂ) 0 (stokesU 0 (s : ℂ) (s : ℂ)) (s : ℂ)‖ ≤
      30 / s ^ (7 / 2 : ℝ) := by
    have h := norm_laxPhase_saddle_sub_le (y₂ := (s : ℂ)) hx1 hy1_s4
      (by rw [sub_self, norm_zero]; positivity)
    dsimp only at h
    have h6s : 6 * (s : ℂ) ^ 2 - (x : ℂ) = 0 := by rw [hx_eq]; push_cast; ring
    rw [show Real.sqrt (x / 6) = s from rfl, h6s, sub_self, norm_zero,
      max_eq_left (norm_nonneg _), hx_eq] at h
    refine le_trans h ?_
    have hs72 : s ^ (7 / 2 : ℝ) = s ^ 2 * s ^ 2 / Real.sqrt s := by
      rw [Real.sqrt_eq_rpow, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_sub hs_pos]; norm_num
    calc 30 * Real.sqrt s * ‖y₁ - (s : ℂ)‖ * ‖y₁ - (s : ℂ)‖
      _ ≤ 30 * Real.sqrt s * (1 / s ^ 2) * (1 / s ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy₁ (by positivity)) hy₁ (norm_nonneg _)
            (by positivity)
      _ = 30 / s ^ (7 / 2 : ℝ) := by
          rw [hs72]; field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']
  have hΦ₁_Φ₂ : ‖Φ₁ - Φ₂‖ ≤ (30 / s ^ (3 / 2 : ℝ)) * D := by
    have h := norm_laxPhase_saddle_sub_le hx1 hy1_s4 hy2_s4
    dsimp only at h
    rw [show Real.sqrt (x / 6) = s from rfl, hx_eq] at h
    refine le_trans h ?_
    have hmax : max ‖y₁ - (s : ℂ)‖ ‖y₂ - (s : ℂ)‖ ≤ 1 / s ^ 2 := max_le hy₁ hy₂
    have hdy : ‖y₁ - y₂‖ ≤ D := le_add_of_nonneg_right (by positivity)
    have hs32 : s ^ (3 / 2 : ℝ) = s ^ 2 / Real.sqrt s := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hs_pos]; norm_num
    calc 30 * Real.sqrt s * max ‖y₁ - (s : ℂ)‖ ‖y₂ - (s : ℂ)‖ * ‖y₁ - y₂‖
      _ ≤ 30 * Real.sqrt s * (1 / s ^ 2) * D :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmax (by positivity)) hdy (norm_nonneg _)
            (by positivity)
      _ = (30 / s ^ (3 / 2 : ℝ)) * D := by
          rw [hs32]; field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']
  have hE1_sub_Eξ : ‖Complex.exp (-2 * Φ₁) - Eξ‖ ≤
      (120 / s ^ (7 / 2 : ℝ)) * Real.exp (ODE.boutrouxVar x) := by
    set δ₁ : ℂ := -2 * (Φ₁ - laxPhase (s : ℂ) 0 (stokesU 0 (s : ℂ) (s : ℂ)) (s : ℂ))
    have hfac : Complex.exp (-2 * Φ₁) - Eξ = Eξ * (Complex.exp δ₁ - 1) := by
      rw [← hEξ_eq, mul_sub, mul_one, ← Complex.exp_add]; congr 2; dsimp [δ₁]; ring
    have hδ1 : ‖δ₁‖ ≤ 60 / s ^ (7 / 2 : ℝ) := by
      dsimp [δ₁]; rw [norm_mul, norm_neg, Complex.norm_ofNat]
      calc 2 * ‖Φ₁ - laxPhase (s : ℂ) 0 (stokesU 0 (s : ℂ) (s : ℂ)) (s : ℂ)‖
        _ ≤ 2 * (30 / s ^ (7 / 2 : ℝ)) := by linarith only [hΦ₁_sub]
        _ = 60 / s ^ (7 / 2 : ℝ) := by ring
    have hδ1_le1 : ‖δ₁‖ ≤ 1 := le_trans hδ1 (by
      rw [div_le_one (by positivity)]
      have h72 : s ≤ s ^ (7 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one s]
        exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
      linarith only [hs_num, h72])
    rw [hfac, norm_mul, hEξ_norm]
    have h := le_trans (Complex.norm_exp_sub_one_le hδ1_le1)
      (mul_le_mul_of_nonneg_left hδ1 (by norm_num))
    calc Real.exp (ODE.boutrouxVar x) * ‖Complex.exp δ₁ - 1‖
      _ ≤ Real.exp (ODE.boutrouxVar x) * (2 * (60 / s ^ (7 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = (120 / s ^ (7 / 2 : ℝ)) * Real.exp (ODE.boutrouxVar x) := by ring
  have hE1_norm : ‖Complex.exp (-2 * Φ₁)‖ ≤ 2 * Real.exp (ODE.boutrouxVar x) := by
    have h1 : 120 / s ^ (7 / 2 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h72 : s ≤ s ^ (7 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one s]
        exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
      linarith only [hs_num, h72]
    have htri := norm_add_le (Complex.exp (-2 * Φ₁) - Eξ) Eξ
    rw [sub_add_cancel, hEξ_norm] at htri
    have hmul : (120 / s ^ (7 / 2 : ℝ)) * Real.exp (ODE.boutrouxVar x) ≤
        1 * Real.exp (ODE.boutrouxVar x) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    linarith only [htri, hE1_sub_Eξ, hmul]
  have hE1_sub_E2 : ‖Complex.exp (-2 * Φ₁) - Complex.exp (-2 * Φ₂)‖ ≤
      (240 / s ^ (3 / 2 : ℝ)) * (Real.exp (ODE.boutrouxVar x) * D) := by
    set δ : ℂ := -2 * (Φ₂ - Φ₁)
    have hfac : Complex.exp (-2 * Φ₁) - Complex.exp (-2 * Φ₂) =
        -(Complex.exp (-2 * Φ₁) * (Complex.exp δ - 1)) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; ring_nf; congr 3; dsimp [δ]; ring
    have hδ : ‖δ‖ ≤ (60 / s ^ (3 / 2 : ℝ)) * D := by
      dsimp [δ]; rw [norm_mul, norm_neg, Complex.norm_ofNat, norm_sub_rev]
      calc 2 * ‖Φ₁ - Φ₂‖ ≤ 2 * ((30 / s ^ (3 / 2 : ℝ)) * D) := by linarith only [hΦ₁_Φ₂]
        _ = (60 / s ^ (3 / 2 : ℝ)) * D := by ring
    have hD_le1 : D ≤ 1 := by
      have h1 : ‖y₁ - y₂‖ ≤ 2 / s ^ 2 := by
        have hsub : y₁ - y₂ = (y₁ - (s : ℂ)) - (y₂ - (s : ℂ)) := by ring
        rw [hsub]
        have htri := norm_sub_le (y₁ - (s : ℂ)) (y₂ - (s : ℂ))
        calc ‖(y₁ - (s : ℂ)) - (y₂ - (s : ℂ))‖ ≤ 1 / s ^ 2 + 1 / s ^ 2 := by
              linarith only [htri, hy₁, hy₂]
          _ = 2 / s ^ 2 := by ring
      have h2 : ‖yp₁ - yp₂‖ ≤ 2 / s := by
        have htri := norm_sub_le yp₁ yp₂
        calc ‖yp₁ - yp₂‖ ≤ 1 / s + 1 / s := by linarith only [htri, hyp₁, hyp₂]
          _ = 2 / s := by ring
      have hsq1 : 1 ≤ Real.sqrt s := by
        rw [Real.le_sqrt (by norm_num) hs_pos.le]; linarith only [hs1]
      have h3 : ‖yp₁ - yp₂‖ / Real.sqrt s ≤ 2 / s :=
        le_trans (div_le_self (norm_nonneg _) hsq1) h2
      have h4 : 2 / s ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hs2_ge : s ≤ s ^ 2 := by nlinarith only [hs1]
        linarith only [hs_num, hs2_ge]
      have h5 : 2 / s ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith only [hs_num]
      dsimp [D]; linarith only [h1, h3, h4, h5]
    have hδ_le1 : ‖δ‖ ≤ 1 := le_trans hδ (by
      have h1 : 60 / s ^ (3 / 2 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h32 : s ≤ s ^ (3 / 2 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one s]
          exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
        linarith only [hs_num, h32]
      calc (60 / s ^ (3 / 2 : ℝ)) * D ≤ 1 * 1 :=
            mul_le_mul h1 hD_le1 (by positivity) (by norm_num)
        _ = 1 := one_mul 1)
    rw [hfac, norm_neg, norm_mul]
    have h := le_trans (Complex.norm_exp_sub_one_le hδ_le1)
      (mul_le_mul_of_nonneg_left hδ (by norm_num))
    calc ‖Complex.exp (-2 * Φ₁)‖ * ‖Complex.exp δ - 1‖
      _ ≤ (2 * Real.exp (ODE.boutrouxVar x)) * (2 * ((60 / s ^ (3 / 2 : ℝ)) * D)) :=
          mul_le_mul hE1_norm h (norm_nonneg _) (by positivity)
      _ = (240 / s ^ (3 / 2 : ℝ)) * (Real.exp (ODE.boutrouxVar x) * D) := by ring
  set leadDet : ℂ := ((Real.sqrt Real.pi / (12 * s) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) - (yp₁ - yp₂))
  set lead0 : ℂ := ((Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) *
    (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) - (yp₁ - yp₂))
  have hL_eq : ((Real.exp (ODE.boutrouxVar x) * Real.sqrt Real.pi /
      (12 * s) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) - (yp₁ - yp₂)) = Eξ * leadDet := by
    dsimp [Eξ, leadDet]; push_cast; ring
  have hlead0_bound : ‖lead0‖ ≤ 10 * s ^ (1 / 4 : ℝ) * D := by
    have hlin : ‖((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) - (yp₁ - yp₂)‖ ≤
        5 * Real.sqrt s * D := by
      have h1 : ‖((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂)‖ ≤ 5 * Real.sqrt s * ‖y₁ - y₂‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Real.sqrt_mul (by norm_num)]
        have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have h23 : 2 * (Real.sqrt 3 * Real.sqrt s) ≤ 5 * Real.sqrt s := by
          nlinarith only [hsq3, Real.sqrt_nonneg s]
        exact mul_le_mul_of_nonneg_right h23 (norm_nonneg _)
      have h2 : ‖yp₁ - yp₂‖ = Real.sqrt s * (‖yp₁ - yp₂‖ / Real.sqrt s) := by
        field_simp [(Real.sqrt_pos.mpr hs_pos).ne']
      have htri := norm_sub_le (((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂)) (yp₁ - yp₂)
      have h2' : ‖yp₁ - yp₂‖ ≤ 5 * Real.sqrt s * (‖yp₁ - yp₂‖ / Real.sqrt s) := by
        have hnn : 0 ≤ Real.sqrt s * (‖yp₁ - yp₂‖ / Real.sqrt s) := by positivity
        linarith only [h2, hnn]
      dsimp [D]
      linarith only [htri, h1, h2']
    have hcoef : Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ)) ≤ 2 / s ^ (1 / 4 : ℝ) := by
      have hsqpi : Real.sqrt Real.pi ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith only [Real.pi_lt_four]
      have h12 : s ^ (1 / 4 : ℝ) ≤ (12 * s) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hs_pos.le (by linarith only [hs_pos]) (by positivity)
      calc Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ))
        _ ≤ 2 / (2 * s ^ (1 / 4 : ℝ)) :=
            div_le_div₀ (by norm_num) hsqpi (by positivity) (by linarith only [h12])
        _ ≤ 2 / s ^ (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (by linarith only [Real.rpow_pos_of_pos hs_pos (1 / 4 : ℝ)])
    have hsr_div : Real.sqrt s / s ^ (1 / 4 : ℝ) = s ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hs_pos]; norm_num
    dsimp [lead0]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ))) *
          ‖((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * (y₁ - y₂) - (yp₁ - yp₂)‖
      _ ≤ (2 / s ^ (1 / 4 : ℝ)) * (5 * Real.sqrt s * D) :=
          mul_le_mul hcoef hlin (norm_nonneg _) (by positivity)
      _ = 10 * (Real.sqrt s / s ^ (1 / 4 : ℝ)) * D := by ring
      _ = 10 * s ^ (1 / 4 : ℝ) * D := by rw [hsr_div]
  have hleadDet_bound : ‖leadDet‖ ≤ 20 * s ^ (1 / 4 : ℝ) * D := by
    have heq : leadDet = 2 * lead0 := by dsimp [leadDet, lead0]; push_cast; ring
    rw [heq, norm_mul, Complex.norm_ofNat]; linarith only [hlead0_bound]
  have hm_b1_0 : ∀ {z : ℂ}, ‖z‖ ≤ (24 / s) * saddleKernelMajorant s 0 →
      ‖z‖ ≤ 240 / s ^ (5 / 4 : ℝ) := by
    intro z hb
    rw [saddleKernelMajorant_zero s] at hb
    refine le_trans hb ?_
    have hs54 : s * s ^ (1 / 4 : ℝ) = s ^ (5 / 4 : ℝ) := by
      rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hs_pos, Real.rpow_one]
    rw [div_mul_div_comm, hs54]; norm_num
  have h20_1_0 : ‖(m20 0).1‖ ≤ 240 / s ^ (5 / 4 : ℝ) := hm_b1_0 h20_1_raw
  have h22_1_0 : ‖(m22 0).1‖ ≤ 240 / s ^ (5 / 4 : ℝ) := hm_b1_0 h22_1_raw
  have hs54_ge : 240 / s ^ (5 / 4 : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h54 : s ≤ s ^ (5 / 4 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one s]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
    linarith only [hs_num, h54]
  have hdet_m2 : ‖laxDet (m20 0) (m22 0)‖ ≤ 1 := by
    rw [laxDet_def]
    have ha1 : ‖(m20 0).1‖ ≤ 1 / 4 := le_trans h20_1_0 hs54_ge
    have hb1 : ‖(m22 0).1‖ ≤ 1 / 4 := le_trans h22_1_0 hs54_ge
    have hm1 : ‖(m20 0).1‖ * ‖(m22 0).2‖ ≤ (1 / 4) * 2 :=
      mul_le_mul ha1 h22_2_0.2 (norm_nonneg _) (by norm_num)
    have hm2 : ‖(m20 0).2‖ * ‖(m22 0).1‖ ≤ 2 * (1 / 4) :=
      mul_le_mul h20_2_0.2 hb1 (norm_nonneg _) (by norm_num)
    calc ‖(m20 0).1 * (m22 0).2 - (m20 0).2 * (m22 0).1‖
      _ ≤ ‖(m20 0).1 * (m22 0).2‖ + ‖(m20 0).2 * (m22 0).1‖ := norm_sub_le _ _
      _ = ‖(m20 0).1‖ * ‖(m22 0).2‖ + ‖(m20 0).2‖ * ‖(m22 0).1‖ := by rw [norm_mul, norm_mul]
      _ ≤ (1 / 4) * 2 + 2 * (1 / 4) := add_le_add hm1 hm2
      _ = 1 := by norm_num
  have hd0_err : ‖((m10 0).1 - (m20 0).1) - lead0‖ ≤ 40 * D := by
    have h := hdiff0_1; simp only [↓reduceIte, one_mul] at h; exact h
  have hd2_err : ‖((m12 0).1 - (m22 0).1) - (-lead0)‖ ≤ 40 * D := by
    have h := hdiff2_1
    simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte, neg_mul, one_mul] at h; exact h
  have hd0_norm : ‖(m10 0).1 - (m20 0).1‖ ≤ 50 * s ^ (1 / 4 : ℝ) * D := by
    have htri := norm_add_le (((m10 0).1 - (m20 0).1) - lead0) lead0
    rw [sub_add_cancel] at htri
    have hs14_1 : 1 ≤ s ^ (1 / 4 : ℝ) := by linarith only [hs14_ge]
    have h40 : 40 * D ≤ 40 * s ^ (1 / 4 : ℝ) * D := by
      have : 40 * 1 ≤ 40 * s ^ (1 / 4 : ℝ) := by linarith only [hs14_1]
      simpa only [mul_one] using mul_le_mul_of_nonneg_right this (show 0 ≤ D by positivity)
    linarith only [htri, hd0_err, hlead0_bound, h40]
  have hd2_norm : ‖(m12 0).1 - (m22 0).1‖ ≤ 50 * s ^ (1 / 4 : ℝ) * D := by
    have htri := norm_add_le (((m12 0).1 - (m22 0).1) - (-lead0)) (-lead0)
    rw [sub_add_cancel, norm_neg] at htri
    have hs14_1 : 1 ≤ s ^ (1 / 4 : ℝ) := by linarith only [hs14_ge]
    have h40 : 40 * D ≤ 40 * s ^ (1 / 4 : ℝ) * D := by
      have : 40 * 1 ≤ 40 * s ^ (1 / 4 : ℝ) := by linarith only [hs14_1]
      simpa only [mul_one] using mul_le_mul_of_nonneg_right this (show 0 ≤ D by positivity)
    linarith only [htri, hd2_err, hlead0_bound, h40]
  have hdet_diff :
      ‖laxDet (m10 0) (m12 0) - laxDet (m20 0) (m22 0) - leadDet‖ ≤ 82 * D := by
    have hlead_split : lead0 - (-lead0) = leadDet := by dsimp [lead0, leadDet]; push_cast; ring
    have hdecomp : laxDet (m10 0) (m12 0) - laxDet (m20 0) (m22 0) - leadDet =
        ((((m10 0).1 - (m20 0).1) - lead0) - (((m12 0).1 - (m22 0).1) - (-lead0))) +
        ((m10 0).1 - (m20 0).1) * ((m12 0).2 - 1) +
        (m20 0).1 * ((m12 0).2 - (m22 0).2) -
        ((m12 0).1 - (m22 0).1) * ((m10 0).2 - 1) -
        (m22 0).1 * ((m10 0).2 - (m20 0).2) := by
      rw [laxDet_def, laxDet_def, ← hlead_split]; ring
    have hs_ratio : s ^ (1 / 4 : ℝ) / s ^ (9 / 8 : ℝ) = (s ^ (7 / 8 : ℝ))⁻¹ := by
      rw [← Real.rpow_sub hs_pos, show (1 / 4 : ℝ) - 9 / 8 = -(7 / 8) by norm_num,
        Real.rpow_neg hs_pos.le]
    have hcoef_78 : 3200 / s ^ (7 / 8 : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h64 : (6400 : ℝ) ≤ (1000 : ℝ) ^ 7 := by norm_num
      linarith only [h64, hs78_ge]
    have hs2 : s ^ (5 / 4 : ℝ) * s ^ (3 / 4 : ℝ) = s ^ 2 := by
      rw [← Real.rpow_add hs_pos, show (5 / 4 : ℝ) + 3 / 4 = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hcoef_2 : 120000000 / s ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h24 : (240000000 : ℝ) ≤ ((1000 : ℝ) ^ 8) ^ 2 := by norm_num
      have hsq : ((1000 : ℝ) ^ 8) ^ 2 ≤ s ^ 2 := by nlinarith only [hs_ge]
      linarith only [h24, hsq]
    have hcross1 : ‖((m10 0).1 - (m20 0).1) * ((m12 0).2 - 1)‖ ≤ (1 / 2) * D := by
      rw [norm_mul]
      calc ‖(m10 0).1 - (m20 0).1‖ * ‖(m12 0).2 - 1‖
        _ ≤ (50 * s ^ (1 / 4 : ℝ) * D) * (64 / s ^ (9 / 8 : ℝ)) :=
            mul_le_mul hd0_norm h12_2_0.1 (norm_nonneg _) (by positivity)
        _ = (3200 * (s ^ (1 / 4 : ℝ) / s ^ (9 / 8 : ℝ))) * D := by ring
        _ = (3200 / s ^ (7 / 8 : ℝ)) * D := by rw [hs_ratio]; ring
        _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hcoef_78 (by positivity)
    have hcross2 : ‖((m12 0).1 - (m22 0).1) * ((m10 0).2 - 1)‖ ≤ (1 / 2) * D := by
      rw [norm_mul]
      calc ‖(m12 0).1 - (m22 0).1‖ * ‖(m10 0).2 - 1‖
        _ ≤ (50 * s ^ (1 / 4 : ℝ) * D) * (64 / s ^ (9 / 8 : ℝ)) :=
            mul_le_mul hd2_norm h10_2_0.1 (norm_nonneg _) (by positivity)
        _ = (3200 * (s ^ (1 / 4 : ℝ) / s ^ (9 / 8 : ℝ))) * D := by ring
        _ = (3200 / s ^ (7 / 8 : ℝ)) * D := by rw [hs_ratio]; ring
        _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hcoef_78 (by positivity)
    have hcross3 : ‖(m20 0).1 * ((m12 0).2 - (m22 0).2)‖ ≤ (1 / 2) * D := by
      rw [norm_mul]
      calc ‖(m20 0).1‖ * ‖(m12 0).2 - (m22 0).2‖
        _ ≤ (240 / s ^ (5 / 4 : ℝ)) * ((500000 / s ^ (3 / 4 : ℝ)) * D) :=
            mul_le_mul h20_1_0 hdiff2_2 (norm_nonneg _) (by positivity)
        _ = (120000000 / (s ^ (5 / 4 : ℝ) * s ^ (3 / 4 : ℝ))) * D := by ring
        _ = (120000000 / s ^ 2) * D := by rw [hs2]
        _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hcoef_2 (by positivity)
    have hcross4 : ‖(m22 0).1 * ((m10 0).2 - (m20 0).2)‖ ≤ (1 / 2) * D := by
      rw [norm_mul]
      calc ‖(m22 0).1‖ * ‖(m10 0).2 - (m20 0).2‖
        _ ≤ (240 / s ^ (5 / 4 : ℝ)) * ((500000 / s ^ (3 / 4 : ℝ)) * D) :=
            mul_le_mul h22_1_0 hdiff0_2 (norm_nonneg _) (by positivity)
        _ = (120000000 / (s ^ (5 / 4 : ℝ) * s ^ (3 / 4 : ℝ))) * D := by ring
        _ = (120000000 / s ^ 2) * D := by rw [hs2]
        _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hcoef_2 (by positivity)
    rw [hdecomp]
    have h1 := norm_sub_le
      ((((((m10 0).1 - (m20 0).1) - lead0) - (((m12 0).1 - (m22 0).1) - (-lead0))) +
        ((m10 0).1 - (m20 0).1) * ((m12 0).2 - 1) +
        (m20 0).1 * ((m12 0).2 - (m22 0).2)) -
        ((m12 0).1 - (m22 0).1) * ((m10 0).2 - 1))
      ((m22 0).1 * ((m10 0).2 - (m20 0).2))
    have h2 := norm_sub_le
      (((((m10 0).1 - (m20 0).1) - lead0) - (((m12 0).1 - (m22 0).1) - (-lead0))) +
        ((m10 0).1 - (m20 0).1) * ((m12 0).2 - 1) +
        (m20 0).1 * ((m12 0).2 - (m22 0).2))
      (((m12 0).1 - (m22 0).1) * ((m10 0).2 - 1))
    have h3 := norm_add_le
      (((((m10 0).1 - (m20 0).1) - lead0) - (((m12 0).1 - (m22 0).1) - (-lead0))) +
        ((m10 0).1 - (m20 0).1) * ((m12 0).2 - 1))
      ((m20 0).1 * ((m12 0).2 - (m22 0).2))
    have h4 := norm_add_le
      ((((m10 0).1 - (m20 0).1) - lead0) - (((m12 0).1 - (m22 0).1) - (-lead0)))
      (((m10 0).1 - (m20 0).1) * ((m12 0).2 - 1))
    have h5 := norm_sub_le (((m10 0).1 - (m20 0).1) - lead0)
      (((m12 0).1 - (m22 0).1) - (-lead0))
    linarith only [h1, h2, h3, h4, h5, hd0_err, hd2_err, hcross1, hcross2, hcross3, hcross4]
  have hnegI_sub : (-Complex.I) - Eξ * leadDet =
      Complex.exp (-2 * Φ₁) * (laxDet (m10 0) (m12 0) - laxDet (m20 0) (m22 0) - leadDet) +
      (Complex.exp (-2 * Φ₁) - Eξ) * leadDet +
      (Complex.exp (-2 * Φ₁) - Complex.exp (-2 * Φ₂)) * laxDet (m20 0) (m22 0) := by
    have hjump_eq : (-Complex.I : ℂ) =
        Complex.exp (-2 * Φ₁) * laxDet (m10 0) (m12 0) -
          Complex.exp (-2 * Φ₂) * laxDet (m20 0) (m22 0) := by
      dsimp only [Φ₁, Φ₂]
      rw [← hjump_s]
      push_cast
      rw [hdet1, hdet2]
    rw [hjump_eq]; ring
  have ht1 : ‖Complex.exp (-2 * Φ₁) *
      (laxDet (m10 0) (m12 0) - laxDet (m20 0) (m22 0) - leadDet)‖ ≤
      164 * (Real.exp (ODE.boutrouxVar x) * D) := by
    rw [norm_mul]
    calc ‖Complex.exp (-2 * Φ₁)‖ *
          ‖laxDet (m10 0) (m12 0) - laxDet (m20 0) (m22 0) - leadDet‖
      _ ≤ (2 * Real.exp (ODE.boutrouxVar x)) * (82 * D) :=
          mul_le_mul hE1_norm hdet_diff (norm_nonneg _) (by positivity)
      _ = 164 * (Real.exp (ODE.boutrouxVar x) * D) := by ring
  have ht2 : ‖(Complex.exp (-2 * Φ₁) - Eξ) * leadDet‖ ≤
      Real.exp (ODE.boutrouxVar x) * D := by
    rw [norm_mul]
    have hs_ratio : s ^ (1 / 4 : ℝ) / s ^ (7 / 2 : ℝ) = (s ^ (13 / 4 : ℝ))⁻¹ := by
      rw [← Real.rpow_sub hs_pos, show (1 / 4 : ℝ) - 7 / 2 = -(13 / 4) by norm_num,
        Real.rpow_neg hs_pos.le]
    have hcoef : 2400 / s ^ (13 / 4 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h134 : s ≤ s ^ (13 / 4 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one s]
        exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
      linarith only [hs_num, h134]
    calc ‖Complex.exp (-2 * Φ₁) - Eξ‖ * ‖leadDet‖
      _ ≤ ((120 / s ^ (7 / 2 : ℝ)) * Real.exp (ODE.boutrouxVar x)) *
            (20 * s ^ (1 / 4 : ℝ) * D) :=
          mul_le_mul hE1_sub_Eξ hleadDet_bound (norm_nonneg _) (by positivity)
      _ = (2400 * (s ^ (1 / 4 : ℝ) / s ^ (7 / 2 : ℝ))) *
            (Real.exp (ODE.boutrouxVar x) * D) := by ring
      _ = (2400 / s ^ (13 / 4 : ℝ)) * (Real.exp (ODE.boutrouxVar x) * D) := by
          rw [hs_ratio]; ring
      _ ≤ 1 * (Real.exp (ODE.boutrouxVar x) * D) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = Real.exp (ODE.boutrouxVar x) * D := one_mul _
  have ht3 : ‖(Complex.exp (-2 * Φ₁) - Complex.exp (-2 * Φ₂)) * laxDet (m20 0) (m22 0)‖ ≤
      Real.exp (ODE.boutrouxVar x) * D := by
    rw [norm_mul]
    have hcoef : 240 / s ^ (3 / 2 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h32 : s ≤ s ^ (3 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one s]
        exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
      linarith only [hs_num, h32]
    calc ‖Complex.exp (-2 * Φ₁) - Complex.exp (-2 * Φ₂)‖ * ‖laxDet (m20 0) (m22 0)‖
      _ ≤ ((240 / s ^ (3 / 2 : ℝ)) * (Real.exp (ODE.boutrouxVar x) * D)) * 1 :=
          mul_le_mul hE1_sub_E2 hdet_m2 (norm_nonneg _) (by positivity)
      _ = (240 / s ^ (3 / 2 : ℝ)) * (Real.exp (ODE.boutrouxVar x) * D) := mul_one _
      _ ≤ 1 * (Real.exp (ODE.boutrouxVar x) * D) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = Real.exp (ODE.boutrouxVar x) * D := one_mul _
  rw [hL_eq, hnegI_sub]
  have htri1 := norm_add_le
    (Complex.exp (-2 * Φ₁) * (laxDet (m10 0) (m12 0) - laxDet (m20 0) (m22 0) - leadDet) +
      (Complex.exp (-2 * Φ₁) - Eξ) * leadDet)
    ((Complex.exp (-2 * Φ₁) - Complex.exp (-2 * Φ₂)) * laxDet (m20 0) (m22 0))
  have htri2 := norm_add_le
    (Complex.exp (-2 * Φ₁) * (laxDet (m10 0) (m12 0) - laxDet (m20 0) (m22 0) - leadDet))
    ((Complex.exp (-2 * Φ₁) - Eξ) * leadDet)
  have hED_nn : 0 ≤ Real.exp (ODE.boutrouxVar x) * D := by positivity
  linarith only [htri1, htri2, ht1, ht2, ht3, hED_nn]

/-- **Takei–Joshi–Kitaev–Kapaev exact Stokes constant for Painlevé I**:
$$\mathrm{painleveIStokesConst} = \frac{\sqrt{15}}{20 \pi^2}.$$
Proved unconditionally under standard Lean axioms by combining the keyhole Cauchy dispersion
relation (`exists_tritronquee_dispersion`), the isomonodromic Wronskian jump
(`tritronquee_wronskian_jump`), and the saddle-point steepest-descent evaluation
(`PaperLib.Analysis.ODE.PainleveI.saddleRay_volterra_diff_eval`) of
$\det(\psi_0[y_1](s), \psi_2[y_1](s)) - \det(\psi_0[y_{-1}](s), \psi_2[y_{-1}](s))$ as
$x = 6s^2 \to +\infty$. -/
theorem painleveIStokesConst_eq_exact :
    ODE.painleveIStokesConst = Real.sqrt 15 / (20 * Real.pi ^ 2) := by
  obtain ⟨R₀, y₀, c, hR₀, hy₀_pi, hy₀_conj, hy₀_rem, _, hc_lim, hcd_lim, hdisp⟩ :=
    exists_tritronquee_dispersion
  obtain ⟨X₀, C_as, hX₀, hCas_pos, hasymp⟩ :=
    rotTritronquee_posAxis_asymp hR₀ hy₀_pi hy₀_conj hy₀_rem
  obtain ⟨r₀, hr₀, hjump⟩ :=
    tritronquee_wronskian_jump hR₀ hy₀_pi hy₀_conj hy₀_rem
  let y₁ : ℝ → ℂ := fun x ↦ rotTritronquee y₀ (x : ℂ)
  let yp₁ : ℝ → ℂ := fun x ↦ deriv (rotTritronquee y₀) (x : ℂ)
  let y₂ : ℝ → ℂ := fun x ↦ rotTritronqueeConj y₀ (x : ℂ)
  let yp₂ : ℝ → ℂ := fun x ↦ deriv (rotTritronqueeConj y₀) (x : ℂ)
  let D_of : ℝ → ℝ := fun x ↦ ‖y₁ x - y₂ x‖ + ‖yp₁ x - yp₂ x‖ / Real.sqrt (Real.sqrt (x / 6))
  let L_of : ℝ → ℂ := fun x ↦
    ((Real.exp (ODE.boutrouxVar x) * Real.sqrt Real.pi /
      (12 * Real.sqrt (x / 6)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (((2 * Real.sqrt (3 * Real.sqrt (x / 6)) : ℝ) : ℂ) * (y₁ x - y₂ x) - (yp₁ x - yp₂ x))
  obtain ⟨hL_tendsto, hD_tendsto⟩ := stokesConnection_L_D_tendsto hc_lim hcd_lim
  let X₁ : ℝ :=
    max (max X₀ (r₀ + 1)) (max (6 * ((1000 : ℝ) ^ 8) ^ 2) (36 * C_as ^ 2 + 1))
  have hjump_approx : ∀ᶠ x : ℝ in atTop,
      ‖(-Complex.I) - L_of x‖ ≤ 200 * (Real.exp (ODE.boutrouxVar x) * D_of x) := by
    filter_upwards [eventually_ge_atTop X₁] with x hx
    have hx_X0 : X₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx_r0 : r₀ < x := by
      have : r₀ + 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
      linarith
    have hx_big : 6 * ((1000 : ℝ) ^ 8) ^ 2 ≤ x :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hx_Cas : 36 * C_as ^ 2 + 1 ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    have hx_pos : 0 < x := by positivity
    set s : ℝ := Real.sqrt (x / 6)
    have hs_ge : (1000 : ℝ) ^ 8 ≤ s := by
      dsimp [s]; rw [Real.le_sqrt (by positivity) (by positivity)]; linarith
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
    have hs1 : 1 ≤ s := le_trans (by norm_num) hs_ge
    have hs_sq : s ^ 2 = x / 6 := Real.sq_sqrt (by positivity)
    have hx6 : x = 6 * s ^ 2 := by linarith
    have hCas_s : C_as ≤ s := by
      have h1 : C_as ^ 2 ≤ s ^ 2 := by linarith
      nlinarith
    have ha := hasymp x hx_X0
    have hy_aux : ∀ {w : ℂ}, ‖w - (s : ℂ)‖ ≤ C_as * x ^ (-(2 : ℝ)) → ‖w - (s : ℂ)‖ ≤ 1 / s ^ 2 := by
      intro w hw
      refine le_trans hw ?_
      rw [Real.rpow_neg hx_pos.le, Real.rpow_two, hx6]
      calc C_as * ((6 * s ^ 2) ^ 2)⁻¹ = (C_as / (36 * s ^ 2)) * (1 / s ^ 2) := by ring
        _ ≤ 1 * (1 / s ^ 2) := mul_le_mul_of_nonneg_right
              (by rw [div_le_one (by positivity)]; nlinarith) (by positivity)
        _ = 1 / s ^ 2 := one_mul _
    have hyp_aux : ∀ {v : ℂ}, ‖v - ((1 / (12 * s) : ℝ) : ℂ)‖ ≤ C_as * x ^ (-(3 : ℝ)) →
        ‖v‖ ≤ 1 / s := by
      intro v hv
      have h1 : C_as * x ^ (-(3 : ℝ)) ≤ 1 / (2 * s) := by
        rw [Real.rpow_neg hx_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          hx6]
        have hs5 : s ≤ s ^ 5 := by
          simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
        calc C_as * ((6 * s ^ 2) ^ 3)⁻¹ = (C_as / (108 * s ^ 5)) * (1 / (2 * s)) := by ring
          _ ≤ 1 * (1 / (2 * s)) := mul_le_mul_of_nonneg_right
                (by rw [div_le_one (by positivity)]; nlinarith) (by positivity)
          _ = 1 / (2 * s) := one_mul _
      calc ‖v‖ = ‖(v - ((1 / (12 * s) : ℝ) : ℂ)) + ((1 / (12 * s) : ℝ) : ℂ)‖ := by ring_nf
        _ ≤ ‖v - ((1 / (12 * s) : ℝ) : ℂ)‖ + ‖((1 / (12 * s) : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ‖v - ((1 / (12 * s) : ℝ) : ℂ)‖ + 1 / (12 * s) := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ 1 / (2 * s) + 1 / (12 * s) := by linarith
        _ ≤ 1 / s := by
            rw [div_add_div _ _ (by positivity) (by positivity),
              div_le_div_iff₀ (by positivity) hs_pos]
            linarith
    have hypp_aux : ∀ {w : ℂ}, ‖w‖ ≤ C_as * x ^ (-(3 / 2 : ℝ)) → ‖w‖ ≤ 1 / s := by
      intro w hw
      refine le_trans hw ?_
      have hx32 : 6 * s ^ 3 ≤ x ^ (3 / 2 : ℝ) := by
        have h1 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        have h2 : s ≤ Real.sqrt x := by dsimp [s]; exact Real.sqrt_le_sqrt (by linarith)
        rw [h1]; nlinarith [sq_nonneg s]
      rw [Real.rpow_neg hx_pos.le]
      calc C_as * (x ^ (3 / 2 : ℝ))⁻¹ ≤ C_as * (6 * s ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hx32) hCas_pos.le
        _ = (C_as / (6 * s ^ 2)) * (1 / s) := by ring
        _ ≤ 1 * (1 / s) := mul_le_mul_of_nonneg_right
              (by rw [div_le_one (by positivity)]; nlinarith) (by positivity)
        _ = 1 / s := one_mul _
    exact stokesConnection_pointwise_bound hs_ge (hy_aux ha.1) (hy_aux ha.2.1)
      (hyp_aux ha.2.2.1) (hyp_aux ha.2.2.2.1) (hypp_aux ha.2.2.2.2.1) (hypp_aux ha.2.2.2.2.2)
      ((hjump x hx_r0).2.2 (s : ℂ))
  have hlim_negI : Tendsto (fun _ : ℝ ↦ (-Complex.I : ℂ)) atTop
      (𝓝 (((2 * (24 : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt Real.pi : ℝ) : ℂ) * c)) := by
    have hdiff_zero : Tendsto (fun x : ℝ ↦ (-Complex.I : ℂ) - L_of x) atTop (𝓝 0) :=
      squeeze_zero_norm' hjump_approx
        (by simpa only [mul_zero] using hD_tendsto.const_mul (200 : ℝ))
    have h := hdiff_zero.add hL_tendsto
    rw [zero_add] at h
    exact h.congr fun x ↦ sub_add_cancel _ _
  have heq_I : (-Complex.I : ℂ) =
      ((2 * (24 : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt Real.pi : ℝ) : ℂ) * c :=
    tendsto_nhds_unique tendsto_const_nhds hlim_negI
  have hnorm_I := congr_arg norm heq_I
  rw [norm_neg, Complex.norm_I, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hnorm_I
  rw [hdisp, ← hnorm_I, mul_one]

end ExactConstant

end PaperLib.Analysis.PainleveI

end
