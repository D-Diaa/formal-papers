/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.MellinInversion
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Generalized Smoothed Approximate Functional Equation Weight

Develops the inverse Mellin representation of $\Gamma(s/2 + \alpha)$ for $\alpha > 0$ (and the
$\alpha = 1/4$ specializations), together with the parity- and scale-parameterized smoothed
approximate functional equation kernel and weight
$$V_{\kappa, c}(x) = \frac{1}{2\pi i} \int_{(2)} c^{s/2}
  \frac{\Gamma(s / 2 + 1 / 4 + \kappa / 2)}{\Gamma(1 / 4 + \kappa / 2)}\,x^{-s}\,\frac{ds}{s},$$
the Dirichlet character parity index `charParity`, the complementary incomplete-gamma representation
`smoothedAfeTailIntegral`, the rescaling identity `smoothedAfeWeight_rescale`, strict monotonicity,
smoothness, positivity, small-$x$ asymptotic $V_{\kappa, c}(x) = 1 + O(x^{1/2 + \kappa})$,
super-exponential decay of $V_{\kappa, c}$ and all its iterated derivatives, and sharpness of the
$x^{-1/2}$ derivative singularity at $x = 0$ for $\kappa = 0$, under standard Lean axioms.

## Main declarations

- **Inverse Mellin (`PaperLib.Complex`)**: `mellinConvergent_rpow_mul_exp_neg_sq`,
  `mellin_rpow_mul_exp_neg_sq`, `verticalIntegrable_gamma_half_add`,
  `mellinInv_gamma_half_add`, `integral_cpow_neg_mul_gamma_half_add`, and the $\alpha = 1/4$
  specializations (`*_quarter`, `mellinConvergent_rpow_half_mul_exp_neg_sq`,
  `mellin_rpow_half_mul_exp_neg_sq`).
- **Weight $V_{\kappa, c}(x)$ (`PaperLib.DirichletCharacter`)**: `charParity`, `smoothedAfeKernel`,
  `smoothedAfeWeight`, `smoothedAfeTailIntegral`, `ofReal_smoothedAfeWeight_eq_mellinInv`,
  `smoothedAfeWeight_eq_tailIntegral`, `smoothedAfeWeight_rescale`,
  `hasDerivAt_smoothedAfeWeight`, `deriv_smoothedAfeWeight_eq_contour`,
  `deriv_smoothedAfeWeight_neg`, `strictAntiOn_smoothedAfeWeight`, `contDiffOn_smoothedAfeWeight`,
  `smoothedAfeWeight_pos`, `smoothedAfeWeight_lt_one`, `abs_smoothedAfeWeight_sub_one_le`,
  `abs_smoothedAfeWeight_sub_one_le_sqrt`, `exists_smoothedAfeWeight_le_exp_neg`,
  `exists_abs_iteratedDeriv_smoothedAfeWeight_le`,
  `exists_abs_iteratedDeriv_smoothedAfeWeight_le_of_le`,
  `not_exists_abs_deriv_smoothedAfeWeight_le_exp_neg`.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped ContDiff Real

/-! ### Section 1: Inverse Mellin transform of $\Gamma(s/2 + \alpha)$ -/

namespace PaperLib.Complex

open _root_.Complex

private lemma rpowExpNegSq_eq_on_Ioi (α : ℝ) :
    EqOn (fun t : ℝ ↦ ((2 * t ^ (2 * α) * Real.exp (-t ^ 2) : ℝ) : ℂ))
      (fun t : ℝ ↦ (2 : ℂ) •
        ((t : ℂ) ^ ((2 * α : ℝ) : ℂ) • (Real.exp (-(t ^ (2 : ℝ))) : ℂ)))
      (Ioi 0) := fun t ht ↦ by
  have hrpow : ((t ^ (2 * α) : ℝ) : ℂ) = (t : ℂ) ^ ((2 * α : ℝ) : ℂ) :=
    Complex.ofReal_cpow ht.le _
  simp only [smul_eq_mul, Real.rpow_two, ← hrpow]; push_cast; ring

/-- The function $t \mapsto 2 t^{2\alpha} e^{-t^2}$ is Mellin-convergent for
$-(2\alpha) < s.\mathrm{re}$. -/
theorem mellinConvergent_rpow_mul_exp_neg_sq {α : ℝ} (_hα : 0 < α) {s : ℂ}
    (hs : -(2 * α) < s.re) :
    MellinConvergent (fun t : ℝ ↦ ((2 * t ^ (2 * α) * Real.exp (-t ^ 2) : ℝ) : ℂ)) s := by
  have hz : 0 < (s / 2 + (α : ℂ)).re := by simp; linarith
  have h0 : MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (s / 2 + (α : ℂ)) :=
    (Complex.GammaIntegral_convergent hz).congr_fun (fun u _ ↦ by simp [smul_eq_mul, mul_comm])
      measurableSet_Ioi
  have h1 : MellinConvergent (fun t : ℝ ↦ (Real.exp (-(t ^ (2 : ℝ))) : ℂ))
      (s + ((2 * α : ℝ) : ℂ)) := by
    rw [MellinConvergent.comp_rpow (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ)) two_ne_zero]
    simpa only [show (s + ((2 * α : ℝ) : ℂ)) / (2 : ℝ) = s / 2 + (α : ℂ) by
      push_cast; ring] using h0
  refine ((MellinConvergent.cpow_smul.mpr h1).const_smul (2 : ℂ)).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioi
  rw [rpowExpNegSq_eq_on_Ioi α ht]

/-- For $-(2\alpha) < s.\mathrm{re}$, the Mellin transform of $t \mapsto 2 t^{2\alpha} e^{-t^2}$ is
$\Gamma(s/2 + \alpha)$. -/
theorem mellin_rpow_mul_exp_neg_sq {α : ℝ} (_hα : 0 < α) {s : ℂ} (hs : -(2 * α) < s.re) :
    mellin (fun t : ℝ ↦ ((2 * t ^ (2 * α) * Real.exp (-t ^ 2) : ℝ) : ℂ)) s =
      Gamma (s / 2 + (α : ℂ)) := by
  have hz : 0 < (s / 2 + (α : ℂ)).re := by simp; linarith
  have hcongr : mellin (fun t : ℝ ↦ ((2 * t ^ (2 * α) * Real.exp (-t ^ 2) : ℝ) : ℂ)) s =
      mellin (fun t : ℝ ↦ (2 : ℂ) •
        ((t : ℂ) ^ ((2 * α : ℝ) : ℂ) • (Real.exp (-(t ^ (2 : ℝ))) : ℂ))) s :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [rpowExpNegSq_eq_on_Ioi α ht]
  rw [hcongr, mellin_const_smul, mellin_cpow_smul,
    mellin_comp_rpow (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (s + ((2 * α : ℝ) : ℂ)) 2,
    show (s + ((2 * α : ℝ) : ℂ)) / (2 : ℝ) = s / 2 + (α : ℂ) by push_cast; ring,
    ← GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hz]
  simp only [smul_eq_mul, real_smul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  push_cast; norm_num; ring

/-- $s \mapsto \Gamma(s/2 + \alpha)$ is vertically integrable for
$\mathrm{Re}(s) = \sigma > -2\alpha$. -/
theorem verticalIntegrable_gamma_half_add {α : ℝ} (_hα : 0 < α) {σ : ℝ} (hσ : -(2 * α) < σ) :
    VerticalIntegrable (fun s : ℂ ↦ Gamma (s / 2 + (α : ℂ))) σ := by
  have hvert : VerticalIntegrable Gamma (σ / 2 + α) :=
    verticalIntegrable_Gamma fun n hn ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcomp : Integrable (fun t : ℝ ↦ Gamma (((σ / 2 + α : ℝ) : ℂ) + (t / 2 : ℝ) * I)) := by
    simpa [div_eq_mul_inv] using hvert.comp_div (by norm_num : (2 : ℝ) ≠ 0)
  refine hcomp.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [show (((σ / 2 + α : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) =
    ((σ : ℂ) + (t : ℂ) * I) / 2 + (α : ℂ) by push_cast; ring]

/-- **Inverse Mellin formula for $\Gamma(s/2 + \alpha)$** on $\sigma > -2\alpha$, $x > 0$. -/
theorem mellinInv_gamma_half_add {α : ℝ} (hα : 0 < α) {σ : ℝ} (hσ : -(2 * α) < σ)
    {x : ℝ} (hx : 0 < x) :
    mellinInv σ (fun s : ℂ ↦ Gamma (s / 2 + (α : ℂ))) x =
      ((2 * x ^ (2 * α) * Real.exp (-x ^ 2) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ ((2 * t ^ (2 * α) * Real.exp (-t ^ 2) : ℝ) : ℂ)
  have hconv : MellinConvergent f σ :=
    mellinConvergent_rpow_mul_exp_neg_sq hα (by simpa using hσ)
  have hvert : VerticalIntegrable (mellin f) σ :=
    (verticalIntegrable_gamma_half_add hα hσ).congr (Eventually.of_forall fun t ↦
      (mellin_rpow_mul_exp_neg_sq hα (s := σ + t * I) (by simpa using hσ)).symm)
  have heq : mellinInv σ (fun s : ℂ ↦ Gamma (s / 2 + (α : ℂ))) x =
      mellinInv σ (mellin f) x :=
    congrArg (fun u ↦ (1 / (2 * π)) • u) (integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [← mellin_rpow_mul_exp_neg_sq hα (s := σ + t * I) (by simpa using hσ)]))
  have hcont : ContinuousAt f x := by
    have hrpow : ContinuousAt (fun t : ℝ ↦ t ^ (2 * α)) x :=
      (continuousAt_rpow_const x (2 * α) (Or.inl hx.ne'))
    exact Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.mul hrpow).mul (Real.continuous_exp.continuousAt.comp
        (continuous_neg.continuousAt.comp (continuous_pow 2).continuousAt)))
  exact heq.trans (mellinInv_mellin_eq σ f hx hconv hvert hcont)

/-- Unnormalized vertical-integral form of `mellinInv_gamma_half_add`. -/
theorem integral_cpow_neg_mul_gamma_half_add {α : ℝ} (hα : 0 < α) {σ : ℝ}
    (hσ : -(2 * α) < σ) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ, (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        Gamma (((σ : ℂ) + (t : ℂ) * I) / 2 + (α : ℂ)) =
      ((2 * Real.pi * (2 * x ^ (2 * α) * Real.exp (-x ^ 2)) : ℝ) : ℂ) := by
  have h := mellinInv_gamma_half_add hα hσ hx
  rw [mellinInv, real_smul] at h; simp only [smul_eq_mul] at h
  have hmul := congrArg (fun z : ℂ ↦ (2 * Real.pi : ℂ) * z) h
  rw [← mul_assoc, show (2 * Real.pi : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 by
    push_cast; field_simp, one_mul] at hmul
  simpa [Complex.ofReal_mul] using hmul

/-- The function $t \mapsto 2\sqrt{t} e^{-t^2}$ is Mellin-convergent for `-1 / 2 < s.re`. -/
theorem mellinConvergent_rpow_half_mul_exp_neg_sq {s : ℂ} (hs : -1 / 2 < s.re) :
    MellinConvergent (fun t : ℝ ↦ ((2 * Real.sqrt t * Real.exp (-t ^ 2) : ℝ) : ℂ)) s := by
  refine (mellinConvergent_rpow_mul_exp_neg_sq (α := 1 / 4) (by norm_num)
    (show -(2 * (1 / 4 : ℝ)) < s.re by linarith)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Real.sqrt_eq_rpow]; norm_num

/-- For `-1 / 2 < s.re`, the Mellin transform of $t \mapsto 2\sqrt{t} e^{-t^2}$ is
$\Gamma(s/2 + 1/4)$. -/
theorem mellin_rpow_half_mul_exp_neg_sq {s : ℂ} (hs : -1 / 2 < s.re) :
    mellin (fun t : ℝ ↦ ((2 * Real.sqrt t * Real.exp (-t ^ 2) : ℝ) : ℂ)) s =
      Gamma (s / 2 + 1 / 4) := by
  have hcongr : mellin (fun t : ℝ ↦ ((2 * Real.sqrt t * Real.exp (-t ^ 2) : ℝ) : ℂ)) s =
      mellin (fun t : ℝ ↦ ((2 * t ^ (2 * (1 / 4 : ℝ)) * Real.exp (-t ^ 2) : ℝ) : ℂ)) s :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only; rw [Real.sqrt_eq_rpow]; norm_num
  simpa [show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by norm_num] using
    hcongr.trans (mellin_rpow_mul_exp_neg_sq (α := 1 / 4) (by norm_num)
      (show -(2 * (1 / 4 : ℝ)) < s.re by linarith))

/-- $s \mapsto \Gamma(s/2 + 1/4)$ is vertically integrable for $\mathrm{Re}(s) = \sigma > -1/2$. -/
theorem verticalIntegrable_gamma_half_add_quarter {σ : ℝ} (hσ : -1 / 2 < σ) :
    VerticalIntegrable (fun s : ℂ ↦ Gamma (s / 2 + 1 / 4)) σ := by
  simpa [show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by norm_num] using
    verticalIntegrable_gamma_half_add (α := 1 / 4) (by norm_num)
      (show -(2 * (1 / 4 : ℝ)) < σ by linarith)

/-- **Inverse Mellin formula for $\Gamma(s/2 + 1/4)$** on $\sigma > -1/2$, $x > 0$. -/
theorem mellinInv_gamma_half_add_quarter {σ : ℝ} (hσ : -1 / 2 < σ) {x : ℝ} (hx : 0 < x) :
    mellinInv σ (fun s : ℂ ↦ Gamma (s / 2 + 1 / 4)) x =
      ((2 * Real.sqrt x * Real.exp (-x ^ 2) : ℝ) : ℂ) := by
  have h := mellinInv_gamma_half_add (α := 1 / 4) (by norm_num)
    (show -(2 * (1 / 4 : ℝ)) < σ by linarith) hx
  rw [show (2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  simpa [show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by norm_num] using h

/-- Unnormalized vertical-integral form of `mellinInv_gamma_half_add_quarter`. -/
theorem integral_cpow_neg_mul_gamma_half_add_quarter {σ : ℝ} (hσ : -1 / 2 < σ) {x : ℝ}
    (hx : 0 < x) :
    ∫ t : ℝ, (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        Gamma (((σ : ℂ) + (t : ℂ) * I) / 2 + 1 / 4) =
      ((2 * Real.pi * (2 * Real.sqrt x * Real.exp (-x ^ 2)) : ℝ) : ℂ) := by
  have h := integral_cpow_neg_mul_gamma_half_add (α := 1 / 4) (by norm_num)
    (show -(2 * (1 / 4 : ℝ)) < σ by linarith) hx
  rw [show (2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  simpa [show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by norm_num] using h

end PaperLib.Complex

/-! ### Section 2: Generalized smoothed AFE weight `smoothedAfeWeight` -/

namespace PaperLib.DirichletCharacter

open _root_.Complex _root_.DirichletCharacter

/-- Parity index $\kappa(\chi) \in \{0, 1\}$ of a complex Dirichlet character
(`0` when `χ` is even, `1` when `χ` is odd). -/
noncomputable def charParity {q : ℕ} (χ : _root_.DirichletCharacter ℂ q) : ℕ := by
  classical exact if χ.Even then 0 else 1

/-- Definitional unfolding of `charParity`. -/
theorem charParity_def {q : ℕ} (χ : _root_.DirichletCharacter ℂ q) :
    charParity χ = by classical exact if χ.Even then 0 else 1 := by rfl

/-- For an even Dirichlet character, `charParity χ = 0`. -/
@[simp] theorem charParity_of_even {q : ℕ} {χ : _root_.DirichletCharacter ℂ q} (he : χ.Even) :
    charParity χ = 0 := by
  classical simp [charParity_def, he]

/-- For an odd Dirichlet character, `charParity χ = 1`. -/
@[simp] theorem charParity_of_odd {q : ℕ} {χ : _root_.DirichletCharacter ℂ q} (ho : χ.Odd) :
    charParity χ = 1 := by
  classical simp [charParity_def, ho.not_even]

/-- Parity index is invariant under character inversion. -/
@[simp] theorem charParity_inv {q : ℕ} (χ : _root_.DirichletCharacter ℂ q) :
    charParity χ⁻¹ = charParity χ := by
  have hev : χ⁻¹.Even ↔ χ.Even := by
    simp only [_root_.DirichletCharacter.Even]
    have hneg : (-1 : ZMod q) = ((-1 : (ZMod q)ˣ) : ZMod q) := rfl
    rw [hneg, MulChar.inv_apply, Ring.inverse_unit, inv_neg, inv_one, Units.val_neg, Units.val_one]
  classical simp [charParity_def, hev]

/-- The generalized Mellin kernel $c^{s/2} \Gamma(s/2 + 1/4 + \kappa/2) /
(s\,\Gamma(1/4 + \kappa/2))$. -/
noncomputable def smoothedAfeKernel (κ : ℕ) (c : ℝ) (s : ℂ) : ℂ :=
  (c : ℂ) ^ (s / 2) * Complex.Gamma (s / 2 + (1 / 4 + (κ : ℂ) / 2)) /
    (s * Complex.Gamma (1 / 4 + (κ : ℂ) / 2))

/-- Definitional unfolding of `smoothedAfeKernel`. -/
theorem smoothedAfeKernel_def (κ : ℕ) (c : ℝ) (s : ℂ) :
    smoothedAfeKernel κ c s =
      (c : ℂ) ^ (s / 2) * Complex.Gamma (s / 2 + (1 / 4 + (κ : ℂ) / 2)) /
        (s * Complex.Gamma (1 / 4 + (κ : ℂ) / 2)) := by rfl

@[simp] theorem smoothedAfeKernel_zero (κ : ℕ) (c : ℝ) :
    smoothedAfeKernel κ c 0 = 0 := by simp [smoothedAfeKernel]

/-- The generalized smoothed approximate functional equation weight $V_{\kappa, c}(x)$ for
$x > 0$ ($0$ for $x \le 0$). -/
noncomputable def smoothedAfeWeight (κ : ℕ) (c : ℝ) (x : ℝ) : ℝ :=
  if 0 < x then (mellinInv 2 (smoothedAfeKernel κ c) x).re else 0

/-- Definitional unfolding of `smoothedAfeWeight` for `0 < x`. -/
theorem smoothedAfeWeight_def (κ : ℕ) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    smoothedAfeWeight κ c x = (mellinInv 2 (smoothedAfeKernel κ c) x).re := by
  simp [smoothedAfeWeight, hx]

/-- `smoothedAfeWeight` vanishes for nonpositive arguments `x ≤ 0`. -/
theorem smoothedAfeWeight_of_nonpos (κ : ℕ) (c : ℝ) {x : ℝ} (hx : x ≤ 0) :
    smoothedAfeWeight κ c x = 0 := by
  simp [smoothedAfeWeight, not_lt.mpr hx]

@[simp] theorem smoothedAfeWeight_zero (κ : ℕ) (c : ℝ) : smoothedAfeWeight κ c 0 = 0 :=
  smoothedAfeWeight_of_nonpos κ c le_rfl

/-- The complementary incomplete-gamma integral representation of $V_{\kappa, c}(x)$. -/
noncomputable def smoothedAfeTailIntegral (κ : ℕ) (c : ℝ) (x : ℝ) : ℝ :=
  (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) *
    ∫ u in Ioi x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c)

/-- Definitional unfolding of `smoothedAfeTailIntegral`. -/
theorem smoothedAfeTailIntegral_def (κ : ℕ) (c : ℝ) (x : ℝ) :
    smoothedAfeTailIntegral κ c x =
      (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) *
        ∫ u in Ioi x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) := by rfl

private lemma alpha_pos (κ : ℕ) : 0 < 1 / 4 + (κ : ℝ) / 2 := by positivity

private lemma real_gamma_alpha_pos (κ : ℕ) : 0 < Real.Gamma (1 / 4 + (κ : ℝ) / 2) :=
  Real.Gamma_pos_of_pos (alpha_pos κ)

private lemma complex_gamma_alpha_eq (κ : ℕ) :
    Complex.Gamma (1 / 4 + (κ : ℂ) / 2) = (Real.Gamma (1 / 4 + (κ : ℝ) / 2) : ℂ) := by
  simpa [show ((1 / 4 + (κ : ℝ) / 2 : ℝ) : ℂ) = 1 / 4 + (κ : ℂ) / 2 by push_cast; ring] using
    Complex.Gamma_ofReal (1 / 4 + (κ : ℝ) / 2)

private lemma complex_gamma_alpha_ne_zero (κ : ℕ) :
    Complex.Gamma (1 / 4 + (κ : ℂ) / 2) ≠ 0 := by
  rw [complex_gamma_alpha_eq]; exact Complex.ofReal_ne_zero.mpr (real_gamma_alpha_pos κ).ne'

private lemma cpow_div_two_eq {c : ℝ} (hc : 0 < c) (w : ℂ) :
    (c : ℂ) ^ (w / 2) = ((Real.sqrt c⁻¹ : ℝ) : ℂ) ^ (-w) := by
  have hsqrt_pos : 0 < Real.sqrt c⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hc)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne')]
  have hlog : Complex.log ((Real.sqrt c⁻¹ : ℝ) : ℂ) =
      ((-(1 / 2 : ℝ) * Real.log c : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hsqrt_pos.le, Real.sqrt_eq_rpow, Real.log_rpow (inv_pos.mpr hc),
      Real.log_inv]; push_cast; ring
  congr 1; rw [← Complex.ofReal_log hc.le, hlog]; push_cast; ring

private lemma sq_div_ge_mul_sub {c : ℝ} (hc : 0 < c) (a u : ℝ) :
    a * u - c * a ^ 2 / 4 ≤ u ^ 2 / c := by
  have hsq : 0 ≤ (u - c * a / 2) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  have hid : u ^ 2 / c - (a * u - c * a ^ 2 / 4) = (u - c * a / 2) ^ 2 / c := by
    field_simp [hc.ne']; ring
  linarith

private lemma pow_mul_exp_neg_sq_div_le {c : ℝ} (hc : 0 < c) (m : ℕ) (b : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    x ^ m * Real.exp (-x ^ 2 / c) ≤
      ((m.factorial : ℝ) * Real.exp (c * (b + 1) ^ 2 / 4)) * Real.exp (-b * x) := by
  have hfact : x ^ m ≤ (m.factorial : ℝ) * Real.exp x := by
    rw [mul_comm (m.factorial : ℝ)]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
      (Real.pow_div_factorial_le_exp x hx m)
  have hexp : Real.exp (-x ^ 2 / c) ≤
      Real.exp (c * (b + 1) ^ 2 / 4) * Real.exp (-(b + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have hsq := sq_div_ge_mul_sub hc (b + 1) x
      rw [show -x ^ 2 / c = -(x ^ 2 / c) by ring, show -(b + 1) * x = -((b + 1) * x) by ring]
      linarith)
  calc _ ≤ ((m.factorial : ℝ) * Real.exp x) *
          (Real.exp (c * (b + 1) ^ 2 / 4) * Real.exp (-(b + 1) * x)) :=
          mul_le_mul hfact hexp (Real.exp_pos _).le (by positivity)
    _ = ((m.factorial : ℝ) * Real.exp (c * (b + 1) ^ 2 / 4)) *
          (Real.exp x * Real.exp (-(b + 1) * x)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

private lemma rpow_kappa_mul_exp_neg_sq_div_le (κ : ℕ) {c : ℝ} (hc : 0 < c) (b : ℝ)
    {u : ℝ} (hu : 1 ≤ u) :
    u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) ≤
      ((κ.factorial : ℝ) * Real.exp (c * (b + 1) ^ 2 / 4)) * Real.exp (-b * u) := by
  have hpow : u ^ ((κ : ℝ) - 1 / 2) ≤ u ^ κ := by
    rw [← Real.rpow_natCast u κ]
    exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans
    (pow_mul_exp_neg_sq_div_le hc κ b (zero_le_one.trans hu))

private lemma integrableOn_tailIntegrand_Ioi_zero (κ : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hIoc : IntegrableOn (fun u : ℝ ↦ u ^ ((κ : ℝ) - 1 / 2)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow'
          (by linarith [Nat.cast_nonneg (α := ℝ) κ] : (-1 : ℝ) < (κ : ℝ) - 1 / 2))
    refine hIoc.mono' (((ContinuousOn.rpow_const continuousOn_id fun u hu ↦
        Or.inl (Set.mem_Ioc.mp hu).1.ne').mul (by fun_prop)).aestronglyMeasurable
        measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 ≤ u ^ ((κ : ℝ) - 1 / 2) := Real.rpow_nonneg hu.1.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu0 (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hu0
      (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) hc.le))
  · let K : ℝ := (κ.factorial : ℝ) * Real.exp (c * ((1 : ℝ) + 1) ^ 2 / 4)
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).const_mul K).mono'
      (((ContinuousOn.rpow_const continuousOn_id fun u hu ↦
        Or.inl (zero_lt_one.trans (Set.mem_Ioi.mp hu)).ne').mul (by fun_prop)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u ^ ((κ : ℝ) - 1 / 2) := Real.rpow_nonneg (zero_lt_one.trans hu).le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu0 (Real.exp_pos _).le)]
    exact rpow_kappa_mul_exp_neg_sq_div_le κ hc 1 hu.le

private lemma integrableOn_tailIntegrand_Ioi (κ : ℕ) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun u : ℝ ↦ u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c)) (Ioi x) :=
  (integrableOn_tailIntegrand_Ioi_zero κ hc).mono_set (Ioi_subset_Ioi hx)

private lemma integral_tailIntegrand_Ioi_zero (κ : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (0 : ℝ), u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) =
      (Real.Gamma (1 / 4 + (κ : ℝ) / 2) / 2) * c ^ (1 / 4 + (κ : ℝ) / 2) := by
  let α : ℝ := 1 / 4 + (κ : ℝ) / 2; have hα : 0 < α := alpha_pos κ
  let a : ℝ := Real.sqrt c⁻¹; have ha : 0 < a := Real.sqrt_pos.mpr (inv_pos.mpr hc)
  have hm := PaperLib.Complex.mellin_rpow_mul_exp_neg_sq hα (s := 0) (by simp; linarith)
  rw [zero_div, zero_add] at hm
  have hm_real : (mellin (fun t : ℝ ↦ ((2 * t ^ (2 * α) * Real.exp (-t ^ 2) : ℝ) : ℂ)) 0).re =
      Real.Gamma α := by
    rw [hm, Complex.Gamma_ofReal, Complex.ofReal_re]
  have hm_eq : mellin (fun t : ℝ ↦ ((2 * t ^ (2 * α) * Real.exp (-t ^ 2) : ℝ) : ℂ)) 0 =
      ((2 * ∫ t in Ioi (0 : ℝ), t ^ ((κ : ℝ) - 1 / 2) * Real.exp (-t ^ 2) : ℝ) : ℂ) := by
    rw [mellin]
    have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((0 : ℂ) - 1) •
          ((2 * t ^ (2 * α) * Real.exp (-t ^ 2) : ℝ) : ℂ))
        (fun t : ℝ ↦ ((2 * (t ^ ((κ : ℝ) - 1 / 2) * Real.exp (-t ^ 2)) : ℝ) : ℂ)) (Ioi 0) :=
      fun t ht ↦ by
        have hpow : (t : ℂ) ^ ((0 : ℂ) - 1) = ((t ^ (-1 : ℝ) : ℝ) : ℂ) := by
          rw [zero_sub, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow ht.le]
        dsimp only; rw [smul_eq_mul, hpow, ← Complex.ofReal_mul]; congr 1
        have hexp : t ^ (-1 : ℝ) * t ^ (2 * α) = t ^ ((κ : ℝ) - 1 / 2) := by
          rw [← Real.rpow_add ht]; congr 1; dsimp only [α]; ring
        calc _ = 2 * ((t ^ (-1 : ℝ) * t ^ (2 * α)) * Real.exp (-t ^ 2)) := by ring
          _ = _ := by rw [hexp]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_complex_ofReal,
      integral_const_mul, Complex.ofReal_mul]
  rw [hm_eq, Complex.ofReal_re] at hm_real
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ t ^ ((κ : ℝ) - 1 / 2) * Real.exp (-t ^ 2)) 0 ha
  rw [mul_zero, smul_eq_mul] at hcomp
  have hscale : ∫ u in Ioi (0 : ℝ), (a * u) ^ ((κ : ℝ) - 1 / 2) * Real.exp (-(a * u) ^ 2) =
      a ^ ((κ : ℝ) - 1 / 2) *
        ∫ u in Ioi (0 : ℝ), u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [Real.mul_rpow ha.le hu.le, mul_pow, Real.sq_sqrt (inv_pos.mpr hc).le,
      show -(c⁻¹ * u ^ 2) = -u ^ 2 / c by ring, mul_assoc]
  rw [hscale, show ∫ t in Ioi (0 : ℝ), t ^ ((κ : ℝ) - 1 / 2) * Real.exp (-t ^ 2) =
    Real.Gamma α / 2 by linarith] at hcomp
  have ha_inv : a⁻¹ * (a ^ ((κ : ℝ) - 1 / 2))⁻¹ = c ^ α := by
    rw [← Real.rpow_neg_one, ← Real.rpow_neg ha.le, ← Real.rpow_add ha,
      show (-1 : ℝ) + -((κ : ℝ) - 1 / 2) = -(2 * α) by dsimp only [α]; ring,
      show a = (c⁻¹) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
      ← Real.rpow_mul (inv_pos.mpr hc).le, show (1 / 2 : ℝ) * -(2 * α) = -α by ring,
      Real.rpow_neg (inv_pos.mpr hc).le, ← Real.inv_rpow (inv_pos.mpr hc).le, inv_inv]
  calc _ = (a ^ ((κ : ℝ) - 1 / 2))⁻¹ * (a⁻¹ * (Real.Gamma α / 2)) := by
          rw [eq_inv_mul_iff_mul_eq₀ (Real.rpow_pos_of_pos ha _).ne', hcomp]
    _ = (Real.Gamma α / 2) * (a⁻¹ * (a ^ ((κ : ℝ) - 1 / 2))⁻¹) := by ring
    _ = _ := by rw [ha_inv]

/-- At $x = 0$, `smoothedAfeTailIntegral κ c 0 = 1` for every `κ : ℕ` and `0 < c`. -/
theorem smoothedAfeTailIntegral_zero (κ : ℕ) {c : ℝ} (hc : 0 < c) :
    smoothedAfeTailIntegral κ c 0 = 1 := by
  rw [smoothedAfeTailIntegral_def, integral_tailIntegrand_Ioi_zero κ hc]
  have hpow : c ^ (-(1 / 4 + (κ : ℝ) / 2)) * c ^ (1 / 4 + (κ : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  calc _ = (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2) * (Real.Gamma (1 / 4 + (κ : ℝ) / 2) / 2)) *
          (c ^ (-(1 / 4 + (κ : ℝ) / 2)) * c ^ (1 / 4 + (κ : ℝ) / 2)) := by ring
    _ = 1 := by rw [hpow, mul_one]; field_simp [(real_gamma_alpha_pos κ).ne']

/-- The Mellin kernel `smoothedAfeKernel κ c` is vertically integrable on
$\mathrm{Re}(s) = \sigma > 0$ for every `κ : ℕ` and `0 < c`. -/
theorem verticalIntegrable_smoothedAfeKernel (κ : ℕ) {c : ℝ} (hc : 0 < c) {σ : ℝ} (hσ : 0 < σ) :
    VerticalIntegrable (smoothedAfeKernel κ c) σ := by
  let α : ℝ := 1 / 4 + (κ : ℝ) / 2; have hα : 0 < α := alpha_pos κ
  have hvert := PaperLib.Complex.verticalIntegrable_gamma_half_add hα
    (show -(2 * α) < σ by linarith)
  refine (hvert.norm.const_mul (c ^ (σ / 2) / (σ * Real.Gamma α))).mono'
    (Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun t ↦ ?_))
    (Eventually.of_forall fun t ↦ ?_)
  · have hre : 0 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
    have hs0 : (σ : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by simp [h] at hre
    have hgam : ∀ m : ℕ, ((σ : ℂ) + (t : ℂ) * I) / 2 + (1 / 4 + (κ : ℂ) / 2) ≠ -m := fun m h ↦ by
      have hm := congrArg Complex.re h
      simp only [add_re, div_ofNat_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, one_re, natCast_re, neg_re] at hm
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) κ]
    have hdiff : DifferentiableAt ℂ (smoothedAfeKernel κ c) ((σ : ℂ) + (t : ℂ) * I) := by
      unfold smoothedAfeKernel
      have hpow_d : DifferentiableAt ℂ (fun z : ℂ ↦ (c : ℂ) ^ (z / (2 : ℂ)))
          ((σ : ℂ) + (t : ℂ) * I) := ((differentiable_id.div_const (2 : ℂ)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))).differentiableAt
      have hgam_d : DifferentiableAt ℂ
          (fun z : ℂ ↦ Complex.Gamma (z / (2 : ℂ) + (1 / 4 + (κ : ℂ) / 2)))
          ((σ : ℂ) + (t : ℂ) * I) := DifferentiableAt.comp ((σ : ℂ) + (t : ℂ) * I)
        (differentiableAt_Gamma _ hgam)
        ((differentiableAt_id.div_const (2 : ℂ)).add_const _)
      exact (hpow_d.mul hgam_d).div (differentiableAt_id.mul_const _)
        (mul_ne_zero hs0 (complex_gamma_alpha_ne_zero κ))
    exact ContinuousAt.comp (x := t) (g := smoothedAfeKernel κ c) hdiff.continuousAt
      (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
  · rw [smoothedAfeKernel, norm_div, norm_mul, norm_mul]
    have hnorm_pow : ‖(c : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) / 2)‖ = c ^ (σ / 2) := by
      rw [show ((σ : ℂ) + (t : ℂ) * I) / 2 = ((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I by
          push_cast; ring, Complex.norm_cpow_eq_rpow_re_of_pos hc]; simp
    have hnorm_den :
        σ * Real.Gamma α ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖Complex.Gamma (α : ℂ)‖ := by
      have hα_c : ((α : ℝ) : ℂ) = 1 / 4 + (κ : ℂ) / 2 := by dsimp only [α]; push_cast; ring
      rw [hα_c, complex_gamma_alpha_eq, Complex.norm_real,
        Real.norm_of_nonneg (real_gamma_alpha_pos κ).le]
      exact mul_le_mul_of_nonneg_right
        (by simpa [abs_of_pos hσ] using Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * I))
        (real_gamma_alpha_pos κ).le
    rw [hnorm_pow, show (1 / 4 + (κ : ℂ) / 2) = ((α : ℝ) : ℂ) by dsimp only [α]; push_cast; ring]
    calc _ ≤ c ^ (σ / 2) *
          ‖Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2 + (α : ℂ))‖ / (σ * Real.Gamma α) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hnorm_den
      _ = _ := by ring

private lemma eval_afe_deriv_factor (κ : ℕ) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    -((2 * Real.pi)⁻¹) * (x⁻¹ * (Real.Gamma (1 / 4 + (κ : ℝ) / 2))⁻¹ *
      (2 * Real.pi * (2 * (Real.sqrt c⁻¹ * x) ^ (2 * (1 / 4 + (κ : ℝ) / 2)) *
        Real.exp (-(Real.sqrt c⁻¹ * x) ^ 2)))) =
    -((2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) *
      x ^ ((κ : ℝ) - 1 / 2) * Real.exp (-x ^ 2 / c)) := by
  let a : ℝ := Real.sqrt c⁻¹; have ha : 0 < a := Real.sqrt_pos.mpr (inv_pos.mpr hc)
  have hrpow_a : a ^ (2 * (1 / 4 + (κ : ℝ) / 2)) = c ^ (-(1 / 4 + (κ : ℝ) / 2)) := by
    rw [show a = (c⁻¹) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
      ← Real.rpow_mul (inv_pos.mpr hc).le,
      show (1 / 2 : ℝ) * (2 * (1 / 4 + (κ : ℝ) / 2)) = 1 / 4 + (κ : ℝ) / 2 by ring,
      Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  have hrpow_x : x⁻¹ * x ^ (2 * (1 / 4 + (κ : ℝ) / 2)) = x ^ ((κ : ℝ) - 1 / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]; congr 1; ring
  have hsq : -(a * x) ^ 2 = -x ^ 2 / c := by
    dsimp only [a]; rw [mul_pow, Real.sq_sqrt (inv_pos.mpr hc).le]; ring
  rw [Real.mul_rpow ha.le hx.le, hrpow_a, hsq]
  calc _ = -((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (2 * (Real.Gamma (1 / 4 + (κ : ℝ) / 2))⁻¹ *
          c ^ (-(1 / 4 + (κ : ℝ) / 2)) * (x⁻¹ * x ^ (2 * (1 / 4 + (κ : ℝ) / 2))) *
          Real.exp (-x ^ 2 / c)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (by positivity), neg_one_mul, hrpow_x]; ring

private lemma hasDerivAt_mellinInv_smoothedAfeKernel (κ : ℕ) {c : ℝ} (hc : 0 < c) {σ : ℝ}
    (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (mellinInv σ (smoothedAfeKernel κ c))
      ((-((2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) *
        x ^ ((κ : ℝ) - 1 / 2) * Real.exp (-x ^ 2 / c) : ℝ) : ℂ)) x := by
  let α : ℝ := 1 / 4 + (κ : ℝ) / 2; have hα : 0 < α := alpha_pos κ
  let a : ℝ := Real.sqrt c⁻¹; have ha : 0 < a := Real.sqrt_pos.mpr (inv_pos.mpr hc)
  have hα_c : ((α : ℝ) : ℂ) = 1 / 4 + (κ : ℂ) / 2 := by dsimp only [α]; push_cast; ring
  let F : ℝ → ℝ → ℂ := fun y t ↦
    (y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) * smoothedAfeKernel κ c ((σ : ℂ) + (t : ℂ) * I)
  let F' : ℝ → ℝ → ℂ := fun y t ↦ -((y : ℂ)⁻¹ * (Complex.Gamma (1 / 4 + (κ : ℂ) / 2))⁻¹) *
    (((a * y : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
      Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2 + (α : ℂ)))
  let s : Set ℝ := Metric.ball x (x / 2); have hs : s ∈ 𝓝 x := Metric.ball_mem_nhds x (half_pos hx)
  have hy_pos : ∀ y ∈ s, x / 2 < y ∧ y < 3 * x / 2 := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; exact ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) volume := by
    filter_upwards [hs] with y hy
    exact (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr
      (by linarith [(hy_pos y hy).1])))).aestronglyMeasurable.mul
      (verticalIntegrable_smoothedAfeKernel κ hc hσ).1
  have hF_int : Integrable (F x) volume :=
    ((verticalIntegrable_smoothedAfeKernel κ hc hσ).norm.const_mul (x ^ (-σ))).mono'
      ((Continuous.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).aestronglyMeasurable.mul
        (verticalIntegrable_smoothedAfeKernel κ hc hσ).1) (Eventually.of_forall fun t ↦ by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp)
  have hF'_meas : AEStronglyMeasurable (F' x) volume := by
    have hpow : Continuous fun t : ℝ ↦ -((x : ℂ)⁻¹ * (Complex.Gamma (1 / 4 + (κ : ℂ) / 2))⁻¹) *
        ((a * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) :=
      continuous_const.mul (Continuous.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity))))
    have hprod := hpow.aestronglyMeasurable.mul
      (PaperLib.Complex.verticalIntegrable_gamma_half_add hα (show -(2 * α) < σ by linarith)).1
    exact hprod.congr (Eventually.of_forall fun t ↦ by dsimp only [F', Pi.mul_apply]; ring)
  let B : ℝ := (x / 2)⁻¹ * (Real.Gamma α)⁻¹ * (a * (x / 2)) ^ (-σ)
  let bound : ℝ → ℝ := fun t ↦ B * ‖Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2 + (α : ℂ))‖
  have hbound_int : Integrable bound volume :=
    (PaperLib.Complex.verticalIntegrable_gamma_half_add hα
      (show -(2 * α) < σ by linarith)).norm.const_mul B
  have h_bound : ∀ᵐ t ∂volume, ∀ y ∈ s, ‖F' y t‖ ≤ bound t := Eventually.of_forall fun t y hy ↦ by
    obtain ⟨hlo, _⟩ := hy_pos y hy
    have h1 : ‖(y : ℂ)⁻¹‖ ≤ (x / 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact inv_anti₀ (by linarith) hlo.le
    have h2 : ‖(Complex.Gamma (1 / 4 + (κ : ℂ) / 2))⁻¹‖ = (Real.Gamma α)⁻¹ := by
      rw [norm_inv, complex_gamma_alpha_eq, Complex.norm_real,
        Real.norm_of_nonneg (real_gamma_alpha_pos κ).le]
    have h3 : ‖((a * y : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ (a * (x / 2)) ^ (-σ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos ha (by linarith))]
      simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left hlo.le ha.le) (by linarith : -σ ≤ 0)
    dsimp only [F', bound, B]; rw [norm_mul, norm_neg, norm_mul, norm_mul, h2]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (real_gamma_alpha_pos κ).le))
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) (by positivity) (by positivity)).trans_eq
      (by ring)
  have h_diff : ∀ᵐ t ∂volume, ∀ y ∈ s, HasDerivAt (fun z ↦ F z t) (F' y t) y :=
    Eventually.of_forall fun t y hy ↦ by
      have hy0 : y ≠ 0 := by linarith [(hy_pos y hy).1]
      let w : ℂ := (σ : ℂ) + (t : ℂ) * I
      have hw0 : w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [w] at this; linarith
      have hd := (hasDerivAt_ofReal_cpow_const hy0 (neg_ne_zero.mpr hw0)).mul_const
        (smoothedAfeKernel κ c w)
      have heq : (-w * (y : ℂ) ^ (-w - 1)) * smoothedAfeKernel κ c w = F' y t := by
        dsimp only [F', smoothedAfeKernel]
        rw [show (y : ℂ) ^ (-w - 1) = (y : ℂ)⁻¹ * (y : ℂ) ^ (-w) by
            rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy0),
              Complex.cpow_neg_one, mul_comm],
          show ((a * y : ℝ) : ℂ) ^ (-w) = ((a : ℝ) : ℂ) ^ (-w) * (y : ℂ) ^ (-w) by
            rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le
              (by linarith [(hy_pos y hy).1])],
          ← show (c : ℂ) ^ (w / 2) = ((a : ℝ) : ℂ) ^ (-w) from cpow_div_two_eq hc w]
        dsimp only [w]; rw [← hα_c]
        generalize Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2 + (α : ℂ)) = G
        rw [show -((σ : ℂ) + (t : ℂ) * I) * ((y : ℂ)⁻¹ * (y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) *
            ((c : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) / 2) * G /
              (((σ : ℂ) + (t : ℂ) * I) * Complex.Gamma (α : ℂ))) =
          -((y : ℂ)⁻¹ * ((c : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) / 2) *
            (y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) *
            (((σ : ℂ) + (t : ℂ) * I) * G /
              (((σ : ℂ) + (t : ℂ) * I) * Complex.Gamma (α : ℂ)))) by ring,
          mul_div_mul_left _ _ hw0]; ring
      rwa [heq] at hd
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    hF_int hF'_meas h_bound hbound_int h_diff
  have hconst_deriv := hderiv_int.const_smul (1 / (2 * Real.pi) : ℝ)
  have heval_F' : (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, F' x t =
      ((-((2 / Real.Gamma α) * c ^ (-α) * x ^ ((κ : ℝ) - 1 / 2) * Real.exp (-x ^ 2 / c) : ℝ) :
        ℂ)) := by
    have hpull : ∫ t : ℝ, F' x t = -((x : ℂ)⁻¹ * (Complex.Gamma (1 / 4 + (κ : ℂ) / 2))⁻¹) *
        ∫ t : ℝ, ((a * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2 + (α : ℂ)) := by
      simpa only [F'] using
        integral_const_mul (-((x : ℂ)⁻¹ * (Complex.Gamma (1 / 4 + (κ : ℂ) / 2))⁻¹)) _
    have hint_g := PaperLib.Complex.integral_cpow_neg_mul_gamma_half_add hα
      (σ := σ) (by linarith) (mul_pos ha hx)
    rw [real_smul, hpull, hint_g, complex_gamma_alpha_eq]
    have hfac' : (1 / (2 * Real.pi)) * (-(x⁻¹ * (Real.Gamma α)⁻¹) *
        (2 * Real.pi * (2 * (a * x) ^ (2 * α) * Real.exp (-(a * x) ^ 2)))) =
        -((2 / Real.Gamma α) * c ^ (-α) * x ^ ((κ : ℝ) - 1 / 2) * Real.exp (-x ^ 2 / c)) := by
      rw [← eval_afe_deriv_factor κ hc hx]; dsimp only [a, α]; ring
    dsimp only [α] at hfac' ⊢
    simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_neg]; rw [hfac']
  rwa [heval_F'] at hconst_deriv

private lemma mellinInv_smoothedAfeKernel_eq_tailIntegral (κ : ℕ) {c : ℝ} (hc : 0 < c) {σ : ℝ}
    (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    mellinInv σ (smoothedAfeKernel κ c) x = (smoothedAfeTailIntegral κ c x : ℂ) := by
  let g : ℝ → ℝ := fun y ↦ -((2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) *
    y ^ ((κ : ℝ) - 1 / 2) * Real.exp (-y ^ 2 / c))
  have hderiv_tail : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (smoothedAfeTailIntegral κ c) (g y) y :=
    fun y hy ↦ by
      let a : ℝ := y / 2; have ha : 0 < a := half_pos hy; have ha_y : a < y := half_lt_self hy
      let f : ℝ → ℝ := fun u ↦ u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c)
      have hf_cont : ContinuousOn f (Ici a) := (ContinuousOn.rpow_const continuousOn_id fun u hu ↦
        Or.inl (ha.trans_le hu).ne').mul (by fun_prop)
      have hFTC := (intervalIntegral.integral_hasStrictDerivAt_right
        ((hf_cont.mono (by rw [uIcc_of_le ha_y.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
        ((hf_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi y ha_y)
        (hf_cont.continuousAt (Ici_mem_nhds ha_y))).hasDerivAt
      have hev : (fun z : ℝ ↦ (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) *
          c ^ (-(1 / 4 + (κ : ℝ) / 2)) * ((∫ u in Ioi a, f u) - ∫ u in a..z, f u)) =ᶠ[𝓝 y]
          smoothedAfeTailIntegral κ c := by
        filter_upwards [Ioi_mem_nhds ha_y] with z hz
        have hza : a ≤ z := (mem_Ioi.mp hz).le
        have hsplit : ∫ u in Ioi a, f u = (∫ u in a..z, f u) + ∫ u in Ioi z, f u := by
          rw [intervalIntegral.integral_of_le hza, (Ioc_union_Ioi_eq_Ioi hza).symm,
            setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
              ((integrableOn_tailIntegrand_Ioi κ hc ha.le).mono_set Ioc_subset_Ioi_self)
              (integrableOn_tailIntegrand_Ioi κ hc (ha.le.trans hza))]
        rw [smoothedAfeTailIntegral_def, hsplit]
        change _ = (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) *
          ∫ u in Ioi z, f u; ring
      have hD := (((hasDerivAt_const y (∫ u in Ioi a, f u)).sub hFTC).const_mul
        ((2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) *
          c ^ (-(1 / 4 + (κ : ℝ) / 2)))).congr_of_eventuallyEq hev.symm
      convert hD using 1; dsimp only [g, f]; ring
  let D : ℝ → ℂ := fun y ↦
    mellinInv σ (smoothedAfeKernel κ c) y - (smoothedAfeTailIntegral κ c y : ℂ)
  have hD_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt D 0 y := fun y hy ↦ by
    convert (hasDerivAt_mellinInv_smoothedAfeKernel κ hc hσ hy).sub
      ((hderiv_tail y hy).ofReal_comp) using 1
    dsimp only [g]; push_cast; ring
  have hD_const : ∀ y ∈ Ioi (0 : ℝ), D y = D x := fun y hy ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun z hz ↦ (hD_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hD_deriv z hz).deriv) hy hx
  have hlim_mellin : Tendsto (fun y : ℝ ↦ mellinInv σ (smoothedAfeKernel κ c) y) atTop (𝓝 0) := by
    let C : ℝ := (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖smoothedAfeKernel κ c ((σ : ℂ) + (t : ℂ) * I)‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa [mul_zero] using (tendsto_rpow_neg_atTop hσ).const_mul C)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [mellinInv, real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [smul_eq_mul]
    have hint : ‖∫ t : ℝ, (y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        smoothedAfeKernel κ c ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        y ^ (-σ) * ∫ t : ℝ, ‖smoothedAfeKernel κ c ((σ : ℂ) + (t : ℂ) * I)‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
    exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by dsimp only [C]; ring)
  have hlim_tail : Tendsto (smoothedAfeTailIntegral κ c) atTop (𝓝 0) := by
    let K : ℝ := (κ.factorial : ℝ) * Real.exp (c * ((1 : ℝ) + 1) ^ 2 / 4)
    let M : ℝ := (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) * K
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      (by simpa [mul_zero] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul M)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hpos_int : 0 ≤ ∫ u in Ioi y, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) :=
      setIntegral_nonneg measurableSet_Ioi fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp hu]) _) (Real.exp_pos _).le
    have hle_int : ∫ u in Ioi y, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) ≤
        K * Real.exp (-y) := by
      have h1 := setIntegral_mono_on (integrableOn_tailIntegrand_Ioi κ hc (by linarith))
        ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) y).const_mul K)
        measurableSet_Ioi fun u hu ↦ rpow_kappa_mul_exp_neg_sq_div_le κ hc 1
          (hy.trans (mem_Ioi.mp hu).le)
      refine h1.trans_eq ?_
      rw [integral_const_mul, show (fun u : ℝ ↦ Real.exp ((-1 : ℝ) * u)) =
        fun u : ℝ ↦ Real.exp (-u) from by funext u; rw [neg_one_mul], integral_exp_neg_Ioi y]
    rw [Real.norm_eq_abs, smoothedAfeTailIntegral_def,
      abs_of_nonneg (mul_nonneg (by positivity) hpos_int)]
    exact (mul_le_mul_of_nonneg_left hle_int (by positivity)).trans_eq (by dsimp only [M]; ring)
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    simpa using hlim_mellin.sub (Complex.continuous_ofReal.tendsto 0 |>.comp hlim_tail)
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
    (hD_lim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ hD_const y hy)))

/-- For $\sigma > 0$, $0 < c$, and $x > 0$,
`(smoothedAfeWeight κ c x : ℂ) = mellinInv σ (smoothedAfeKernel κ c) x`. -/
theorem ofReal_smoothedAfeWeight_eq_mellinInv (κ : ℕ) {c : ℝ} (hc : 0 < c) {σ : ℝ} (hσ : 0 < σ)
    {x : ℝ} (hx : 0 < x) :
    (smoothedAfeWeight κ c x : ℂ) = mellinInv σ (smoothedAfeKernel κ c) x := by
  rw [smoothedAfeWeight_def κ c hx,
    mellinInv_smoothedAfeKernel_eq_tailIntegral κ hc (σ := 2) (by norm_num) hx,
    Complex.ofReal_re, mellinInv_smoothedAfeKernel_eq_tailIntegral κ hc hσ hx]

/-- **Complementary incomplete-gamma representation of $V_{\kappa, c}(x)$** for $x > 0$. -/
theorem smoothedAfeWeight_eq_tailIntegral (κ : ℕ) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    smoothedAfeWeight κ c x = smoothedAfeTailIntegral κ c x :=
  Complex.ofReal_inj.mp
    ((ofReal_smoothedAfeWeight_eq_mellinInv κ hc (σ := 2) (by norm_num) hx).trans
      (mellinInv_smoothedAfeKernel_eq_tailIntegral κ hc (σ := 2) (by norm_num) hx))

/-- **Scale-invariance / rescaling identity**: for any `c₁ > 0`, `c₂ > 0`, and `x : ℝ`,
`smoothedAfeWeight κ c₁ x = smoothedAfeWeight κ c₂ (x * Real.sqrt (c₂ / c₁))`. -/
theorem smoothedAfeWeight_rescale (κ : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (x : ℝ) :
    smoothedAfeWeight κ c₁ x = smoothedAfeWeight κ c₂ (x * Real.sqrt (c₂ / c₁)) := by
  let r : ℝ := Real.sqrt (c₂ / c₁); have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hc₂ hc₁)
  rcases le_or_gt x 0 with hx | hx
  · rw [smoothedAfeWeight_of_nonpos κ c₁ hx,
      smoothedAfeWeight_of_nonpos κ c₂ (mul_nonpos_of_nonpos_of_nonneg hx hr.le)]
  · rw [smoothedAfeWeight_eq_tailIntegral κ hc₁ hx,
      smoothedAfeWeight_eq_tailIntegral κ hc₂ (mul_pos hx hr),
      smoothedAfeTailIntegral_def, smoothedAfeTailIntegral_def]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c₂)) x hr
    rw [mul_comm r x, smul_eq_mul] at hcomp
    have hscale : ∫ u in Ioi x, (r * u) ^ ((κ : ℝ) - 1 / 2) * Real.exp (-(r * u) ^ 2 / c₂) =
        r ^ ((κ : ℝ) - 1 / 2) *
          ∫ u in Ioi x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c₁) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 ≤ u := hx.le.trans (mem_Ioi.mp hu).le
      rw [Real.mul_rpow hr.le hu0, mul_pow, Real.sq_sqrt (div_pos hc₂ hc₁).le,
        show -(c₂ / c₁ * u ^ 2) / c₂ = -u ^ 2 / c₁ by field_simp [hc₁.ne', hc₂.ne'], mul_assoc]
    rw [hscale] at hcomp
    have hint : ∫ v in Ioi (x * r), v ^ ((κ : ℝ) - 1 / 2) * Real.exp (-v ^ 2 / c₂) =
        r * r ^ ((κ : ℝ) - 1 / 2) *
          ∫ u in Ioi x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c₁) :=
      ((inv_mul_eq_iff_eq_mul₀ hr.ne').mp hcomp.symm).trans (by ring)
    rw [hint]
    have hpow : c₂ ^ (-(1 / 4 + (κ : ℝ) / 2)) * (r * r ^ ((κ : ℝ) - 1 / 2)) =
        c₁ ^ (-(1 / 4 + (κ : ℝ) / 2)) := by
      have hr_pow : r * r ^ ((κ : ℝ) - 1 / 2) = (c₂ / c₁) ^ (1 / 4 + (κ : ℝ) / 2) := by
        rw [← Real.rpow_one_add' hr.le (by linarith [Nat.cast_nonneg (α := ℝ) κ]),
          show (1 : ℝ) + ((κ : ℝ) - 1 / 2) = 1 / 2 + (κ : ℝ) by ring,
          show r = (c₂ / c₁) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
          ← Real.rpow_mul (div_pos hc₂ hc₁).le]
        congr 1; ring
      rw [hr_pow, Real.div_rpow hc₂.le hc₁.le, div_eq_mul_inv (c₂ ^ _), ← Real.rpow_neg hc₁.le,
        ← mul_assoc, ← Real.rpow_add hc₂, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [show 2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2) * c₂ ^ (-(1 / 4 + (κ : ℝ) / 2)) *
        (r * r ^ ((κ : ℝ) - 1 / 2) *
          ∫ u in Ioi x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c₁)) =
        2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2) *
          (c₂ ^ (-(1 / 4 + (κ : ℝ) / 2)) * (r * r ^ ((κ : ℝ) - 1 / 2))) *
          ∫ u in Ioi x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c₁) by ring, hpow]

/-- Explicit real derivative formula for `smoothedAfeWeight κ c` on $(0, \infty)$. -/
theorem hasDerivAt_smoothedAfeWeight (κ : ℕ) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (smoothedAfeWeight κ c)
      (-((2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) *
        x ^ ((κ : ℝ) - 1 / 2) * Real.exp (-x ^ 2 / c))) x := by
  have hev : smoothedAfeWeight κ c =ᶠ[𝓝 x]
      (fun y : ℝ ↦ (mellinInv 2 (smoothedAfeKernel κ c) y).re) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy; exact smoothedAfeWeight_def κ c hy
  have hre : HasDerivAt (fun y : ℝ ↦ (mellinInv 2 (smoothedAfeKernel κ c) y).re)
      (-((2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) *
        x ^ ((κ : ℝ) - 1 / 2) * Real.exp (-x ^ 2 / c))) x := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.neg_re, Complex.ofReal_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_mellinInv_smoothedAfeKernel κ hc (σ := 2) (by norm_num) hx)
  exact hre.congr_of_eventuallyEq hev

/-- Contour-integral formula for $V_{\kappa, c}'(x)$ on $x > 0$. -/
theorem deriv_smoothedAfeWeight_eq_contour (κ : ℕ) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    ((deriv (smoothedAfeWeight κ c) x : ℝ) : ℂ) =
      -((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ,
        (c : ℂ) ^ (((2 : ℂ) + (t : ℂ) * I) / 2) *
          (Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2 + (1 / 4 + (κ : ℂ) / 2)) /
            Complex.Gamma (1 / 4 + (κ : ℂ) / 2)) *
          (x : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I) - 1) := by
  rw [(hasDerivAt_smoothedAfeWeight κ hc hx).deriv]
  let α : ℝ := 1 / 4 + (κ : ℝ) / 2; have hα : 0 < α := alpha_pos κ
  let a : ℝ := Real.sqrt c⁻¹; have ha : 0 < a := Real.sqrt_pos.mpr (inv_pos.mpr hc)
  have hα_c : ((α : ℝ) : ℂ) = 1 / 4 + (κ : ℂ) / 2 := by dsimp only [α]; push_cast; ring
  have hcongr : (fun t : ℝ ↦ (c : ℂ) ^ (((2 : ℂ) + (t : ℂ) * I) / 2) *
        (Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2 + (1 / 4 + (κ : ℂ) / 2)) /
          Complex.Gamma (1 / 4 + (κ : ℂ) / 2)) *
        (x : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I) - 1)) =
      fun t : ℝ ↦ ((x : ℂ)⁻¹ * (Complex.Gamma (1 / 4 + (κ : ℂ) / 2))⁻¹) *
        (((a * x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2 + (α : ℂ))) := funext fun t ↦ by
    let w : ℂ := (2 : ℂ) + (t : ℂ) * I
    rw [show (x : ℂ) ^ (-w - 1) = (x : ℂ)⁻¹ * (x : ℂ) ^ (-w) by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),
          Complex.cpow_neg_one, mul_comm],
      show ((a * x : ℝ) : ℂ) ^ (-w) = ((a : ℝ) : ℂ) ^ (-w) * (x : ℂ) ^ (-w) by
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le hx.le],
      ← show (c : ℂ) ^ (w / 2) = ((a : ℝ) : ℂ) ^ (-w) from cpow_div_two_eq hc w, hα_c]; ring
  have hint_g : ∫ t : ℝ, ((a * x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
      Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2 + (α : ℂ)) =
      ((2 * Real.pi * (2 * (a * x) ^ (2 * α) * Real.exp (-(a * x) ^ 2)) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_ofNat] using
      PaperLib.Complex.integral_cpow_neg_mul_gamma_half_add hα (σ := 2) (by linarith)
        (mul_pos ha hx)
  rw [hcongr, integral_const_mul, hint_g, complex_gamma_alpha_eq]
  dsimp only [a, α]
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    eval_afe_deriv_factor κ hc hx]

/-- For every $x > 0$, `deriv (smoothedAfeWeight κ c) x < 0`. -/
theorem deriv_smoothedAfeWeight_neg (κ : ℕ) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    deriv (smoothedAfeWeight κ c) x < 0 := by
  rw [(hasDerivAt_smoothedAfeWeight κ hc hx).deriv]
  have hpos : 0 < (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) *
      x ^ ((κ : ℝ) - 1 / 2) * Real.exp (-x ^ 2 / c) :=
    mul_pos (mul_pos (mul_pos (div_pos two_pos (real_gamma_alpha_pos κ))
      (Real.rpow_pos_of_pos hc _)) (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _)
  linarith

/-- `smoothedAfeWeight κ c` is strictly antitone on $(0, \infty)$. -/
theorem strictAntiOn_smoothedAfeWeight (κ : ℕ) {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (smoothedAfeWeight κ c) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_smoothedAfeWeight κ hc hx).continuousAt.continuousWithinAt)
    fun _ hx ↦ deriv_smoothedAfeWeight_neg κ hc (interior_subset hx)

/-- `smoothedAfeWeight κ c` is smooth ($C^\infty$) on $(0, \infty)$. -/
theorem contDiffOn_smoothedAfeWeight (κ : ℕ) {c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ ∞ (smoothedAfeWeight κ c) (Ioi 0) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx ↦ (hasDerivAt_smoothedAfeWeight κ hc hx).differentiableAt.differentiableWithinAt,
    ?_⟩
  let c₀ : ℝ := -((2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)))
  have hrpow_cd : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ ((κ : ℝ) - 1 / 2)) (Ioi 0) := fun x hx ↦
    (Real.contDiffAt_rpow_const_of_ne (mem_Ioi.mp hx).ne').contDiffWithinAt
  have hexp_cd : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.exp (-x ^ 2 / c)) (Ioi 0) :=
    ((contDiff_id.pow 2).neg.div_const c).exp.contDiffOn
  refine ((contDiffOn_const (c := c₀)).mul (hrpow_cd.mul hexp_cd)).congr fun x hx ↦ ?_
  rw [(hasDerivAt_smoothedAfeWeight κ hc hx).deriv]; dsimp only [c₀]; ring

private lemma integral_Ioc_tailIntegrand_pos (κ : ℕ) {c : ℝ} (hc : 0 < c) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    0 < ∫ u in Set.Ioc a b, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) := by
  let m : ℝ := (a + b) / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  have hsub : Set.Ioc m b ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_left (by dsimp only [m]; linarith)
  let r₀ : ℝ := if κ = 0 then b ^ ((κ : ℝ) - 1 / 2) else m ^ ((κ : ℝ) - 1 / 2)
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; split_ifs <;> exact Real.rpow_pos_of_pos (by linarith) _
  let c₀ : ℝ := r₀ * Real.exp (-b ^ 2 / c)
  have hc₀_pos : 0 < c₀ := mul_pos hr₀_pos (Real.exp_pos _)
  have hconst : ∫ _u in Set.Ioc m b, c₀ = c₀ * (b - m) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hmb.le]; ring
  have hle_sub : ∫ _u in Set.Ioc m b, c₀ ≤
      ∫ u in Set.Ioc m b, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) := by
    refine setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ioc]))
      ((integrableOn_tailIntegrand_Ioi κ hc hm_pos.le).mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc fun u hu ↦ ?_
    have hu_pos : 0 < u := hm_pos.trans hu.1
    have hr_le : r₀ ≤ u ^ ((κ : ℝ) - 1 / 2) := by
      dsimp only [r₀]; split_ifs with hκ
      · subst hκ; exact Real.rpow_le_rpow_of_nonpos hu_pos hu.2 (by norm_num)
      · have hk1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hκ
        exact Real.rpow_le_rpow hm_pos.le hu.1.le (by linarith)
    have hexp_le : Real.exp (-b ^ 2 / c) ≤ Real.exp (-u ^ 2 / c) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (pow_le_pow_left₀ hu_pos.le hu.2 2)) hc.le)
    exact mul_le_mul hr_le hexp_le (Real.exp_pos _).le (Real.rpow_nonneg hu_pos.le _)
  have hle_full : ∫ u in Set.Ioc m b, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) ≤
      ∫ u in Set.Ioc a b, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) :=
    setIntegral_mono_set ((integrableOn_tailIntegrand_Ioi κ hc ha).mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (ha.trans hu.1.le) _) (Real.exp_pos _).le))
      (Eventually.of_forall hsub)
  linarith [mul_pos hc₀_pos (sub_pos.mpr hmb)]

/-- For every `κ : ℕ`, `0 < c`, and `x > 0`, `0 < smoothedAfeWeight κ c x`. -/
theorem smoothedAfeWeight_pos (κ : ℕ) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    0 < smoothedAfeWeight κ c x := by
  rw [smoothedAfeWeight_eq_tailIntegral κ hc hx, smoothedAfeTailIntegral_def]
  have hsplit : ∫ u in Ioi x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) =
      (∫ u in Set.Ioc x (x + 1), u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c)) +
      ∫ u in Ioi (x + 1), u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) := by
    rw [(Ioc_union_Ioi_eq_Ioi (by linarith : x ≤ x + 1)).symm, setIntegral_union
      Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_tailIntegrand_Ioi κ hc hx.le).mono_set Ioc_subset_Ioi_self)
      (integrableOn_tailIntegrand_Ioi κ hc (by linarith))]
  have h2 : 0 ≤ ∫ u in Ioi (x + 1), u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp hu]) _) (Real.exp_pos _).le
  have hpref : 0 < (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) :=
    mul_pos (div_pos two_pos (real_gamma_alpha_pos κ)) (Real.rpow_pos_of_pos hc _)
  exact mul_pos hpref
    (by linarith [integral_Ioc_tailIntegrand_pos κ hc hx.le (by linarith : x < x + 1)])

/-- Positivity equivalence `0 < smoothedAfeWeight κ c x ↔ 0 < x` for `0 < c`. -/
theorem smoothedAfeWeight_pos_iff (κ : ℕ) {c : ℝ} (hc : 0 < c) {x : ℝ} :
    0 < smoothedAfeWeight κ c x ↔ 0 < x :=
  ⟨fun h ↦ lt_of_not_ge fun hx ↦ by
    rw [smoothedAfeWeight_of_nonpos κ c hx] at h; exact lt_irrefl 0 h,
    smoothedAfeWeight_pos κ hc⟩

private lemma tailIntegrand_split_zero_Ioc (κ : ℕ) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioi (0 : ℝ), u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) =
      (∫ u in Set.Ioc 0 x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c)) +
      ∫ u in Ioi x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) := by
  rw [(Ioc_union_Ioi_eq_Ioi hx.le).symm, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi ((integrableOn_tailIntegrand_Ioi_zero κ hc).mono_set Ioc_subset_Ioi_self)
    (integrableOn_tailIntegrand_Ioi κ hc hx.le)]

/-- For every `κ : ℕ`, `0 < c`, and `x > 0`, `smoothedAfeWeight κ c x < 1`. -/
theorem smoothedAfeWeight_lt_one (κ : ℕ) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    smoothedAfeWeight κ c x < 1 := by
  rw [smoothedAfeWeight_eq_tailIntegral κ hc hx]
  conv_rhs => rw [← smoothedAfeTailIntegral_zero κ hc]
  rw [smoothedAfeTailIntegral_def, smoothedAfeTailIntegral_def]
  have hpref : 0 < (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) :=
    mul_pos (div_pos two_pos (real_gamma_alpha_pos κ)) (Real.rpow_pos_of_pos hc _)
  exact mul_lt_mul_of_pos_left
    (by linarith [tailIntegrand_split_zero_Ioc κ hc hx,
      integral_Ioc_tailIntegrand_pos κ hc le_rfl hx]) hpref

/-- For every `κ : ℕ`, `0 < c`, and `x : ℝ`, `smoothedAfeWeight κ c x ≤ 1`. -/
theorem smoothedAfeWeight_le_one (κ : ℕ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    smoothedAfeWeight κ c x ≤ 1 := by
  by_cases hx : 0 < x; · exact (smoothedAfeWeight_lt_one κ hc hx).le
  · rw [smoothedAfeWeight_of_nonpos κ c (not_lt.mp hx)]; norm_num

/-- For every `κ : ℕ`, `0 < c`, and `x : ℝ`, `0 ≤ smoothedAfeWeight κ c x`. -/
theorem smoothedAfeWeight_nonneg (κ : ℕ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    0 ≤ smoothedAfeWeight κ c x := by
  by_cases hx : 0 < x; · exact (smoothedAfeWeight_pos κ hc hx).le
  · rw [smoothedAfeWeight_of_nonpos κ c (not_lt.mp hx)]

/-- Explicit power-law error bound near $x = 0$ for $x > 0$:
$|V_{\kappa, c}(x) - 1| \le \frac{c^{-(1/4 + \kappa/2)}}{(1/4 + \kappa/2)\,\Gamma(1/4 + \kappa/2)}\,
x^{1/2 + \kappa}$. -/
theorem abs_smoothedAfeWeight_sub_one_le (κ : ℕ) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    |smoothedAfeWeight κ c x - 1| ≤
      (Real.Gamma (1 / 4 + (κ : ℝ) / 2) * (1 / 4 + (κ : ℝ) / 2))⁻¹ *
        c ^ (-(1 / 4 + (κ : ℝ) / 2)) * x ^ (1 / 2 + (κ : ℝ)) := by
  rw [abs_of_neg (sub_neg.mpr (smoothedAfeWeight_lt_one κ hc hx)), neg_sub,
    smoothedAfeWeight_eq_tailIntegral κ hc hx]
  conv_lhs => rw [← smoothedAfeTailIntegral_zero κ hc]
  rw [smoothedAfeTailIntegral_def, smoothedAfeTailIntegral_def, ← mul_sub,
    show (∫ u in Ioi (0 : ℝ), u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c)) -
      ∫ u in Ioi x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) =
      ∫ u in Set.Ioc 0 x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) by
      linarith [tailIntegrand_split_zero_Ioc κ hc hx]]
  have hexp_nz : (-1 : ℝ) < (κ : ℝ) - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) κ]
  have hle_rpow : ∫ u in Set.Ioc (0 : ℝ) x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) ≤
      ∫ u in Set.Ioc (0 : ℝ) x, u ^ ((κ : ℝ) - 1 / 2) :=
    setIntegral_mono_on ((integrableOn_tailIntegrand_Ioi_zero κ hc).mono_set Ioc_subset_Ioi_self)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hexp_nz))
      measurableSet_Ioc fun u hu ↦ mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u))
          hc.le))
  have hrpow_eval : ∫ u in Set.Ioc (0 : ℝ) x, u ^ ((κ : ℝ) - 1 / 2) =
      x ^ (1 / 2 + (κ : ℝ)) / (1 / 2 + (κ : ℝ)) := by
    rw [← intervalIntegral.integral_of_le hx.le, integral_rpow (Or.inl hexp_nz),
      Real.zero_rpow (by linarith), sub_zero]
    congr 1 <;> ring
  have hpref : 0 ≤ (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) :=
    mul_nonneg (div_nonneg two_pos.le (real_gamma_alpha_pos κ).le) (Real.rpow_pos_of_pos hc _).le
  refine (mul_le_mul_of_nonneg_left (hle_rpow.trans_eq hrpow_eval) hpref).trans_eq ?_
  have hα_ne : (1 / 4 + (κ : ℝ) / 2) ≠ 0 := (alpha_pos κ).ne'
  field_simp [(real_gamma_alpha_pos κ).ne', hα_ne]
  ring

/-- Explicit square-root error bound near $x = 0$ for $\kappa = 0$ and $x > 0$. -/
theorem abs_smoothedAfeWeight_sub_one_le_sqrt {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    |smoothedAfeWeight 0 c x - 1| ≤
      (4 / Real.Gamma (1 / 4)) * c ^ (-1 / 4 : ℝ) * Real.sqrt x := by
  simpa [Real.sqrt_eq_rpow, Nat.cast_zero, div_eq_mul_inv,
    show (-1 / 4 : ℝ) = -(1 / 4 + (0 : ℝ) / 2) by norm_num,
    show (4 / Real.Gamma (1 / 4)) =
      (Real.Gamma (1 / 4 + (0 : ℝ) / 2) * (1 / 4 + (0 : ℝ) / 2))⁻¹ by ring] using
    abs_smoothedAfeWeight_sub_one_le 0 hc hx

/-- As $x \to 0^+$, `smoothedAfeWeight κ c x → 1`. -/
theorem tendsto_smoothedAfeWeight_zero (κ : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (smoothedAfeWeight κ c) (𝓝[>] 0) (𝓝 1) := by
  let C : ℝ := (Real.Gamma (1 / 4 + (κ : ℝ) / 2) * (1 / 4 + (κ : ℝ) / 2))⁻¹ *
    c ^ (-(1 / 4 + (κ : ℝ) / 2))
  have hrpow0 : Tendsto (fun x : ℝ ↦ C * x ^ (1 / 2 + (κ : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 2 + (κ : ℝ))) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr (by positivity))
    have h1 := ((h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul C)
    rwa [Real.zero_rpow (by positivity), mul_zero] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow0
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simpa only [Real.norm_eq_abs, C] using abs_smoothedAfeWeight_sub_one_le κ hc hx

/-- Small-$x$ asymptotic $|V_{\kappa, c}(x) - 1| \le C x^{1/2 + \kappa - \varepsilon}$ for
$0 < x < 1$. -/
theorem exists_abs_smoothedAfeWeight_sub_one_le (κ : ℕ) {c : ℝ} (hc : 0 < c) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x < 1 →
      |smoothedAfeWeight κ c x - 1| ≤ C * x ^ (1 / 2 + (κ : ℝ) - ε) := by
  let C : ℝ := (Real.Gamma (1 / 4 + (κ : ℝ) / 2) * (1 / 4 + (κ : ℝ) / 2))⁻¹ *
    c ^ (-(1 / 4 + (κ : ℝ) / 2))
  have hC : 0 < C := mul_pos (inv_pos.mpr (mul_pos (real_gamma_alpha_pos κ) (alpha_pos κ)))
    (Real.rpow_pos_of_pos hc _)
  exact ⟨C, hC, fun x hx0 hx1 ↦ (abs_smoothedAfeWeight_sub_one_le κ hc hx0).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (by linarith)) hC.le)⟩

/-- Exponential decay: for every $b \in \mathbb{R}$, $V_{\kappa, c}(x) \le C e^{-bx}$ for all
$x > 0$. -/
theorem exists_smoothedAfeWeight_le_exp_neg_mul (κ : ℕ) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → smoothedAfeWeight κ c x ≤ C * Real.exp (-b * x) := by
  let M : ℝ := max 1 (|b| + 1); have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : ℝ := (κ.factorial : ℝ) * Real.exp (c * (M + 1) ^ 2 / 4)
  let C₀ : ℝ := (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) * (K / M)
  let C : ℝ := max (Real.exp M) C₀
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos M) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hMc : Real.exp (-M * x) ≤ Real.exp (-b * x) :=
    Real.exp_le_exp.mpr (by nlinarith [le_abs_self b, le_max_right (1 : ℝ) (|b| + 1)])
  by_cases hx1 : x < 1
  · have h1_exp : (1 : ℝ) ≤ Real.exp M * Real.exp (-M * x) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    linarith [smoothedAfeWeight_le_one κ hc x,
      mul_le_mul (le_max_left (Real.exp M) C₀) hMc (Real.exp_pos _).le hC_pos.le]
  · push Not at hx1
    rw [smoothedAfeWeight_eq_tailIntegral κ hc hx, smoothedAfeTailIntegral_def]
    have hint_le : ∫ u in Ioi x, u ^ ((κ : ℝ) - 1 / 2) * Real.exp (-u ^ 2 / c) ≤
        (K / M) * Real.exp (-M * x) := by
      refine (setIntegral_mono_on (integrableOn_tailIntegrand_Ioi κ hc hx.le)
        ((integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hM_pos) x).const_mul K)
        measurableSet_Ioi fun u hu ↦
          rpow_kappa_mul_exp_neg_sq_div_le κ hc M (hx1.trans (mem_Ioi.mp hu).le)).trans_eq ?_
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_iff_pos.mpr hM_pos) x]; ring
    have hpref : 0 ≤ (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) :=
      mul_nonneg (div_nonneg two_pos.le (real_gamma_alpha_pos κ).le) (Real.rpow_pos_of_pos hc _).le
    calc _ ≤ (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) *
          ((K / M) * Real.exp (-M * x)) := mul_le_mul_of_nonneg_left hint_le hpref
      _ = C₀ * Real.exp (-M * x) := by dsimp only [C₀]; ring
      _ ≤ C * Real.exp (-b * x) := mul_le_mul (le_max_right _ _) hMc (Real.exp_pos _).le hC_pos.le

/-- Exponential decay $V_{\kappa, c}(x) = O(e^{-x})$ for all $x > 0$. -/
theorem exists_smoothedAfeWeight_le_exp_neg (κ : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → smoothedAfeWeight κ c x ≤ C * Real.exp (-x) := by
  simpa using exists_smoothedAfeWeight_le_exp_neg_mul κ hc 1

/-- As $x \to +\infty$, `smoothedAfeWeight κ c x → 0`. -/
theorem tendsto_smoothedAfeWeight_atTop (κ : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (smoothedAfeWeight κ c) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_smoothedAfeWeight_le_exp_neg κ hc
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (by simpa [mul_zero] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (smoothedAfeWeight_pos κ hc hx)]; exact hbd x hx

/-- For all $x > 0$, $|V_{\kappa, c}'(x)| \le C\,x^{\kappa - 1/2} e^{-x}$. -/
theorem exists_abs_deriv_smoothedAfeWeight_le_rpow_exp_neg (κ : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      |deriv (smoothedAfeWeight κ c) x| ≤ C * x ^ ((κ : ℝ) - 1 / 2) * Real.exp (-x) := by
  let C : ℝ := (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) *
    Real.exp (c * ((1 : ℝ) + 1) ^ 2 / 4)
  have hC : 0 < C := mul_pos (mul_pos (div_pos two_pos (real_gamma_alpha_pos κ))
    (Real.rpow_pos_of_pos hc _)) (Real.exp_pos _)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [(hasDerivAt_smoothedAfeWeight κ hc hx).deriv, abs_neg,
    abs_of_pos (mul_pos (mul_pos (mul_pos (div_pos two_pos (real_gamma_alpha_pos κ))
      (Real.rpow_pos_of_pos hc _)) (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _))]
  have hexp : Real.exp (-x ^ 2 / c) ≤ Real.exp (c * ((1 : ℝ) + 1) ^ 2 / 4) * Real.exp (-x) := by
    simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, neg_one_mul] using
      pow_mul_exp_neg_sq_div_le hc 0 1 hx.le
  have hpref : 0 ≤ (2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) * c ^ (-(1 / 4 + (κ : ℝ) / 2)) *
      x ^ ((κ : ℝ) - 1 / 2) :=
    mul_nonneg (mul_nonneg (div_nonneg two_pos.le (real_gamma_alpha_pos κ).le)
      (Real.rpow_pos_of_pos hc _).le) (Real.rpow_nonneg hx.le _)
  exact (mul_le_mul_of_nonneg_left hexp hpref).trans_eq (by dsimp only [C]; ring)

private noncomputable def afePolyStep (κ : ℕ) (c : ℝ) (k : ℕ) (P : Polynomial ℝ) :
    Polynomial ℝ :=
  Polynomial.X * Polynomial.derivative P + Polynomial.C ((κ : ℝ) - 1 / 2 - (k : ℝ)) * P -
    Polynomial.C (2 / c) * Polynomial.X ^ 2 * P

private lemma exists_poly_iteratedDeriv_smoothedAfeWeight (κ : ℕ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ P : Polynomial ℝ, ∀ x : ℝ, 0 < x →
      iteratedDeriv (k + 1) (smoothedAfeWeight κ c) x =
        P.eval x * x ^ ((κ : ℝ) - 1 / 2 - (k : ℝ)) * Real.exp (-x ^ 2 / c) := by
  induction k with
  | zero =>
    refine ⟨Polynomial.C (-((2 / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) *
        c ^ (-(1 / 4 + (κ : ℝ) / 2)))), fun x hx ↦ ?_⟩
    rw [iteratedDeriv_one, (hasDerivAt_smoothedAfeWeight κ hc hx).deriv]
    simp only [Polynomial.eval_C, Nat.cast_zero, sub_zero]; ring
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨afePolyStep κ c k P, fun x hx ↦ ?_⟩
    let g : ℝ → ℝ := fun y ↦ P.eval y * y ^ ((κ : ℝ) - 1 / 2 - (k : ℝ)) * Real.exp (-y ^ 2 / c)
    have hev : iteratedDeriv (k + 1) (smoothedAfeWeight κ c) =ᶠ[𝓝 x] g := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; exact hP y hy
    have hd3 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / c))
        ((-2 / c * x) * Real.exp (-x ^ 2 / c)) x := by
      simpa only [mul_comm (Real.exp _)] using
        (show HasDerivAt (fun y : ℝ ↦ -y ^ 2 / c) (-2 / c * x) x by
          convert ((hasDerivAt_pow 2 x).neg).div_const c using 1; ring).exp
    have hdg : HasDerivAt g ((afePolyStep κ c k P).eval x *
        x ^ ((κ : ℝ) - 1 / 2 - ((k + 1 : ℕ) : ℝ)) * Real.exp (-x ^ 2 / c)) x := by
      convert ((P.hasDerivAt x).mul (Real.hasDerivAt_rpow_const (p := (κ : ℝ) - 1 / 2 - (k : ℝ))
        (Or.inl hx.ne'))).mul hd3 using 1
      dsimp only [Pi.mul_apply]
      have hrpow_x' : x ^ ((κ : ℝ) - 1 / 2 - (k : ℝ) - 1) =
          x ^ ((κ : ℝ) - 1 / 2 - ((k : ℝ) + 1)) := by congr 1; ring
      have hrpow_x : x ^ ((κ : ℝ) - 1 / 2 - (k : ℝ)) =
          x * x ^ ((κ : ℝ) - 1 / 2 - ((k : ℝ) + 1)) := by
        rw [← hrpow_x', ← Real.rpow_one_add' hx.le]
        · congr 1; ring
        · intro h0
          have hz : (2 * ((κ : ℤ) - (k : ℤ)) - 1 : ℤ) = 0 := by
            exact_mod_cast (by linarith : 2 * ((κ : ℝ) - (k : ℝ)) - 1 = 0)
          omega
      simp only [afePolyStep, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Nat.cast_add, Nat.cast_one]
      rw [hrpow_x', hrpow_x]; ring_nf
    rw [iteratedDeriv_succ, hev.deriv_eq, hdg.deriv]

private lemma abs_poly_eval_le_const_mul_one_add_pow (P : Polynomial ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x → |P.eval x| ≤ B * (1 + x ^ P.natDegree) := by
  let B : ℝ := max 1 (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|)
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx ↦ ?_⟩
  have hsum : |P.eval x| ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * x ^ i := by
    rw [Polynomial.eval_eq_sum_range]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx i)])
  have hpow_le : ∀ i ∈ Finset.range (P.natDegree + 1), x ^ i ≤ 1 + x ^ P.natDegree := fun i hi ↦ by
    rcases le_or_gt x 1 with hx1 | hx1
    · exact le_trans (pow_le_one₀ hx hx1) (by linarith [pow_nonneg hx P.natDegree])
    · exact le_trans (pow_le_pow_right₀ hx1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (by linarith)
  calc |P.eval x| ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * x ^ i := hsum
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (1 + x ^ P.natDegree) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hpow_le i hi) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * (1 + x ^ P.natDegree) := by
        rw [← Finset.sum_mul]
    _ ≤ B * (1 + x ^ P.natDegree) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Global derivative bound on $(0, \infty)$ for all orders $j \ge 1$. -/
theorem exists_abs_iteratedDeriv_smoothedAfeWeight_le (κ : ℕ) {c : ℝ} (hc : 0 < c) {j : ℕ}
    (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      |iteratedDeriv j (smoothedAfeWeight κ c) x| ≤
        C * x ^ (1 / 2 + (κ : ℝ) - j) * Real.exp (-x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_smoothedAfeWeight κ hc k
  obtain ⟨B, _, hPB⟩ := abs_poly_eval_le_const_mul_one_add_pow P
  let d : ℕ := P.natDegree
  let E : ℝ := Real.exp (c * ((1 : ℝ) + 1) ^ 2 / 4)
  let C : ℝ := B * (E + (d.factorial : ℝ) * E)
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  rw [hP x hx, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _),
    abs_of_pos (Real.exp_pos _),
    show (κ : ℝ) - 1 / 2 - (k : ℝ) = 1 / 2 + (κ : ℝ) - ((k + 1 : ℕ) : ℝ) by push_cast; ring]
  have h0 := pow_mul_exp_neg_sq_div_le hc 0 1 hx.le
  rw [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, one_mul, neg_one_mul] at h0
  have hd := pow_mul_exp_neg_sq_div_le hc d 1 hx.le
  rw [neg_one_mul] at hd
  calc _ ≤ (B * (1 + x ^ d)) * x ^ (1 / 2 + (κ : ℝ) - ((k + 1 : ℕ) : ℝ)) *
          Real.exp (-x ^ 2 / c) := by gcongr; exact hPB x hx.le
    _ = B * (Real.exp (-x ^ 2 / c) + x ^ d * Real.exp (-x ^ 2 / c)) *
          x ^ (1 / 2 + (κ : ℝ) - ((k + 1 : ℕ) : ℝ)) := by ring
    _ ≤ B * (E * Real.exp (-x) + ((d.factorial : ℝ) * E) * Real.exp (-x)) *
          x ^ (1 / 2 + (κ : ℝ) - ((k + 1 : ℕ) : ℝ)) := by gcongr
    _ = C * x ^ (1 / 2 + (κ : ℝ) - ((k + 1 : ℕ) : ℝ)) * Real.exp (-x) := by
          dsimp only [C, E]; ring

/-- Exponential decay of higher derivatives on any half-line $[x_0, \infty)$ with $x_0 > 0$. -/
theorem exists_abs_iteratedDeriv_smoothedAfeWeight_le_of_le (κ : ℕ) {c : ℝ} (hc : 0 < c) (j : ℕ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      |iteratedDeriv j (smoothedAfeWeight κ c) x| ≤ C * Real.exp (-x) := by
  rcases eq_or_ne j 0 with rfl | hj
  · obtain ⟨C, hC, hbd⟩ := exists_smoothedAfeWeight_le_exp_neg κ hc
    exact ⟨C, hC, fun x hx ↦ by
      rw [iteratedDeriv_zero, abs_of_pos (smoothedAfeWeight_pos κ hc (hx₀.trans_le hx))]
      exact hbd x (hx₀.trans_le hx)⟩
  · by_cases hjk : κ < j
    · obtain ⟨C, _, hbd⟩ :=
        exists_abs_iteratedDeriv_smoothedAfeWeight_le κ hc (Nat.pos_of_ne_zero hj)
      refine ⟨C * x₀ ^ (1 / 2 + (κ : ℝ) - j), by positivity, fun x hx ↦ ?_⟩
      have hκj : (κ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjk
      have hrpow : x ^ (1 / 2 + (κ : ℝ) - j) ≤ x₀ ^ (1 / 2 + (κ : ℝ) - j) :=
        Real.rpow_le_rpow_of_nonpos hx₀ hx (by linarith)
      calc |iteratedDeriv j (smoothedAfeWeight κ c) x|
          ≤ C * x ^ (1 / 2 + (κ : ℝ) - j) * Real.exp (-x) := hbd x (hx₀.trans_le hx)
        _ ≤ (C * x₀ ^ (1 / 2 + (κ : ℝ) - j)) * Real.exp (-x) := by gcongr
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_smoothedAfeWeight κ hc k
      obtain ⟨B, _, hPB⟩ := abs_poly_eval_le_const_mul_one_add_pow P
      let d : ℕ := P.natDegree
      let E : ℝ := Real.exp (c * ((1 : ℝ) + 1) ^ 2 / 4)
      let C' : ℝ := B * (E + (d.factorial : ℝ) * E +
        (κ.factorial : ℝ) * E + ((d + κ).factorial : ℝ) * E)
      refine ⟨C', by positivity, fun x hx ↦ ?_⟩
      have hx_pos : 0 < x := hx₀.trans_le hx
      have hle_j : k + 1 ≤ κ := not_lt.mp hjk
      have hexp_ge : 0 ≤ (κ : ℝ) - 1 / 2 - (k : ℝ) := by
        have hk_le : (k : ℝ) + 1 ≤ (κ : ℝ) := by exact_mod_cast hle_j
        linarith
      have hrpow_le : x ^ ((κ : ℝ) - 1 / 2 - (k : ℝ)) ≤ 1 + x ^ κ := by
        rcases le_or_gt x 1 with hx1 | hx1
        · exact (Real.rpow_le_one hx_pos.le hx1 hexp_ge).trans
            (by linarith [pow_nonneg hx_pos.le κ])
        · have hk_le : (κ : ℝ) - 1 / 2 - (k : ℝ) ≤ (κ : ℝ) := by
            linarith [Nat.cast_nonneg (α := ℝ) k]
          exact ((Real.rpow_le_rpow_of_exponent_le hx1.le hk_le).trans_eq
            (Real.rpow_natCast x κ)).trans (by linarith)
      rw [hP x hx_pos, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
        abs_of_pos (Real.exp_pos _)]
      have h0 := pow_mul_exp_neg_sq_div_le hc 0 1 hx_pos.le
      rw [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, one_mul, neg_one_mul] at h0
      have hd := pow_mul_exp_neg_sq_div_le hc d 1 hx_pos.le; rw [neg_one_mul] at hd
      have hκ := pow_mul_exp_neg_sq_div_le hc κ 1 hx_pos.le; rw [neg_one_mul] at hκ
      have hdκ := pow_mul_exp_neg_sq_div_le hc (d + κ) 1 hx_pos.le; rw [neg_one_mul] at hdκ
      calc _ ≤ (B * (1 + x ^ d)) * (1 + x ^ κ) * Real.exp (-x ^ 2 / c) := by
              gcongr; exact hPB x hx_pos.le
        _ = B * (Real.exp (-x ^ 2 / c) + x ^ d * Real.exp (-x ^ 2 / c) +
              x ^ κ * Real.exp (-x ^ 2 / c) + x ^ (d + κ) * Real.exp (-x ^ 2 / c)) := by
              rw [pow_add]; ring
        _ ≤ B * (E * Real.exp (-x) + ((d.factorial : ℝ) * E) * Real.exp (-x) +
              ((κ.factorial : ℝ) * E) * Real.exp (-x) +
              (((d + κ).factorial : ℝ) * E) * Real.exp (-x)) := by gcongr
        _ = C' * Real.exp (-x) := by dsimp only [C', E]; ring

/-- Sharpness of the singular factor $x^{-1/2}$ near $0$ for $\kappa = 0$: $V_{0, c}'(x)$ is not
$O(e^{-x})$ on $(0, \infty)$. -/
theorem not_exists_abs_deriv_smoothedAfeWeight_le_exp_neg {c : ℝ} (hc : 0 < c) :
    ¬ ∃ C : ℝ, ∀ x : ℝ, 0 < x → |deriv (smoothedAfeWeight 0 c) x| ≤ C * Real.exp (-x) := by
  rintro ⟨C, hC⟩
  let c₀ : ℝ := (2 / Real.Gamma (1 / 4)) * c ^ (-1 / 4 : ℝ)
  have hc₀ : 0 < c₀ := mul_pos (div_pos two_pos (Real.Gamma_pos_of_pos (by norm_num)))
    (Real.rpow_pos_of_pos hc _)
  have hC_pos : 0 ≤ C := nonneg_of_mul_nonneg_left
    (le_trans (abs_nonneg (deriv (smoothedAfeWeight 0 c) 1)) (hC 1 one_pos)) (Real.exp_pos _)
  let M : ℝ := max 1 ((C / (c₀ * Real.exp (-1 / c))) + 1); have hM : 1 ≤ M := le_max_left _ _
  let x : ℝ := M ^ (-2 : ℝ); have hx : 0 < x := Real.rpow_pos_of_pos (by linarith) _
  have hx_rpow : x ^ ((0 : ℕ) - 1 / 2 : ℝ) = M := by
    dsimp only [x]; rw [Nat.cast_zero, zero_sub, ← Real.rpow_mul (by linarith),
      show (-2 : ℝ) * -(1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hexp_ge : Real.exp (-1 / c) ≤ Real.exp (-x ^ 2 / c) := by
    have hxsq : x ^ 2 ≤ 1 :=
      pow_le_one₀ hx.le (Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num))
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hc.le)
  have hbd := hC x hx
  rw [(hasDerivAt_smoothedAfeWeight 0 hc hx).deriv, abs_neg,
    abs_of_pos (mul_pos (mul_pos (mul_pos (div_pos two_pos (real_gamma_alpha_pos 0))
      (Real.rpow_pos_of_pos hc _)) (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _)),
    show (1 / 4 + ((0 : ℕ) : ℝ) / 2) = 1 / 4 by norm_num,
    show -((1 / 4 : ℝ)) = -1 / 4 by norm_num,
    show (2 / Real.Gamma (1 / 4)) * c ^ (-1 / 4 : ℝ) = c₀ from rfl, hx_rpow] at hbd
  have hle : c₀ * M * Real.exp (-1 / c) ≤ C := (mul_le_mul_of_nonneg_left hexp_ge
    (by positivity)).trans (hbd.trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by linarith)) hC_pos).trans_eq (mul_one C)))
  have hden : 0 < c₀ * Real.exp (-1 / c) := by positivity
  linarith [show C < c₀ * M * Real.exp (-1 / c) by
    calc C = (C / (c₀ * Real.exp (-1 / c))) * (c₀ * Real.exp (-1 / c)) :=
          (div_mul_cancel₀ C hden.ne').symm
      _ < M * (c₀ * Real.exp (-1 / c)) :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hden
      _ = _ := by ring]

end PaperLib.DirichletCharacter
