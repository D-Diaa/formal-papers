module

public import PaperLib.Analysis.SpecialFunctions.CompleteElliptic.Basic
public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.RG

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Deriv
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.FourthArgument
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Holomorphy
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Legendre
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Complex-Parameter Complete Elliptic Integrals and Imaginary-Amplitude Integrals

This module extends the real-variable elliptic integral theory (`Real.completeEllipticK`,
`Real.completeEllipticE`, `TauCeti.Real.ellipticKParam`, `TauCeti.Real.ellipticEParam`,
`TauCeti.Real.legendrePic`) to `{m : ℂ | 1 - m ∈ slitPlane}` under standard Lean axioms.

## Main declarations

* `Complex.completeEllipticK`, `Complex.completeEllipticE`, `Complex.completeEllipticPi`,
  `Real.ellipticFImag`, `Real.ellipticEImag`, `Complex.ellipticFImag`, `Complex.ellipticEImag`
  with `*_def`, `*_zero`, and `elliptic*Imag_neg_left`.
* `Complex.one_sub_mul_sin_sq_mem_slitPlane`, real-parameter bridges
  (`*_ofReal_eq_*`, `*_sq_of_abs_*`), conjugation symmetries (`*_conj`), and boundary witnesses
  (`completeEllipticE_one_eq_one`, `completeEllipticK_neg_one_re_pos`,
  `not_intervalIntegrable_completeEllipticK_one`).
* `Complex.analyticOnNhd_completeElliptic*` and Carlson representations (`*_eq_carlsonR*`).
* `Real.hasDerivAt_ellipticFImag_left`, `Real.hasDerivAt_ellipticEImag_left`, and
  `Real.ellipticFImag_eq_legendreF`.

## References

* NIST *Digital Library of Mathematical Functions*, §19.2, §19.7, §19.25,
  <https://dlmf.nist.gov/19>.
* B. C. Carlson, *Special Functions of Applied Mathematics*, Academic Press, 1977, Chapter 9.
-/

public section

open MeasureTheory Set Filter intervalIntegral
open scoped Interval Topology

namespace Real

/-! ### Real imaginary-amplitude elliptic integrals -/

/-- The real-valued imaginary-amplitude incomplete elliptic integral of the first kind:
$$F_{\mathrm{imag}}(\psi, m) = \int_0^\psi (1 + m \sinh^2 u)^{-1/2}\,\mathrm{d}u.$$ -/
noncomputable def ellipticFImag (ψ m : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..ψ, (1 + m * Real.sinh u ^ 2) ^ (-1 / 2 : ℝ)

/-- Unfolding identity for `Real.ellipticFImag`. -/
theorem ellipticFImag_def (ψ m : ℝ) :
    ellipticFImag ψ m = ∫ u in (0 : ℝ)..ψ, (1 + m * Real.sinh u ^ 2) ^ (-1 / 2 : ℝ) := (rfl)

/-- The real-valued imaginary-amplitude incomplete elliptic integral of the second kind:
$$E_{\mathrm{imag}}(\psi, m) = \int_0^\psi (1 + m \sinh^2 u)^{1/2}\,\mathrm{d}u.$$ -/
noncomputable def ellipticEImag (ψ m : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..ψ, (1 + m * Real.sinh u ^ 2) ^ (1 / 2 : ℝ)

/-- Unfolding identity for `Real.ellipticEImag`. -/
theorem ellipticEImag_def (ψ m : ℝ) :
    ellipticEImag ψ m = ∫ u in (0 : ℝ)..ψ, (1 + m * Real.sinh u ^ 2) ^ (1 / 2 : ℝ) := (rfl)

@[simp, grind =]
theorem ellipticFImag_zero (m : ℝ) : ellipticFImag 0 m = 0 := by simp [ellipticFImag_def]

@[simp, grind =]
theorem ellipticEImag_zero (m : ℝ) : ellipticEImag 0 m = 0 := by simp [ellipticEImag_def]

/-- Oddness of `Real.ellipticFImag` in the hyperbolic amplitude $\psi$. -/
theorem ellipticFImag_neg_left (ψ m : ℝ) : ellipticFImag (-ψ) m = -ellipticFImag ψ m := by
  rw [ellipticFImag_def, ellipticFImag_def, intervalIntegral.integral_symm (-ψ) 0]
  congr 1
  have hcomp := intervalIntegral.integral_comp_neg
    (fun u : ℝ ↦ (1 + m * Real.sinh u ^ 2) ^ (-1 / 2 : ℝ)) (a := 0) (b := ψ)
  simp only [neg_zero, Real.sinh_neg, neg_sq] at hcomp; exact hcomp.symm

/-- Oddness of `Real.ellipticEImag` in the hyperbolic amplitude $\psi$. -/
theorem ellipticEImag_neg_left (ψ m : ℝ) : ellipticEImag (-ψ) m = -ellipticEImag ψ m := by
  rw [ellipticEImag_def, ellipticEImag_def, intervalIntegral.integral_symm (-ψ) 0]
  congr 1
  have hcomp := intervalIntegral.integral_comp_neg
    (fun u : ℝ ↦ (1 + m * Real.sinh u ^ 2) ^ (1 / 2 : ℝ)) (a := 0) (b := ψ)
  simp only [neg_zero, Real.sinh_neg, neg_sq] at hcomp; exact hcomp.symm

private lemma one_add_mul_sinh_sq_pos {m : ℝ} (hm : 0 ≤ m) (u : ℝ) :
    0 < 1 + m * Real.sinh u ^ 2 := by
  have h0 : 0 ≤ m * Real.sinh u ^ 2 := mul_nonneg hm (sq_nonneg _); linarith

/-- Derivative of `Real.ellipticFImag` with respect to the hyperbolic amplitude $\psi$. -/
theorem hasDerivAt_ellipticFImag_left {m : ℝ} (hm : 0 ≤ m) (ψ : ℝ) :
    HasDerivAt (fun x ↦ ellipticFImag x m) ((1 + m * Real.sinh ψ ^ 2) ^ (-1 / 2 : ℝ)) ψ := by
  rw [funext (ellipticFImag_def · m)]
  have hcont : Continuous fun u : ℝ ↦ (1 + m * Real.sinh u ^ 2) ^ (-1 / 2 : ℝ) :=
    Continuous.rpow_const (by fun_prop) fun u ↦ Or.inl (one_add_mul_sinh_sq_pos hm u).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 ψ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 ψ)) hcont.continuousAt

/-- Derivative of `Real.ellipticEImag` with respect to the hyperbolic amplitude $\psi$. -/
theorem hasDerivAt_ellipticEImag_left {m : ℝ} (hm : 0 ≤ m) (ψ : ℝ) :
    HasDerivAt (fun x ↦ ellipticEImag x m) ((1 + m * Real.sinh ψ ^ 2) ^ (1 / 2 : ℝ)) ψ := by
  rw [funext (ellipticEImag_def · m)]
  have hcont : Continuous fun u : ℝ ↦ (1 + m * Real.sinh u ^ 2) ^ (1 / 2 : ℝ) :=
    Continuous.rpow_const (by fun_prop) fun u ↦ Or.inl (one_add_mul_sinh_sq_pos hm u).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 ψ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 ψ)) hcont.continuousAt

/-- **Jacobi imaginary-amplitude transformation**: for $0 \le m \le 1$ and $\psi \in \mathbb{R}$,
$$F_{\mathrm{imag}}(\psi, m) = F\!\bigl(\arctan(\sinh\psi), \sqrt{1 - m}\bigr).$$ -/
theorem ellipticFImag_eq_legendreF {ψ m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ellipticFImag ψ m =
      TauCeti.Real.legendreF (Real.arctan (Real.sinh ψ)) (Real.sqrt (1 - m)) := by
  let k : ℝ := Real.sqrt (1 - m)
  let f : ℝ → ℝ := fun θ ↦ (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)
  have hk2 : k ^ 2 = 1 - m := Real.sq_sqrt (sub_nonneg.mpr hm1)
  have hpos_open : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      0 < 1 - k ^ 2 * Real.sin θ ^ 2 := fun θ hθ ↦ by
    have hcos : 0 < Real.cos θ ^ 2 := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hθ)
    have hsplit : 1 - k ^ 2 * Real.sin θ ^ 2 = Real.cos θ ^ 2 + m * Real.sin θ ^ 2 := by
      rw [hk2]; linarith [Real.cos_sq_add_sin_sq θ]
    linarith [mul_nonneg hm0 (sq_nonneg (Real.sin θ))]
  have hf_cont : ContinuousOn f (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    ContinuousOn.rpow_const (by fun_prop) fun θ hθ ↦ Or.inl (hpos_open θ hθ).ne'
  have hderiv_rhs : ∀ x : ℝ, HasDerivAt (fun x ↦ TauCeti.Real.legendreF
      (Real.arctan (Real.sinh x)) k) ((1 + m * Real.sinh x ^ 2) ^ (-1 / 2 : ℝ)) x := by
    intro x
    let φ : ℝ := Real.arctan (Real.sinh x)
    have hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := Real.arctan_mem_Ioo _
    have hsub : uIcc 0 φ ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun θ ⟨h1, h2⟩ ↦
      ⟨lt_of_lt_of_le (lt_min (neg_lt_zero.mpr (half_pos Real.pi_pos)) hφ.1) h1,
        lt_of_le_of_lt h2 (max_lt (half_pos Real.pi_pos) hφ.2)⟩
    have hd1 : HasDerivAt (fun u ↦ TauCeti.Real.legendreF u k) (f φ) φ := by
      rw [funext (TauCeti.Real.legendreF_def · k)]
      exact intervalIntegral.integral_hasDerivAt_right (hf_cont.mono hsub).intervalIntegrable
        (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo φ hφ)
        (hf_cont.continuousAt (isOpen_Ioo.mem_nhds hφ))
    have hd2 : HasDerivAt (fun u ↦ Real.arctan (Real.sinh u)) (Real.cosh x)⁻¹ x := by
      refine ((Real.hasDerivAt_arctan (Real.sinh x)).comp x
        (Real.hasDerivAt_sinh x)).congr_deriv ?_
      rw [one_div, ← Real.cosh_sq', sq, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ (Real.cosh_pos x).ne', mul_one]
    refine (hd1.comp x hd2).congr_deriv ?_
    have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
    have harg : 1 - k ^ 2 * Real.sin φ ^ 2 = (1 + m * Real.sinh x ^ 2) / Real.cosh x ^ 2 := by
      dsimp [φ]; rw [Real.sin_sq_arctan, hk2, ← Real.cosh_sq']
      have hc2 : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 hcosh_pos.ne'
      field_simp; linarith [Real.cosh_sq' x]
    have hden : (Real.cosh x ^ 2) ^ (-1 / 2 : ℝ) = (Real.cosh x)⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (sq_nonneg _),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hcosh_pos.le]
    dsimp [f]
    rw [harg, Real.div_rpow (one_add_mul_sinh_sq_pos hm0 x).le (sq_nonneg _), hden,
      div_eq_mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hcosh_pos.ne', mul_one]
  have hzero : ∀ x : ℝ, HasDerivAt (fun u ↦ ellipticFImag u m -
      TauCeti.Real.legendreF (Real.arctan (Real.sinh u)) k) 0 x := fun x ↦ by
    simpa [Pi.sub_def] using (hasDerivAt_ellipticFImag_left hm0 x).sub (hderiv_rhs x)
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hzero x).differentiableAt)
    (fun x ↦ (hzero x).deriv) ψ 0
  simp only [ellipticFImag_zero, Real.sinh_zero, Real.arctan_zero,
    TauCeti.Real.legendreF_zero, sub_self] at hconst
  exact sub_eq_zero.mp hconst

end Real

namespace Complex

/-! ### Complex-parameter complete elliptic integrals and imaginary-amplitude integrals -/

/-- The complex-parameter complete elliptic integral of the first kind:
$$K_{\mathrm{param}}(m) = \int_0^{\pi/2} (1 - m \sin^2\theta)^{-1/2}\,\mathrm{d}\theta.$$ -/
noncomputable def completeEllipticK (m : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - m * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))

/-- Unfolding identity for `Complex.completeEllipticK`. -/
theorem completeEllipticK_def (m : ℂ) : completeEllipticK m =
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - m * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := (rfl)

/-- The complex-parameter complete elliptic integral of the second kind:
$$E_{\mathrm{param}}(m) = \int_0^{\pi/2} (1 - m \sin^2\theta)^{1/2}\,\mathrm{d}\theta.$$ -/
noncomputable def completeEllipticE (m : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - m * (Real.sin θ : ℂ) ^ 2) ^ (1 / 2 : ℂ)

/-- Unfolding identity for `Complex.completeEllipticE`. -/
theorem completeEllipticE_def (m : ℂ) : completeEllipticE m =
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - m * (Real.sin θ : ℂ) ^ 2) ^ (1 / 2 : ℂ) := (rfl)

/-- The complex-parameter complete elliptic integral of the third kind:
$$\Pi_{\mathrm{param}}(n, m) =
  \int_0^{\pi/2} (1 - n \sin^2\theta)^{-1} (1 - m \sin^2\theta)^{-1/2}\,\mathrm{d}\theta.$$ -/
noncomputable def completeEllipticPi (n m : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2),
    (1 - n * (Real.sin θ : ℂ) ^ 2)⁻¹ * (1 - m * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))

/-- Unfolding identity for `Complex.completeEllipticPi`. -/
theorem completeEllipticPi_def (n m : ℂ) :
    completeEllipticPi n m =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (1 - n * (Real.sin θ : ℂ) ^ 2)⁻¹ *
          (1 - m * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := (rfl)

/-- The complex-valued imaginary-amplitude incomplete elliptic integral of the first kind:
$i\,F_{\mathrm{imag}}(\psi, m)$. -/
noncomputable def ellipticFImag (ψ m : ℝ) : ℂ := Complex.I * (Real.ellipticFImag ψ m : ℂ)

/-- Unfolding identity for `Complex.ellipticFImag`. -/
theorem ellipticFImag_def (ψ m : ℝ) :
    ellipticFImag ψ m = Complex.I * (Real.ellipticFImag ψ m : ℂ) := (rfl)

/-- The complex-valued imaginary-amplitude incomplete elliptic integral of the second kind:
$i\,E_{\mathrm{imag}}(\psi, m)$. -/
noncomputable def ellipticEImag (ψ m : ℝ) : ℂ := Complex.I * (Real.ellipticEImag ψ m : ℂ)

/-- Unfolding identity for `Complex.ellipticEImag`. -/
theorem ellipticEImag_def (ψ m : ℝ) :
    ellipticEImag ψ m = Complex.I * (Real.ellipticEImag ψ m : ℂ) := (rfl)

@[simp, grind =] theorem completeEllipticK_zero :
    completeEllipticK 0 = (Real.pi / 2 : ℂ) := by simp [completeEllipticK_def]

@[simp, grind =] theorem completeEllipticE_zero :
    completeEllipticE 0 = (Real.pi / 2 : ℂ) := by simp [completeEllipticE_def]

@[simp, grind =]
theorem completeEllipticPi_zero_left (m : ℂ) :
    completeEllipticPi 0 m = completeEllipticK m := by
  simp [completeEllipticPi_def, completeEllipticK_def]

theorem completeEllipticPi_zero_zero : completeEllipticPi 0 0 = (Real.pi / 2 : ℂ) := by simp

@[simp, grind =]
theorem ellipticFImag_zero (m : ℝ) : ellipticFImag 0 m = 0 := by simp [ellipticFImag_def]

@[simp, grind =]
theorem ellipticEImag_zero (m : ℝ) : ellipticEImag 0 m = 0 := by simp [ellipticEImag_def]

/-- Oddness of `Complex.ellipticFImag` in the hyperbolic amplitude $\psi$. -/
theorem ellipticFImag_neg_left (ψ m : ℝ) : ellipticFImag (-ψ) m = -ellipticFImag ψ m := by
  simp [ellipticFImag_def, Real.ellipticFImag_neg_left]

/-- Oddness of `Complex.ellipticEImag` in the hyperbolic amplitude $\psi$. -/
theorem ellipticEImag_neg_left (ψ m : ℝ) : ellipticEImag (-ψ) m = -ellipticEImag ψ m := by
  simp [ellipticEImag_def, Real.ellipticEImag_neg_left]

/-! ### Slit-plane stability and real-parameter bridges -/

/-- If $1 - m \in \mathbb{C} \setminus (-\infty, 0]$, then $1 - m \sin^2\theta$ stays in the
slit plane for every $\theta \in \mathbb{R}$. -/
theorem one_sub_mul_sin_sq_mem_slitPlane {m : ℂ} (hm : 1 - m ∈ slitPlane) (θ : ℝ) :
    1 - m * (Real.sin θ : ℂ) ^ 2 ∈ slitPlane := by
  have hsplit : 1 - m * (Real.sin θ : ℂ) ^ 2 =
      ((1 - Real.sin θ ^ 2 : ℝ) : ℂ) + (Real.sin θ ^ 2 : ℝ) * (1 - m) := by
    push_cast; ring
  rw [hsplit]
  rcases eq_or_lt_of_le (sq_nonneg (Real.sin θ)) with h0 | hpos
  · rw [← h0]; simp [one_mem_slitPlane]
  · exact TauCeti.ofReal_add_mem_slitPlane (TauCeti.ofReal_mul_mem_slitPlane hpos hm)
      (sub_nonneg.mpr (Real.sin_sq_le_one θ))

private lemma one_sub_mul_sin_sq_real_nonneg {m : ℝ} (hm : m ≤ 1) (θ : ℝ) :
    0 ≤ 1 - m * Real.sin θ ^ 2 := by
  have h1 : 0 ≤ 1 - Real.sin θ ^ 2 := sub_nonneg.mpr (Real.sin_sq_le_one θ)
  linarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (Real.sin θ))]

private lemma ofReal_one_sub_mul_sin_sq_cpow {m : ℝ} (hm : m ≤ 1) (r : ℝ) (θ : ℝ) :
    (1 - (m : ℂ) * (Real.sin θ : ℂ) ^ 2) ^ (r : ℂ) =
      (((1 - m * Real.sin θ ^ 2) ^ r : ℝ) : ℂ) := by
  have hc := (Complex.ofReal_cpow (one_sub_mul_sin_sq_real_nonneg hm θ) r).symm
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow] at hc
  exact hc

/-- For real $m < 1$, `Complex.completeEllipticK m` equals
`(TauCeti.Real.ellipticKParam m : ℂ)`. -/
theorem completeEllipticK_ofReal_eq_ellipticKParam {m : ℝ} (hm : m < 1) :
    completeEllipticK (m : ℂ) = (TauCeti.Real.ellipticKParam m : ℂ) := by
  rw [completeEllipticK_def, TauCeti.Real.ellipticKParam_def, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show -(1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num]
  exact ofReal_one_sub_mul_sin_sq_cpow hm.le (-1 / 2) θ

/-- For real $m \le 1$, `Complex.completeEllipticE m` equals
`(TauCeti.Real.ellipticEParam m : ℂ)`. -/
theorem completeEllipticE_ofReal_eq_ellipticEParam {m : ℝ} (hm : m ≤ 1) :
    completeEllipticE (m : ℂ) = (TauCeti.Real.ellipticEParam m : ℂ) := by
  rw [completeEllipticE_def, TauCeti.Real.ellipticEParam_def, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  exact ofReal_one_sub_mul_sin_sq_cpow hm (1 / 2) θ

/-- For $|k| < 1$, `Complex.completeEllipticK (k ^ 2)` agrees with
`(Real.completeEllipticK k : ℂ)`. -/
theorem completeEllipticK_sq_of_abs_lt_one {k : ℝ} (hk : |k| < 1) :
    completeEllipticK ((k ^ 2 : ℝ) : ℂ) = (Real.completeEllipticK k : ℂ) := by
  have hk2 : k ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg k]
  rw [completeEllipticK_ofReal_eq_ellipticKParam hk2]
  congr 1; rw [TauCeti.Real.ellipticKParam_def, Real.completeEllipticK_def]
  exact intervalIntegral.integral_congr fun θ _ ↦
    TauCeti.Real.legendreF_integrand_eq_inv_sqrt k θ

/-- For $|k| \le 1$, `Complex.completeEllipticE (k ^ 2)` agrees with
`(Real.completeEllipticE k : ℂ)`. -/
theorem completeEllipticE_sq_of_abs_le_one {k : ℝ} (hk : |k| ≤ 1) :
    completeEllipticE ((k ^ 2 : ℝ) : ℂ) = (Real.completeEllipticE k : ℂ) := by
  have hk2 : k ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg k]
  rw [completeEllipticE_ofReal_eq_ellipticEParam hk2]
  congr 1; rw [TauCeti.Real.ellipticEParam_def, Real.completeEllipticE_def]
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [← Real.sqrt_eq_rpow]

/-- For $k^2 < 1$ and $\alpha^2 < 1$, `Complex.completeEllipticPi α² k²` agrees with
`(TauCeti.Real.legendrePic k α² : ℂ)`. -/
theorem completeEllipticPi_ofReal_eq_legendrePic {k α2 : ℝ} (hk : k ^ 2 < 1) (hα : α2 < 1) :
    completeEllipticPi (α2 : ℂ) ((k ^ 2 : ℝ) : ℂ) = (TauCeti.Real.legendrePic k α2 : ℂ) := by
  have hcomm := (Complex.ofRealCLM.intervalIntegral_comp_comm
    (TauCeti.Real.intervalIntegrable_legendrePi_integrand hk hα 0 (Real.pi / 2))).symm
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [completeEllipticPi_def, TauCeti.Real.legendrePic_def, TauCeti.Real.legendrePi_def, hcomm]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show -(1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
    ofReal_one_sub_mul_sin_sq_cpow hk.le (-1 / 2) θ]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow]

/-! ### Conjugation symmetries -/

private lemma conj_one_sub_mul_sin_sq_cpow {m p : ℂ} (hm : 1 - m ∈ slitPlane)
    (hp : starRingEnd ℂ p = p) (θ : ℝ) :
    (1 - star m * (Real.sin θ : ℂ) ^ 2) ^ p =
      starRingEnd ℂ ((1 - m * (Real.sin θ : ℂ) ^ 2) ^ p) := by
  have hz := one_sub_mul_sin_sq_mem_slitPlane hm θ
  have hconj := Complex.conj_cpow (1 - m * (Real.sin θ : ℂ) ^ 2) p
    (Complex.slitPlane_arg_ne_pi hz)
  have hbase : starRingEnd ℂ (1 - m * (Real.sin θ : ℂ) ^ 2) =
      1 - star m * (Real.sin θ : ℂ) ^ 2 := by
    rw [Complex.star_def]
    simp only [map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal]
  rwa [hp, hbase] at hconj

/-- Conjugation symmetry of `Complex.completeEllipticK` on the slit domain. -/
theorem completeEllipticK_conj {m : ℂ} (hm : 1 - m ∈ slitPlane) :
    completeEllipticK (star m) = star (completeEllipticK m) := by
  rw [completeEllipticK_def, completeEllipticK_def, Complex.star_def,
    ← intervalIntegral.intervalIntegral_conj]
  exact intervalIntegral.integral_congr fun θ _ ↦ conj_one_sub_mul_sin_sq_cpow hm
    (by simp only [map_neg, map_div₀, map_one, map_ofNat]) θ

/-- Conjugation symmetry of `Complex.completeEllipticE` on the slit domain. -/
theorem completeEllipticE_conj {m : ℂ} (hm : 1 - m ∈ slitPlane) :
    completeEllipticE (star m) = star (completeEllipticE m) := by
  rw [completeEllipticE_def, completeEllipticE_def, Complex.star_def,
    ← intervalIntegral.intervalIntegral_conj]
  exact intervalIntegral.integral_congr fun θ _ ↦ conj_one_sub_mul_sin_sq_cpow hm
    (by simp only [map_div₀, map_one, map_ofNat]) θ

/-- Conjugation symmetry of `Complex.completeEllipticPi` on the product slit domain. -/
theorem completeEllipticPi_conj {n m : ℂ} (hn : 1 - n ∈ slitPlane) (hm : 1 - m ∈ slitPlane) :
    completeEllipticPi (star n) (star m) = star (completeEllipticPi n m) := by
  have hint : IntervalIntegrable (fun θ : ℝ ↦
      (1 - n * (Real.sin θ : ℂ) ^ 2)⁻¹ * (1 - m * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)))
      volume 0 (Real.pi / 2) := by
    refine Continuous.intervalIntegrable ?_ 0 (Real.pi / 2)
    refine ((by fun_prop : Continuous fun θ : ℝ ↦ 1 - n * (Real.sin θ : ℂ) ^ 2).inv₀
      fun θ ↦ slitPlane_ne_zero (one_sub_mul_sin_sq_mem_slitPlane hn θ)).mul ?_
    exact continuousOn_univ.mp <|
      (by fun_prop : Continuous fun θ : ℝ ↦ 1 - m * (Real.sin θ : ℂ) ^ 2).continuousOn.cpow
        continuousOn_const fun θ _ ↦ one_sub_mul_sin_sq_mem_slitPlane hm θ
  have hcomm := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint).symm
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
  rw [completeEllipticPi_def, completeEllipticPi_def]
  trans starRingEnd ℂ (∫ θ in (0 : ℝ)..(Real.pi / 2),
    (1 - n * (Real.sin θ : ℂ) ^ 2)⁻¹ * (1 - m * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)))
  · rw [hcomm]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hbasen : starRingEnd ℂ (1 - n * (Real.sin θ : ℂ) ^ 2) =
        1 - star n * (Real.sin θ : ℂ) ^ 2 := by
      rw [Complex.star_def]; simp only [map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal]
    rw [map_mul, map_inv₀, hbasen, ← conj_one_sub_mul_sin_sq_cpow hm
      (by simp only [map_neg, map_div₀, map_one, map_ofNat]) θ]
  · rfl

/-! ### Holomorphy on the slit parameter domain -/

private lemma isOpen_one_sub_slitPlane : IsOpen {m : ℂ | 1 - m ∈ slitPlane} :=
  isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

private lemma differentiableOn_intervalIntegral_of_continuousOn
    {U : Set ℂ} (hU : IsOpen U) {F F' : ℂ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF_cont : ContinuousOn (fun p : ℂ × ℝ ↦ F p.1 p.2) (U ×ˢ Icc a b))
    (hF'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2) (U ×ˢ Icc a b))
    (hdiff : ∀ w ∈ U, ∀ θ ∈ Icc a b, HasDerivAt (fun z ↦ F z θ) (F' w θ) w) :
    DifferentiableOn ℂ (fun w ↦ ∫ θ in a..b, F w θ) U := by
  intro m hm
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hm)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall m r).prod isCompact_Icc).exists_bound_of_continuousOn
    (hF'_cont.mono (Set.prod_mono hball Subset.rfl))
  have hslice_F : ∀ w ∈ U, ContinuousOn (fun θ ↦ F w θ) (Icc a b) := fun w hw ↦
    hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨hw, hθ⟩
  have hslice_F' : ContinuousOn (fun θ ↦ F' m θ) (Icc a b) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨hm, hθ⟩
  have hsub : Ι a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hF_meas : ∀ᶠ w in 𝓝 m, AEStronglyMeasurable (F w) (volume.restrict (Ι a b)) := by
    filter_upwards [Metric.closedBall_mem_nhds m hr] with w hw
    exact ((hslice_F w (hball hw)).mono hsub).aestronglyMeasurable measurableSet_uIoc
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds m hr) hF_meas ((hslice_F m hm).intervalIntegrable_of_Icc hab)
    ((hslice_F'.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun θ hθ w hw ↦ hC (w, θ) ⟨hw, hsub hθ⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ hθ w hw ↦ hdiff w (hball hw) θ (hsub hθ))
  exact hd.2.differentiableAt.differentiableWithinAt

private lemma analyticOnNhd_one_sub_mul_sin_sq_cpow (p : ℂ) :
    AnalyticOnNhd ℂ
      (fun m ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - m * (Real.sin θ : ℂ) ^ 2) ^ p)
      {m : ℂ | 1 - m ∈ slitPlane} := by
  let U : Set ℂ := {m : ℂ | 1 - m ∈ slitPlane}
  let F : ℂ → ℝ → ℂ := fun w θ ↦ (1 - w * (Real.sin θ : ℂ) ^ 2) ^ p
  let F' : ℂ → ℝ → ℂ := fun w θ ↦
    p * (1 - w * (Real.sin θ : ℂ) ^ 2) ^ (p - 1) * (-(Real.sin θ : ℂ) ^ 2)
  have hbase : Continuous (fun q : ℂ × ℝ ↦ 1 - q.1 * (Real.sin q.2 : ℂ) ^ 2) := by fun_prop
  have hcpow : ∀ r : ℂ, ContinuousOn
      (fun q : ℂ × ℝ ↦ (1 - q.1 * (Real.sin q.2 : ℂ) ^ 2) ^ r) (U ×ˢ Icc 0 (Real.pi / 2)) :=
    fun r ↦ hbase.continuousOn.cpow continuousOn_const fun q hq ↦
      one_sub_mul_sin_sq_mem_slitPlane hq.1 q.2
  have hF'_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F' q.1 q.2) (U ×ˢ Icc 0 (Real.pi / 2)) :=
    (continuousOn_const.mul (hcpow (p - 1))).mul (by fun_prop)
  have hdiff : ∀ w ∈ U, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun z ↦ F z θ) (F' w θ) w := fun w hw θ _ ↦
    (((hasDerivAt_id w).mul_const ((Real.sin θ : ℂ) ^ 2)).const_sub 1
      |>.congr_deriv (by simp)).cpow_const (one_sub_mul_sin_sq_mem_slitPlane hw θ)
  exact (differentiableOn_intervalIntegral_of_continuousOn isOpen_one_sub_slitPlane
    (half_pos Real.pi_pos).le (hcpow p) hF'_cont hdiff).analyticOnNhd isOpen_one_sub_slitPlane

/-- Holomorphy of `Complex.completeEllipticK` on
$\{m \in \mathbb{C} : 1 - m \in \mathrm{slitPlane}\}$. -/
theorem analyticOnNhd_completeEllipticK :
    AnalyticOnNhd ℂ completeEllipticK {m : ℂ | 1 - m ∈ slitPlane} := by
  simpa only [funext completeEllipticK_def] using
    analyticOnNhd_one_sub_mul_sin_sq_cpow (-(1 / 2 : ℂ))

/-- Holomorphy of `Complex.completeEllipticE` on
$\{m \in \mathbb{C} : 1 - m \in \mathrm{slitPlane}\}$. -/
theorem analyticOnNhd_completeEllipticE :
    AnalyticOnNhd ℂ completeEllipticE {m : ℂ | 1 - m ∈ slitPlane} := by
  simpa only [funext completeEllipticE_def] using
    analyticOnNhd_one_sub_mul_sin_sq_cpow (1 / 2 : ℂ)

/-- Holomorphy of `Complex.completeEllipticPi` in the first argument $n$ on
$\{n \in \mathbb{C} : 1 - n \in \mathrm{slitPlane}\}$ for fixed $m$ with
$1 - m \in \mathrm{slitPlane}$. -/
theorem analyticOnNhd_completeEllipticPi_first {m : ℂ} (hm : 1 - m ∈ slitPlane) :
    AnalyticOnNhd ℂ (fun n ↦ completeEllipticPi n m) {n : ℂ | 1 - n ∈ slitPlane} := by
  let U : Set ℂ := {n : ℂ | 1 - n ∈ slitPlane}
  let g : ℝ → ℂ := fun θ ↦ (1 - m * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))
  let F : ℂ → ℝ → ℂ := fun w θ ↦ (1 - w * (Real.sin θ : ℂ) ^ 2)⁻¹ * g θ
  let F' : ℂ → ℝ → ℂ := fun w θ ↦
    (Real.sin θ : ℂ) ^ 2 / (1 - w * (Real.sin θ : ℂ) ^ 2) ^ 2 * g θ
  have hg_cont : Continuous g := continuousOn_univ.mp <|
    (by fun_prop : Continuous fun θ : ℝ ↦ 1 - m * (Real.sin θ : ℂ) ^ 2).continuousOn.cpow
      continuousOn_const fun θ _ ↦ one_sub_mul_sin_sq_mem_slitPlane hm θ
  have hbase : Continuous (fun q : ℂ × ℝ ↦ 1 - q.1 * (Real.sin q.2 : ℂ) ^ 2) := by fun_prop
  have hne : ∀ q ∈ U ×ˢ Icc (0 : ℝ) (Real.pi / 2), 1 - q.1 * (Real.sin q.2 : ℂ) ^ 2 ≠ 0 :=
    fun q hq ↦ slitPlane_ne_zero (one_sub_mul_sin_sq_mem_slitPlane hq.1 q.2)
  have hF_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F q.1 q.2) (U ×ˢ Icc 0 (Real.pi / 2)) :=
    (hbase.continuousOn.inv₀ hne).mul (hg_cont.comp continuous_snd).continuousOn
  have hF'_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F' q.1 q.2) (U ×ˢ Icc 0 (Real.pi / 2)) :=
    ((by fun_prop : Continuous fun q : ℂ × ℝ ↦ (Real.sin q.2 : ℂ) ^ 2).continuousOn.div
      (hbase.continuousOn.pow 2) fun q hq ↦ pow_ne_zero 2 (hne q hq)).mul
      (hg_cont.comp continuous_snd).continuousOn
  have hdiff : ∀ w ∈ U, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun z ↦ F z θ) (F' w θ) w := fun w hw θ _ ↦
    ((((((hasDerivAt_id w).mul_const ((Real.sin θ : ℂ) ^ 2)).const_sub 1).inv
      (slitPlane_ne_zero (one_sub_mul_sin_sq_mem_slitPlane hw θ))).mul_const (g θ)).congr_deriv
      (by dsimp [F']; ring))
  simpa only [funext (completeEllipticPi_def · m)] using
    (differentiableOn_intervalIntegral_of_continuousOn isOpen_one_sub_slitPlane
      (half_pos Real.pi_pos).le hF_cont hF'_cont hdiff).analyticOnNhd isOpen_one_sub_slitPlane

/-- Holomorphy of `Complex.completeEllipticPi` in the second argument $m$ on
$\{m \in \mathbb{C} : 1 - m \in \mathrm{slitPlane}\}$ for fixed $n$ with
$1 - n \in \mathrm{slitPlane}$. -/
theorem analyticOnNhd_completeEllipticPi_second {n : ℂ} (hn : 1 - n ∈ slitPlane) :
    AnalyticOnNhd ℂ (completeEllipticPi n) {m : ℂ | 1 - m ∈ slitPlane} := by
  let U : Set ℂ := {m : ℂ | 1 - m ∈ slitPlane}
  let g : ℝ → ℂ := fun θ ↦ (1 - n * (Real.sin θ : ℂ) ^ 2)⁻¹
  let F : ℂ → ℝ → ℂ := fun w θ ↦ g θ * (1 - w * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w θ ↦ g θ *
    ((1 / 2 : ℂ) * (1 - w * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ) - 1) * (Real.sin θ : ℂ) ^ 2)
  have hg_cont : Continuous g :=
    (by fun_prop : Continuous fun θ : ℝ ↦ 1 - n * (Real.sin θ : ℂ) ^ 2).inv₀ fun θ ↦
      slitPlane_ne_zero (one_sub_mul_sin_sq_mem_slitPlane hn θ)
  have hbase : Continuous (fun q : ℂ × ℝ ↦ 1 - q.1 * (Real.sin q.2 : ℂ) ^ 2) := by fun_prop
  have hcpow : ∀ r : ℂ, ContinuousOn
      (fun q : ℂ × ℝ ↦ (1 - q.1 * (Real.sin q.2 : ℂ) ^ 2) ^ r) (U ×ˢ Icc 0 (Real.pi / 2)) :=
    fun r ↦ hbase.continuousOn.cpow continuousOn_const fun q hq ↦
      one_sub_mul_sin_sq_mem_slitPlane hq.1 q.2
  have hF_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F q.1 q.2) (U ×ˢ Icc 0 (Real.pi / 2)) :=
    (hg_cont.comp continuous_snd).continuousOn.mul (hcpow (-(1 / 2 : ℂ)))
  have hF'_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F' q.1 q.2) (U ×ˢ Icc 0 (Real.pi / 2)) :=
    (hg_cont.comp continuous_snd).continuousOn.mul
      ((continuousOn_const.mul (hcpow (-(1 / 2 : ℂ) - 1))).mul
        (by fun_prop : Continuous fun q : ℂ × ℝ ↦ (Real.sin q.2 : ℂ) ^ 2).continuousOn)
  have hdiff : ∀ w ∈ U, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun z ↦ F z θ) (F' w θ) w := fun w hw θ _ ↦
    (((((hasDerivAt_id w).mul_const ((Real.sin θ : ℂ) ^ 2)).const_sub 1).cpow_const
      (one_sub_mul_sin_sq_mem_slitPlane hw θ)).const_mul (g θ)).congr_deriv
      (by dsimp [F']; ring)
  simpa only [funext (completeEllipticPi_def n)] using
    (differentiableOn_intervalIntegral_of_continuousOn isOpen_one_sub_slitPlane
      (half_pos Real.pi_pos).le hF_cont hF'_cont hdiff).analyticOnNhd isOpen_one_sub_slitPlane

/-! ### Carlson symmetric representations on the slit domain -/

private lemma eqOn_one_sub_slitPlane_of_Ioo_eq {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {m : ℂ | 1 - m ∈ slitPlane})
    (hg : AnalyticOnNhd ℂ g {m : ℂ | 1 - m ∈ slitPlane})
    (hreal : ∀ t : ℝ, 0 < t → t < 1 → f (t : ℂ) = g (t : ℂ)) :
    Set.EqOn f g {m : ℂ | 1 - m ∈ slitPlane} := by
  have him : (fun w : ℂ ↦ 1 - w) '' slitPlane = {m : ℂ | 1 - m ∈ slitPlane} := by
    ext m; exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hm ↦ ⟨1 - m, hm, by ring⟩⟩
  have hpre : IsPreconnected {m : ℂ | 1 - m ∈ slitPlane} :=
    him ▸ ((Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected.image _
      (continuous_const.sub continuous_id).continuousOn)
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ {m : ℂ | 1 - m ∈ slitPlane} := by
    change 1 - ((1 / 2 : ℝ) : ℂ) ∈ slitPlane
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_mem_slitPlane.mpr (by norm_num)
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hpre hhalf ?_
  have htend : Tendsto (fun n : ℕ ↦ (((1 / 2 : ℝ) + 1 / ((n : ℝ) + 3) : ℝ) : ℂ)) atTop
      (𝓝[≠] ((1 / 2 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / ((n : ℝ) + 3)) atTop (𝓝 (1 / 2)) := by
        simpa using h0.const_add (1 / 2 : ℝ)
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 / 2)).comp h1
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]
  refine htend.frequently (Frequently.of_forall fun n ↦ hreal _ (by positivity) ?_)
  have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hn]

private lemma analyticOnNhd_one_sub_comp {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F slitPlane) :
    AnalyticOnNhd ℂ (fun m ↦ F (1 - m)) {m : ℂ | 1 - m ∈ slitPlane} := fun m hm ↦
  (hF (1 - m) hm).comp ((analyticAt_const (v := (1 : ℂ))).sub analyticAt_id)

/-- Carlson $R_F$ representation of `Complex.completeEllipticK` on
$\{m \in \mathbb{C} : 1 - m \in \mathrm{slitPlane}\}$:
$$K_{\mathrm{param}}(m) = R_F(0, 1 - m, 1).$$ -/
theorem completeEllipticK_eq_carlsonRF {m : ℂ} (hm : 1 - m ∈ slitPlane) :
    completeEllipticK m = carlsonRF 0 (1 - m) 1 := by
  refine eqOn_one_sub_slitPlane_of_Ioo_eq analyticOnNhd_completeEllipticK
    (analyticOnNhd_one_sub_comp
      (Complex.analyticOnNhd_carlsonRF_middle (Or.inr rfl) Complex.one_mem_slitPlane))
    (fun t ht0 ht1 ↦ ?_) hm
  have hk2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  rw [completeEllipticK_ofReal_eq_ellipticKParam ht1,
    TauCeti.Real.ellipticKParam_eq_legendreK ht0.le,
    TauCeti.Real.ofReal_legendreK_eq_carlsonRF (by linarith : Real.sqrt t ^ 2 < 1)]
  simp [hk2]

/-- Carlson $R_G$ representation of `Complex.completeEllipticE` on
$\{m \in \mathbb{C} : 1 - m \in \mathrm{slitPlane}\}$:
$$E_{\mathrm{param}}(m) = 2\,R_G(0, 1 - m, 1).$$ -/
theorem completeEllipticE_eq_carlsonRG {m : ℂ} (hm : 1 - m ∈ slitPlane) :
    completeEllipticE m = 2 * carlsonRG 0 (1 - m) 1 := by
  refine eqOn_one_sub_slitPlane_of_Ioo_eq analyticOnNhd_completeEllipticE
    ((analyticOnNhd_const (v := (2 : ℂ))).mul
      (analyticOnNhd_one_sub_comp (Complex.analyticOnNhd_carlsonRG_middle (Or.inr rfl)
        (Or.inl Complex.one_mem_slitPlane))))
    (fun t ht0 ht1 ↦ ?_) hm
  have hk2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  rw [completeEllipticE_ofReal_eq_ellipticEParam ht1.le,
    TauCeti.Real.ellipticEParam_eq_legendreEc ht0.le,
    TauCeti.Real.ofReal_legendreEc_eq_carlsonRG (by linarith : Real.sqrt t ^ 2 ≤ 1)]
  simp [hk2]

/-- Carlson $R_F + R_J$ representation of `Complex.completeEllipticPi` on
$\{(n, m) \in \mathbb{C}^2 : 1 - n, 1 - m \in \mathrm{slitPlane}\}$:
$$\Pi_{\mathrm{param}}(n, m) = R_F(0, 1 - m, 1) + \frac{n}{3}\,R_J(0, 1 - m, 1, 1 - n).$$ -/
theorem completeEllipticPi_eq_carlsonRF_add_carlsonRJ {n m : ℂ}
    (hn : 1 - n ∈ slitPlane) (hm : 1 - m ∈ slitPlane) :
    completeEllipticPi n m =
      carlsonRF 0 (1 - m) 1 + n / 3 * carlsonRJ 0 (1 - m) 1 (1 - n) := by
  have hreal_m : ∀ t : ℝ, 0 < t → t < 1 →
      completeEllipticPi n (t : ℂ) =
        carlsonRF 0 (1 - (t : ℂ)) 1 + (n / 3) * carlsonRJ 0 (1 - (t : ℂ)) 1 (1 - n) := by
    intro t ht0 ht1
    have ht_slit : 1 - (t : ℂ) ∈ slitPlane := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr ht1)
    have hrhs_an : AnalyticOnNhd ℂ
        (fun w ↦ carlsonRF 0 (1 - (t : ℂ)) 1 + (w / 3) * carlsonRJ 0 (1 - (t : ℂ)) 1 (1 - w))
        {w : ℂ | 1 - w ∈ slitPlane} := fun w hw ↦
      (analyticAt_const (v := carlsonRF 0 (1 - (t : ℂ)) 1)).add
        ((analyticAt_id.div analyticAt_const (by norm_num : (3 : ℂ) ≠ 0)).mul
          (analyticOnNhd_one_sub_comp (Complex.analyticOnNhd_carlsonRJ_fourth
            (Or.inr rfl) ht_slit Complex.one_mem_slitPlane) w hw))
    refine eqOn_one_sub_slitPlane_of_Ioo_eq (analyticOnNhd_completeEllipticPi_first ht_slit)
      hrhs_an (fun α _ hα1 ↦ ?_) hn
    have hk2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    rw [show (t : ℂ) = ((Real.sqrt t ^ 2 : ℝ) : ℂ) by rw [hk2],
      completeEllipticPi_ofReal_eq_legendrePic (by linarith) hα1,
      TauCeti.Real.ofReal_legendrePic_eq_carlsonRF_add_carlsonRJ (by linarith) hα1]
    simp [hk2]
  have hrhs_m : AnalyticOnNhd ℂ
      (fun w ↦ carlsonRF 0 (1 - w) 1 + (n / 3) * carlsonRJ 0 (1 - w) 1 (1 - n))
      {w : ℂ | 1 - w ∈ slitPlane} :=
    (analyticOnNhd_one_sub_comp
      (Complex.analyticOnNhd_carlsonRF_middle (Or.inr rfl) Complex.one_mem_slitPlane)).add
      (analyticOnNhd_const.mul (analyticOnNhd_one_sub_comp
        (Complex.analyticOnNhd_carlsonRJ_second (Or.inr rfl) Complex.one_mem_slitPlane hn)))
  exact eqOn_one_sub_slitPlane_of_Ioo_eq (analyticOnNhd_completeEllipticPi_second hn)
    hrhs_m hreal_m hm

/-! ### Non-vacuity and boundary sharpness witnesses -/

/-- Exact value of the complex second-kind elliptic integral at the branch endpoint $m = 1$:
$E_{\mathrm{param}}(1) = 1$. -/
theorem completeEllipticE_one_eq_one : completeEllipticE 1 = 1 := by
  rw [← Complex.ofReal_one, completeEllipticE_ofReal_eq_ellipticEParam le_rfl,
    TauCeti.Real.ellipticEParam_one, Complex.ofReal_one]

/-- Non-vacuity witness at the negative parameter $m = -1$:
$\mathrm{Re}\,K_{\mathrm{param}}(-1) > 0$. -/
theorem completeEllipticK_neg_one_re_pos : 0 < (completeEllipticK (-1)).re := by
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp,
    completeEllipticK_ofReal_eq_ellipticKParam (by norm_num), Complex.ofReal_re]
  exact TauCeti.Real.ellipticKParam_pos (by norm_num)

/-- Boundary sharpness at $m = 1$: the integrand of `Complex.completeEllipticK` is not interval
integrable on $[0, \pi / 2]$ at $m = 1$. -/
theorem not_intervalIntegrable_completeEllipticK_one :
    ¬ IntervalIntegrable
      (fun θ : ℝ ↦ (1 - (1 : ℂ) * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)))
      volume 0 (Real.pi / 2) := by
  intro h
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (half_pos Real.pi_pos).le] at h
  have hinv_ioo : IntegrableOn (fun θ : ℝ ↦ (θ - Real.pi / 2)⁻¹) (Ioo 0 (Real.pi / 2)) := by
    have hcont : ContinuousOn (fun θ : ℝ ↦ (θ - Real.pi / 2)⁻¹) (Ioo 0 (Real.pi / 2)) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun θ hθ ↦ sub_ne_zero.mpr hθ.2.ne
    refine h.norm.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦ ?_
      have hsub_pos : 0 < Real.pi / 2 - θ := sub_pos.mpr hθ.2
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
        ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hθ.1, hθ.2⟩
      have hcos_le : Real.cos θ ≤ Real.pi / 2 - θ := by
        simpa [Real.sin_pi_div_two_sub] using Real.sin_le hsub_pos.le
      have hnorm1 : ‖(θ - Real.pi / 2)⁻¹‖ = (Real.pi / 2 - θ)⁻¹ := by
        rw [Real.norm_eq_abs, abs_inv, abs_sub_comm, abs_of_pos hsub_pos]
      have hval : (1 - (1 : ℂ) * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) =
          (((Real.cos θ)⁻¹ : ℝ) : ℂ) := by
        have h1s : 1 - (1 : ℝ) * Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
          linarith [Real.cos_sq_add_sin_sq θ]
        have hreal : (Real.cos θ ^ 2) ^ (-1 / 2 : ℝ) = (Real.cos θ)⁻¹ := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (sq_nonneg _),
            ← Real.sqrt_eq_rpow, Real.sqrt_sq hcos_pos.le]
        have hc := ofReal_one_sub_mul_sin_sq_cpow le_rfl (-1 / 2) θ
        rw [Complex.ofReal_one] at hc
        rw [show -(1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num, hc, h1s, hreal]
      rw [hnorm1, hval, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hcos_pos.le)]
      exact inv_anti₀ hcos_pos hcos_le
  have hinv : IntervalIntegrable (fun θ : ℝ ↦ (θ - Real.pi / 2)⁻¹) volume 0 (Real.pi / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (half_pos Real.pi_pos).le).mpr hinv_ioo
  rw [intervalIntegrable_sub_inv_iff] at hinv
  exact hinv.elim (half_pos Real.pi_pos).ne (· right_mem_uIcc)

end Complex

end
