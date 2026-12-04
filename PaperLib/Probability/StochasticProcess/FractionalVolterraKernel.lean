module

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Fractional Volterra Kernels and Kellogg–Beta Equilibrium

This module develops the deterministic kernel analysis underlying Volterra representations and
martingale transforms of fractional Brownian motion for Hurst exponents `H ∈ (0, 1)`, following
Norros, Valkeila, and Virtamo (1999):

1. **Normalizing constants**: `fbmConstCH`, `fbmConstC1`, and `fbmConstC2`, their strict
   positivity on `(0, 1)`, reduction to `1` at the Brownian exponent `H = 1 / 2`, and exact
   identities relating them to Euler's Beta function `ProbabilityTheory.beta`.
2. **Weight and Volterra kernels**: the symmetric power weight `fbmWeightKernel` and the
   fractional Volterra representation kernel `fbmVolterraKernel`, their boundary vanishing,
   Brownian reduction at `H = 1 / 2`, strict positivity on `0 < s < t` across all `H ∈ (0, 1)`
   (via Fundamental Theorem of Calculus integration by parts in the regular regime `H > 1 / 2`),
   and the exact Beta moment of `fbmWeightKernel` on `(0, t)`.
3. **Kellogg–Beta equilibrium identity**: the left partial derivative `fbmCovDerivLeft` of
   `fbmCov H`, pointwise `HasDerivAt` off the diagonal `u = v`, integrability against
   `fbmWeightKernel H s`, the exact equilibrium identity
   `∫ u in Set.Ioo 0 s, fbmWeightKernel H s u * fbmCovDerivLeft H u v = v` for `0 ≤ v ≤ s` proved
   via elementary Möbius Beta substitutions, and sharpness when `s < v`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ProbabilityTheory.fbmConstCH`, `ProbabilityTheory.fbmConstC1`, `ProbabilityTheory.fbmConstC2`,
  `ProbabilityTheory.fbmConstCH_pos`, `ProbabilityTheory.fbmConstC1_pos`,
  `ProbabilityTheory.fbmConstC2_pos`, `ProbabilityTheory.sq_fbmConstCH`,
  `ProbabilityTheory.fbmConstCH_half`, `ProbabilityTheory.fbmConstC1_half`,
  `ProbabilityTheory.fbmConstC2_half`, `ProbabilityTheory.two_mul_fbmConstC1_mul_beta`,
  `ProbabilityTheory.four_mul_sq_fbmConstC2`, `ProbabilityTheory.fbmConstC1_mul_beta_self`:
  normalizing constants for fractional Volterra kernels and their Beta–Gamma identities.
* `ProbabilityTheory.fbmWeightKernel`, `ProbabilityTheory.fbmVolterraKernel`,
  `ProbabilityTheory.fbmWeightKernel_pos`, `ProbabilityTheory.fbmVolterraKernel_eq_of_half_lt`,
  `ProbabilityTheory.fbmVolterraKernel_pos`, `ProbabilityTheory.integrableOn_fbmWeightKernel`,
  `ProbabilityTheory.integral_fbmWeightKernel_Ioo`: fractional weight and Volterra kernels,
  strict positivity on `(0, t)`, and Beta moment evaluation.
* `ProbabilityTheory.fbmCovDerivLeft`, `ProbabilityTheory.hasDerivAt_fbmCov_of_lt`,
  `ProbabilityTheory.hasDerivAt_fbmCov_of_gt`,
  `ProbabilityTheory.integrableOn_fbmWeightKernel_mul_fbmCovDerivLeft`,
  `ProbabilityTheory.integral_fbmWeightKernel_mul_fbmCovDerivLeft`,
  `ProbabilityTheory.integral_fbmWeightKernel_mul_fbmCovDerivLeft_half`,
  `ProbabilityTheory.integral_fbmWeightKernel_mul_fbmCovDerivLeft_ne_of_lt`:
  Kellogg–Beta equilibrium integral identity for `fbmCov` and boundary sharpness for `s < v`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Normalizing constants and Beta–Gamma identities -/

section NormalizingConstants

/-- Normalizing constant `c_H` in the fractional Volterra kernel of fractional Brownian motion:
`c_H = √(2 H Γ(3/2 - H) / (Γ(H + 1/2) Γ(2 - 2H)))`. -/
noncomputable def fbmConstCH (H : ℝ) : ℝ :=
  Real.sqrt (2 * H * Real.Gamma (3 / 2 - H) /
    (Real.Gamma (H + 1 / 2) * Real.Gamma (2 - 2 * H)))

theorem fbmConstCH_def (H : ℝ) :
    fbmConstCH H =
      Real.sqrt (2 * H * Real.Gamma (3 / 2 - H) /
        (Real.Gamma (H + 1 / 2) * Real.Gamma (2 - 2 * H))) := by
  rfl

/-- Normalizing constant `c_1` in the fractional martingale weight kernel:
`c_1 = (2 H Γ(3/2 - H) Γ(H + 1/2))⁻¹`. -/
noncomputable def fbmConstC1 (H : ℝ) : ℝ :=
  (2 * H * Real.Gamma (3 / 2 - H) * Real.Gamma (H + 1 / 2))⁻¹

theorem fbmConstC1_def (H : ℝ) :
    fbmConstC1 H = (2 * H * Real.Gamma (3 / 2 - H) * Real.Gamma (H + 1 / 2))⁻¹ := by
  rfl

/-- Normalizing constant `c_2` in the fundamental martingale variance profile:
`c_2 = c_H / (2 H √(2 - 2H))`. -/
noncomputable def fbmConstC2 (H : ℝ) : ℝ :=
  fbmConstCH H / (2 * H * Real.sqrt (2 - 2 * H))

theorem fbmConstC2_def (H : ℝ) :
    fbmConstC2 H = fbmConstCH H / (2 * H * Real.sqrt (2 - 2 * H)) := by
  rfl

private lemma fbmConstCH_radicand_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < 2 * H * Real.Gamma (3 / 2 - H) /
      (Real.Gamma (H + 1 / 2) * Real.Gamma (2 - 2 * H)) := by
  have h1 : 0 < 2 * H := by positivity
  have h2 : 0 < Real.Gamma (3 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma (2 - 2 * H) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- For `H ∈ (0, 1)`, the Volterra normalizing constant `fbmConstCH H` is strictly positive. -/
theorem fbmConstCH_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) : 0 < fbmConstCH H :=
  Real.sqrt_pos.mpr (fbmConstCH_radicand_pos hH0 hH1)

/-- For `H ∈ (0, 1)`, the weight normalizing constant `fbmConstC1 H` is strictly positive. -/
theorem fbmConstC1_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) : 0 < fbmConstC1 H := by
  rw [fbmConstC1_def]
  have h1 : 0 < 2 * H := by positivity
  have h2 : 0 < Real.Gamma (3 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- For `H ∈ (0, 1)`, the variance normalizing constant `fbmConstC2 H` is strictly positive. -/
theorem fbmConstC2_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) : 0 < fbmConstC2 H := by
  rw [fbmConstC2_def]
  have hcH : 0 < fbmConstCH H := fbmConstCH_pos hH0 hH1
  have hsqrt : 0 < Real.sqrt (2 - 2 * H) := Real.sqrt_pos.mpr (by linarith)
  positivity

/-- Square of `fbmConstCH H` for `H ∈ (0, 1)`. -/
theorem sq_fbmConstCH {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    (fbmConstCH H) ^ 2 =
      2 * H * Real.Gamma (3 / 2 - H) /
        (Real.Gamma (H + 1 / 2) * Real.Gamma (2 - 2 * H)) :=
  Real.sq_sqrt (fbmConstCH_radicand_pos hH0 hH1).le

/-- At the Brownian Hurst exponent `H = 1 / 2`, `fbmConstCH (1 / 2) = 1`. -/
theorem fbmConstCH_half : fbmConstCH (1 / 2) = 1 := by
  rw [fbmConstCH_def]
  norm_num [Real.Gamma_one]

/-- At the Brownian Hurst exponent `H = 1 / 2`, `fbmConstC1 (1 / 2) = 1`. -/
theorem fbmConstC1_half : fbmConstC1 (1 / 2) = 1 := by
  rw [fbmConstC1_def]
  norm_num [Real.Gamma_one]

/-- At the Brownian Hurst exponent `H = 1 / 2`, `fbmConstC2 (1 / 2) = 1`. -/
theorem fbmConstC2_half : fbmConstC2 (1 / 2) = 1 := by
  rw [fbmConstC2_def, fbmConstCH_half]
  norm_num

/-- Reciprocal Beta normalization identity:
`2 * H * fbmConstC1 H * beta (H + 1 / 2) (3 / 2 - H) = 1` for `H ∈ (0, 1)`. -/
theorem two_mul_fbmConstC1_mul_beta {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    2 * H * fbmConstC1 H * beta (H + 1 / 2) (3 / 2 - H) = 1 := by
  rw [fbmConstC1_def, ProbabilityTheory.beta]
  have hsum : (H + 1 / 2) + (3 / 2 - H) = 2 := by ring
  rw [hsum, Real.Gamma_two, div_one]
  have hprod : 2 * H * Real.Gamma (3 / 2 - H) * Real.Gamma (H + 1 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hH0.ne')
      (Real.Gamma_pos_of_pos (by linarith)).ne') (Real.Gamma_pos_of_pos (by linarith)).ne'
  calc
    2 * H * (2 * H * Real.Gamma (3 / 2 - H) * Real.Gamma (H + 1 / 2))⁻¹ *
        (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))
        = (2 * H * Real.Gamma (3 / 2 - H) * Real.Gamma (H + 1 / 2)) *
          (2 * H * Real.Gamma (3 / 2 - H) * Real.Gamma (H + 1 / 2))⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ hprod

/-- Quadratic relation `4 H² (2 - 2H) c_2² = c_H²` for `H ∈ (0, 1)`. -/
theorem four_mul_sq_fbmConstC2 {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    4 * H ^ 2 * (2 - 2 * H) * (fbmConstC2 H) ^ 2 = (fbmConstCH H) ^ 2 := by
  rw [fbmConstC2_def, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  have hH : H ≠ 0 := hH0.ne'
  have h2H : 2 - 2 * H ≠ 0 := by linarith
  field_simp
  ring

/-- Symmetric Beta identity `fbmConstC1 H * beta (3 / 2 - H) (3 / 2 - H) = (fbmConstC2 H) ^ 2`
for `H ∈ (0, 1)`. -/
theorem fbmConstC1_mul_beta_self {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    fbmConstC1 H * beta (3 / 2 - H) (3 / 2 - H) = (fbmConstC2 H) ^ 2 := by
  have hsq : (fbmConstC2 H) ^ 2 = (fbmConstCH H) ^ 2 / (4 * H ^ 2 * (2 - 2 * H)) := by
    rw [← four_mul_sq_fbmConstC2 hH0 hH1]
    have hH : H ≠ 0 := hH0.ne'
    have h2H : 2 - 2 * H ≠ 0 := by linarith
    field_simp
  rw [hsq, sq_fbmConstCH hH0 hH1, fbmConstC1_def, ProbabilityTheory.beta]
  have hsum : (3 / 2 - H) + (3 / 2 - H) = (2 - 2 * H) + 1 := by ring
  have h2H : 2 - 2 * H ≠ 0 := by linarith
  rw [hsum, Real.Gamma_add_one h2H]
  have hH : H ≠ 0 := hH0.ne'
  have hG1 : Real.Gamma (3 / 2 - H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma (2 - 2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp
  ring

end NormalizingConstants

/-! ### Rescaled Euler Beta integrals on `(0, t)` -/

section RescaledBetaHelpers

private lemma mul_pos_image_Ioo_zero_one {t : ℝ} (ht : 0 < t) :
    (fun x : ℝ ↦ t * x) '' Ioo 0 1 = Ioo 0 t := by
  ext s
  simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨x, ⟨hx0, hx1⟩, h⟩ ↦ ⟨h ▸ mul_pos ht hx0, by nlinarith⟩,
    fun ⟨hs0, hst⟩ ↦ ⟨s / t, ⟨div_pos hs0 ht, (div_lt_one ht).mpr hst⟩, mul_div_cancel₀ s ht.ne'⟩⟩

private lemma integral_Ioo_zero_mul_pos {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ s in Ioo 0 t, f s) = t * ∫ x in Ioo 0 1, f (t * x) := by
  have hinj : InjOn (fun x : ℝ ↦ t * x) (Ioo 0 1) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ ht.ne' h
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun y : ℝ ↦ t * y) t (Ioo 0 1) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul t).hasDerivWithinAt
  rw [← mul_pos_image_Ioo_zero_one ht,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  simp_rw [smul_eq_mul, abs_of_pos ht, integral_const_mul]

private lemma integrableOn_Ioo_rpow_mul_sub_rpow {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s ^ (a - 1) * (t - s) ^ (b - 1)) (Ioo 0 t) := by
  have hint : IntegrableOn
      (fun s : ℝ ↦ |s - 0| ^ (a - 1) * |s - t| ^ (b - 1)) (Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (α := a - 1) (β := b - 1) (by linarith) (by linarith))
  refine hint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [sub_zero, abs_of_pos hs.1, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2)]

private lemma integral_Ioo_rpow_mul_sub_rpow {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (∫ s in Ioo 0 t, s ^ (a - 1) * (t - s) ^ (b - 1)) = t ^ (a + b - 1) * beta a b := by
  rw [integral_Ioo_zero_mul_pos ht]
  have hcongr : EqOn
      (fun x : ℝ ↦ (t * x) ^ (a - 1) * (t - t * x) ^ (b - 1))
      (fun x : ℝ ↦ t ^ (a + b - 2) * (x ^ (a - 1) * (1 - x) ^ (b - 1))) (Ioo 0 1) := by
    intro x hx
    dsimp only
    have hsub : t - t * x = t * (1 - x) := by ring
    rw [hsub, Real.mul_rpow ht.le hx.1.le, Real.mul_rpow ht.le (sub_pos.mpr hx.2).le]
    have hpow : t ^ (a - 1) * t ^ (b - 1) = t ^ (a + b - 2) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    calc
      t ^ (a - 1) * x ^ (a - 1) * (t ^ (b - 1) * (1 - x) ^ (b - 1))
          = (t ^ (a - 1) * t ^ (b - 1)) * (x ^ (a - 1) * (1 - x) ^ (b - 1)) := by ring
      _ = t ^ (a + b - 2) * (x ^ (a - 1) * (1 - x) ^ (b - 1)) := by rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb, ← mul_assoc]
  congr 1
  nth_rw 1 [← Real.rpow_one t]
  rw [← Real.rpow_add ht]
  congr 1
  ring

private lemma integrableOn_Ioo_zero_one_rpow_neg {a : ℝ} (ha1 : -1 < a) (ha2 : a < 1) :
    IntegrableOn (fun x : ℝ ↦ x ^ a * (1 - x) ^ (-a)) (Ioo 0 1) := by
  refine (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 + a) (b := 1 - a).mpr
    ⟨by linarith, by linarith⟩).congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
  dsimp only
  congr 2 <;> ring

private lemma integral_Ioo_zero_one_rpow_neg {a : ℝ} (ha1 : -1 < a) (ha2 : a < 1) :
    (∫ x in Ioo 0 1, x ^ a * (1 - x) ^ (-a)) = beta (1 + a) (1 - a) := by
  have hcongr : EqOn (fun x : ℝ ↦ x ^ a * (1 - x) ^ (-a))
      (fun x : ℝ ↦ x ^ ((1 + a) - 1) * (1 - x) ^ ((1 - a) - 1)) (Ioo 0 1) := by
    intro x _
    dsimp only
    congr 2 <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_Ioo_rpow_mul_sub_rpow (by linarith) (by linarith) zero_lt_one]
  simp

end RescaledBetaHelpers

/-! ### Fractional weight kernel and Norros–Valkeila–Virtamo Volterra kernel -/

section Kernels

/-- The symmetric fractional weight kernel `w_H(t, s) = c_1 s^(1/2 - H) (t - s)^(1/2 - H)` on
`0 < s < t` (extended by `0` outside `0 < s < t`). -/
noncomputable def fbmWeightKernel (H t s : ℝ) : ℝ :=
  if 0 < s ∧ s < t then fbmConstC1 H * s ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H) else 0

theorem fbmWeightKernel_def (H t s : ℝ) :
    fbmWeightKernel H t s =
      if 0 < s ∧ s < t then fbmConstC1 H * s ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H) else 0 := by
  rfl

/-- Evaluation of `fbmWeightKernel H t s` on `s ∈ Set.Ioo 0 t`. -/
theorem fbmWeightKernel_apply_of_mem_Ioo {H t s : ℝ} (hs : s ∈ Ioo 0 t) :
    fbmWeightKernel H t s = fbmConstC1 H * s ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H) := by
  rw [fbmWeightKernel_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hs.1, hs.2⟩).elim)]

@[simp]
theorem fbmWeightKernel_of_le_zero {H t s : ℝ} (hs : s ≤ 0) :
    fbmWeightKernel H t s = 0 := by
  rw [fbmWeightKernel_def, ite_eq_right_iff.mpr]
  rintro ⟨hs0, _⟩
  linarith

@[simp]
theorem fbmWeightKernel_of_le {H t s : ℝ} (hts : t ≤ s) :
    fbmWeightKernel H t s = 0 := by
  rw [fbmWeightKernel_def, ite_eq_right_iff.mpr]
  rintro ⟨_, hst⟩
  linarith

/-- The Norros–Valkeila–Virtamo fractional Volterra kernel `ζ_H(t, s)` on `0 < s < t`
(extended by `0` outside `0 < s < t`). -/
noncomputable def fbmVolterraKernel (H t s : ℝ) : ℝ :=
  if 0 < s ∧ s < t then
    fbmConstCH H * ((t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) -
      (H - 1 / 2) * s ^ (1 / 2 - H) *
        ∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))
  else 0

theorem fbmVolterraKernel_def (H t s : ℝ) :
    fbmVolterraKernel H t s =
      if 0 < s ∧ s < t then
        fbmConstCH H * ((t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) -
          (H - 1 / 2) * s ^ (1 / 2 - H) *
            ∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))
      else 0 := by
  rfl

/-- Evaluation of `fbmVolterraKernel H t s` on `s ∈ Set.Ioo 0 t`. -/
theorem fbmVolterraKernel_apply_of_mem_Ioo {H t s : ℝ} (hs : s ∈ Ioo 0 t) :
    fbmVolterraKernel H t s =
      fbmConstCH H * ((t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) -
        (H - 1 / 2) * s ^ (1 / 2 - H) *
          ∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) := by
  rw [fbmVolterraKernel_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hs.1, hs.2⟩).elim)]

@[simp]
theorem fbmVolterraKernel_of_le_zero {H t s : ℝ} (hs : s ≤ 0) :
    fbmVolterraKernel H t s = 0 := by
  rw [fbmVolterraKernel_def, ite_eq_right_iff.mpr]
  rintro ⟨hs0, _⟩
  linarith

@[simp]
theorem fbmVolterraKernel_of_le {H t s : ℝ} (hts : t ≤ s) :
    fbmVolterraKernel H t s = 0 := by
  rw [fbmVolterraKernel_def, ite_eq_right_iff.mpr]
  rintro ⟨_, hst⟩
  linarith

/-- At `H = 1 / 2`, `fbmWeightKernel (1 / 2) t s = 1` for `0 < s < t`. -/
theorem fbmWeightKernel_half {t s : ℝ} (hs0 : 0 < s) (hst : s < t) :
    fbmWeightKernel (1 / 2) t s = 1 := by
  rw [fbmWeightKernel_apply_of_mem_Ioo ⟨hs0, hst⟩, fbmConstC1_half]
  norm_num

/-- At `H = 1 / 2`, `fbmVolterraKernel (1 / 2) t s = 1` for `0 < s < t`. -/
theorem fbmVolterraKernel_half {t s : ℝ} (hs0 : 0 < s) (hst : s < t) :
    fbmVolterraKernel (1 / 2) t s = 1 := by
  rw [fbmVolterraKernel_apply_of_mem_Ioo ⟨hs0, hst⟩, fbmConstCH_half]
  norm_num

/-- For `H ∈ (0, 1)`, `fbmWeightKernel H t s ≥ 0` everywhere on `ℝ × ℝ`. -/
theorem fbmWeightKernel_nonneg {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t s : ℝ) :
    0 ≤ fbmWeightKernel H t s := by
  rw [fbmWeightKernel_def]
  split_ifs with h
  · have hc1 : 0 < fbmConstC1 H := fbmConstC1_pos hH0 hH1
    have hs : 0 < s ^ (1 / 2 - H) := Real.rpow_pos_of_pos h.1 _
    have hts : 0 < (t - s) ^ (1 / 2 - H) := Real.rpow_pos_of_pos (sub_pos.mpr h.2) _
    positivity
  · exact le_rfl

/-- Strict positivity of `fbmWeightKernel H t s` on `0 < s < t` for `H ∈ (0, 1)`. -/
theorem fbmWeightKernel_pos {H t s : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hs0 : 0 < s) (hst : s < t) :
    0 < fbmWeightKernel H t s := by
  rw [fbmWeightKernel_apply_of_mem_Ioo ⟨hs0, hst⟩]
  have hc1 : 0 < fbmConstC1 H := fbmConstC1_pos hH0 hH1
  have hs : 0 < s ^ (1 / 2 - H) := Real.rpow_pos_of_pos hs0 _
  have hts : 0 < (t - s) ^ (1 / 2 - H) := Real.rpow_pos_of_pos (sub_pos.mpr hst) _
  positivity

private lemma integrableOn_volterraAux {s t α β : ℝ} (hs0 : 0 < s) (hst : s < t) (hβ : -1 < β) :
    IntegrableOn (fun u : ℝ ↦ u ^ α * (u - s) ^ β) (Ioo s t) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ α) (Icc s t) :=
    ContinuousOn.rpow_const continuousOn_id (fun u hu ↦ Or.inl (by linarith [hu.1]))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hint_sub : IntegrableOn (fun u : ℝ ↦ |u - s| ^ β * |u - t| ^ (0 : ℝ)) (Ioo s t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp
      (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (α := β) (β := 0) hβ (by norm_num))
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ (u - s) ^ β) (Ioo s t) := by
    refine hint_sub.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [abs_of_pos (sub_pos.mpr hu.1), Real.rpow_zero, mul_one]
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ α * (u - s) ^ β)
      (volume.restrict (Ioo s t)) := by
    fun_prop
  refine (hint_rpow.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.1) _)]
  exact mul_le_mul_of_nonneg_right (hC u ⟨hu.1.le, hu.2.le⟩)
    (Real.rpow_pos_of_pos (sub_pos.mpr hu.1) _).le

/-- Single-integral representation of `fbmVolterraKernel H t s` in the regular Hurst regime
`1 / 2 < H < 1` for `0 < s < t`, obtained via integration by parts. -/
theorem fbmVolterraKernel_eq_of_half_lt {H t s : ℝ} (hH_half : 1 / 2 < H) (hH1 : H < 1)
    (hs0 : 0 < s) (hst : s < t) :
    fbmVolterraKernel H t s =
      fbmConstCH H * (H - 1 / 2) * s ^ (1 / 2 - H) *
        ∫ u in Ioo s t, u ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2) := by
  rw [fbmVolterraKernel_apply_of_mem_Ioo ⟨hs0, hst⟩]
  set α : ℝ := H - 1 / 2
  have hα : 0 < α := by dsimp [α]; linarith
  let F : ℝ → ℝ := fun u ↦ u ^ α * (u - s) ^ α
  let f₁ : ℝ → ℝ := fun u ↦ α * (u ^ (α - 1) * (u - s) ^ α)
  let f₂ : ℝ → ℝ := fun u ↦ α * (u ^ α * (u - s) ^ (α - 1))
  have hF_cont : ContinuousOn F (Icc s t) :=
    (ContinuousOn.rpow_const continuousOn_id (fun u hu ↦ Or.inl (by simp; linarith [hu.1]))).mul
      (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) (fun _ _ ↦ Or.inr hα.le))
  have hF_deriv : ∀ u ∈ Ioo s t, HasDerivAt F (f₁ u + f₂ u) u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hs0 hu.1
    have hus : 0 < u - s := sub_pos.mpr hu.1
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * u ^ (α - 1)) u := by
      simpa using (hasDerivAt_id u).rpow_const (Or.inl hu0.ne')
    have hd2 : HasDerivAt (fun x : ℝ ↦ (x - s) ^ α) (α * (u - s) ^ (α - 1)) u := by
      simpa using ((hasDerivAt_id u).sub_const s).rpow_const (Or.inl hus.ne')
    convert hd1.mul hd2 using 1
    dsimp [f₁, f₂]
    ring
  have hf₁_int : IntegrableOn f₁ (Ioo s t) :=
    (integrableOn_volterraAux (α := α - 1) (β := α) hs0 hst (by linarith)).const_mul α
  have hf₂_int : IntegrableOn f₂ (Ioo s t) :=
    (integrableOn_volterraAux (α := α) (β := α - 1) hs0 hst
      (by dsimp [α]; linarith)).const_mul α
  have hsum_ii : IntervalIntegrable (fun u ↦ f₁ u + f₂ u) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr (hf₁_int.add hf₂_int)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le hF_cont hF_deriv hsum_ii
  rw [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo,
    integral_add hf₁_int hf₂_int] at hftc
  have hFs : F s = 0 := by
    dsimp [F]
    rw [sub_self, Real.zero_rpow hα.ne', mul_zero]
  rw [hFs, sub_zero] at hftc
  have h1 : α - 1 = H - 3 / 2 := by dsimp [α]; ring
  have hint1_eq : (∫ u in Ioo s t, f₁ u) =
      (H - 1 / 2) * ∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) := by
    simp only [f₁, h1, α]
    exact integral_const_mul _ _
  have hint2_eq : (∫ u in Ioo s t, f₂ u) =
      (H - 1 / 2) * ∫ u in Ioo s t, u ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2) := by
    simp only [f₂, h1, α]
    exact integral_const_mul _ _
  have ht0 : 0 < t := lt_trans hs0 hst
  have hts_div : (t / s) ^ (H - 1 / 2) = t ^ α * s ^ (1 / 2 - H) := by
    rw [Real.div_rpow ht0.le hs0.le, div_eq_mul_inv, ← Real.rpow_neg hs0.le]
    congr 2
    ring
  have hFt : t ^ α * s ^ (1 / 2 - H) * (t - s) ^ (H - 1 / 2) = s ^ (1 / 2 - H) * F t := by
    dsimp [F, α]
    ring
  rw [hts_div, hFt, ← hftc, hint1_eq, hint2_eq]
  ring

/-- Strict positivity of `fbmVolterraKernel H t s` on `0 < s < t` across the entire Hurst range
`H ∈ (0, 1)`. -/
theorem fbmVolterraKernel_pos {H t s : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hs0 : 0 < s)
    (hst : s < t) :
    0 < fbmVolterraKernel H t s := by
  rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
  · rw [fbmVolterraKernel_apply_of_mem_Ioo ⟨hs0, hst⟩]
    have hcH : 0 < fbmConstCH H := fbmConstCH_pos hH0 hH1
    have ht0 : 0 < t := lt_trans hs0 hst
    have hterm1 : 0 < (t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) :=
      mul_pos (Real.rpow_pos_of_pos (div_pos ht0 hs0) _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hst) _)
    have hint_nonneg : 0 ≤ ∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) :=
      setIntegral_nonneg measurableSet_Ioo (fun u hu ↦
        mul_nonneg (Real.rpow_pos_of_pos (lt_trans hs0 hu.1) _).le
          (Real.rpow_pos_of_pos (sub_pos.mpr hu.1) _).le)
    have hsub_nonpos :
        (H - 1 / 2) * s ^ (1 / 2 - H) *
          (∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_pos_of_pos hs0 _).le)
        hint_nonneg
    exact mul_pos hcH (by linarith)
  · rw [fbmVolterraKernel_half hs0 hst]
    exact zero_lt_one
  · rw [fbmVolterraKernel_eq_of_half_lt hgt hH1 hs0 hst]
    have hcH : 0 < fbmConstCH H := fbmConstCH_pos hH0 hH1
    have hs_pos : 0 < s ^ (1 / 2 - H) := Real.rpow_pos_of_pos hs0 _
    have hint : IntegrableOn (fun u : ℝ ↦ u ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2)) (Ioo s t) :=
      integrableOn_volterraAux hs0 hst (by linarith)
    have hae : 0 ≤ᵐ[volume.restrict (Ioo s t)]
        fun u : ℝ ↦ u ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (Real.rpow_pos_of_pos (lt_trans hs0 hu.1) _).le
        (Real.rpow_pos_of_pos (sub_pos.mpr hu.1) _).le
    have hsupp : Function.support
        (fun u : ℝ ↦ u ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2)) ∩ Ioo s t = Ioo s t := by
      ext u
      simp only [mem_inter_iff, Function.mem_support, mem_Ioo, and_iff_right_iff_imp]
      intro hu
      exact (mul_pos (Real.rpow_pos_of_pos (lt_trans hs0 hu.1) _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hu.1) _)).ne'
    have hint_pos : 0 < ∫ u in Ioo s t, u ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae hae hint, hsupp, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)
    have hH_sub : 0 < H - 1 / 2 := by linarith
    positivity

/-- For `H ∈ (0, 1)`, `fbmWeightKernel H t` is integrable on `Set.Ioo 0 t`. -/
theorem integrableOn_fbmWeightKernel {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    IntegrableOn (fbmWeightKernel H t) (Ioo 0 t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioo_eq_empty (not_lt.mpr ht)]
    exact integrableOn_empty
  · have hβ : IntegrableOn
        (fun s : ℝ ↦ fbmConstC1 H * (s ^ ((3 / 2 - H) - 1) * (t - s) ^ ((3 / 2 - H) - 1)))
        (Ioo 0 t) :=
      (integrableOn_Ioo_rpow_mul_sub_rpow (by linarith) (by linarith) ht).const_mul _
    refine hβ.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [fbmWeightKernel_apply_of_mem_Ioo hs]
    have hexp : (3 / 2 - H) - 1 = 1 / 2 - H := by ring
    rw [hexp]
    ring

/-- Beta moment of `fbmWeightKernel`: for `H ∈ (0, 1)` and `t ≥ 0`,
`∫ s in Set.Ioo 0 t, fbmWeightKernel H t s = (fbmConstC2 H) ^ 2 * t ^ (2 - 2 * H)`. -/
theorem integral_fbmWeightKernel_Ioo {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t, fbmWeightKernel H t s) = (fbmConstC2 H) ^ 2 * t ^ (2 - 2 * H) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow (by linarith : (2 - 2 * H) ≠ 0)]
  · have hcongr : EqOn (fbmWeightKernel H t)
        (fun s : ℝ ↦ fbmConstC1 H * (s ^ ((3 / 2 - H) - 1) * (t - s) ^ ((3 / 2 - H) - 1)))
        (Ioo 0 t) := by
      intro s hs
      dsimp only
      rw [fbmWeightKernel_apply_of_mem_Ioo hs]
      have hexp : (3 / 2 - H) - 1 = 1 / 2 - H := by ring
      rw [hexp]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_Ioo_rpow_mul_sub_rpow (by linarith) (by linarith) ht_pos]
    have hexp : (3 / 2 - H) + (3 / 2 - H) - 1 = 2 - 2 * H := by ring
    rw [hexp, ← fbmConstC1_mul_beta_self hH0 hH1]
    ring

end Kernels

/-! ### Kellogg–Beta equilibrium identity for fractional Brownian covariance -/

section KelloggBetaIdentity

/-- Left partial derivative `∂_1 R_H(u, v)` of the fractional Brownian covariance kernel:
`H * (u ^ (2H - 1) + (v - u) ^ (2H - 1))` for `u < v` and
`H * (u ^ (2H - 1) - (u - v) ^ (2H - 1))` for `v ≤ u`. -/
noncomputable def fbmCovDerivLeft (H u v : ℝ) : ℝ :=
  H * (u ^ (2 * H - 1) + if u < v then (v - u) ^ (2 * H - 1) else -(u - v) ^ (2 * H - 1))

theorem fbmCovDerivLeft_def (H u v : ℝ) :
    fbmCovDerivLeft H u v =
      H * (u ^ (2 * H - 1) +
        if u < v then (v - u) ^ (2 * H - 1) else -(u - v) ^ (2 * H - 1)) := by
  rfl

theorem fbmCovDerivLeft_of_lt {H u v : ℝ} (huv : u < v) :
    fbmCovDerivLeft H u v = H * (u ^ (2 * H - 1) + (v - u) ^ (2 * H - 1)) := by
  rw [fbmCovDerivLeft_def, ite_eq_left_iff.mpr (fun h ↦ (h huv).elim)]

theorem fbmCovDerivLeft_of_le {H u v : ℝ} (hvu : v ≤ u) :
    fbmCovDerivLeft H u v = H * (u ^ (2 * H - 1) - (u - v) ^ (2 * H - 1)) := by
  rw [fbmCovDerivLeft_def, ite_eq_right_iff.mpr (fun h ↦ by linarith)]
  ring

theorem fbmCovDerivLeft_half_of_lt {u v : ℝ} (huv : u < v) :
    fbmCovDerivLeft (1 / 2) u v = 1 := by
  rw [fbmCovDerivLeft_of_lt huv]
  norm_num

theorem fbmCovDerivLeft_half_of_le {u v : ℝ} (hvu : v ≤ u) :
    fbmCovDerivLeft (1 / 2) u v = 0 := by
  rw [fbmCovDerivLeft_of_le hvu]
  norm_num

/-- For `0 < u < v`, `x ↦ fbmCov H x.toNNReal v.toNNReal` has derivative `fbmCovDerivLeft H u v`
at `u`. -/
theorem hasDerivAt_fbmCov_of_lt (H : ℝ) {u v : ℝ} (hu0 : 0 < u) (huv : u < v) :
    HasDerivAt (fun x : ℝ ↦ fbmCov H x.toNNReal v.toNNReal) (fbmCovDerivLeft H u v) u := by
  have hv0 : 0 ≤ v := (lt_trans hu0 huv).le
  have heq : (fun x : ℝ ↦ fbmCov H x.toNNReal v.toNNReal) =ᶠ[𝓝 u]
      fun x : ℝ ↦ (1 / 2 : ℝ) * (x ^ (2 * H) + v ^ (2 * H) - (v - x) ^ (2 * H)) := by
    filter_upwards [Ioo_mem_nhds hu0 huv] with x hx
    rw [fbmCov_apply, Real.coe_toNNReal x hx.1.le, Real.coe_toNNReal v hv0,
      abs_of_pos (sub_pos.mpr hx.2)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * H)) (2 * H * u ^ (2 * H - 1)) u := by
    simpa using (hasDerivAt_id u).rpow_const (Or.inl hu0.ne')
  have hd2 : HasDerivAt (fun _ : ℝ ↦ v ^ (2 * H)) 0 u := hasDerivAt_const u _
  have hd3 : HasDerivAt (fun x : ℝ ↦ (v - x) ^ (2 * H))
      (-(2 * H * (v - u) ^ (2 * H - 1))) u := by
    have hsub : HasDerivAt (fun x : ℝ ↦ v - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub v
    convert hsub.rpow_const (Or.inl (sub_pos.mpr huv).ne') using 1
    ring
  convert ((hd1.add hd2).sub hd3).const_mul (1 / 2 : ℝ) using 1
  rw [fbmCovDerivLeft_of_lt huv]
  ring

/-- For `0 ≤ v < u`, `x ↦ fbmCov H x.toNNReal v.toNNReal` has derivative `fbmCovDerivLeft H u v`
at `u`. -/
theorem hasDerivAt_fbmCov_of_gt (H : ℝ) {u v : ℝ} (hv0 : 0 ≤ v) (hvu : v < u) :
    HasDerivAt (fun x : ℝ ↦ fbmCov H x.toNNReal v.toNNReal) (fbmCovDerivLeft H u v) u := by
  have hu0 : 0 < u := lt_of_le_of_lt hv0 hvu
  have heq : (fun x : ℝ ↦ fbmCov H x.toNNReal v.toNNReal) =ᶠ[𝓝 u]
      fun x : ℝ ↦ (1 / 2 : ℝ) * (x ^ (2 * H) + v ^ (2 * H) - (x - v) ^ (2 * H)) := by
    filter_upwards [Ioi_mem_nhds hvu] with x hx
    have hx0 : 0 ≤ x := le_trans hv0 hx.le
    rw [fbmCov_apply, Real.coe_toNNReal x hx0, Real.coe_toNNReal v hv0,
      abs_sub_comm, abs_of_pos (sub_pos.mpr hx)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * H)) (2 * H * u ^ (2 * H - 1)) u := by
    simpa using (hasDerivAt_id u).rpow_const (Or.inl hu0.ne')
  have hd2 : HasDerivAt (fun _ : ℝ ↦ v ^ (2 * H)) 0 u := hasDerivAt_const u _
  have hd3 : HasDerivAt (fun x : ℝ ↦ (x - v) ^ (2 * H)) (2 * H * (u - v) ^ (2 * H - 1)) u := by
    simpa using ((hasDerivAt_id u).sub_const v).rpow_const (Or.inl (sub_pos.mpr hvu).ne')
  convert ((hd1.add hd2).sub hd3).const_mul (1 / 2 : ℝ) using 1
  rw [fbmCovDerivLeft_of_le hvu.le]
  ring

/-- For `H ∈ (0, 1)` and arbitrary `s, v : ℝ`, `u ↦ fbmWeightKernel H s u * fbmCovDerivLeft H u v`
is integrable on `Set.Ioo 0 s`. -/
theorem integrableOn_fbmWeightKernel_mul_fbmCovDerivLeft {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (s v : ℝ) :
    IntegrableOn (fun u : ℝ ↦ fbmWeightKernel H s u * fbmCovDerivLeft H u v) (Ioo 0 s) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [Ioo_eq_empty (not_lt.mpr hs)]
    exact integrableOn_empty
  have hmeas_w : Measurable (fbmWeightKernel H s) := by
    have hw_eq : fbmWeightKernel H s =
        fun u ↦ if 0 < u ∧ u < s then fbmConstC1 H * u ^ (1 / 2 - H) * (s - u) ^ (1 / 2 - H)
          else 0 := funext (fbmWeightKernel_def H s)
    rw [hw_eq]
    exact Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) (by fun_prop) measurable_const
  have hmeas_d : Measurable (fun u : ℝ ↦ fbmCovDerivLeft H u v) := by
    have hd_eq : (fun u : ℝ ↦ fbmCovDerivLeft H u v) =
        fun u ↦ H * (u ^ (2 * H - 1) +
          if u < v then (v - u) ^ (2 * H - 1) else -(u - v) ^ (2 * H - 1)) :=
      funext (fun u ↦ fbmCovDerivLeft_def H u v)
    rw [hd_eq]
    exact measurable_const.mul ((by fun_prop : Measurable fun u : ℝ ↦ u ^ (2 * H - 1)).add
      (Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)))
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ fbmWeightKernel H s u * fbmCovDerivLeft H u v)
      (volume.restrict (Ioo 0 s)) := (hmeas_w.mul hmeas_d).aestronglyMeasurable
  rcases le_or_gt (1 / 2 : ℝ) H with hH_ge | hH_lt
  · set M : ℝ := H * (s ^ (2 * H - 1) + (|v| + s) ^ (2 * H - 1))
    refine ((integrableOn_fbmWeightKernel hH0 hH1).mul_const M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fbmWeightKernel_nonneg hH0 hH1 s u)]
    refine mul_le_mul_of_nonneg_left ?_ (fbmWeightKernel_nonneg hH0 hH1 s u)
    have hexp : 0 ≤ 2 * H - 1 := by linarith
    have hu_le : u ^ (2 * H - 1) ≤ s ^ (2 * H - 1) :=
      Real.rpow_le_rpow hu.1.le hu.2.le hexp
    rw [fbmCovDerivLeft_def, abs_mul, abs_of_pos hH0]
    refine mul_le_mul_of_nonneg_left ?_ hH0.le
    rcases lt_or_ge u v with huv | hvu
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h huv).elim)]
      have hvu_le : (v - u) ^ (2 * H - 1) ≤ (|v| + s) ^ (2 * H - 1) :=
        Real.rpow_le_rpow (sub_pos.mpr huv).le (by linarith [le_abs_self v, hu.1]) hexp
      exact (abs_add_le _ _).trans (by
        rw [abs_of_nonneg (Real.rpow_nonneg hu.1.le _),
          abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr huv).le _)]
        linarith)
    · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      have huv_le : (u - v) ^ (2 * H - 1) ≤ (|v| + s) ^ (2 * H - 1) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hvu) (by linarith [neg_le_abs v, hu.2]) hexp
      exact (abs_add_le _ _).trans (by
        rw [abs_of_nonneg (Real.rpow_nonneg hu.1.le _), abs_neg,
          abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hvu) _)]
        linarith)
  · have hexp_pos : 0 ≤ 1 / 2 - H := by linarith
    set W : ℝ := fbmConstC1 H * s ^ (1 / 2 - H) * s ^ (1 / 2 - H)
    have hint1 : IntegrableOn (fun u : ℝ ↦ |u - 0| ^ (2 * H - 1) * |u - s| ^ (0 : ℝ))
        (Ioo 0 s) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mp
        (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
          (α := 2 * H - 1) (β := 0) (by linarith) (by norm_num))
    have hint2 : IntegrableOn (fun u : ℝ ↦ |u - v| ^ (2 * H - 1) * |u - s| ^ (0 : ℝ))
        (Ioo 0 s) := by
      have hv_int : IntervalIntegrable
          (fun u : ℝ ↦ |u - v| ^ (2 * H - 1) * |u - 0| ^ (0 : ℝ)) volume v 0 :=
        TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
          (α := 2 * H - 1) (β := 0) (by linarith) (by norm_num)
      have hs_int : IntervalIntegrable
          (fun u : ℝ ↦ |u - v| ^ (2 * H - 1) * |u - s| ^ (0 : ℝ)) volume v s :=
        TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
          (α := 2 * H - 1) (β := 0) (by linarith) (by norm_num)
      have h0s : IntervalIntegrable
          (fun u : ℝ ↦ |u - v| ^ (2 * H - 1) * |u - s| ^ (0 : ℝ)) volume 0 s := by
        have hv_int' : IntervalIntegrable
            (fun u : ℝ ↦ |u - v| ^ (2 * H - 1) * |u - s| ^ (0 : ℝ)) volume 0 v := by
          refine hv_int.symm.congr (fun u _ ↦ ?_)
          simp
        exact hv_int'.trans hs_int
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mp h0s
    have hdom : IntegrableOn
        (fun u : ℝ ↦ W * H * (|u - 0| ^ (2 * H - 1) * |u - s| ^ (0 : ℝ) +
          |u - v| ^ (2 * H - 1) * |u - s| ^ (0 : ℝ))) (Ioo 0 s) :=
      (hint1.add hint2).const_mul (W * H)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hw_le : fbmWeightKernel H s u ≤ W := by
      rw [fbmWeightKernel_apply_of_mem_Ioo hu]
      have hc1 : 0 ≤ fbmConstC1 H := (fbmConstC1_pos hH0 hH1).le
      have h1 : u ^ (1 / 2 - H) ≤ s ^ (1 / 2 - H) := Real.rpow_le_rpow hu.1.le hu.2.le hexp_pos
      have h2 : (s - u) ^ (1 / 2 - H) ≤ s ^ (1 / 2 - H) :=
        Real.rpow_le_rpow (sub_pos.mpr hu.2).le (by linarith [hu.1]) hexp_pos
      have h3 : 0 ≤ (s - u) ^ (1 / 2 - H) := Real.rpow_nonneg (sub_pos.mpr hu.2).le _
      have h4 : 0 ≤ s ^ (1 / 2 - H) := Real.rpow_nonneg hs.le _
      dsimp [W]
      nlinarith [mul_le_mul h1 h2 h3 h4]
    have hd_le : |fbmCovDerivLeft H u v| ≤
        H * (|u - 0| ^ (2 * H - 1) * |u - s| ^ (0 : ℝ) +
          |u - v| ^ (2 * H - 1) * |u - s| ^ (0 : ℝ)) := by
      rw [Real.rpow_zero, mul_one, mul_one, sub_zero, abs_of_pos hu.1,
        fbmCovDerivLeft_def, abs_mul, abs_of_pos hH0]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hH0.le
      rw [abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
      refine add_le_add le_rfl ?_
      rcases lt_trichotomy u v with huv | huv_eq | hvu
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h huv).elim), abs_sub_comm,
          abs_of_pos (sub_pos.mpr huv), abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr huv) _)]
      · subst huv_eq
        rw [ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl u h).elim), sub_self, abs_zero, abs_neg,
          Real.zero_rpow (by linarith), abs_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), abs_neg,
          abs_of_pos (sub_pos.mpr hvu), abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hvu) _)]
    have hW_nonneg : 0 ≤ W := by
      dsimp [W]
      have hc1 : 0 < fbmConstC1 H := fbmConstC1_pos hH0 hH1
      positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fbmWeightKernel_nonneg hH0 hH1 s u), mul_assoc]
    exact mul_le_mul hw_le hd_le (abs_nonneg _) hW_nonneg

private lemma kelloggAux_eq_half_line {a r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∫ x in Ioo 0 r, x ^ (-a) * (1 - x) ^ (-a) * (r - x) ^ (2 * a)) =
      r ^ (1 + a) * (1 - r) ^ (1 + a) *
        ∫ w in Ioi (0 : ℝ), w ^ (-a) * (1 + w) ^ (-a) / (1 - r + w) ^ 2 := by
  let φ : ℝ → ℝ := fun w ↦ r * w / (1 - r + w)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have himg : φ '' Ioi 0 = Ioo 0 r := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hden : 0 < 1 - r + w := by linarith
      exact ⟨div_pos (mul_pos hr0 hw) hden, (div_lt_iff₀ hden).mpr (by nlinarith)⟩
    · intro ⟨hx0, hxr⟩
      refine ⟨(1 - r) * x / (r - x), div_pos (mul_pos h1r hx0) (sub_pos.mpr hxr), ?_⟩
      have hrx : r - x ≠ 0 := (sub_pos.mpr hxr).ne'
      have hr_ne : r ≠ 0 := hr0.ne'
      have h1r_ne : 1 - r ≠ 0 := h1r.ne'
      field_simp
      ring
  have hinj : InjOn φ (Ioi 0) := by
    intro w₁ hw₁ w₂ hw₂ h
    dsimp [φ] at h
    have hd1 : (1 - r + w₁) ≠ 0 := by linarith [mem_Ioi.mp hw₁]
    have hd2 : (1 - r + w₂) ≠ 0 := by linarith [mem_Ioi.mp hw₂]
    rw [div_eq_div_iff hd1 hd2] at h
    have hmul : r * (1 - r) * (w₁ - w₂) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hmul with h0 | hw_eq
    · exfalso; exact (mul_pos hr0 h1r).ne' h0
    · linarith
  have hderiv : ∀ w ∈ Ioi (0 : ℝ),
      HasDerivWithinAt φ (r * (1 - r) / (1 - r + w) ^ 2) (Ioi 0) w := by
    intro w hw
    have hd : 1 - r + w ≠ 0 := by linarith [mem_Ioi.mp hw]
    have hnum : HasDerivAt (fun y : ℝ ↦ r * y) r w := by
      simpa using (hasDerivAt_id w).const_mul r
    have hden : HasDerivAt (fun y : ℝ ↦ 1 - r + y) 1 w := by
      simpa using (hasDerivAt_id w).const_add (1 - r)
    convert (hnum.div hden hd).hasDerivWithinAt using 1
    ring
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hcongr : EqOn
      (fun w : ℝ ↦ |r * (1 - r) / (1 - r + w) ^ 2| •
        (φ w ^ (-a) * (1 - φ w) ^ (-a) * (r - φ w) ^ (2 * a)))
      (fun w : ℝ ↦ r ^ (1 + a) * (1 - r) ^ (1 + a) *
        (w ^ (-a) * (1 + w) ^ (-a) / (1 - r + w) ^ 2)) (Ioi 0) := by
    intro w hw
    dsimp only
    have hw0 : 0 < w := mem_Ioi.mp hw
    have hden : 0 < 1 - r + w := by linarith
    have h1w : 0 < 1 + w := by linarith
    have hφ1 : 1 - φ w = (1 - r) * (1 + w) / (1 - r + w) := by dsimp [φ]; field_simp; ring
    have hφr : r - φ w = r * (1 - r) / (1 - r + w) := by dsimp [φ]; field_simp; ring
    have hd_pos : 0 < r * (1 - r) / (1 - r + w) ^ 2 := by positivity
    simp only [smul_eq_mul, abs_of_pos hd_pos, hφ1, hφr]
    dsimp [φ]
    rw [Real.div_rpow (mul_pos hr0 hw0).le hden.le, Real.mul_rpow hr0.le hw0.le,
      Real.div_rpow (mul_pos h1r h1w).le hden.le, Real.mul_rpow h1r.le h1w.le,
      Real.div_rpow (mul_pos hr0 h1r).le hden.le, Real.mul_rpow hr0.le h1r.le]
    have hr_pow : r * (r ^ (-a) * r ^ (2 * a)) = r ^ (1 + a) := by
      rw [← Real.rpow_add hr0]
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr0]
      congr 1; ring
    have h1r_pow : (1 - r) * ((1 - r) ^ (-a) * (1 - r) ^ (2 * a)) = (1 - r) ^ (1 + a) := by
      rw [← Real.rpow_add h1r]
      nth_rw 1 [← Real.rpow_one (1 - r)]
      rw [← Real.rpow_add h1r]
      congr 1; ring
    have hden_pow : (1 - r + w) ^ (-a) * (1 - r + w) ^ (-a) * (1 - r + w) ^ (2 * a) = 1 := by
      have hadd : -a + -a + 2 * a = 0 := by ring
      rw [← Real.rpow_add hden, ← Real.rpow_add hden, hadd, Real.rpow_zero]
    have hd_ne : (1 - r + w) ^ (-a) ≠ 0 := (Real.rpow_pos_of_pos hden _).ne'
    have hd2_ne : (1 - r + w) ^ (2 * a) ≠ 0 := (Real.rpow_pos_of_pos hden _).ne'
    have hsq_ne : (1 - r + w) ^ 2 ≠ 0 := pow_ne_zero 2 hden.ne'
    calc
      r * (1 - r) / (1 - r + w) ^ 2 *
          (r ^ (-a) * w ^ (-a) / (1 - r + w) ^ (-a) *
            ((1 - r) ^ (-a) * (1 + w) ^ (-a) / (1 - r + w) ^ (-a)) *
            (r ^ (2 * a) * (1 - r) ^ (2 * a) / (1 - r + w) ^ (2 * a)))
          = (r * (r ^ (-a) * r ^ (2 * a))) *
            ((1 - r) * ((1 - r) ^ (-a) * (1 - r) ^ (2 * a))) *
            (w ^ (-a) * (1 + w) ^ (-a) / (1 - r + w) ^ 2) /
            ((1 - r + w) ^ (-a) * (1 - r + w) ^ (-a) * (1 - r + w) ^ (2 * a)) := by
        field_simp
      _ = r ^ (1 + a) * (1 - r) ^ (1 + a) *
            (w ^ (-a) * (1 + w) ^ (-a) / (1 - r + w) ^ 2) := by
        rw [hr_pow, h1r_pow, hden_pow, div_one]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]

private lemma integrableOn_kelloggHalfLine {a b : ℝ} (ha1 : -1 / 2 < a) (ha2 : a < 1 / 2)
    (hb0 : 0 < b) (hb1 : b < 1) :
    IntegrableOn (fun w : ℝ ↦ w ^ (-a) * (1 + w) ^ (-a) / (b + w) ^ 2) (Ioi 0) := by
  have hdom : IntegrableOn
      (fun w : ℝ ↦ b⁻¹ ^ 2 *
        (w ^ ((1 - a) - 1) * (1 + w) ^ (-((1 - a) + (2 * a + 1))))) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_one_add_rpow (by linarith) (by linarith)).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun w : ℝ ↦ w ^ (-a) * (1 + w) ^ (-a) / (b + w) ^ 2) (volume.restrict (Ioi 0)) :=
    (Measurable.div (by fun_prop) (by fun_prop)).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  have hw0 : 0 < w := mem_Ioi.mp hw
  have h1w : 0 < 1 + w := by linarith
  have hsq : (b * (1 + w)) ^ 2 ≤ (b + w) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hpos : 0 ≤ w ^ (-a) * (1 + w) ^ (-a) / (b + w) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq).trans_eq ?_
  have hexp1 : (1 - a) - 1 = -a := by ring
  have hexp2 : -((1 - a) + (2 * a + 1)) = -a - 2 := by ring
  rw [hexp1, hexp2, Real.rpow_sub h1w, Real.rpow_two, mul_pow]
  field_simp

private lemma kelloggAux_sub {a r : ℝ} (ha1 : -1 / 2 < a) (ha2 : a < 1 / 2)
    (hr0 : 0 < r) (hr1 : r < 1) :
    (∫ x in Ioo 0 r, x ^ (-a) * (1 - x) ^ (-a) * (r - x) ^ (2 * a)) -
      (∫ x in Ioo 0 (1 - r), x ^ (-a) * (1 - x) ^ (-a) * ((1 - r) - x) ^ (2 * a)) =
      (2 * r - 1) * beta (1 + a) (1 - a) := by
  have h1r0 : 0 < 1 - r := sub_pos.mpr hr1
  have h1r1 : 1 - r < 1 := by linarith
  rw [kelloggAux_eq_half_line hr0 hr1, kelloggAux_eq_half_line h1r0 h1r1]
  have hsymm : 1 - (1 - r) = r := by ring
  rw [hsymm, mul_comm ((1 - r) ^ (1 + a)) (r ^ (1 + a)), ← mul_sub]
  have hint1 := integrableOn_kelloggHalfLine ha1 ha2 h1r0 h1r1
  have hint2 := integrableOn_kelloggHalfLine ha1 ha2 hr0 hr1
  rw [← integral_sub hint1 hint2]
  set c : ℝ := r * (1 - r)
  have hc0 : 0 < c := mul_pos hr0 h1r0
  have hdiff : EqOn
      (fun w : ℝ ↦ w ^ (-a) * (1 + w) ^ (-a) / (1 - r + w) ^ 2 -
        w ^ (-a) * (1 + w) ^ (-a) / (r + w) ^ 2)
      (fun w : ℝ ↦ (2 * r - 1) *
        (w ^ (-a) * (1 + w) ^ (-a) * (2 * w + 1) / (c + w * (1 + w)) ^ 2)) (Ioi 0) := by
    intro w hw
    dsimp only
    have hw0 : 0 < w := mem_Ioi.mp hw
    have hd1 : (1 - r + w) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    have hd2 : (r + w) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    have hdc : c + w * (1 + w) = (1 - r + w) * (r + w) := by dsimp [c]; ring
    rw [hdc, mul_pow]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hdiff, integral_const_mul]
  let ψ : ℝ → ℝ := fun w ↦ c / (c + w * (1 + w))
  have himg : ψ '' Ioi 0 = Ioo 0 1 := by
    ext z
    simp only [mem_image, mem_Ioi, mem_Ioo, ψ]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hden : 0 < c + w * (1 + w) := by positivity
      exact ⟨div_pos hc0 hden, (div_lt_one hden).mpr (by nlinarith)⟩
    · intro ⟨hz0, hz1⟩
      set q : ℝ := c * (1 - z) / z
      have hq : 0 < q := div_pos (mul_pos hc0 (sub_pos.mpr hz1)) hz0
      refine ⟨Real.sqrt (1 / 4 + q) - 1 / 2, ?_, ?_⟩
      · have hgt : (1 / 2 : ℝ) < Real.sqrt (1 / 4 + q) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
        linarith
      · set w₀ : ℝ := Real.sqrt (1 / 4 + q) - 1 / 2
        have hw_quad : w₀ * (1 + w₀) = q := by
          have hsq : (w₀ + 1 / 2) ^ 2 = 1 / 4 + q := by
            dsimp [w₀]
            rw [sub_add_cancel]
            exact Real.sq_sqrt (by positivity)
          linarith
        rw [hw_quad]
        dsimp [q]
        have hz_ne : z ≠ 0 := hz0.ne'
        have hc_ne : c ≠ 0 := hc0.ne'
        field_simp
        ring
  have hinj : InjOn ψ (Ioi 0) := by
    intro w₁ hw₁ w₂ hw₂ h
    dsimp [ψ] at h
    have hw1 : 0 < w₁ := mem_Ioi.mp hw₁
    have hw2 : 0 < w₂ := mem_Ioi.mp hw₂
    have hd1 : c + w₁ * (1 + w₁) ≠ 0 := (by positivity : 0 < c + w₁ * (1 + w₁)).ne'
    have hd2 : c + w₂ * (1 + w₂) ≠ 0 := (by positivity : 0 < c + w₂ * (1 + w₂)).ne'
    rw [div_eq_div_iff hd1 hd2] at h
    have hmul : c * (w₁ - w₂) * (w₁ + w₂ + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hmul with hcw | hsum
    · rcases mul_eq_zero.mp hcw with hc_zero | hsub
      · exfalso; exact hc0.ne' hc_zero
      · linarith
    · linarith
  have hderiv : ∀ w ∈ Ioi (0 : ℝ),
      HasDerivWithinAt ψ (-(c * (2 * w + 1) / (c + w * (1 + w)) ^ 2)) (Ioi 0) w := by
    intro w hw
    have hw0 : 0 < w := mem_Ioi.mp hw
    have hd : c + w * (1 + w) ≠ 0 := (by positivity : 0 < c + w * (1 + w)).ne'
    have hden : HasDerivAt (fun y : ℝ ↦ c + y * (1 + y)) (2 * w + 1) w := by
      have hid := hasDerivAt_id w
      convert (hid.mul (hid.const_add 1)).const_add c using 1
      · ext y; simp
      · simp; ring
    convert ((hasDerivAt_const w c).div hden hd).hasDerivWithinAt using 1
    ring
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun z : ℝ ↦ z ^ a * (1 - z) ^ (-a))
  rw [himg, integral_Ioo_zero_one_rpow_neg (by linarith) (by linarith)] at hjac
  have hjac_congr : EqOn
      (fun w : ℝ ↦ |-(c * (2 * w + 1) / (c + w * (1 + w)) ^ 2)| •
        (ψ w ^ a * (1 - ψ w) ^ (-a)))
      (fun w : ℝ ↦ r ^ (1 + a) * (1 - r) ^ (1 + a) *
        (w ^ (-a) * (1 + w) ^ (-a) * (2 * w + 1) / (c + w * (1 + w)) ^ 2)) (Ioi 0) := by
    intro w hw
    dsimp only
    have hw0 : 0 < w := mem_Ioi.mp hw
    have h1w : 0 < 1 + w := by linarith
    have hden : 0 < c + w * (1 + w) := by positivity
    have hd_pos : 0 < c * (2 * w + 1) / (c + w * (1 + w)) ^ 2 := by positivity
    have h1ψ : 1 - ψ w = w * (1 + w) / (c + w * (1 + w)) := by dsimp [ψ]; field_simp; ring
    simp only [smul_eq_mul, abs_neg, abs_of_pos hd_pos, h1ψ]
    dsimp [ψ]
    rw [Real.div_rpow hc0.le hden.le, Real.div_rpow (mul_pos hw0 h1w).le hden.le,
      Real.mul_rpow hw0.le h1w.le]
    have hc_pow : c * c ^ a = r ^ (1 + a) * (1 - r) ^ (1 + a) := by
      nth_rw 1 [← Real.rpow_one c]
      rw [← Real.rpow_add hc0]
      dsimp [c]
      exact Real.mul_rpow hr0.le h1r0.le
    have hden_cancel : (c + w * (1 + w)) ^ a * (c + w * (1 + w)) ^ (-a) = 1 := by
      have hadd : a + -a = 0 := by ring
      rw [← Real.rpow_add hden, hadd, Real.rpow_zero]
    have hda_ne : (c + w * (1 + w)) ^ a ≠ 0 := (Real.rpow_pos_of_pos hden _).ne'
    have hdna_ne : (c + w * (1 + w)) ^ (-a) ≠ 0 := (Real.rpow_pos_of_pos hden _).ne'
    have hdsq_ne : (c + w * (1 + w)) ^ 2 ≠ 0 := pow_ne_zero 2 hden.ne'
    calc
      c * (2 * w + 1) / (c + w * (1 + w)) ^ 2 *
          (c ^ a / (c + w * (1 + w)) ^ a * (w ^ (-a) * (1 + w) ^ (-a) / (c + w * (1 + w)) ^ (-a)))
          = (c * c ^ a) * (w ^ (-a) * (1 + w) ^ (-a) * (2 * w + 1) / (c + w * (1 + w)) ^ 2) /
            ((c + w * (1 + w)) ^ a * (c + w * (1 + w)) ^ (-a)) := by
        field_simp
      _ = r ^ (1 + a) * (1 - r) ^ (1 + a) *
            (w ^ (-a) * (1 + w) ^ (-a) * (2 * w + 1) / (c + w * (1 + w)) ^ 2) := by
        rw [hc_pow, hden_cancel, div_one]
  rw [setIntegral_congr_fun measurableSet_Ioi hjac_congr, integral_const_mul] at hjac
  linear_combination -(2 * r - 1) * hjac

/-- **Kellogg–NVV Equilibrium Beta Identity**: for `H ∈ (0, 1)` and `0 ≤ v ≤ s`,
`∫ u in Set.Ioo 0 s, fbmWeightKernel H s u * fbmCovDerivLeft H u v = v`. -/
theorem integral_fbmWeightKernel_mul_fbmCovDerivLeft {H s v : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hv0 : 0 ≤ v) (hvs : v ≤ s) :
    (∫ u in Ioo 0 s, fbmWeightKernel H s u * fbmCovDerivLeft H u v) = v := by
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · have hzero : EqOn (fun u : ℝ ↦ fbmWeightKernel H s u * fbmCovDerivLeft H u 0)
        (fun _ ↦ 0) (Ioo 0 s) := by
      intro u hu
      dsimp only
      rw [fbmCovDerivLeft_of_le hu.1.le, sub_zero, sub_self, mul_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero]
  have hs_pos : 0 < s := lt_of_lt_of_le hv_pos hvs
  rcases eq_or_lt_of_le hvs with rfl | hvs_lt
  · have hcongr : EqOn (fun u : ℝ ↦ fbmWeightKernel H v u * fbmCovDerivLeft H u v)
        (fun u : ℝ ↦ fbmConstC1 H * H *
          (u ^ ((H + 1 / 2) - 1) * (v - u) ^ ((3 / 2 - H) - 1) +
            u ^ ((3 / 2 - H) - 1) * (v - u) ^ ((H + 1 / 2) - 1))) (Ioo 0 v) := by
      intro u hu
      dsimp only
      rw [fbmWeightKernel_apply_of_mem_Ioo hu, fbmCovDerivLeft_of_lt hu.2]
      have h1 : u ^ (1 / 2 - H) * u ^ (2 * H - 1) = u ^ ((H + 1 / 2) - 1) := by
        rw [← Real.rpow_add hu.1]; congr 1; ring
      have h2 : (v - u) ^ (1 / 2 - H) * (v - u) ^ (2 * H - 1) =
          (v - u) ^ ((H + 1 / 2) - 1) := by
        rw [← Real.rpow_add (sub_pos.mpr hu.2)]; congr 1; ring
      have h3 : (3 / 2 - H) - 1 = 1 / 2 - H := by ring
      rw [h3]
      linear_combination fbmConstC1 H * H * (v - u) ^ (1 / 2 - H) * h1 +
        fbmConstC1 H * H * u ^ (1 / 2 - H) * h2
    have hint1 := integrableOn_Ioo_rpow_mul_sub_rpow
      (a := H + 1 / 2) (b := 3 / 2 - H) (by linarith) (by linarith) hv_pos
    have hint2 := integrableOn_Ioo_rpow_mul_sub_rpow
      (a := 3 / 2 - H) (b := H + 1 / 2) (by linarith) (by linarith) hv_pos
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_add hint1 hint2,
      integral_Ioo_rpow_mul_sub_rpow (by linarith) (by linarith) hv_pos,
      integral_Ioo_rpow_mul_sub_rpow (by linarith) (by linarith) hv_pos]
    have hexp1 : (H + 1 / 2) + (3 / 2 - H) - 1 = 1 := by ring
    have hexp2 : (3 / 2 - H) + (H + 1 / 2) - 1 = 1 := by ring
    rw [hexp1, hexp2, Real.rpow_one, beta_comm (3 / 2 - H) (H + 1 / 2)]
    linear_combination v * two_mul_fbmConstC1_mul_beta hH0 hH1
  · set a : ℝ := H - 1 / 2
    have ha1 : -1 / 2 < a := by dsimp [a]; linarith
    have ha2 : a < 1 / 2 := by dsimp [a]; linarith
    set r : ℝ := v / s
    have hr0 : 0 < r := div_pos hv_pos hs_pos
    have hr1 : r < 1 := (div_lt_one hs_pos).mpr hvs_lt
    have hinj : InjOn (fun x : ℝ ↦ s * x) (Ioo 0 1) :=
      fun _ _ _ _ h ↦ mul_left_cancel₀ hs_pos.ne' h
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun y : ℝ ↦ s * y) s (Ioo 0 1) x :=
      fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul s).hasDerivWithinAt
    rw [← mul_pos_image_Ioo_zero_one hs_pos,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    let g : ℝ → ℝ := fun x ↦
      if x < r then x ^ (-a) * (1 - x) ^ (-a) * (r - x) ^ (2 * a)
      else -(x ^ (-a) * (1 - x) ^ (-a) * (x - r) ^ (2 * a))
    have hscale : EqOn
        (fun x : ℝ ↦ |s| • (fbmWeightKernel H s (s * x) * fbmCovDerivLeft H (s * x) v))
        (fun x : ℝ ↦ fbmConstC1 H * H * s * (x ^ a * (1 - x) ^ (-a) + g x)) (Ioo 0 1) := by
      intro x hx
      dsimp only
      have hsx : s * x ∈ Ioo 0 s := by
        rw [← mul_pos_image_Ioo_zero_one hs_pos]; exact mem_image_of_mem _ hx
      have hv_eq : v = s * r := by dsimp [r]; rw [mul_div_cancel₀ v hs_pos.ne']
      have hsub_s : s - s * x = s * (1 - x) := by ring
      have hexp_neg : 1 / 2 - H = -a := by dsimp [a]; ring
      have hexp_two : 2 * H - 1 = 2 * a := by dsimp [a]; ring
      simp only [smul_eq_mul, abs_of_pos hs_pos]
      rw [fbmWeightKernel_apply_of_mem_Ioo hsx, fbmCovDerivLeft_def, hexp_neg, hexp_two, hsub_s,
        Real.mul_rpow hs_pos.le hx.1.le, Real.mul_rpow hs_pos.le (sub_pos.mpr hx.2).le,
        Real.mul_rpow hs_pos.le hx.1.le]
      have hs_cancel : s ^ (-a) * s ^ (-a) * s ^ (2 * a) = 1 := by
        have hadd : -a + -a + 2 * a = 0 := by ring
        rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos, hadd, Real.rpow_zero]
      have hx_add : x ^ (-a) * x ^ (2 * a) = x ^ a := by
        rw [← Real.rpow_add hx.1]; congr 1; ring
      rcases lt_or_ge x r with hxr | hrx
      · have hsxr : s * x < v := by rw [hv_eq]; exact mul_lt_mul_of_pos_left hxr hs_pos
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hsxr).elim)]
        have hg_lt : g x = x ^ (-a) * (1 - x) ^ (-a) * (r - x) ^ (2 * a) := by
          dsimp [g]; exact ite_eq_left_iff.mpr (fun h ↦ (h hxr).elim)
        have hvr : (v - s * x) ^ (2 * a) = s ^ (2 * a) * (r - x) ^ (2 * a) := by
          rw [hv_eq, ← mul_sub, Real.mul_rpow hs_pos.le (sub_pos.mpr hxr).le]
        rw [hg_lt, hvr]
        calc
          s * (fbmConstC1 H * (s ^ (-a) * x ^ (-a)) * (s ^ (-a) * (1 - x) ^ (-a)) *
              (H * (s ^ (2 * a) * x ^ (2 * a) + s ^ (2 * a) * (r - x) ^ (2 * a))))
              = fbmConstC1 H * H * s * (s ^ (-a) * s ^ (-a) * s ^ (2 * a)) *
                ((x ^ (-a) * x ^ (2 * a)) * (1 - x) ^ (-a) +
                  x ^ (-a) * (1 - x) ^ (-a) * (r - x) ^ (2 * a)) := by ring
          _ = fbmConstC1 H * H * s * (x ^ a * (1 - x) ^ (-a) +
                x ^ (-a) * (1 - x) ^ (-a) * (r - x) ^ (2 * a)) := by
            rw [hs_cancel, mul_one, hx_add]
      · have hvsx : ¬ (s * x < v) := by
          rw [hv_eq]; exact not_lt.mpr (mul_le_mul_of_nonneg_left hrx hs_pos.le)
        rw [ite_eq_right_iff.mpr (fun h ↦ (hvsx h).elim)]
        have hg_ge : g x = -(x ^ (-a) * (1 - x) ^ (-a) * (x - r) ^ (2 * a)) := by
          dsimp [g]; exact ite_eq_right_iff.mpr (fun h ↦ by linarith)
        have hvr : (s * x - v) ^ (2 * a) = s ^ (2 * a) * (x - r) ^ (2 * a) := by
          rw [hv_eq, ← mul_sub, Real.mul_rpow hs_pos.le (sub_nonneg.mpr hrx)]
        rw [hg_ge, hvr]
        calc
          s * (fbmConstC1 H * (s ^ (-a) * x ^ (-a)) * (s ^ (-a) * (1 - x) ^ (-a)) *
              (H * (s ^ (2 * a) * x ^ (2 * a) + -(s ^ (2 * a) * (x - r) ^ (2 * a)))))
              = fbmConstC1 H * H * s * (s ^ (-a) * s ^ (-a) * s ^ (2 * a)) *
                ((x ^ (-a) * x ^ (2 * a)) * (1 - x) ^ (-a) -
                  x ^ (-a) * (1 - x) ^ (-a) * (x - r) ^ (2 * a)) := by ring
          _ = fbmConstC1 H * H * s * (x ^ a * (1 - x) ^ (-a) +
                -(x ^ (-a) * (1 - x) ^ (-a) * (x - r) ^ (2 * a))) := by
            rw [hs_cancel, mul_one, hx_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hscale, integral_const_mul]
    have hint_beta : IntegrableOn (fun x : ℝ ↦ x ^ a * (1 - x) ^ (-a)) (Ioo 0 1) :=
      integrableOn_Ioo_zero_one_rpow_neg (by linarith) (by linarith)
    have hint_total : IntegrableOn
        (fun x : ℝ ↦ fbmConstC1 H * H * s * (x ^ a * (1 - x) ^ (-a) + g x)) (Ioo 0 1) := by
      have hp := integrableOn_fbmWeightKernel_mul_fbmCovDerivLeft hH0 hH1 s v
      rw [← mul_pos_image_Ioo_zero_one hs_pos,
        integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj] at hp
      exact hp.congr_fun hscale measurableSet_Ioo
    have hc1Hs_ne : fbmConstC1 H * H * s ≠ 0 := by
      have hc1 : 0 < fbmConstC1 H := fbmConstC1_pos hH0 hH1
      positivity
    have hint_sum : IntegrableOn (fun x : ℝ ↦ x ^ a * (1 - x) ^ (-a) + g x) (Ioo 0 1) :=
      IntegrableOn.congr_fun (hint_total.const_mul (fbmConstC1 H * H * s)⁻¹)
        (fun _ _ ↦ inv_mul_cancel_left₀ hc1Hs_ne _) measurableSet_Ioo
    have hint_g : IntegrableOn g (Ioo 0 1) := by
      refine IntegrableOn.congr_fun (hint_sum.sub hint_beta) (fun x _ ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.sub_apply]
      ring
    rw [integral_add hint_beta hint_g, integral_Ioo_zero_one_rpow_neg (by linarith) (by linarith)]
    have hsplit_set : Ioo (0 : ℝ) 1 = Ioo 0 r ∪ Ico r 1 :=
      (Ioo_union_Ico_eq_Ioo hr0 hr1.le).symm
    have hdisj : Disjoint (Ioo (0 : ℝ) r) (Ico r 1) :=
      disjoint_left.mpr (fun x hx1 hx2 ↦ not_le.mpr hx1.2 hx2.1)
    have hg_split : (∫ x in Ioo 0 1, g x) =
        (∫ x in Ioo 0 r, x ^ (-a) * (1 - x) ^ (-a) * (r - x) ^ (2 * a)) -
          ∫ y in Ioo 0 (1 - r), y ^ (-a) * (1 - y) ^ (-a) * ((1 - r) - y) ^ (2 * a) := by
      rw [hsplit_set, setIntegral_union hdisj measurableSet_Ico
        (hint_g.mono_set (Ioo_subset_Ioo_right hr1.le))
        (hint_g.mono_set (Ico_subset_Ioo_left hr0)),
        integral_Ico_eq_integral_Ioo]
      have hg1 : EqOn g (fun x : ℝ ↦ x ^ (-a) * (1 - x) ^ (-a) * (r - x) ^ (2 * a))
          (Ioo 0 r) :=
        fun x hx ↦ ite_eq_left_iff.mpr (fun h ↦ (h hx.2).elim)
      have hg2 : EqOn g (fun x : ℝ ↦ -(x ^ (-a) * (1 - x) ^ (-a) * (x - r) ^ (2 * a)))
          (Ioo r 1) :=
        fun x hx ↦ ite_eq_right_iff.mpr (fun h ↦ by linarith [hx.1])
      rw [setIntegral_congr_fun measurableSet_Ioo hg1,
        setIntegral_congr_fun measurableSet_Ioo hg2, integral_neg]
      have hflip_img : (fun y : ℝ ↦ 1 - y) '' Ioo 0 (1 - r) = Ioo r 1 := by
        ext x
        simp only [mem_image, mem_Ioo]
        exact ⟨fun ⟨y, ⟨_, _⟩, h⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨_, _⟩ ↦ ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩⟩
      have hflip_inj : InjOn (fun y : ℝ ↦ 1 - y) (Ioo 0 (1 - r)) :=
        fun _ _ _ _ h ↦ by linarith
      have hflip_deriv : ∀ y ∈ Ioo (0 : ℝ) (1 - r),
          HasDerivWithinAt (fun z : ℝ ↦ 1 - z) (-1) (Ioo 0 (1 - r)) y :=
        fun y _ ↦ by simpa using ((hasDerivAt_id y).const_sub (1 : ℝ)).hasDerivWithinAt
      rw [← hflip_img,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hflip_deriv hflip_inj]
      have hflip_congr : EqOn
          (fun y : ℝ ↦ |(-1 : ℝ)| •
            ((1 - y) ^ (-a) * (1 - (1 - y)) ^ (-a) * ((1 - y) - r) ^ (2 * a)))
          (fun y : ℝ ↦ y ^ (-a) * (1 - y) ^ (-a) * ((1 - r) - y) ^ (2 * a))
          (Ioo 0 (1 - r)) := by
        intro y _
        dsimp only
        simp only [abs_neg, abs_one, one_smul]
        have h1 : 1 - (1 - y) = y := by ring
        have h2 : (1 - y) - r = (1 - r) - y := by ring
        rw [h1, h2]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioo hflip_congr]
      ring
    rw [hg_split, kelloggAux_sub ha1 ha2 hr0 hr1]
    have ha_one : 1 + a = H + 1 / 2 := by dsimp [a]; ring
    have ha_sub : 1 - a = 3 / 2 - H := by dsimp [a]; ring
    rw [ha_one, ha_sub]
    have hrs : r * s = v := div_mul_cancel₀ v hs_pos.ne'
    linear_combination r * s * two_mul_fbmConstC1_mul_beta hH0 hH1 + hrs

/-- At `H = 1 / 2`, for all `s, v ≥ 0`,
`∫ u in Set.Ioo 0 s, fbmWeightKernel (1 / 2) s u * fbmCovDerivLeft (1 / 2) u v = min s v`. -/
theorem integral_fbmWeightKernel_mul_fbmCovDerivLeft_half {s v : ℝ} (hs0 : 0 ≤ s) (hv0 : 0 ≤ v) :
    (∫ u in Ioo 0 s, fbmWeightKernel (1 / 2) s u * fbmCovDerivLeft (1 / 2) u v) = min s v := by
  rcases le_or_gt v s with hvs | hsv
  · rw [min_eq_right hvs]
    exact integral_fbmWeightKernel_mul_fbmCovDerivLeft (by norm_num) (by norm_num) hv0 hvs
  · rw [min_eq_left hsv.le]
    have hcongr : EqOn
        (fun u : ℝ ↦ fbmWeightKernel (1 / 2) s u * fbmCovDerivLeft (1 / 2) u v)
        (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 s) := by
      intro u hu
      dsimp only
      rw [fbmWeightKernel_half hu.1 hu.2, fbmCovDerivLeft_half_of_lt (lt_trans hu.2 hsv), mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Measure.real_def,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hs0, smul_eq_mul, mul_one]

/-- Sharpness of `v ≤ s` in `integral_fbmWeightKernel_mul_fbmCovDerivLeft`: at `H = 1 / 2`, for
`0 ≤ s < v`, the equilibrium integral evaluates to `s ≠ v`. -/
theorem integral_fbmWeightKernel_mul_fbmCovDerivLeft_ne_of_lt {s v : ℝ} (hs0 : 0 ≤ s)
    (hsv : s < v) :
    (∫ u in Ioo 0 s, fbmWeightKernel (1 / 2) s u * fbmCovDerivLeft (1 / 2) u v) ≠ v := by
  rw [integral_fbmWeightKernel_mul_fbmCovDerivLeft_half hs0 (le_trans hs0 hsv.le),
    min_eq_left hsv.le]
  exact hsv.ne

end KelloggBetaIdentity

end ProbabilityTheory
