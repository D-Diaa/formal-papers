module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Multiplicative Prékopa–Leindler Inequality on `(0, ∞)` and Cumulative Log-Concavity

This module develops two reusable corollaries of the one-dimensional Prékopa–Leindler inequality
(`TauCeti.Real.hasPrekopaLeindler_volume`) and log-concave marginal preservation
(`TauCeti.LogConcave.lintegral_prod_right`):

1. **Exponential change of variables and multiplicative Prékopa–Leindler on `(0, ∞)`**:
   Pulling back along `Real.exp : ℝ → (0, ∞)` turns the multiplicative geometric mean
   `s ^ (1 - θ) * t ^ θ` into the additive convex combination `(1 - θ) * u + θ * v` while the
   Jacobian `Real.exp u` is itself multiplicative
   (`exp u ^ (1 - θ) * exp v ^ θ = exp ((1 - θ) * u + θ * v)`).
   We establish the `ℝ≥0∞` exponential change of variables
   (`MeasureTheory.lintegral_Ioi_eq_lintegral_exp`), its Bochner companion
   (`MeasureTheory.integral_Ioi_eq_integral_exp`,
   `MeasureTheory.integrableOn_Ioi_iff_integrable_exp_smul`), and the weighted and symmetric
   multiplicative Prékopa–Leindler inequalities on `(0, ∞)` in both extended-valued Lebesgue
   (`MeasureTheory.lintegral_Ioi_rpow_mul_rpow_le`, `MeasureTheory.lintegral_Ioi_mul_le_sq_of_sqrt`)
   and Bochner real-valued forms (`MeasureTheory.integral_Ioi_rpow_mul_rpow_le`,
   `MeasureTheory.integral_Ioi_mul_le_sq_of_sqrt`).
2. **Cumulative and survival log-concavity**:
   Integrating a measurable log-concave function `φ : ℝ → ℝ≥0∞` over `Set.Iic t` or `Set.Ici t`
   preserves `TauCeti.LogConcave` (`TauCeti.LogConcave.lintegral_Iic`,
   `TauCeti.LogConcave.lintegral_Ici`, and open-ray / Bochner variants), obtained via
   `TauCeti.LogConcave.lintegral_prod_right` on convex epigraph/hypograph subsets of `ℝ × ℝ`.
3. **Concrete non-vacuity and sharpness witnesses**:
   An explicit exponential family achieving exact equality on `(0, ∞)`, a diagonal-bound
   counterexample demonstrating the necessity of the off-diagonal geometric-mean hypothesis, a
   signed-`h` counterexample demonstrating the necessity of nonnegativity of `h` in the squared
   symmetric form, and an explicit indicator witness for cumulative log-concavity.

## Main declarations

* `MeasureTheory.lintegral_Ioi_eq_lintegral_exp`,
  `MeasureTheory.integrableOn_Ioi_iff_integrable_exp_smul`,
  `MeasureTheory.integral_Ioi_eq_integral_exp`.
* `MeasureTheory.lintegral_Ioi_rpow_mul_rpow_le`,
  `MeasureTheory.lintegral_Ioi_mul_le_sq_of_sqrt`,
  `MeasureTheory.integral_Ioi_rpow_mul_rpow_le`,
  `MeasureTheory.integral_Ioi_mul_le_sq_of_sqrt`.
* `TauCeti.LogConcave.setLIntegral_preimage_prodMk`,
  `TauCeti.LogConcave.lintegral_Iic`, `TauCeti.LogConcave.lintegral_Ici`,
  `TauCeti.LogConcave.lintegral_Iio`, `TauCeti.LogConcave.lintegral_Ioi`,
  `TauCeti.LogConcave.ofReal_integral_Iic`, `TauCeti.LogConcave.ofReal_integral_Ici`.
* `MeasureTheory.multiplicativePrekopa_exp_equality_witness`,
  `MeasureTheory.multiplicativePrekopa_diagonal_counterexample`,
  `MeasureTheory.multiplicativePrekopa_signed_h_counterexample`,
  `MeasureTheory.logConcave_lintegral_Iic_indicator_witness`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

/-! ### Exponential Change of Variables on `(0, ∞)` -/

section ExpChangeOfVariables

/-- Change of variables along `Real.exp` for extended-valued Lebesgue integrals on `(0, ∞)`:
for any `g : ℝ → ℝ≥0∞`,
`∫⁻ s in Set.Ioi 0, g s = ∫⁻ u, ENNReal.ofReal (Real.exp u) * g (Real.exp u)`. -/
theorem lintegral_Ioi_eq_lintegral_exp (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Set.Ioi (0 : ℝ), g s =
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp u) * g (Real.exp u) := by
  have himg : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ]
  refine lintegral_congr fun u ↦ ?_
  rw [abs_of_pos (Real.exp_pos u)]

/-- Integrability equivalence under exponential substitution on `(0, ∞)`:
a function `g : ℝ → F` into a real normed space is integrable on `Set.Ioi 0` if and only if
`u ↦ Real.exp u • g (Real.exp u)` is integrable on `ℝ`. -/
theorem integrableOn_Ioi_iff_integrable_exp_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → F) :
    IntegrableOn g (Set.Ioi (0 : ℝ)) ↔ Integrable (fun u : ℝ ↦ Real.exp u • g (Real.exp u)) := by
  have himg : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
    IntegrableOn, Measure.restrict_univ]
  refine integrable_congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos u)]

/-- Bochner change of variables along `Real.exp` on `(0, ∞)`:
for any `g : ℝ → F` into a real normed space,
`∫ s in Set.Ioi 0, g s = ∫ u, Real.exp u • g (Real.exp u)`. -/
theorem integral_Ioi_eq_integral_exp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) :
    ∫ s in Set.Ioi (0 : ℝ), g s = ∫ u : ℝ, Real.exp u • g (Real.exp u) := by
  have himg : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos u)]

end ExpChangeOfVariables

/-! ### Multiplicative Prékopa–Leindler Inequality on `(0, ∞)` -/

section MultiplicativePrekopaLeindler

/-- **Multiplicative Prékopa–Leindler inequality on `(0, ∞)` (`ℝ≥0∞` form)**:
if `0 ≤ θ ≤ 1`, `f g h : ℝ → ℝ≥0∞` are `Measurable`, and
`f s ^ (1 - θ) * g t ^ θ ≤ h (s ^ (1 - θ) * t ^ θ)` for all `s, t ∈ Set.Ioi 0`, then
`(∫⁻ s in Set.Ioi 0, f s) ^ (1 - θ) * (∫⁻ t in Set.Ioi 0, g t) ^ θ ≤ ∫⁻ r in Set.Ioi 0, h r`. -/
theorem lintegral_Ioi_rpow_mul_rpow_le {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
      f s ^ (1 - θ) * g t ^ θ ≤ h (s ^ (1 - θ) * t ^ θ)) :
    (∫⁻ s in Set.Ioi (0 : ℝ), f s) ^ (1 - θ) * (∫⁻ t in Set.Ioi (0 : ℝ), g t) ^ θ ≤
      ∫⁻ r in Set.Ioi (0 : ℝ), h r := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  let F : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp u) * f (Real.exp u)
  let G : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (Real.exp v) * g (Real.exp v)
  let H : ℝ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp w) * h (Real.exp w)
  have hF : Measurable F :=
    (Real.continuous_exp.measurable.ennreal_ofReal).mul (hf.comp Real.continuous_exp.measurable)
  have hG : Measurable G :=
    (Real.continuous_exp.measurable.ennreal_ofReal).mul (hg.comp Real.continuous_exp.measurable)
  have hH : Measurable H :=
    (Real.continuous_exp.measurable.ennreal_ofReal).mul (hh.comp Real.continuous_exp.measurable)
  have hPL := (Measure.hasPrekopaLeindler_def (volume : Measure ℝ) θ).mp
    (TauCeti.Real.hasPrekopaLeindler_volume hθ₀ hθ₁) hF hG hH fun u v ↦ ?_
  · rw [lintegral_Ioi_eq_lintegral_exp f, lintegral_Ioi_eq_lintegral_exp g,
      lintegral_Ioi_eq_lintegral_exp h]
    simpa only [ENNReal.rpow_eq_pow] using hPL
  · simp only [smul_eq_mul, F, G, H]
    rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ hθ₀]
    have hjac :
        ENNReal.ofReal (Real.exp u) ^ (1 - θ) * ENNReal.ofReal (Real.exp v) ^ θ =
          ENNReal.ofReal (Real.exp ((1 - θ) * u + θ * v)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos u).le h1θ,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos v).le hθ₀,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos u).le _),
        ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, mul_comm u (1 - θ), mul_comm v θ]
    have hexp :
        Real.exp u ^ (1 - θ) * Real.exp v ^ θ = Real.exp ((1 - θ) * u + θ * v) := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, mul_comm u (1 - θ), mul_comm v θ]
    calc ENNReal.ofReal (Real.exp u) ^ (1 - θ) * f (Real.exp u) ^ (1 - θ) *
          (ENNReal.ofReal (Real.exp v) ^ θ * g (Real.exp v) ^ θ)
        = (ENNReal.ofReal (Real.exp u) ^ (1 - θ) * ENNReal.ofReal (Real.exp v) ^ θ) *
            (f (Real.exp u) ^ (1 - θ) * g (Real.exp v) ^ θ) := by ring
      _ ≤ ENNReal.ofReal (Real.exp ((1 - θ) * u + θ * v)) *
            h (Real.exp u ^ (1 - θ) * Real.exp v ^ θ) := by
          rw [hjac]
          exact mul_le_mul_right (hfgh (Real.exp u) (Real.exp_pos u)
            (Real.exp v) (Real.exp_pos v)) _
      _ = ENNReal.ofReal (Real.exp ((1 - θ) * u + θ * v)) *
            h (Real.exp ((1 - θ) * u + θ * v)) := by rw [hexp]

/-- **Symmetric multiplicative Prékopa–Leindler inequality on `(0, ∞)` (`ℝ≥0∞` form)**:
if `f g h : ℝ → ℝ≥0∞` are `Measurable` and `f s * g t ≤ h (Real.sqrt (s * t)) ^ 2` for all
`s, t ∈ Set.Ioi 0`, then
`(∫⁻ s in Set.Ioi 0, f s) * (∫⁻ t in Set.Ioi 0, g t) ≤ (∫⁻ r in Set.Ioi 0, h r) ^ 2`. -/
theorem lintegral_Ioi_mul_le_sq_of_sqrt {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
      f s * g t ≤ h (Real.sqrt (s * t)) ^ 2) :
    (∫⁻ s in Set.Ioi (0 : ℝ), f s) * (∫⁻ t in Set.Ioi (0 : ℝ), g t) ≤
      (∫⁻ r in Set.Ioi (0 : ℝ), h r) ^ 2 := by
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hhalf : (∫⁻ s in Set.Ioi (0 : ℝ), f s) ^ (1 / 2 : ℝ) *
      (∫⁻ t in Set.Ioi (0 : ℝ), g t) ^ (1 / 2 : ℝ) ≤ ∫⁻ r in Set.Ioi (0 : ℝ), h r := by
    have key := lintegral_Ioi_rpow_mul_rpow_le (θ := 1 / 2) (by norm_num) (by norm_num)
      hf hg hh fun s hs t ht ↦ ?_
    · simpa only [h12] using key
    · have hs' : 0 ≤ s := (mem_Ioi.mp hs).le
      have hst : s ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = Real.sqrt (s * t) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hs']
      rw [h12, hst, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      calc (f s * g t) ^ (1 / 2 : ℝ)
          ≤ (h (Real.sqrt (s * t)) ^ 2) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (hfgh s hs t ht) (by norm_num)
        _ = h (Real.sqrt (s * t)) := by
            rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num),
              ENNReal.rpow_one]
  calc (∫⁻ s in Set.Ioi (0 : ℝ), f s) * (∫⁻ t in Set.Ioi (0 : ℝ), g t)
      = ((∫⁻ s in Set.Ioi (0 : ℝ), f s) ^ (1 / 2 : ℝ) *
          (∫⁻ t in Set.Ioi (0 : ℝ), g t) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
          ENNReal.rpow_one, ENNReal.rpow_one]
    _ ≤ (∫⁻ r in Set.Ioi (0 : ℝ), h r) ^ 2 := by gcongr

/-- **Multiplicative Prékopa–Leindler inequality on `(0, ∞)` (Bochner real-valued form)**:
if `0 ≤ θ ≤ 1`, `f g h : ℝ → ℝ` are `Measurable`, nonnegative and integrable on `Set.Ioi 0`, and
`f s ^ (1 - θ) * g t ^ θ ≤ h (s ^ (1 - θ) * t ^ θ)` for all `s, t ∈ Set.Ioi 0`, then
`(∫ s in Set.Ioi 0, f s) ^ (1 - θ) * (∫ t in Set.Ioi 0, g t) ^ θ ≤ ∫ r in Set.Ioi 0, h r`. -/
theorem integral_Ioi_rpow_mul_rpow_le {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s)
    (hg_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t)
    (hh_nn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ h r)
    (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)))
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)))
    (hh_int : IntegrableOn h (Set.Ioi (0 : ℝ)))
    (hfgh : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
      f s ^ (1 - θ) * g t ^ θ ≤ h (s ^ (1 - θ) * t ^ θ)) :
    (∫ s in Set.Ioi (0 : ℝ), f s) ^ (1 - θ) * (∫ t in Set.Ioi (0 : ℝ), g t) ^ θ ≤
      ∫ r in Set.Ioi (0 : ℝ), h r := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hIf_nn : 0 ≤ ∫ s in Set.Ioi (0 : ℝ), f s :=
    setIntegral_nonneg measurableSet_Ioi hf_nn
  have hIg_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), g t :=
    setIntegral_nonneg measurableSet_Ioi hg_nn
  have hIh_nn : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), h r :=
    setIntegral_nonneg measurableSet_Ioi hh_nn
  have hPL := lintegral_Ioi_rpow_mul_rpow_le hθ₀ hθ₁
    hf.ennreal_ofReal hg.ennreal_ofReal hh.ennreal_ofReal fun s hs t ht ↦ ?_
  · rw [← ofReal_integral_eq_lintegral_ofReal hf_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn),
      ← ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hg_nn),
      ← ofReal_integral_eq_lintegral_ofReal hh_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hh_nn),
      ENNReal.ofReal_rpow_of_nonneg hIf_nn h1θ,
      ENNReal.ofReal_rpow_of_nonneg hIg_nn hθ₀,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hIf_nn _),
      ENNReal.ofReal_le_ofReal_iff hIh_nn] at hPL
    exact hPL
  · rw [ENNReal.ofReal_rpow_of_nonneg (hf_nn s hs) h1θ,
      ENNReal.ofReal_rpow_of_nonneg (hg_nn t ht) hθ₀,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf_nn s hs) _)]
    exact ENNReal.ofReal_le_ofReal (hfgh s hs t ht)

/-- **Symmetric multiplicative Prékopa–Leindler inequality on `(0, ∞)` (Bochner real-valued form)**:
if `f g h : ℝ → ℝ` are `Measurable`, nonnegative and integrable on `Set.Ioi 0`, and
`f s * g t ≤ h (Real.sqrt (s * t)) ^ 2` for all `s, t ∈ Set.Ioi 0`, then
`(∫ s in Set.Ioi 0, f s) * (∫ t in Set.Ioi 0, g t) ≤ (∫ r in Set.Ioi 0, h r) ^ 2`. -/
theorem integral_Ioi_mul_le_sq_of_sqrt {f g h : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s)
    (hg_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t)
    (hh_nn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ h r)
    (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)))
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)))
    (hh_int : IntegrableOn h (Set.Ioi (0 : ℝ)))
    (hfgh : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
      f s * g t ≤ h (Real.sqrt (s * t)) ^ 2) :
    (∫ s in Set.Ioi (0 : ℝ), f s) * (∫ t in Set.Ioi (0 : ℝ), g t) ≤
      (∫ r in Set.Ioi (0 : ℝ), h r) ^ 2 := by
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hhalf := integral_Ioi_rpow_mul_rpow_le (θ := 1 / 2) (by norm_num) (by norm_num)
    hf hg hh hf_nn hg_nn hh_nn hf_int hg_int hh_int fun s hs t ht ↦ ?_
  · have hIf_nn : 0 ≤ ∫ s in Set.Ioi (0 : ℝ), f s :=
      setIntegral_nonneg measurableSet_Ioi hf_nn
    have hIg_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), g t :=
      setIntegral_nonneg measurableSet_Ioi hg_nn
    rw [h12, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hIf_nn] at hhalf
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hhalf 2
    rwa [Real.sq_sqrt (mul_nonneg hIf_nn hIg_nn)] at hsq
  · have hs_pos : 0 < s := mem_Ioi.mp hs
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hsqrt_mem : Real.sqrt (s * t) ∈ Set.Ioi (0 : ℝ) :=
      Real.sqrt_pos.mpr (mul_pos hs_pos ht_pos)
    have hst : s ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = Real.sqrt (s * t) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hs_pos.le]
    rw [h12, hst, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (hf_nn s hs)]
    calc Real.sqrt (f s * g t)
        ≤ Real.sqrt (h (Real.sqrt (s * t)) ^ 2) := Real.sqrt_le_sqrt (hfgh s hs t ht)
      _ = h (Real.sqrt (s * t)) := Real.sqrt_sq (hh_nn _ hsqrt_mem)

end MultiplicativePrekopaLeindler

end MeasureTheory

namespace TauCeti.LogConcave

/-! ### Cumulative and Survival Log-Concavity -/

section CumulativeLogConcavity

/-- **Log-concavity of slice integrals**: if `ν` has the Prékopa–Leindler property at every weight
`0 ≤ θ ≤ 1`, `φ : F → ℝ≥0∞` is measurable and log-concave, and `S ⊆ E × F` is measurable and
convex, then `x ↦ ∫⁻ y in Prod.mk x ⁻¹' S, φ y ∂ν` is log-concave. -/
theorem setLIntegral_preimage_prodMk
    {E F : Type*} [MeasurableSpace E] [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace F] [AddCommMonoid F] [Module ℝ F] {ν : Measure F}
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {φ : F → ℝ≥0∞} (hφ : Measurable φ) (hlc : LogConcave φ)
    {S : Set (E × F)} (hSm : MeasurableSet S) (hSc : Convex ℝ S) :
    LogConcave fun x ↦ ∫⁻ y in Prod.mk x ⁻¹' S, φ y ∂ν := by
  let F₀ : E × F → ℝ≥0∞ := S.indicator 1 * (φ ∘ LinearMap.snd ℝ E F)
  have hF₀m : Measurable F₀ := (measurable_one.indicator hSm).mul (hφ.comp measurable_snd)
  have hF₀lc : LogConcave F₀ :=
    (hSc.logConcave_indicator 1).mul (hlc.comp_linearMap (LinearMap.snd ℝ E F))
  convert lintegral_prod_right hν hF₀m hF₀lc using 2 with x
  rw [← lintegral_indicator (measurable_prodMk_left hSm) φ]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : (x, y) ∈ S <;> simp [F₀, hy]

/-- **Cumulative log-concavity**: if `φ : ℝ → ℝ≥0∞` is measurable and log-concave, then its
cumulative integral `t ↦ ∫⁻ u in Set.Iic t, φ u` is log-concave. -/
theorem lintegral_Iic {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hlc : LogConcave φ) :
    LogConcave fun t : ℝ ↦ ∫⁻ u in Set.Iic t, φ u := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hSm : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hSc : Convex ℝ S := fun p hp q hq a b ha hb _ ↦
    add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  have hslice (t : ℝ) : Prod.mk t ⁻¹' S = Set.Iic t := rfl
  simpa only [hslice] using setLIntegral_preimage_prodMk
    (fun _ h0 h1 ↦ TauCeti.Real.hasPrekopaLeindler_volume h0 h1) hφ hlc hSm hSc

/-- **Survival log-concavity**: if `φ : ℝ → ℝ≥0∞` is measurable and log-concave, then its
survival integral `t ↦ ∫⁻ u in Set.Ici t, φ u` is log-concave. -/
theorem lintegral_Ici {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hlc : LogConcave φ) :
    LogConcave fun t : ℝ ↦ ∫⁻ u in Set.Ici t, φ u := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hSm : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have hSc : Convex ℝ S := fun p hp q hq a b ha hb _ ↦
    add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  have hslice (t : ℝ) : Prod.mk t ⁻¹' S = Set.Ici t := rfl
  simpa only [hslice] using setLIntegral_preimage_prodMk
    (fun _ h0 h1 ↦ TauCeti.Real.hasPrekopaLeindler_volume h0 h1) hφ hlc hSm hSc

/-- **Open-ray cumulative log-concavity**: if `φ : ℝ → ℝ≥0∞` is measurable and log-concave, then
`t ↦ ∫⁻ u in Set.Iio t, φ u` is log-concave. -/
theorem lintegral_Iio {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hlc : LogConcave φ) :
    LogConcave fun t : ℝ ↦ ∫⁻ u in Set.Iio t, φ u := by
  have heq : (fun t : ℝ ↦ ∫⁻ u in Set.Iio t, φ u) = fun t : ℝ ↦ ∫⁻ u in Set.Iic t, φ u :=
    funext fun t ↦ setLIntegral_congr Iio_ae_eq_Iic
  rw [heq]
  exact lintegral_Iic hφ hlc

/-- **Open-ray survival log-concavity**: if `φ : ℝ → ℝ≥0∞` is measurable and log-concave, then
`t ↦ ∫⁻ u in Set.Ioi t, φ u` is log-concave. -/
theorem lintegral_Ioi {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hlc : LogConcave φ) :
    LogConcave fun t : ℝ ↦ ∫⁻ u in Set.Ioi t, φ u := by
  have heq : (fun t : ℝ ↦ ∫⁻ u in Set.Ioi t, φ u) = fun t : ℝ ↦ ∫⁻ u in Set.Ici t, φ u :=
    funext fun t ↦ setLIntegral_congr Ioi_ae_eq_Ici
  rw [heq]
  exact lintegral_Ici hφ hlc

/-- **Bochner cumulative log-concavity**: if `φ : ℝ → ℝ` is measurable, nonnegative, integrable on
`ℝ`, and `ENNReal.ofReal ∘ φ` is log-concave, then `t ↦ ENNReal.ofReal (∫ u in Set.Iic t, φ u)` is
log-concave. -/
theorem ofReal_integral_Iic {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_nn : ∀ u : ℝ, 0 ≤ φ u) (hφ_int : Integrable φ volume)
    (hlc : LogConcave fun u : ℝ ↦ ENNReal.ofReal (φ u)) :
    LogConcave fun t : ℝ ↦ ENNReal.ofReal (∫ u in Set.Iic t, φ u) := by
  have heq : (fun t : ℝ ↦ ENNReal.ofReal (∫ u in Set.Iic t, φ u)) =
      fun t : ℝ ↦ ∫⁻ u in Set.Iic t, ENNReal.ofReal (φ u) :=
    funext fun t ↦ ofReal_integral_eq_lintegral_ofReal hφ_int.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Iic fun u _ ↦ hφ_nn u)
  rw [heq]
  exact lintegral_Iic hφ.ennreal_ofReal hlc

/-- **Bochner survival log-concavity**: if `φ : ℝ → ℝ` is measurable, nonnegative, integrable on
`ℝ`, and `ENNReal.ofReal ∘ φ` is log-concave, then `t ↦ ENNReal.ofReal (∫ u in Set.Ici t, φ u)` is
log-concave. -/
theorem ofReal_integral_Ici {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_nn : ∀ u : ℝ, 0 ≤ φ u) (hφ_int : Integrable φ volume)
    (hlc : LogConcave fun u : ℝ ↦ ENNReal.ofReal (φ u)) :
    LogConcave fun t : ℝ ↦ ENNReal.ofReal (∫ u in Set.Ici t, φ u) := by
  have heq : (fun t : ℝ ↦ ENNReal.ofReal (∫ u in Set.Ici t, φ u)) =
      fun t : ℝ ↦ ∫⁻ u in Set.Ici t, ENNReal.ofReal (φ u) :=
    funext fun t ↦ ofReal_integral_eq_lintegral_ofReal hφ_int.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ici fun u _ ↦ hφ_nn u)
  rw [heq]
  exact lintegral_Ici hφ.ennreal_ofReal hlc

end CumulativeLogConcavity

end TauCeti.LogConcave

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

namespace MeasureTheory

section Witnesses

/-- **Positive equality witness**: for `f s = exp (-s)`, `g t = exp (-4 * t)`, and
`h r = exp (-2 * r)`, all hypotheses of `MeasureTheory.integral_Ioi_mul_le_sq_of_sqrt` hold on
`(0, ∞)`, with `∫ s in Set.Ioi 0, f s = 1`, `∫ t in Set.Ioi 0, g t = 1 / 4`, and
`∫ r in Set.Ioi 0, h r = 1 / 2`, attaining exact equality `1 * (1 / 4) = (1 / 2) ^ 2`. -/
theorem multiplicativePrekopa_exp_equality_witness :
    let f : ℝ → ℝ := fun s ↦ Real.exp (-s)
    let g : ℝ → ℝ := fun t ↦ Real.exp (-4 * t)
    let h : ℝ → ℝ := fun r ↦ Real.exp (-2 * r)
    Measurable f ∧ Measurable g ∧ Measurable h ∧
    (∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t) ∧
    (∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ h r) ∧
    IntegrableOn f (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn g (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn h (Set.Ioi (0 : ℝ)) ∧
    (∀ s ∈ Set.Ioi (0 : ℝ), ∀ t ∈ Set.Ioi (0 : ℝ), f s * g t ≤ h (Real.sqrt (s * t)) ^ 2) ∧
    (∫ s in Set.Ioi (0 : ℝ), f s = 1) ∧
    (∫ t in Set.Ioi (0 : ℝ), g t = 1 / 4) ∧
    (∫ r in Set.Ioi (0 : ℝ), h r = 1 / 2) ∧
    ((∫ s in Set.Ioi (0 : ℝ), f s) * (∫ t in Set.Ioi (0 : ℝ), g t) =
      (∫ r in Set.Ioi (0 : ℝ), h r) ^ 2) := by
  intro f g h
  have hf_meas : Measurable f := (Real.continuous_exp.comp continuous_neg).measurable
  have hg_meas : Measurable g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hh_meas : Measurable h :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    simpa [f] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (a := -4) (by norm_num) 0
  have hh_int : IntegrableOn h (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0
  have hf_val : ∫ s in Set.Ioi (0 : ℝ), f s = 1 := by
    simpa [f, neg_mul, one_mul] using (integral_exp_mul_Ioi (a := -1) (by norm_num) 0).trans
      (by norm_num)
  have hg_val : ∫ t in Set.Ioi (0 : ℝ), g t = 1 / 4 := by
    simpa [g, neg_mul] using (integral_exp_mul_Ioi (a := -4) (by norm_num) 0).trans (by norm_num)
  have hh_val : ∫ r in Set.Ioi (0 : ℝ), h r = 1 / 2 := by
    simpa [h, neg_mul] using (integral_exp_mul_Ioi (a := -2) (by norm_num) 0).trans (by norm_num)
  have hpw : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
      f s * g t ≤ h (Real.sqrt (s * t)) ^ 2 := by
    intro s hs t ht
    have hs' : 0 ≤ s := (mem_Ioi.mp hs).le
    have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
    dsimp only [f, g, h]
    rw [← Real.exp_add, sq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (Real.sqrt s - 2 * Real.sqrt t) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (s * t) = Real.sqrt s * Real.sqrt t := Real.sqrt_mul hs' t
    nlinarith [Real.mul_self_sqrt hs', Real.mul_self_sqrt ht']
  refine ⟨hf_meas, hg_meas, hh_meas,
    fun s _ ↦ (Real.exp_pos _).le, fun t _ ↦ (Real.exp_pos _).le, fun r _ ↦ (Real.exp_pos _).le,
    hf_int, hg_int, hh_int, hpw, hf_val, hg_val, hh_val, ?_⟩
  rw [hf_val, hg_val, hh_val]
  norm_num

/-- **Sharpness counterexample (dropping the off-diagonal geometric-mean bound)**:
taking `f = 1_{(0, 1]}`, `g = 1_{(3, 4]}`, and `h = (1 / 2) · 1_{(1, 3 / 2)}`, the functions are
measurable, nonnegative, integrable on `(0, ∞)` with positive integrals (`1`, `1`, and `1 / 4`),
and satisfy the diagonal bound `f s ^ (1 / 2) * g s ^ (1 / 2) ≤ h s` everywhere on `(0, ∞)`, yet
the geometric-mean bound fails at `(1, 4)` and the integral inequality fails strictly:
`∫ r in Set.Ioi 0, h r < (∫ s in Set.Ioi 0, f s) ^ (1 / 2) * (∫ t in Set.Ioi 0, g t) ^ (1 / 2)`. -/
theorem multiplicativePrekopa_diagonal_counterexample :
    let f : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    let g : ℝ → ℝ := (Set.Ioc (3 : ℝ) 4).indicator (fun _ ↦ 1)
    let h : ℝ → ℝ := (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ 1 / 2)
    Measurable f ∧ Measurable g ∧ Measurable h ∧
    (∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t) ∧
    (∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ h r) ∧
    IntegrableOn f (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn g (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn h (Set.Ioi (0 : ℝ)) ∧
    (∀ s ∈ Set.Ioi (0 : ℝ), f s ^ (1 - (1 / 2 : ℝ)) * g s ^ (1 / 2 : ℝ) ≤ h s) ∧
    (h (Real.sqrt (1 * 4)) < f 1 ^ (1 - (1 / 2 : ℝ)) * g 4 ^ (1 / 2 : ℝ)) ∧
    (∫ r in Set.Ioi (0 : ℝ), h r <
      (∫ s in Set.Ioi (0 : ℝ), f s) ^ (1 - (1 / 2 : ℝ)) *
        (∫ t in Set.Ioi (0 : ℝ), g t) ^ (1 / 2 : ℝ)) := by
  intro f g h
  have hf_meas : Measurable f := measurable_one.indicator measurableSet_Ioc
  have hg_meas : Measurable g := measurable_one.indicator measurableSet_Ioc
  have hh_meas : Measurable h := measurable_const.indicator measurableSet_Ioo
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) :=
    ((continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    ((continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hh_int : IntegrableOn h (Set.Ioi (0 : ℝ)) :=
    ((continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator
      measurableSet_Ioo).integrableOn
  have hdiag : ∀ s ∈ Set.Ioi (0 : ℝ), f s ^ (1 - (1 / 2 : ℝ)) * g s ^ (1 / 2 : ℝ) ≤ h s := by
    intro s _
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioc (3 : ℝ) 4) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    have hmul0 : f s * g s = 0 := by
      by_cases hs1 : s ∈ Set.Ioc (0 : ℝ) 1
      · have hs2 : s ∉ Set.Ioc (3 : ℝ) 4 := Set.disjoint_left.mp hdisj hs1
        simp [f, g, hs1, hs2]
      · simp [f, hs1]
    have hzero : f s ^ (1 - (1 / 2 : ℝ)) * g s ^ (1 / 2 : ℝ) = 0 := by
      have hf_nn : 0 ≤ f s := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s
      have hg_nn : 0 ≤ g s := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul hf_nn, hmul0, Real.sqrt_zero]
    rw [hzero]
    exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) s
  have hfail_pt : h (Real.sqrt (1 * 4)) < f 1 ^ (1 - (1 / 2 : ℝ)) * g 4 ^ (1 / 2 : ℝ) := by
    have hsqrt4 : Real.sqrt (1 * 4) = 2 := by
      rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hnot : (2 : ℝ) ∉ Set.Ioo (1 : ℝ) (3 / 2) := by
      simp only [Set.mem_Ioo, not_and, not_lt]; intro _; norm_num
    have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    have h4 : (4 : ℝ) ∈ Set.Ioc (3 : ℝ) 4 := ⟨by norm_num, le_rfl⟩
    dsimp only [h]
    rw [hsqrt4, Set.indicator_of_notMem hnot]
    simp [f, g, h1, h4]
  have hf_val : ∫ s in Set.Ioi (0 : ℝ), f s = 1 := by
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := Set.Ioc_subset_Ioi_self
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
      setIntegral_const, Real.volume_real_Ioc]
    norm_num
  have hg_val : ∫ t in Set.Ioi (0 : ℝ), g t = 1 := by
    have hsub : Set.Ioc (3 : ℝ) 4 ⊆ Set.Ioi (0 : ℝ) :=
      fun x hx ↦ lt_of_lt_of_le (by norm_num) hx.1.le
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
      setIntegral_const, Real.volume_real_Ioc]
    norm_num
  have hh_val : ∫ r in Set.Ioi (0 : ℝ), h r = 1 / 4 := by
    have hsub : Set.Ioo (1 : ℝ) (3 / 2) ⊆ Set.Ioi (0 : ℝ) :=
      fun x hx ↦ lt_trans zero_lt_one hx.1
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_right hsub,
      setIntegral_const, Real.volume_real_Ioo]
    norm_num
  refine ⟨hf_meas, hg_meas, hh_meas,
    fun s _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s,
    fun t _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t,
    fun r _ ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) r,
    hf_int, hg_int, hh_int, hdiag, hfail_pt, ?_⟩
  rw [hf_val, hg_val, hh_val]
  norm_num

/-- **Sharpness counterexample (dropping nonnegativity of `h` in the squared symmetric form)**:
taking `f = g = 1_{(0, 1]}` and `h = 1_{(0, 1]} - 1_{(1, 2]}`, all hypotheses of
`MeasureTheory.integral_Ioi_mul_le_sq_of_sqrt` hold except nonnegativity of `h` on `(0, ∞)`, yet
`(∫ h) ^ 2 = 0 < 1 = (∫ f) * (∫ g)`. -/
theorem multiplicativePrekopa_signed_h_counterexample :
    let f : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    let h : ℝ → ℝ := fun r ↦
      (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 1) r - (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ 1) r
    Measurable f ∧ Measurable h ∧
    (∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s) ∧
    IntegrableOn f (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn h (Set.Ioi (0 : ℝ)) ∧
    (∀ s ∈ Set.Ioi (0 : ℝ), ∀ t ∈ Set.Ioi (0 : ℝ), f s * f t ≤ h (Real.sqrt (s * t)) ^ 2) ∧
    ((∫ r in Set.Ioi (0 : ℝ), h r) ^ 2 <
      (∫ s in Set.Ioi (0 : ℝ), f s) * (∫ t in Set.Ioi (0 : ℝ), f t)) := by
  intro f h
  have hf_meas : Measurable f := measurable_one.indicator measurableSet_Ioc
  have hh_meas : Measurable h :=
    (measurable_one.indicator measurableSet_Ioc).sub (measurable_one.indicator measurableSet_Ioc)
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) :=
    ((continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hg2_int : IntegrableOn ((Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))) (Set.Ioi (0 : ℝ)) :=
    ((continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hh_int : IntegrableOn h (Set.Ioi (0 : ℝ)) := hf_int.sub hg2_int
  have hpw : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
      f s * f t ≤ h (Real.sqrt (s * t)) ^ 2 := by
    intro s hs t ht
    by_cases hs1 : s ∈ Set.Ioc (0 : ℝ) 1
    · by_cases ht1 : t ∈ Set.Ioc (0 : ℝ) 1
      · have hst_pos : 0 < Real.sqrt (s * t) := Real.sqrt_pos.mpr (mul_pos hs ht)
        have hst_le : Real.sqrt (s * t) ≤ 1 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt ((mul_le_mul hs1.2 ht1.2 (mem_Ioi.mp ht).le zero_le_one).trans
            (one_mul 1).le)
        have hmem1 : Real.sqrt (s * t) ∈ Set.Ioc (0 : ℝ) 1 := ⟨hst_pos, hst_le⟩
        have hnot2 : Real.sqrt (s * t) ∉ Set.Ioc (1 : ℝ) 2 := fun hx ↦ hst_le.not_gt hx.1
        simp [f, h, hs1, ht1, hmem1, hnot2]
      · simp [f, ht1, sq_nonneg]
    · simp [f, hs1, sq_nonneg]
  have hf_val : ∫ s in Set.Ioi (0 : ℝ), f s = 1 := by
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := Set.Ioc_subset_Ioi_self
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
      setIntegral_const, Real.volume_real_Ioc]
    norm_num
  have hg2_val : ∫ r in Set.Ioi (0 : ℝ), (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) r = 1 := by
    have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) :=
      fun x hx ↦ lt_trans zero_lt_one hx.1
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
      setIntegral_const, Real.volume_real_Ioc]
    norm_num
  have hh_val : ∫ r in Set.Ioi (0 : ℝ), h r = 0 := by
    rw [show h = fun r ↦ f r - (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) r from rfl,
      integral_sub hf_int hg2_int, hf_val, hg2_val, sub_self]
  refine ⟨hf_meas, hh_meas, fun s _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s,
    hf_int, hh_int, hpw, ?_⟩
  rw [hh_val, hf_val]
  norm_num

end Witnesses

end MeasureTheory

namespace MeasureTheory

section CumulativeWitness

/-- **Concrete witness for cumulative log-concavity**:
the cumulative integral `F t = ∫⁻ u in Set.Iic t, (Set.Icc (0 : ℝ) 1).indicator 1 u` is
log-concave on `ℝ` and evaluates explicitly to `ENNReal.ofReal (min (max t 0) 1)`, with
`F 0 = 0`, `F (1 / 2) = ENNReal.ofReal (1 / 2)`, `F 1 = 1`, and
`F (1 / 4) ^ (1 / 2 : ℝ) * F 1 ^ (1 / 2 : ℝ) ≤ F (5 / 8)`. -/
theorem logConcave_lintegral_Iic_indicator_witness :
    let φ : ℝ → ℝ≥0∞ := (Set.Icc (0 : ℝ) 1).indicator 1
    let F : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ u in Set.Iic t, φ u
    TauCeti.LogConcave F ∧
    (∀ t : ℝ, F t = ENNReal.ofReal (min (max t 0) 1)) ∧
    F 0 = 0 ∧
    F (1 / 2) = ENNReal.ofReal (1 / 2) ∧
    F 1 = 1 ∧
    F (1 / 4) ^ (1 / 2 : ℝ) * F 1 ^ (1 / 2 : ℝ) ≤ F (5 / 8) := by
  intro φ F
  have hφ_meas : Measurable φ := measurable_one.indicator measurableSet_Icc
  have hφ_lc : TauCeti.LogConcave φ := (convex_Icc (0 : ℝ) 1).logConcave_indicator 1
  have hF_lc : TauCeti.LogConcave F := hφ_lc.lintegral_Iic hφ_meas
  have hF_eval (t : ℝ) : F t = ENNReal.ofReal (min (max t 0) 1) := by
    dsimp only [F, φ]
    have hinter : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (min t 1) := by
      ext u; simp [Set.mem_Icc, Set.mem_Iic, le_min_iff]; tauto
    rw [setLIntegral_indicator measurableSet_Icc, Set.inter_comm, hinter]
    simp only [Pi.one_apply, setLIntegral_const, one_mul, Real.volume_Icc]
    rcases le_total t 0 with ht0 | ht0
    · have hmin : min t 1 - 0 ≤ 0 := by linarith [min_le_left t 1]
      rw [ENNReal.ofReal_of_nonpos hmin, max_eq_right ht0, min_eq_left zero_le_one,
        ENNReal.ofReal_zero]
    · simp [ht0]
  refine ⟨hF_lc, hF_eval, ?_, ?_, ?_, ?_⟩
  · simp [hF_eval]
  · rw [hF_eval]; norm_num
  · rw [hF_eval]; norm_num
  · have hle := hF_lc.rpow_mul_rpow_le (x := 1 / 4) (y := 1)
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rwa [smul_eq_mul, smul_eq_mul,
      show (1 / 2 : ℝ) * (1 / 4) + 1 / 2 * 1 = 5 / 8 by norm_num] at hle

end CumulativeWitness

end MeasureTheory
