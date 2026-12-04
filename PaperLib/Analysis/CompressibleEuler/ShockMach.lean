module

public import PaperLib.Analysis.CompressibleEuler.RiemannWaves

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Relative-Mach Rankine–Hugoniot Inversion and Lax 1-Shock Ratios

Theory of the relative-Mach parametrization ($x = M_1 - M_2$ where $M_1$ is the pre-shock Mach
number and $M_2 = s / a_1$ is the normalized shock speed) of 1D polytropic Rankine–Hugoniot jump
relations, derivative positivity and strict monotonicity of $f_5$, sharp Lax shock solvability
and inversion $f_6$, quartic reduction, ratio monotonicity, and direct/reverse bridges to
`CompressibleEuler.IsOneShock`:

1. **Relative-Mach ratios and post-shock Mach map**: `shockDensityRatio` ($f_1$),
   `shockPressureRatio` ($f_2$), `shockRelVelRatio` ($f_3$), `shockVelRatio` ($f_4$),
   `shockPostMachRadicand` ($R$), `shockPostMach` ($f_5$), and `shockPostMachDeriv`.
2. **Derivative positivity, monotonicity, and limits**: `shockPostMachRadicand_pos`,
   `hasDerivAt_shockPostMach`, `shockPostMachDeriv_pos`, `strictMonoOn_shockPostMach`,
   `tendsto_shockPostMach_sub_one`, and `tendsto_shockPostMach_sub_atTop`.
3. **Sharp Lax shock solvability, inverse `shockMachInv`, and quartic reduction**:
   `existsUnique_shockPostMach_eq_iff`, `shockMachInv` ($f_6$, with `_spec`, `_eq`,
   `strictMonoOn_shockMachInv_right`, `continuousOn_shockMachInv_left`, and sign comparisons at
   $0$), `shockPostMach_eq_iff_quartic`, and `shockMachInv_quartic_eq`.
4. **Ratio bounds and `IsOneShock` bridges**: bounds and monotonicity of $f_1$--$f_4$,
   `isOneShock_mach_ratios`, `isOneShock_reverse_mach`, `isOneShock_shockMachInv_eq`,
   diatomic gas ($\gamma = 7 / 5$) witnesses, and the two-root quartic counterexample at
   $\gamma = 11 / 4$.

## Main declarations

- `CompressibleEuler.shockDensityRatio`, `CompressibleEuler.shockPressureRatio`,
  `CompressibleEuler.shockRelVelRatio`, `CompressibleEuler.shockVelRatio`,
  `CompressibleEuler.shockPostMachRadicand`, `CompressibleEuler.shockPostMach`,
  `CompressibleEuler.shockPostMachDeriv`
- `CompressibleEuler.shockPostMachRadicand_eq_mul`, `CompressibleEuler.shockPostMachRadicand_pos`,
  `CompressibleEuler.hasDerivAt_shockPostMach`, `CompressibleEuler.shockPostMachDeriv_pos`,
  `CompressibleEuler.strictMonoOn_shockPostMach`, `CompressibleEuler.tendsto_shockPostMach_sub_one`,
  `CompressibleEuler.tendsto_shockPostMach_sub_atTop`
- `CompressibleEuler.existsUnique_shockPostMach_eq_iff`, `CompressibleEuler.shockMachInv`,
  `CompressibleEuler.shockMachInv_spec`, `CompressibleEuler.shockMachInv_eq`,
  `CompressibleEuler.shockMachInv_le_sub_one`, `CompressibleEuler.shockMachInv_eq_sub_one_of_eq`,
  `CompressibleEuler.strictMonoOn_shockMachInv_right`,
  `CompressibleEuler.continuousOn_shockMachInv_left`, `CompressibleEuler.shockMachInv_pos_of_gt`,
  `CompressibleEuler.shockMachInv_le_zero_iff`, `CompressibleEuler.shockPostMach_eq_iff_quartic`,
  `CompressibleEuler.shockMachInv_quartic_eq`
- `CompressibleEuler.one_le_shockDensityRatio`, `CompressibleEuler.one_le_shockPressureRatio`,
  `CompressibleEuler.shockRelVelRatio_pos`, `CompressibleEuler.shockRelVelRatio_le_one`,
  `CompressibleEuler.shockVelRatio_pos`, `CompressibleEuler.shockVelRatio_le_one`,
  `CompressibleEuler.strictAntiOn_shockPressureRatio_M₂`,
  `CompressibleEuler.strictMonoOn_shockVelRatio_M₂`,
  `CompressibleEuler.continuousOn_shockPressureRatio`,
  `CompressibleEuler.continuousOn_shockVelRatio`
- `CompressibleEuler.isOneShock_mach_ratios`, `CompressibleEuler.isOneShock_reverse_mach`,
  `CompressibleEuler.isOneShock_shockMachInv_eq`, `CompressibleEuler.diatomic_shock_mach_witness`,
  `CompressibleEuler.not_exists_shockPostMach_eq_witness`,
  `CompressibleEuler.not_exists_shockPostMach_eq_lower_witness`,
  `CompressibleEuler.exists_two_quartic_roots_witness`
-/

@[expose] public section

noncomputable section

namespace CompressibleEuler

/-! ### 1. Relative-Mach Rankine–Hugoniot Functions -/

section ShockMachDefs

/-- Relative-Mach Rankine–Hugoniot density ratio $f_1(\gamma, M_1, M_2)$. -/
def shockDensityRatio' (γ M₁ M₂ : ℝ) : ℝ :=
  ((γ + 1) * (M₁ - M₂) ^ 2) / ((γ - 1) * (M₁ - M₂) ^ 2 + 2)

theorem shockDensityRatio_def' (γ M₁ M₂ : ℝ) :
    shockDensityRatio' γ M₁ M₂ = ((γ + 1) * (M₁ - M₂) ^ 2) / ((γ - 1) * (M₁ - M₂) ^ 2 + 2) := rfl

@[simp, grind =]
theorem shockDensityRatio_self' (γ M₁ : ℝ) : shockDensityRatio' γ M₁ M₁ = 0 := by
  rw [shockDensityRatio_def', sub_self]; simp

@[simp, grind =]
theorem shockDensityRatio_sub_one {γ : ℝ} (hγ : γ + 1 ≠ 0) (M₁ : ℝ) :
    shockDensityRatio' γ M₁ (M₁ - 1) = 1 := by
  rw [shockDensityRatio_def', show M₁ - (M₁ - 1) = 1 by ring, one_pow, mul_one,
    show (γ - 1) * 1 + 2 = γ + 1 by ring, div_self hγ]

/-- Relative-Mach Rankine–Hugoniot pressure ratio $f_2(\gamma, M_1, M_2)$. -/
def shockPressureRatio (γ M₁ M₂ : ℝ) : ℝ := (2 * γ * (M₁ - M₂) ^ 2 - γ + 1) / (γ + 1)

theorem shockPressureRatio_def (γ M₁ M₂ : ℝ) :
    shockPressureRatio γ M₁ M₂ = (2 * γ * (M₁ - M₂) ^ 2 - γ + 1) / (γ + 1) := rfl

@[simp, grind =]
theorem shockPressureRatio_sub_one {γ : ℝ} (hγ : γ + 1 ≠ 0) (M₁ : ℝ) :
    shockPressureRatio γ M₁ (M₁ - 1) = 1 := by
  rw [shockPressureRatio_def, show M₁ - (M₁ - 1) = 1 by ring,
    show 2 * γ * 1 ^ 2 - γ + 1 = γ + 1 by ring, div_self hγ]

/-- Relative-Mach Rankine–Hugoniot relative velocity ratio $f_3(\gamma, M_1, M_2)$. -/
def shockRelVelRatio (γ M₁ M₂ : ℝ) : ℝ :=
  ((γ - 1) * (M₁ - M₂) ^ 2 + 2) / ((γ + 1) * (M₁ - M₂) ^ 2)

theorem shockRelVelRatio_def (γ M₁ M₂ : ℝ) :
    shockRelVelRatio γ M₁ M₂ = ((γ - 1) * (M₁ - M₂) ^ 2 + 2) / ((γ + 1) * (M₁ - M₂) ^ 2) := rfl

@[simp, grind =]
theorem shockRelVelRatio_sub_one {γ : ℝ} (hγ : γ + 1 ≠ 0) (M₁ : ℝ) :
    shockRelVelRatio γ M₁ (M₁ - 1) = 1 := by
  rw [shockRelVelRatio_def, show M₁ - (M₁ - 1) = 1 by ring, one_pow, mul_one, mul_one,
    show γ - 1 + 2 = γ + 1 by ring, div_self hγ]

/-- Product identity $f_1(\gamma, M_1, M_2) f_3(\gamma, M_1, M_2) = 1$ away from singular points. -/
theorem shockDensityRatio_mul_shockRelVelRatio {γ M₁ M₂ : ℝ} (hγ : γ + 1 ≠ 0)
    (hx : M₁ - M₂ ≠ 0) (hd : (γ - 1) * (M₁ - M₂) ^ 2 + 2 ≠ 0) :
    shockDensityRatio' γ M₁ M₂ * shockRelVelRatio γ M₁ M₂ = 1 := by
  rw [shockDensityRatio_def', shockRelVelRatio_def, div_mul_div_comm,
    mul_comm ((γ + 1) * (M₁ - M₂) ^ 2)]
  exact div_self (mul_ne_zero hd (mul_ne_zero hγ (pow_ne_zero 2 hx)))

/-- Relative-Mach Rankine–Hugoniot lab-frame velocity ratio $f_4(\gamma, M_1, M_2)$. -/
def shockVelRatio (γ M₁ M₂ : ℝ) : ℝ :=
  shockRelVelRatio γ M₁ M₂ + (M₂ / M₁) * (1 - shockRelVelRatio γ M₁ M₂)

theorem shockVelRatio_def (γ M₁ M₂ : ℝ) :
    shockVelRatio γ M₁ M₂ =
      shockRelVelRatio γ M₁ M₂ + (M₂ / M₁) * (1 - shockRelVelRatio γ M₁ M₂) := rfl

@[simp, grind =]
theorem shockVelRatio_sub_one {γ : ℝ} (hγ : γ + 1 ≠ 0) (M₁ : ℝ) :
    shockVelRatio γ M₁ (M₁ - 1) = 1 := by
  rw [shockVelRatio_def, shockRelVelRatio_sub_one hγ, sub_self, mul_zero, add_zero]

@[simp, grind =]
theorem shockVelRatio_zero (γ M₁ : ℝ) : shockVelRatio γ M₁ 0 = shockRelVelRatio γ M₁ 0 := by
  rw [shockVelRatio_def, zero_div, zero_mul, add_zero]

/-- Shifted representation of $f_4(\gamma, M_1, M_1 - x)$ for $M_1 \ne 0$, $x \ne 0$, and
$\gamma + 1 \ne 0$. -/
theorem shockVelRatio_sub_eq {γ M₁ x : ℝ} (hγ : γ + 1 ≠ 0) (hM₁ : M₁ ≠ 0) (hx : x ≠ 0) :
    shockVelRatio γ M₁ (M₁ - x) =
      (-2 * x ^ 2 + (γ + 1) * M₁ * x + 2) / ((γ + 1) * M₁ * x) := by
  rw [shockVelRatio_def, shockRelVelRatio_def, show M₁ - (M₁ - x) = x by ring]
  field_simp [hγ, hM₁, hx]; ring

/-- Radicand $R_\gamma(x) = 2\gamma(\gamma - 1)x^4 + (6\gamma - \gamma^2 - 1)x^2 -
2(\gamma - 1)$. -/
def shockPostMachRadicand (γ x : ℝ) : ℝ :=
  2 * γ * (γ - 1) * x ^ 4 + (6 * γ - γ ^ 2 - 1) * x ^ 2 - 2 * (γ - 1)

theorem shockPostMachRadicand_def (γ x : ℝ) :
    shockPostMachRadicand γ x =
      2 * γ * (γ - 1) * x ^ 4 + (6 * γ - γ ^ 2 - 1) * x ^ 2 - 2 * (γ - 1) := rfl

@[simp, grind =]
theorem shockPostMachRadicand_one (γ : ℝ) : shockPostMachRadicand γ 1 = (γ + 1) ^ 2 := by
  rw [shockPostMachRadicand_def]; ring

@[simp, grind =]
theorem shockPostMachRadicand_neg (γ x : ℝ) :
    shockPostMachRadicand γ (-x) = shockPostMachRadicand γ x := by
  rw [shockPostMachRadicand_def, shockPostMachRadicand_def]; ring

/-- Algebraic factorization $R_\gamma(x) = ((\gamma - 1)x^2 + 2)(2\gamma x^2 - \gamma + 1)$. -/
theorem shockPostMachRadicand_eq_mul (γ x : ℝ) :
    shockPostMachRadicand γ x = ((γ - 1) * x ^ 2 + 2) * (2 * γ * x ^ 2 - γ + 1) := by
  rw [shockPostMachRadicand_def]; ring

/-- Relative-Mach post-shock signed Mach number map $f_5(\gamma, M_1, M_2)$. -/
def shockPostMach (γ M₁ M₂ : ℝ) : ℝ :=
  (((γ - 1) * M₁ + 2 * M₂) * (M₁ - M₂) + 2) / Real.sqrt (shockPostMachRadicand γ (M₁ - M₂))

theorem shockPostMach_def (γ M₁ M₂ : ℝ) :
    shockPostMach γ M₁ M₂ = (((γ - 1) * M₁ + 2 * M₂) * (M₁ - M₂) + 2) /
      Real.sqrt (shockPostMachRadicand γ (M₁ - M₂)) := rfl

/-- Relative-variable form $f_5(\gamma, M_1, M_1 - x) =
(-2 x^2 + (\gamma + 1) M_1 x + 2) / \sqrt{R_\gamma(x)}$. -/
theorem shockPostMach_sub_eq (γ M₁ x : ℝ) :
    shockPostMach γ M₁ (M₁ - x) =
      (-2 * x ^ 2 + (γ + 1) * M₁ * x + 2) / Real.sqrt (shockPostMachRadicand γ x) := by
  rw [shockPostMach_def, show M₁ - (M₁ - x) = x by ring,
    show ((γ - 1) * M₁ + 2 * (M₁ - x)) * x + 2 = -2 * x ^ 2 + (γ + 1) * M₁ * x + 2 by ring]

@[simp, grind =]
theorem shockPostMach_sub_one {γ : ℝ} (hγ : -1 < γ) (M₁ : ℝ) :
    shockPostMach γ M₁ (M₁ - 1) = M₁ := by
  rw [shockPostMach_sub_eq, shockPostMachRadicand_one, Real.sqrt_sq (by linarith)]
  have hγp : γ + 1 ≠ 0 := by linarith
  field_simp [hγp]; ring

private lemma sq_gt_of_sqrt_lt {γ x : ℝ} (hγ : 1 < γ)
    (hx : Real.sqrt ((γ - 1) / (2 * γ)) < x) : (γ - 1) / (2 * γ) < x ^ 2 := by
  have hlt : Real.sqrt ((γ - 1) / (2 * γ)) ^ 2 < x ^ 2 := by
    nlinarith [Real.sqrt_nonneg ((γ - 1) / (2 * γ))]
  rwa [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hγ.le) (by linarith))] at hlt

/-- At $M_2 = 0$ with $M_1 > \sqrt{(\gamma - 1)/(2\gamma)}$, `shockPostMach γ M₁ 0` equals
$\sqrt{((\gamma - 1)M_1^2 + 2)/(2\gamma M_1^2 - \gamma + 1)}$. -/
theorem shockPostMach_zero {γ M₁ : ℝ} (hγ : 1 < γ) (hx : Real.sqrt ((γ - 1) / (2 * γ)) < M₁) :
    shockPostMach γ M₁ 0 = Real.sqrt (((γ - 1) * M₁ ^ 2 + 2) / (2 * γ * M₁ ^ 2 - γ + 1)) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have ha : 0 < (γ - 1) * M₁ ^ 2 + 2 := by positivity
  have hb : 0 < 2 * γ * M₁ ^ 2 - γ + 1 := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * γ)).mp (sq_gt_of_sqrt_lt hγ hx); linarith
  rw [shockPostMach_def, sub_zero, mul_zero, add_zero, shockPostMachRadicand_eq_mul,
    Real.sqrt_mul ha.le, Real.sqrt_div ha.le,
    show (γ - 1) * M₁ * M₁ + 2 = Real.sqrt ((γ - 1) * M₁ ^ 2 + 2) ^ 2 by
      rw [Real.sq_sqrt ha.le]; ring]
  field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']

/-- Explicit derivative formula $\frac{\partial f_5}{\partial M_2}(\gamma, M_1, M_2)$. -/
def shockPostMachDeriv (γ M₁ M₂ : ℝ) : ℝ :=
  (2 * (γ + 1) * ((M₁ - M₂) * ((3 * γ - 1) * (M₁ - M₂) ^ 2 + 3 - γ) +
    M₁ * (γ - 1) * (γ * (M₁ - M₂) ^ 4 + 1))) /
    (shockPostMachRadicand γ (M₁ - M₂)) ^ ((3 : ℝ) / 2)

theorem shockPostMachDeriv_def (γ M₁ M₂ : ℝ) :
    shockPostMachDeriv γ M₁ M₂ =
      (2 * (γ + 1) * ((M₁ - M₂) * ((3 * γ - 1) * (M₁ - M₂) ^ 2 + 3 - γ) +
        M₁ * (γ - 1) * (γ * (M₁ - M₂) ^ 4 + 1))) /
        (shockPostMachRadicand γ (M₁ - M₂)) ^ ((3 : ℝ) / 2) := rfl

@[simp, grind =]
theorem shockPostMachDeriv_sub_one {γ : ℝ} (hγ : -1 < γ) (M₁ : ℝ) :
    shockPostMachDeriv γ M₁ (M₁ - 1) = 2 * (2 + M₁ * (γ - 1)) / (γ + 1) := by
  have hγp : 0 < γ + 1 := by linarith
  rw [shockPostMachDeriv_def, show M₁ - (M₁ - 1) = 1 by ring, shockPostMachRadicand_one]
  have hden : ((γ + 1) ^ 2) ^ ((3 : ℝ) / 2) = (γ + 1) ^ 3 := by
    rw [← Real.rpow_natCast (γ + 1) 2, ← Real.rpow_mul hγp.le]; norm_num
  rw [hden]; field_simp [hγp.ne']; ring

end ShockMachDefs

/-! ### 2. Radicand Positivity, Exact Derivative, Monotonicity, and Limits -/

section DerivativeAndLimits

private lemma sqrt_sub_one_div_two_mul_lt_one {γ : ℝ} (hγ : 1 < γ) :
    Real.sqrt ((γ - 1) / (2 * γ)) < 1 := by
  simpa using Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.mpr hγ.le) (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith))

/-- Positivity of `shockPostMachRadicand γ x` for $\gamma > 1$ and
$x > \sqrt{(\gamma - 1)/(2\gamma)}$. -/
theorem shockPostMachRadicand_pos {γ x : ℝ} (hγ : 1 < γ)
    (hx : Real.sqrt ((γ - 1) / (2 * γ)) < x) : 0 < shockPostMachRadicand γ x := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hb : 0 < 2 * γ * x ^ 2 - γ + 1 := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * γ)).mp (sq_gt_of_sqrt_lt hγ hx); linarith
  rw [shockPostMachRadicand_eq_mul]; exact mul_pos (by positivity) hb

/-- Positivity of `shockPostMachRadicand γ x` for $\gamma > 1$ and $x \ge 1$. -/
theorem shockPostMachRadicand_pos_of_one_le {γ x : ℝ} (hγ : 1 < γ) (hx : 1 ≤ x) :
    0 < shockPostMachRadicand γ x :=
  shockPostMachRadicand_pos hγ ((sqrt_sub_one_div_two_mul_lt_one hγ).trans_le hx)

/-- Exact $M_2$-derivative of `shockPostMach γ M₁` on
$M_1 - M_2 > \sqrt{(\gamma - 1)/(2\gamma)}$. -/
theorem hasDerivAt_shockPostMach {γ M₁ M₂ : ℝ} (hγ : 1 < γ)
    (hx : Real.sqrt ((γ - 1) / (2 * γ)) < M₁ - M₂) :
    HasDerivAt (shockPostMach γ M₁) (shockPostMachDeriv γ M₁ M₂) M₂ := by
  set x₀ := M₁ - M₂
  have hrad : 0 < shockPostMachRadicand γ x₀ := shockPostMachRadicand_pos hγ hx
  have hsrad : 0 < Real.sqrt (shockPostMachRadicand γ x₀) := Real.sqrt_pos.mpr hrad
  let num : ℝ → ℝ := fun t ↦ ((γ - 1) * M₁ + 2 * t) * (M₁ - t) + 2
  let rad : ℝ → ℝ := fun t ↦ shockPostMachRadicand γ (M₁ - t)
  have hsub : HasDerivAt (fun t ↦ M₁ - t) (-1) M₂ := by
    simpa using (hasDerivAt_id M₂).const_sub M₁
  have hnum : HasDerivAt num (2 * (M₁ - M₂) + ((γ - 1) * M₁ + 2 * M₂) * (-1)) M₂ := by
    have h1 : HasDerivAt (fun t ↦ (γ - 1) * M₁ + 2 * t) 2 M₂ := by
      simpa using ((hasDerivAt_id M₂).const_mul 2).const_add ((γ - 1) * M₁)
    simpa [num] using (h1.mul hsub).add_const 2
  have hrad_d : HasDerivAt rad
      (-(8 * γ * (γ - 1) * x₀ ^ 3 + 2 * (6 * γ - γ ^ 2 - 1) * x₀)) M₂ := by
    have h4 : HasDerivAt (fun t ↦ 2 * γ * (γ - 1) * (M₁ - t) ^ 4)
        (2 * γ * (γ - 1) * (4 * x₀ ^ 3 * (-1))) M₂ := by
      simpa using (((hasDerivAt_pow 4 x₀).comp M₂ hsub).const_mul (2 * γ * (γ - 1)))
    have h2 : HasDerivAt (fun t ↦ (6 * γ - γ ^ 2 - 1) * (M₁ - t) ^ 2)
        ((6 * γ - γ ^ 2 - 1) * (2 * x₀ * (-1))) M₂ := by
      simpa using (((hasDerivAt_pow 2 x₀).comp M₂ hsub).const_mul (6 * γ - γ ^ 2 - 1))
    refine ((h4.add h2).sub_const (2 * (γ - 1))).congr_deriv (by ring)
  have hsqrt_d : HasDerivAt (fun t ↦ Real.sqrt (rad t))
      ((-(8 * γ * (γ - 1) * x₀ ^ 3 + 2 * (6 * γ - γ ^ 2 - 1) * x₀)) /
        (2 * Real.sqrt (shockPostMachRadicand γ x₀))) M₂ :=
    ((Real.hasDerivAt_sqrt hrad.ne').comp M₂ hrad_d).congr_deriv (by ring)
  refine (hnum.div hsqrt_d hsrad.ne').congr_deriv ?_
  rw [shockPostMachDeriv_def]
  have hpow : (shockPostMachRadicand γ x₀) ^ ((3 : ℝ) / 2) =
      shockPostMachRadicand γ x₀ * Real.sqrt (shockPostMachRadicand γ x₀) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hrad, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  change _ = _ / (shockPostMachRadicand γ x₀) ^ ((3 : ℝ) / 2)
  rw [hpow, Real.sq_sqrt hrad.le]; dsimp only [num, rad]
  rw [show M₁ - M₂ = x₀ from rfl, show M₂ = M₁ - x₀ by dsimp [x₀]; ring, sub_sub_cancel]
  have hsq : Real.sqrt (shockPostMachRadicand γ x₀) ^ 2 = shockPostMachRadicand γ x₀ :=
    Real.sq_sqrt hrad.le
  field_simp [hsrad.ne', hrad.ne']; rw [hsq, shockPostMachRadicand_def γ x₀]; ring

/-- Positivity of `shockPostMachDeriv γ M₁ M₂` for $\gamma > 1$, $M_1 \ge 0$, and
$M_1 - M_2 > \sqrt{(\gamma - 1)/(2\gamma)}$. -/
theorem shockPostMachDeriv_pos {γ M₁ M₂ : ℝ} (hγ : 1 < γ) (hM₁ : 0 ≤ M₁)
    (hx : Real.sqrt ((γ - 1) / (2 * γ)) < M₁ - M₂) : 0 < shockPostMachDeriv γ M₁ M₂ := by
  set x := M₁ - M₂
  have hγ0 : 0 < γ := zero_lt_one.trans hγ; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hx0 : 0 < x := (Real.sqrt_nonneg _).trans_lt hx
  have hsq := sq_gt_of_sqrt_lt hγ hx
  have hquad : 0 < (3 * γ - 1) * x ^ 2 + 3 - γ := by
    have h1 : (3 * γ - 1) * ((γ - 1) / (2 * γ)) + 3 - γ = (γ + 1) ^ 2 / (2 * γ) := by
      field_simp [hγ0.ne']; ring
    have h2 : 0 < (γ + 1) ^ 2 / (2 * γ) := by positivity
    nlinarith
  have hden : 0 < (shockPostMachRadicand γ x) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (shockPostMachRadicand_pos hγ hx) _
  have ht1 : 0 < x * ((3 * γ - 1) * x ^ 2 + 3 - γ) := mul_pos hx0 hquad
  have ht2 : 0 ≤ M₁ * (γ - 1) * (γ * x ^ 4 + 1) := by positivity
  rw [shockPostMachDeriv_def]; exact div_pos (by nlinarith) hden

/-- Continuity of `shockPostMach γ M₁` on
$\{M_2 \mid M_2 < M_1 - \sqrt{(\gamma - 1)/(2\gamma)}\}$. -/
theorem continuousOn_shockPostMach {γ : ℝ} (hγ : 1 < γ) (M₁ : ℝ) :
    ContinuousOn (shockPostMach γ M₁) {M₂ : ℝ | M₂ < M₁ - Real.sqrt ((γ - 1) / (2 * γ))} :=
  fun _ hM₂ ↦ (hasDerivAt_shockPostMach hγ (lt_sub_comm.mp hM₂)).continuousAt.continuousWithinAt

/-- Strict monotonicity of `shockPostMach γ M₁` on
$\{M_2 \mid M_2 < M_1 - \sqrt{(\gamma - 1)/(2\gamma)}\}$ for $\gamma > 1$ and $M_1 \ge 0$. -/
theorem strictMonoOn_shockPostMach {γ M₁ : ℝ} (hγ : 1 < γ) (hM₁ : 0 ≤ M₁) :
    StrictMonoOn (shockPostMach γ M₁) {M₂ : ℝ | M₂ < M₁ - Real.sqrt ((γ - 1) / (2 * γ))} := by
  change StrictMonoOn (shockPostMach γ M₁) (Set.Iio (M₁ - Real.sqrt ((γ - 1) / (2 * γ))))
  refine strictMonoOn_of_deriv_pos (convex_Iio _) (continuousOn_shockPostMach hγ M₁) ?_
  intro M₂ hM₂; rw [interior_Iio] at hM₂
  have hx : Real.sqrt ((γ - 1) / (2 * γ)) < M₁ - M₂ := lt_sub_comm.mp hM₂
  rw [(hasDerivAt_shockPostMach hγ hx).deriv]; exact shockPostMachDeriv_pos hγ hM₁ hx

/-- Strict monotonicity of `shockPostMach γ M₁` on $(-\infty, M_1 - 1]$. -/
theorem strictMonoOn_shockPostMach_Iic {γ M₁ : ℝ} (hγ : 1 < γ) (hM₁ : 0 ≤ M₁) :
    StrictMonoOn (shockPostMach γ M₁) (Set.Iic (M₁ - 1)) :=
  (strictMonoOn_shockPostMach hγ hM₁).mono fun _ hM₂ ↦
    lt_of_le_of_lt hM₂ (by linarith [sqrt_sub_one_div_two_mul_lt_one hγ])

/-- Limit of `shockPostMach γ M₁ (M₁ - x)` as $x \to 1$ is $M_1$. -/
theorem tendsto_shockPostMach_sub_one {γ : ℝ} (hγ : 1 < γ) (M₁ : ℝ) :
    Filter.Tendsto (fun x ↦ shockPostMach γ M₁ (M₁ - x)) (nhds 1) (nhds M₁) := by
  have hmem : M₁ - 1 ∈ Set.Iio (M₁ - Real.sqrt ((γ - 1) / (2 * γ))) := by
    change M₁ - 1 < M₁ - Real.sqrt ((γ - 1) / (2 * γ))
    linarith [sqrt_sub_one_div_two_mul_lt_one hγ]
  have hcont := (continuousOn_shockPostMach hγ M₁).continuousAt (isOpen_Iio.mem_nhds hmem)
  have hcomp := hcont.tendsto.comp (tendsto_const_nhds.sub Filter.tendsto_id :
    Filter.Tendsto (fun x : ℝ ↦ M₁ - x) (nhds 1) (nhds (M₁ - 1)))
  rwa [shockPostMach_sub_one (by linarith : -1 < γ)] at hcomp

/-- Asymptotic limit $\lim_{x \to \infty} f_5(\gamma, M_1, M_1 - x) =
-\sqrt{\frac{2}{\gamma(\gamma - 1)}}$ for $\gamma > 1$. -/
theorem tendsto_shockPostMach_sub_atTop {γ : ℝ} (hγ : 1 < γ) (M₁ : ℝ) :
    Filter.Tendsto (fun x ↦ shockPostMach γ M₁ (M₁ - x)) Filter.atTop
      (nhds (-Real.sqrt (2 / (γ * (γ - 1))))) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have heq : ∀ᶠ x : ℝ in Filter.atTop, shockPostMach γ M₁ (M₁ - x) =
      (-2 + (γ + 1) * M₁ * x⁻¹ + 2 * (x ^ 2)⁻¹) /
        Real.sqrt (2 * γ * (γ - 1) + (6 * γ - γ ^ 2 - 1) * (x ^ 2)⁻¹ -
          2 * (γ - 1) * ((x ^ 2) ^ 2)⁻¹) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [shockPostMach_sub_eq, shockPostMachRadicand_def,
      show -2 * x ^ 2 + (γ + 1) * M₁ * x + 2 =
        x ^ 2 * (-2 + (γ + 1) * M₁ * x⁻¹ + 2 * (x ^ 2)⁻¹) by field_simp [hx0.ne'],
      show 2 * γ * (γ - 1) * x ^ 4 + (6 * γ - γ ^ 2 - 1) * x ^ 2 - 2 * (γ - 1) =
        (x ^ 2) ^ 2 * (2 * γ * (γ - 1) + (6 * γ - γ ^ 2 - 1) * (x ^ 2)⁻¹ -
          2 * (γ - 1) * ((x ^ 2) ^ 2)⁻¹) by field_simp [hx0.ne'],
      Real.sqrt_mul (sq_nonneg (x ^ 2)), Real.sqrt_sq (sq_nonneg x)]
    field_simp [(sq_pos_of_pos hx0).ne']
  have hinv1 : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hinv2 : Filter.Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    simpa [inv_pow] using hinv1.pow 2
  have hinv4 : Filter.Tendsto (fun x : ℝ ↦ ((x ^ 2) ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    simpa [inv_pow] using hinv2.pow 2
  have hnum_t : Filter.Tendsto (fun x : ℝ ↦ -2 + (γ + 1) * M₁ * x⁻¹ + 2 * (x ^ 2)⁻¹)
      Filter.atTop (nhds (-2)) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv1)).add
      (tendsto_const_nhds.mul hinv2)
  have hrad_t : Filter.Tendsto (fun x : ℝ ↦ 2 * γ * (γ - 1) + (6 * γ - γ ^ 2 - 1) * (x ^ 2)⁻¹ -
      2 * (γ - 1) * ((x ^ 2) ^ 2)⁻¹) Filter.atTop (nhds (2 * γ * (γ - 1))) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv2)).sub
      (tendsto_const_nhds.mul hinv4)
  have hdiv_t := hnum_t.div (Real.continuous_sqrt.continuousAt.tendsto.comp hrad_t)
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hlim : -2 / Real.sqrt (2 * γ * (γ - 1)) = -Real.sqrt (2 / (γ * (γ - 1))) := by
    have hsq : (2 / Real.sqrt (2 * γ * (γ - 1))) ^ 2 = (Real.sqrt (2 / (γ * (γ - 1)))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hγ0.ne', hγ1.ne']
    rw [neg_div, (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq]
  rw [hlim] at hdiv_t; exact hdiv_t.congr' (heq.mono fun _ h ↦ h.symm)

/-- Strict lower bound $-\sqrt{2 / (\gamma(\gamma - 1))} < f_5(\gamma, M_1, M_2)$ for
$\gamma > 1$, $M_1 \ge 0$, and $M_2 < M_1 - \sqrt{(\gamma - 1)/(2\gamma)}$. -/
theorem neg_sqrt_lt_shockPostMach {γ M₁ M₂ : ℝ} (hγ : 1 < γ) (hM₁ : 0 ≤ M₁)
    (hx : Real.sqrt ((γ - 1) / (2 * γ)) < M₁ - M₂) :
    -Real.sqrt (2 / (γ * (γ - 1))) < shockPostMach γ M₁ M₂ := by
  set x := M₁ - M₂; have hmono := strictMonoOn_shockPostMach hγ hM₁
  have hm₁ : M₁ - (x + 1) ∈ {t : ℝ | t < M₁ - Real.sqrt ((γ - 1) / (2 * γ))} := by
    change M₁ - (x + 1) < M₁ - Real.sqrt ((γ - 1) / (2 * γ)); linarith
  have hm₂ : M₂ ∈ {t : ℝ | t < M₁ - Real.sqrt ((γ - 1) / (2 * γ))} := by
    change M₂ < M₁ - Real.sqrt ((γ - 1) / (2 * γ)); dsimp [x] at hx; linarith
  have hev : ∀ᶠ z : ℝ in Filter.atTop,
      shockPostMach γ M₁ (M₁ - z) ≤ shockPostMach γ M₁ (M₁ - (x + 1)) := by
    refine Filter.eventually_atTop.mpr ⟨x + 1, fun z hz ↦ ?_⟩
    have hmz : M₁ - z ∈ {t : ℝ | t < M₁ - Real.sqrt ((γ - 1) / (2 * γ))} := by
      change M₁ - z < M₁ - Real.sqrt ((γ - 1) / (2 * γ)); linarith
    exact (hmono.le_iff_le hmz hm₁).mpr (by linarith)
  exact (le_of_tendsto_of_tendsto (tendsto_shockPostMach_sub_atTop hγ M₁)
    tendsto_const_nhds hev).trans_lt (hmono hm₁ hm₂ (by dsimp [x]; linarith))

end DerivativeAndLimits

/-! ### 3. Sharp Lax Shock Solvability, Inverse Map `shockMachInv`, and Quartic Equivalence -/

section InversionAndQuartic

private lemma shockPostMach_mem_Ioc {γ M₁ M₂ : ℝ} (hγ : 1 < γ) (hM₁ : 0 ≤ M₁)
    (hM₂ : M₂ ≤ M₁ - 1) :
    shockPostMach γ M₁ M₂ ∈ Set.Ioc (-Real.sqrt (2 / (γ * (γ - 1)))) M₁ :=
  ⟨neg_sqrt_lt_shockPostMach hγ hM₁ ((sqrt_sub_one_div_two_mul_lt_one hγ).trans_le (by linarith)),
    ((strictMonoOn_shockPostMach_Iic hγ hM₁).le_iff_le hM₂ (le_rfl : M₁ - 1 ∈ Set.Iic (M₁ - 1))).mpr
      hM₂ |>.trans_eq (shockPostMach_sub_one (by linarith) M₁)⟩

/-- Sharp Lax shock solvability criterion: for $\gamma > 1$ and $M_1 > 0$, there exists a unique
$M_2 \le M_1 - 1$ solving $f_5(\gamma, M_1, M_2) = M_4$ iff
$-\sqrt{2 / (\gamma(\gamma - 1))} < M_4 \le M_1$. -/
theorem existsUnique_shockPostMach_eq_iff {γ M₁ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁) (M₄ : ℝ) :
    (∃! M₂, M₂ ≤ M₁ - 1 ∧ shockPostMach γ M₁ M₂ = M₄) ↔
      -Real.sqrt (2 / (γ * (γ - 1))) < M₄ ∧ M₄ ≤ M₁ := by
  have hmono_ic := strictMonoOn_shockPostMach_Iic hγ hM₁.le
  constructor
  · rintro ⟨M₂, ⟨hM₂, heq⟩, _⟩; exact heq ▸ shockPostMach_mem_Ioc hγ hM₁.le hM₂
  · rintro ⟨hlow, hhi⟩
    have hex : ∃ M₂ ≤ M₁ - 1, shockPostMach γ M₁ M₂ = M₄ := by
      rcases hhi.eq_or_lt with hEq | hlt
      · exact ⟨M₁ - 1, le_rfl, (shockPostMach_sub_one (by linarith : -1 < γ) M₁).trans hEq.symm⟩
      · obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp
          ((tendsto_shockPostMach_sub_atTop hγ M₁).eventually (eventually_lt_nhds hlow))
        let x₁ := max 1 x₀
        have hcont : ContinuousOn (shockPostMach γ M₁) (Set.Icc (M₁ - x₁) (M₁ - 1)) :=
          (continuousOn_shockPostMach hγ M₁).mono fun t ht ↦ lt_of_le_of_lt ht.2
            (by linarith [sqrt_sub_one_div_two_mul_lt_one hγ])
        obtain ⟨M₂, hM₂_mem, hM₂_eq⟩ := intermediate_value_Icc
          (by linarith [le_max_left 1 x₀]) hcont
          ⟨(hx₀ x₁ (le_max_right 1 x₀)).le,
            by simpa [shockPostMach_sub_one (by linarith : -1 < γ)] using hlt.le⟩
        exact ⟨M₂, hM₂_mem.2, hM₂_eq⟩
    rcases hex with ⟨M₂, hM₂, heq⟩
    exact ⟨M₂, ⟨hM₂, heq⟩, fun M₂' ⟨hM₂', heq'⟩ ↦ hmono_ic.injOn hM₂' hM₂ (heq'.trans heq.symm)⟩

/-- Unique Lax shock normalized shock-speed inverse $f_6(\gamma, M_1, M_4)$ solving
$f_5(\gamma, M_1, M_2) = M_4$ with $M_2 \le M_1 - 1$ whenever $\gamma > 1$, $M_1 > 0$, and
$-\sqrt{2 / (\gamma(\gamma - 1))} < M_4 \le M_1$ (defaulting to $0$ outside the domain). -/
def shockMachInv (γ M₁ M₄ : ℝ) : ℝ :=
  @dite ℝ (1 < γ ∧ 0 < M₁ ∧ -Real.sqrt (2 / (γ * (γ - 1))) < M₄ ∧ M₄ ≤ M₁)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose ((existsUnique_shockPostMach_eq_iff h.1 h.2.1 M₄).mpr h.2.2).exists)
    (fun _ ↦ 0)

theorem shockMachInv_def (γ M₁ M₄ : ℝ) :
    shockMachInv γ M₁ M₄ =
      @dite ℝ (1 < γ ∧ 0 < M₁ ∧ -Real.sqrt (2 / (γ * (γ - 1))) < M₄ ∧ M₄ ≤ M₁)
        (Classical.propDecidable _)
        (fun h ↦
          Classical.choose ((existsUnique_shockPostMach_eq_iff h.1 h.2.1 M₄).mpr h.2.2).exists)
        (fun _ ↦ 0) := rfl

/-- Specification of `shockMachInv`: $f_6(\gamma, M_1, M_4) \le M_1 - 1$ and
$f_5(\gamma, M_1, f_6(\gamma, M_1, M_4)) = M_4$ on the solvable range. -/
theorem shockMachInv_spec {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁)
    (hlow : -Real.sqrt (2 / (γ * (γ - 1))) < M₄) (hhi : M₄ ≤ M₁) :
    shockMachInv γ M₁ M₄ ≤ M₁ - 1 ∧ shockPostMach γ M₁ (shockMachInv γ M₁ M₄) = M₄ := by
  have h : 1 < γ ∧ 0 < M₁ ∧ -Real.sqrt (2 / (γ * (γ - 1))) < M₄ ∧ M₄ ≤ M₁ :=
    ⟨hγ, hM₁, hlow, hhi⟩
  rw [shockMachInv_def]; simp only [h]
  exact Classical.choose_spec ((existsUnique_shockPostMach_eq_iff hγ hM₁ M₄).mpr ⟨hlow, hhi⟩).exists

/-- Lax bound $f_6(\gamma, M_1, M_4) \le M_1 - 1$ on the solvable range. -/
theorem shockMachInv_le_sub_one {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁)
    (hlow : -Real.sqrt (2 / (γ * (γ - 1))) < M₄) (hhi : M₄ ≤ M₁) :
    shockMachInv γ M₁ M₄ ≤ M₁ - 1 :=
  (shockMachInv_spec hγ hM₁ hlow hhi).1

/-- Right-inverse identity $f_5(\gamma, M_1, f_6(\gamma, M_1, M_4)) = M_4$ on the solvable
range. -/
theorem shockPostMach_shockMachInv {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁)
    (hlow : -Real.sqrt (2 / (γ * (γ - 1))) < M₄) (hhi : M₄ ≤ M₁) :
    shockPostMach γ M₁ (shockMachInv γ M₁ M₄) = M₄ :=
  (shockMachInv_spec hγ hM₁ hlow hhi).2

/-- Uniqueness characterization of `shockMachInv`: any $M_2 \le M_1 - 1$ with
$f_5(\gamma, M_1, M_2) = M_4$ equals $f_6(\gamma, M_1, M_4)$. -/
theorem shockMachInv_eq {γ M₁ M₂ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁) (hM₂ : M₂ ≤ M₁ - 1)
    (heq : shockPostMach γ M₁ M₂ = M₄) : shockMachInv γ M₁ M₄ = M₂ := by
  have hrange := heq ▸ shockPostMach_mem_Ioc hγ hM₁.le hM₂
  have hspec := shockMachInv_spec hγ hM₁ hrange.1 hrange.2
  exact (strictMonoOn_shockPostMach_Iic hγ hM₁.le).injOn hspec.1 hM₂ (hspec.2.trans heq.symm)

@[simp, grind =]
theorem shockMachInv_shockPostMach {γ M₁ M₂ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁)
    (hM₂ : M₂ ≤ M₁ - 1) : shockMachInv γ M₁ (shockPostMach γ M₁ M₂) = M₂ :=
  shockMachInv_eq hγ hM₁ hM₂ rfl

/-- Sonic boundary value: when $M_4 = M_1$, $f_6(\gamma, M_1, M_4) = M_1 - 1$. -/
theorem shockMachInv_eq_sub_one_of_eq {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁)
    (h : M₄ = M₁) : shockMachInv γ M₁ M₄ = M₁ - 1 :=
  shockMachInv_eq hγ hM₁ le_rfl ((shockPostMach_sub_one (by linarith : -1 < γ) M₁).trans h.symm)

@[simp, grind =]
theorem shockMachInv_self {γ M₁ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁) :
    shockMachInv γ M₁ M₁ = M₁ - 1 :=
  shockMachInv_eq_sub_one_of_eq hγ hM₁ rfl

/-- Strict monotonicity of $M_4 \mapsto f_6(\gamma, M_1, M_4)$ on
$\bigl(-\sqrt{2 / (\gamma(\gamma - 1))}, M_1\bigr]$. -/
theorem strictMonoOn_shockMachInv_right {γ M₁ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁) :
    StrictMonoOn (shockMachInv γ M₁) (Set.Ioc (-Real.sqrt (2 / (γ * (γ - 1)))) M₁) := by
  intro a ha b hb hab
  have ha_s := shockMachInv_spec hγ hM₁ ha.1 ha.2
  have hb_s := shockMachInv_spec hγ hM₁ hb.1 hb.2
  exact ((strictMonoOn_shockPostMach_Iic hγ hM₁.le).lt_iff_lt ha_s.1 hb_s.1).mp
    (by rw [ha_s.2, hb_s.2]; exact hab)

/-- Continuity of $M_4 \mapsto f_6(\gamma, M_1, M_4)$ on
$\bigl(-\sqrt{2 / (\gamma(\gamma - 1))}, M_1\bigr]$. -/
theorem continuousOn_shockMachInv_right {γ M₁ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁) :
    ContinuousOn (shockMachInv γ M₁) (Set.Ioc (-Real.sqrt (2 / (γ * (γ - 1)))) M₁) := by
  rw [Metric.continuousOn_iff]; intro M₄ hM₄ ε hε
  let M₂₀ := shockMachInv γ M₁ M₄; have hspec := shockMachInv_spec hγ hM₁ hM₄.1 hM₄.2
  have hmono_ic := strictMonoOn_shockPostMach_Iic hγ hM₁.le
  have hmono_inv := strictMonoOn_shockMachInv_right hγ hM₁
  let M₂l := M₂₀ - ε / 2
  have hM₂l_le : M₂l ≤ M₁ - 1 := by dsimp [M₂l, M₂₀]; linarith [hspec.1]
  have hfl : shockPostMach γ M₁ M₂l < M₄ :=
    hspec.2 ▸ hmono_ic hM₂l_le hspec.1 (by dsimp [M₂l, M₂₀]; linarith)
  have hlower : ∀ {M₄' : ℝ}, M₄' ∈ Set.Ioc (-Real.sqrt (2 / (γ * (γ - 1)))) M₁ →
      |M₄' - M₄| < M₄ - shockPostMach γ M₁ M₂l → M₂l < shockMachInv γ M₁ M₄' := by
    intro M₄' hM₄' hd; rw [← shockMachInv_shockPostMach hγ hM₁ hM₂l_le]
    exact hmono_inv (shockPostMach_mem_Ioc hγ hM₁.le hM₂l_le) hM₄' (by linarith [(abs_lt.mp hd).1])
  rcases hM₄.2.eq_or_lt with hEq | hlt_M₁
  · refine ⟨M₄ - shockPostMach γ M₁ M₂l, sub_pos.mpr hfl, fun M₄' hM₄' hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢; have hlt_l := hlower hM₄' hdist
    have hle_r := shockMachInv_le_sub_one hγ hM₁ hM₄'.1 hM₄'.2
    have hM₂₀ : M₂₀ = M₁ - 1 := shockMachInv_eq_sub_one_of_eq hγ hM₁ hEq
    rw [abs_lt]; exact ⟨by dsimp [M₂l] at hlt_l; linarith, by linarith⟩
  · have hM₂₀_lt : M₂₀ < M₁ - 1 := by
      have hhi := shockPostMach_mem_Ioc hγ hM₁.le (le_rfl : M₁ - 1 ≤ M₁ - 1)
      rw [shockPostMach_sub_one (by linarith : -1 < γ) M₁] at hhi
      have h := hmono_inv hM₄ hhi hlt_M₁; rwa [shockMachInv_self hγ hM₁] at h
    let M₂r := min (M₁ - 1) (M₂₀ + ε / 2); have hM₂r_le : M₂r ≤ M₁ - 1 := min_le_left _ _
    have hfr : M₄ < shockPostMach γ M₁ M₂r :=
      hspec.2 ▸ hmono_ic hspec.1 hM₂r_le (lt_min hM₂₀_lt (by dsimp [M₂₀]; linarith))
    refine ⟨min (M₄ - shockPostMach γ M₁ M₂l) (shockPostMach γ M₁ M₂r - M₄),
      lt_min (sub_pos.mpr hfl) (sub_pos.mpr hfr), fun M₄' hM₄' hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlt_l := hlower hM₄' (hdist.trans_le (min_le_left _ _))
    have hlt_r : shockMachInv γ M₁ M₄' < M₂r := by
      rw [← shockMachInv_shockPostMach hγ hM₁ hM₂r_le]
      exact hmono_inv hM₄' (shockPostMach_mem_Ioc hγ hM₁.le hM₂r_le)
        (by linarith [(abs_lt.mp (hdist.trans_le (min_le_right _ _))).2])
    have hM₂r_le' : M₂r ≤ M₂₀ + ε / 2 := min_le_right _ _
    rw [abs_lt]; exact ⟨by dsimp [M₂l] at hlt_l; linarith, by linarith⟩

/-- Continuity of $M_1 \mapsto f_6(\gamma, M_1, M_4)$ on $\{M_1 \mid 0 < M_1 \wedge M_4 \le M_1\}$
for $\gamma > 1$ and $-\sqrt{2 / (\gamma(\gamma - 1))} < M_4$. -/
theorem continuousOn_shockMachInv_left {γ M₄ : ℝ} (hγ : 1 < γ)
    (hlow : -Real.sqrt (2 / (γ * (γ - 1))) < M₄) :
    ContinuousOn (fun M₁ ↦ shockMachInv γ M₁ M₄) {M₁ : ℝ | 0 < M₁ ∧ M₄ ≤ M₁} := by
  have hanti : ∀ {M₁ : ℝ}, 0 ≤ M₁ → StrictAntiOn (fun x ↦ shockPostMach γ M₁ (M₁ - x))
      (Set.Ici 1) := fun {M₁} hM₁ a ha b hb hab ↦ strictMonoOn_shockPostMach_Iic hγ hM₁
        (by change M₁ - b ≤ M₁ - 1; linarith [Set.mem_Ici.mp hb])
        (by change M₁ - a ≤ M₁ - 1; linarith [Set.mem_Ici.mp ha]) (by linarith)
  have hcont_g : ∀ x : ℝ, Continuous (fun M₁ ↦ shockPostMach γ M₁ (M₁ - x)) := fun x ↦ by
    simp_rw [shockPostMach_sub_eq]
    exact ((continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)).add
      continuous_const).div_const _
  rw [Metric.continuousOn_iff]; intro M₁₀ ⟨hM₁₀_pos, hM₁₀_ge⟩ ε hε
  let x₀ := M₁₀ - shockMachInv γ M₁₀ M₄; have hspec₀ := shockMachInv_spec hγ hM₁₀_pos hlow hM₁₀_ge
  have hx₀_ge : 1 ≤ x₀ := by dsimp [x₀]; linarith [hspec₀.1]
  have hg₀ : shockPostMach γ M₁₀ (M₁₀ - x₀) = M₄ := by
    dsimp [x₀]; rw [sub_sub_cancel]; exact hspec₀.2
  let xHi := x₀ + ε / 2; have hxHi_ge : 1 ≤ xHi := by dsimp [xHi]; linarith
  have hltHi : shockPostMach γ M₁₀ (M₁₀ - xHi) < M₄ :=
    hg₀ ▸ hanti hM₁₀_pos.le hx₀_ge hxHi_ge (by dsimp [xHi]; linarith)
  obtain ⟨δ₁, hδ₁, hnear₁⟩ := Metric.continuousAt_iff.mp (hcont_g xHi).continuousAt
    (M₄ - shockPostMach γ M₁₀ (M₁₀ - xHi)) (sub_pos.mpr hltHi)
  have hupper : ∀ {M₁ : ℝ}, 0 < M₁ → M₄ ≤ M₁ → dist M₁ M₁₀ < δ₁ →
      M₁ - shockMachInv γ M₁ M₄ < xHi := by
    intro M₁ hM₁ hM₄ hdist; have hspec := shockMachInv_spec hγ hM₁ hlow hM₄
    have hgx_lt : shockPostMach γ M₁ (M₁ - xHi) < M₄ := by
      have hd := hnear₁ hdist; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    have hx_ge : 1 ≤ M₁ - shockMachInv γ M₁ M₄ := by linarith [hspec.1]
    rw [show M₄ = shockPostMach γ M₁ (M₁ - (M₁ - shockMachInv γ M₁ M₄)) by
      rw [sub_sub_cancel]; exact hspec.2.symm] at hgx_lt
    exact ((hanti hM₁.le).lt_iff_gt hxHi_ge hx_ge).mp hgx_lt
  by_cases hx₀_eq : x₀ = 1
  · refine ⟨min (ε / 2) δ₁, lt_min (half_pos hε) hδ₁, fun M₁ hM₁ hdist ↦ ?_⟩
    have hx_lt := hupper hM₁.1 hM₁.2 (hdist.trans_le (min_le_right _ _))
    have hx_ge : 1 ≤ M₁ - shockMachInv γ M₁ M₄ := by
      linarith [shockMachInv_le_sub_one hγ hM₁.1 hlow hM₁.2]
    have hde := hdist.trans_le (min_le_left _ _); rw [Real.dist_eq] at hde ⊢; rw [abs_lt] at hde ⊢
    dsimp [x₀, xHi] at hx₀_eq hx_lt; constructor <;> linarith
  · let xLo := max 1 (x₀ - ε / 4); have hxLo_ge : 1 ≤ xLo := le_max_left _ _
    have hgtLo : M₄ < shockPostMach γ M₁₀ (M₁₀ - xLo) := hg₀ ▸ hanti hM₁₀_pos.le hxLo_ge hx₀_ge
      (max_lt (lt_of_le_of_ne hx₀_ge (Ne.symm hx₀_eq)) (by linarith))
    obtain ⟨δ₂, hδ₂, hnear₂⟩ := Metric.continuousAt_iff.mp (hcont_g xLo).continuousAt
      (shockPostMach γ M₁₀ (M₁₀ - xLo) - M₄) (sub_pos.mpr hgtLo)
    refine ⟨min (ε / 2) (min δ₁ δ₂), lt_min (half_pos hε) (lt_min hδ₁ hδ₂),
      fun M₁ hM₁ hdist ↦ ?_⟩
    have hx_lt := hupper hM₁.1 hM₁.2 (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hspec := shockMachInv_spec hγ hM₁.1 hlow hM₁.2
    have hx_ge : 1 ≤ M₁ - shockMachInv γ M₁ M₄ := by linarith [hspec.1]
    have hgx_gt : M₄ < shockPostMach γ M₁ (M₁ - xLo) := by
      have hd := hnear₂ (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
    rw [show M₄ = shockPostMach γ M₁ (M₁ - (M₁ - shockMachInv γ M₁ M₄)) by
      rw [sub_sub_cancel]; exact hspec.2.symm] at hgx_gt
    have hx_gt := ((hanti hM₁.1.le).lt_iff_gt hx_ge hxLo_ge).mp hgx_gt
    have hxLo_ge' : x₀ - ε / 4 ≤ xLo := le_max_right _ _
    have hde := hdist.trans_le (min_le_left _ _); rw [Real.dist_eq] at hde ⊢; rw [abs_lt] at hde ⊢
    dsimp [x₀, xHi] at hx_lt hx_gt hxLo_ge'; constructor <;> linarith

private lemma shockMachInv_le_iff_of_le {γ M₁ M₂ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁)
    (hM₂ : M₂ ≤ M₁ - 1) (hlow : -Real.sqrt (2 / (γ * (γ - 1))) < M₄) (hhi : M₄ ≤ M₁) :
    shockMachInv γ M₁ M₄ ≤ M₂ ↔ M₄ ≤ shockPostMach γ M₁ M₂ := by
  have hspec := shockMachInv_spec hγ hM₁ hlow hhi
  nth_rw 2 [← hspec.2]
  exact ((strictMonoOn_shockPostMach_Iic hγ hM₁.le).le_iff_le hspec.1 hM₂).symm

private lemma le_shockMachInv_iff_of_le {γ M₁ M₂ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁)
    (hM₂ : M₂ ≤ M₁ - 1) (hlow : -Real.sqrt (2 / (γ * (γ - 1))) < M₄) (hhi : M₄ ≤ M₁) :
    M₂ ≤ shockMachInv γ M₁ M₄ ↔ shockPostMach γ M₁ M₂ ≤ M₄ := by
  have hspec := shockMachInv_spec hγ hM₁ hlow hhi
  nth_rw 2 [← hspec.2]
  exact ((strictMonoOn_shockPostMach_Iic hγ hM₁.le).le_iff_le hM₂ hspec.1).symm

/-- Strict positivity of `shockMachInv γ M₁ M₄` when $M_1 > 1$ and
$f_5(\gamma, M_1, 0) < M_4 \le M_1$. -/
theorem shockMachInv_pos_of_gt {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 1 < M₁)
    (hgt : shockPostMach γ M₁ 0 < M₄) (hhi : M₄ ≤ M₁) : 0 < shockMachInv γ M₁ M₄ := by
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans hM₁
  have hlow0 : -Real.sqrt (2 / (γ * (γ - 1))) < shockPostMach γ M₁ 0 :=
    neg_sqrt_lt_shockPostMach hγ hM₁_pos.le
      ((sqrt_sub_one_div_two_mul_lt_one hγ).trans (by linarith))
  simpa only [not_le] using (shockMachInv_le_iff_of_le hγ hM₁_pos (by linarith : (0 : ℝ) ≤ M₁ - 1)
    (hlow0.trans hgt) hhi).not.mpr (not_le.mpr hgt)

/-- Nonpositivity characterization $f_6(\gamma, M_1, M_4) \le 0 \iff M_4 \le f_5(\gamma, M_1, 0)$
for $\gamma > 1$ and $M_1 \ge 1$. -/
theorem shockMachInv_le_zero_iff {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 1 ≤ M₁)
    (hlow : -Real.sqrt (2 / (γ * (γ - 1))) < M₄) (hhi : M₄ ≤ M₁) :
    shockMachInv γ M₁ M₄ ≤ 0 ↔ M₄ ≤ shockPostMach γ M₁ 0 :=
  shockMachInv_le_iff_of_le hγ (zero_lt_one.trans_le hM₁) (by linarith) hlow hhi

/-- Nonnegativity characterization $0 \le f_6(\gamma, M_1, M_4) \iff f_5(\gamma, M_1, 0) \le M_4$
for $\gamma > 1$ and $M_1 \ge 1$. -/
theorem shockMachInv_nonneg_iff {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 1 ≤ M₁)
    (hlow : -Real.sqrt (2 / (γ * (γ - 1))) < M₄) (hhi : M₄ ≤ M₁) :
    0 ≤ shockMachInv γ M₁ M₄ ↔ shockPostMach γ M₁ 0 ≤ M₄ :=
  le_shockMachInv_iff_of_le hγ (zero_lt_one.trans_le hM₁) (by linarith) hlow hhi

/-- Strict positivity characterization $0 < f_6(\gamma, M_1, M_4) \iff f_5(\gamma, M_1, 0) < M_4$
for $\gamma > 1$ and $M_1 \ge 1$. -/
theorem shockMachInv_pos_iff {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 1 ≤ M₁)
    (hlow : -Real.sqrt (2 / (γ * (γ - 1))) < M₄) (hhi : M₄ ≤ M₁) :
    0 < shockMachInv γ M₁ M₄ ↔ shockPostMach γ M₁ 0 < M₄ := by
  simpa only [not_le] using (shockMachInv_le_zero_iff hγ hM₁ hlow hhi).not

/-- Strict negativity characterization $f_6(\gamma, M_1, M_4) < 0 \iff M_4 < f_5(\gamma, M_1, 0)$
for $\gamma > 1$ and $M_1 \ge 1$. -/
theorem shockMachInv_lt_zero_iff {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 1 ≤ M₁)
    (hlow : -Real.sqrt (2 / (γ * (γ - 1))) < M₄) (hhi : M₄ ≤ M₁) :
    shockMachInv γ M₁ M₄ < 0 ↔ M₄ < shockPostMach γ M₁ 0 := by
  simpa only [not_le] using (shockMachInv_nonneg_iff hγ hM₁ hlow hhi).not

/-- Zero characterization $f_6(\gamma, M_1, M_4) = 0 \iff M_4 = f_5(\gamma, M_1, 0)$ for
$\gamma > 1$ and $M_1 \ge 1$. -/
theorem shockMachInv_eq_zero_iff {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 1 ≤ M₁)
    (hlow : -Real.sqrt (2 / (γ * (γ - 1))) < M₄) (hhi : M₄ ≤ M₁) :
    shockMachInv γ M₁ M₄ = 0 ↔ M₄ = shockPostMach γ M₁ 0 := by
  rw [le_antisymm_iff, shockMachInv_le_zero_iff hγ hM₁ hlow hhi,
    shockMachInv_nonneg_iff hγ hM₁ hlow hhi, le_antisymm_iff, and_comm]

/-- When $M_1 < 1$, every Lax 1-shock speed satisfies $f_6(\gamma, M_1, M_4) < 0$. -/
theorem shockMachInv_lt_zero_of_lt_one {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁_pos : 0 < M₁)
    (hM₁ : M₁ < 1) (hlow : -Real.sqrt (2 / (γ * (γ - 1))) < M₄) (hhi : M₄ ≤ M₁) :
    shockMachInv γ M₁ M₄ < 0 :=
  lt_of_le_of_lt (shockMachInv_le_sub_one hγ hM₁_pos hlow hhi) (by linarith)

private lemma quartic_eq_sub_sq {γ M₁ M₄ x : ℝ} :
    (4 - 2 * γ * (γ - 1) * M₄ ^ 2) * x ^ 4 + (-4 * (γ + 1) * M₁) * x ^ 3 +
      ((γ + 1) ^ 2 * M₁ ^ 2 - 8 - (6 * γ - γ ^ 2 - 1) * M₄ ^ 2) * x ^ 2 +
      (4 * (γ + 1) * M₁) * x + (4 + 2 * (γ - 1) * M₄ ^ 2) =
      (-2 * x ^ 2 + (γ + 1) * M₁ * x + 2) ^ 2 - M₄ ^ 2 * shockPostMachRadicand γ x := by
  rw [shockPostMachRadicand_def]; ring

/-- Quartic equivalence for $|f_5(\gamma, M_1, M_1 - x)| = M_4$ on $x \ge 1$, $M_4 \ge 0$,
$\gamma > 1$. -/
theorem abs_shockPostMach_eq_iff_quartic {γ M₁ M₄ x : ℝ} (hγ : 1 < γ) (hx : 1 ≤ x)
    (hM₄ : 0 ≤ M₄) :
    |shockPostMach γ M₁ (M₁ - x)| = M₄ ↔
      (4 - 2 * γ * (γ - 1) * M₄ ^ 2) * x ^ 4 + (-4 * (γ + 1) * M₁) * x ^ 3 +
        ((γ + 1) ^ 2 * M₁ ^ 2 - 8 - (6 * γ - γ ^ 2 - 1) * M₄ ^ 2) * x ^ 2 +
        (4 * (γ + 1) * M₁) * x + (4 + 2 * (γ - 1) * M₄ ^ 2) = 0 := by
  have hrad := shockPostMachRadicand_pos_of_one_le hγ hx
  have hsrad : 0 < Real.sqrt (shockPostMachRadicand γ x) := Real.sqrt_pos.mpr hrad
  rw [shockPostMach_sub_eq, abs_div, abs_of_pos hsrad, div_eq_iff hsrad.ne',
    quartic_eq_sub_sq, sub_eq_zero]
  constructor
  · intro h; calc (-2 * x ^ 2 + (γ + 1) * M₁ * x + 2) ^ 2
        = |-2 * x ^ 2 + (γ + 1) * M₁ * x + 2| ^ 2 := (sq_abs _).symm
      _ = (M₄ * Real.sqrt (shockPostMachRadicand γ x)) ^ 2 := by rw [h]
      _ = M₄ ^ 2 * shockPostMachRadicand γ x := by rw [mul_pow, Real.sq_sqrt hrad.le]
  · intro h
    have hsq : |-2 * x ^ 2 + (γ + 1) * M₁ * x + 2| ^ 2 =
        (M₄ * Real.sqrt (shockPostMachRadicand γ x)) ^ 2 := by
      rw [sq_abs, h, mul_pow, Real.sq_sqrt hrad.le]
    exact (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg hM₄ hsrad.le)).mp hsq

/-- Sharp quartic equivalence for $f_5(\gamma, M_1, M_1 - x) = M_4$ on $x \ge 1$, $M_4 \ge 0$,
$\gamma > 1$: equivalent to the quartic equation with $0 \le -2x^2 + (\gamma + 1) M_1 x + 2$. -/
theorem shockPostMach_eq_iff_quartic {γ M₁ M₄ x : ℝ} (hγ : 1 < γ) (hx : 1 ≤ x)
    (hM₄ : 0 ≤ M₄) :
    shockPostMach γ M₁ (M₁ - x) = M₄ ↔
      ((4 - 2 * γ * (γ - 1) * M₄ ^ 2) * x ^ 4 + (-4 * (γ + 1) * M₁) * x ^ 3 +
        ((γ + 1) ^ 2 * M₁ ^ 2 - 8 - (6 * γ - γ ^ 2 - 1) * M₄ ^ 2) * x ^ 2 +
        (4 * (γ + 1) * M₁) * x + (4 + 2 * (γ - 1) * M₄ ^ 2) = 0 ∧
        0 ≤ -2 * x ^ 2 + (γ + 1) * M₁ * x + 2) := by
  have hsrad : 0 < Real.sqrt (shockPostMachRadicand γ x) :=
    Real.sqrt_pos.mpr (shockPostMachRadicand_pos_of_one_le hγ hx)
  constructor
  · intro heq
    have hq := (abs_shockPostMach_eq_iff_quartic hγ hx hM₄).mp (by rw [heq, abs_of_nonneg hM₄])
    rw [shockPostMach_sub_eq, div_eq_iff hsrad.ne'] at heq
    exact ⟨hq, heq ▸ mul_nonneg hM₄ hsrad.le⟩
  · rintro ⟨hq, hnum⟩
    have habs := (abs_shockPostMach_eq_iff_quartic hγ hx hM₄).mpr hq
    rw [shockPostMach_sub_eq, abs_div, abs_of_pos hsrad, abs_of_nonneg hnum] at habs
    rwa [shockPostMach_sub_eq]

/-- For $0 \le M_4 \le M_1$, $x = M_1 - f_6(\gamma, M_1, M_4) \ge 1$ satisfies the quartic
equation $A x^4 + B x^3 + C x^2 + D x + E = 0$. -/
theorem shockMachInv_quartic_eq {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁)
    (hM₄ : 0 ≤ M₄) (hhi : M₄ ≤ M₁) :
    let x := M₁ - shockMachInv γ M₁ M₄
    (4 - 2 * γ * (γ - 1) * M₄ ^ 2) * x ^ 4 + (-4 * (γ + 1) * M₁) * x ^ 3 +
      ((γ + 1) ^ 2 * M₁ ^ 2 - 8 - (6 * γ - γ ^ 2 - 1) * M₄ ^ 2) * x ^ 2 +
      (4 * (γ + 1) * M₁) * x + (4 + 2 * (γ - 1) * M₄ ^ 2) = 0 := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hspec := shockMachInv_spec hγ hM₁
    (lt_of_lt_of_le (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity))) hM₄) hhi
  exact ((shockPostMach_eq_iff_quartic hγ (by linarith [hspec.1]) hM₄).mp
    (by rw [sub_sub_cancel]; exact hspec.2)).1

/-- Unique root characterization of $x = M_1 - f_6(\gamma, M_1, M_4)$ in $[1, \infty)$ for the
quartic equation together with the sign condition $0 \le -2x^2 + (\gamma + 1)M_1 x + 2$. -/
theorem existsUnique_shockMachInv_quartic_root {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁)
    (hM₄ : 0 ≤ M₄) (hhi : M₄ ≤ M₁) :
    ∃! x : ℝ, 1 ≤ x ∧ 0 ≤ -2 * x ^ 2 + (γ + 1) * M₁ * x + 2 ∧
      (4 - 2 * γ * (γ - 1) * M₄ ^ 2) * x ^ 4 + (-4 * (γ + 1) * M₁) * x ^ 3 +
        ((γ + 1) ^ 2 * M₁ ^ 2 - 8 - (6 * γ - γ ^ 2 - 1) * M₄ ^ 2) * x ^ 2 +
        (4 * (γ + 1) * M₁) * x + (4 + 2 * (γ - 1) * M₄ ^ 2) = 0 := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hspec := shockMachInv_spec hγ hM₁
    (lt_of_lt_of_le (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity))) hM₄) hhi
  let x₀ := M₁ - shockMachInv γ M₁ M₄
  have hx₀ : 1 ≤ x₀ := by dsimp [x₀]; linarith [hspec.1]
  have hq₀ := (shockPostMach_eq_iff_quartic hγ hx₀ hM₄).mp
    (by dsimp [x₀]; rw [sub_sub_cancel]; exact hspec.2)
  refine ⟨x₀, ⟨hx₀, hq₀.2, hq₀.1⟩, fun x ⟨hx, hnum, hq⟩ ↦ ?_⟩
  have hM₂ := shockMachInv_eq hγ hM₁ (by linarith)
    ((shockPostMach_eq_iff_quartic hγ hx hM₄).mpr ⟨hq, hnum⟩)
  dsimp [x₀]; linarith

/-- When $M_4 = 0$ or $M_4 \ge \sqrt{2 / (\gamma(\gamma - 1))}$ (with $M_4 \le M_1$),
$x = M_1 - f_6(\gamma, M_1, M_4)$ is the unique root in $[1, \infty)$ of the quartic without an
extra sign side condition. -/
theorem existsUnique_quartic_root_of_ge {γ M₁ M₄ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁)
    (hM₄ : 0 ≤ M₄) (hhi : M₄ ≤ M₁) (hcase : M₄ = 0 ∨ Real.sqrt (2 / (γ * (γ - 1))) ≤ M₄) :
    ∃! x : ℝ, 1 ≤ x ∧
      (4 - 2 * γ * (γ - 1) * M₄ ^ 2) * x ^ 4 + (-4 * (γ + 1) * M₁) * x ^ 3 +
        ((γ + 1) ^ 2 * M₁ ^ 2 - 8 - (6 * γ - γ ^ 2 - 1) * M₄ ^ 2) * x ^ 2 +
        (4 * (γ + 1) * M₁) * x + (4 + 2 * (γ - 1) * M₄ ^ 2) = 0 := by
  obtain ⟨x₀, ⟨hx₀, _, hq₀⟩, huniq⟩ := existsUnique_shockMachInv_quartic_root hγ hM₁ hM₄ hhi
  refine ⟨x₀, ⟨hx₀, hq₀⟩, fun x ⟨hx, hq⟩ ↦ ?_⟩
  have habs := (abs_shockPostMach_eq_iff_quartic hγ hx hM₄).mpr hq
  have hsrad : 0 < Real.sqrt (shockPostMachRadicand γ x) :=
    Real.sqrt_pos.mpr (shockPostMachRadicand_pos_of_one_le hγ hx)
  have hnum : 0 ≤ -2 * x ^ 2 + (γ + 1) * M₁ * x + 2 := by
    rcases hcase with rfl | hge
    · have h0 := abs_eq_zero.mp habs
      rw [shockPostMach_sub_eq, div_eq_zero_iff] at h0; rw [h0.resolve_right hsrad.ne']
    · have hlt := neg_sqrt_lt_shockPostMach hγ hM₁.le
        (by rw [sub_sub_cancel]; exact (sqrt_sub_one_div_two_mul_lt_one hγ).trans_le hx)
      rcases (abs_eq hM₄).mp habs with heq | hneg
      · rw [shockPostMach_sub_eq, div_eq_iff hsrad.ne'] at heq
        exact heq ▸ mul_nonneg hM₄ hsrad.le
      · exfalso; linarith
  exact huniq x ⟨hx, hnum, hq⟩

end InversionAndQuartic

/-! ### 4. Ratio Positivity, Bounds, Continuity, and Monotonicity -/

section RatioBoundsAndMonotonicity

/-- Density ratio compression bound $f_1(\gamma, M_1, M_2) \ge 1$ for $\gamma > 1$,
$M_2 \le M_1 - 1$. -/
theorem one_le_shockDensityRatio {γ M₁ M₂ : ℝ} (hγ : 1 < γ) (hx : M₂ ≤ M₁ - 1) :
    1 ≤ shockDensityRatio' γ M₁ M₂ := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hx1 : 1 ≤ M₁ - M₂ := by linarith
  have hsq : 1 ≤ (M₁ - M₂) ^ 2 := by nlinarith
  rw [shockDensityRatio_def', one_le_div (by positivity)]; nlinarith

/-- Pressure ratio compression bound $f_2(\gamma, M_1, M_2) \ge 1$ for $\gamma > 1$,
$M_2 \le M_1 - 1$. -/
theorem one_le_shockPressureRatio {γ M₁ M₂ : ℝ} (hγ : 1 < γ) (hx : M₂ ≤ M₁ - 1) :
    1 ≤ shockPressureRatio γ M₁ M₂ := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ; have hγp : 0 < γ + 1 := by linarith
  have hx1 : 1 ≤ M₁ - M₂ := by linarith
  have hsq : 1 ≤ (M₁ - M₂) ^ 2 := by nlinarith
  rw [shockPressureRatio_def, one_le_div hγp]; nlinarith

/-- Positivity of relative velocity ratio $f_3(\gamma, M_1, M_2) > 0$ for $\gamma > 1$,
$M_2 \le M_1 - 1$. -/
theorem shockRelVelRatio_pos {γ M₁ M₂ : ℝ} (hγ : 1 < γ) (hx : M₂ ≤ M₁ - 1) :
    0 < shockRelVelRatio γ M₁ M₂ := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  have hx0 : 0 < M₁ - M₂ := by linarith
  rw [shockRelVelRatio_def]; positivity

/-- Upper bound $f_3(\gamma, M_1, M_2) \le 1$ for $\gamma > 1$ and $M_2 \le M_1 - 1$. -/
theorem shockRelVelRatio_le_one {γ M₁ M₂ : ℝ} (hγ : 1 < γ) (hx : M₂ ≤ M₁ - 1) :
    shockRelVelRatio γ M₁ M₂ ≤ 1 := by
  have hγp : 0 < γ + 1 := by linarith
  have hx1 : 1 ≤ M₁ - M₂ := by linarith
  have hx0 : 0 < M₁ - M₂ := by linarith
  have hsq : 1 ≤ (M₁ - M₂) ^ 2 := by nlinarith
  rw [shockRelVelRatio_def, div_le_one (by positivity)]; nlinarith

/-- Positivity of lab-frame velocity ratio $f_4(\gamma, M_1, M_2) > 0$ for $\gamma > 1$,
$M_1 > 0$, and $0 \le M_2 \le M_1 - 1$. -/
theorem shockVelRatio_pos {γ M₁ M₂ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁) (hM₂ : 0 ≤ M₂)
    (hx : M₂ ≤ M₁ - 1) : 0 < shockVelRatio γ M₁ M₂ := by
  have hf3_pos := shockRelVelRatio_pos hγ hx
  have hterm : 0 ≤ (M₂ / M₁) * (1 - shockRelVelRatio γ M₁ M₂) :=
    mul_nonneg (div_nonneg hM₂ hM₁.le) (sub_nonneg.mpr (shockRelVelRatio_le_one hγ hx))
  rw [shockVelRatio_def]; linarith

/-- Sign equivalence $f_4(\gamma, M_1, M_2) > 0 \iff f_5(\gamma, M_1, M_2) > 0$ for
$\gamma > 1$, $M_1 > 0$, $M_2 \le M_1 - 1$. -/
theorem shockVelRatio_pos_iff_shockPostMach_pos {γ M₁ M₂ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁)
    (hx : M₂ ≤ M₁ - 1) : 0 < shockVelRatio γ M₁ M₂ ↔ 0 < shockPostMach γ M₁ M₂ := by
  have hγp : 0 < γ + 1 := by linarith
  have hx0 : 0 < M₁ - M₂ := by linarith
  have hsrad : 0 < Real.sqrt (shockPostMachRadicand γ (M₁ - M₂)) :=
    Real.sqrt_pos.mpr (shockPostMachRadicand_pos_of_one_le hγ (by linarith))
  have hden : 0 < (γ + 1) * M₁ * (M₁ - M₂) := by positivity
  have heq : shockVelRatio γ M₁ M₂ =
      (((γ - 1) * M₁ + 2 * M₂) * (M₁ - M₂) + 2) / ((γ + 1) * M₁ * (M₁ - M₂)) := by
    have h := shockVelRatio_sub_eq hγp.ne' hM₁.ne' hx0.ne'
    rw [show M₁ - (M₁ - M₂) = M₂ by ring] at h; rw [h]; ring_nf
  rw [heq, shockPostMach_def, div_pos_iff_of_pos_right hden, div_pos_iff_of_pos_right hsrad]

/-- Upper bound $f_4(\gamma, M_1, M_2) \le 1$ for $\gamma > 1$, $M_1 > 0$, and $M_2 \le M_1 - 1$. -/
theorem shockVelRatio_le_one {γ M₁ M₂ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁) (hx : M₂ ≤ M₁ - 1) :
    shockVelRatio γ M₁ M₂ ≤ 1 := by
  have hf3_le := shockRelVelRatio_le_one hγ hx
  have hM₂_lt : M₂ / M₁ < 1 := (div_lt_one hM₁).mpr (by linarith)
  rw [shockVelRatio_def]; nlinarith

/-- Strict antitonicity of $M_2 \mapsto f_2(\gamma, M_1, M_2)$ on $(-\infty, M_1]$ for
$\gamma > 1$. -/
theorem strictAntiOn_shockPressureRatio_Iic {γ : ℝ} (hγ : 1 < γ) (M₁ : ℝ) :
    StrictAntiOn (shockPressureRatio γ M₁) (Set.Iic M₁) := by
  intro a ha b hb hab
  have hγ0 : 0 < γ := zero_lt_one.trans hγ; have hγp : 0 < γ + 1 := by linarith
  have ha0 : 0 ≤ M₁ - a := sub_nonneg.mpr ha; have hb0 : 0 ≤ M₁ - b := sub_nonneg.mpr hb
  have hsq : (M₁ - b) ^ 2 < (M₁ - a) ^ 2 := by nlinarith
  rw [shockPressureRatio_def, shockPressureRatio_def]
  exact div_lt_div_of_pos_right (by nlinarith) hγp

/-- Strict antitonicity of $M_2 \mapsto f_2(\gamma, M_1, M_2)$ on $(-\infty, M_1 - 1]$ for
$\gamma > 1$. -/
theorem strictAntiOn_shockPressureRatio_M₂ {γ : ℝ} (hγ : 1 < γ) (M₁ : ℝ) :
    StrictAntiOn (shockPressureRatio γ M₁) (Set.Iic (M₁ - 1)) :=
  (strictAntiOn_shockPressureRatio_Iic hγ M₁).mono (Set.Iic_subset_Iic.mpr (by linarith))

/-- Strict monotonicity of $M_2 \mapsto f_4(\gamma, M_1, M_2)$ on $(-\infty, M_1)$ for
$\gamma > 1$, $M_1 > 0$. -/
theorem strictMonoOn_shockVelRatio_Iio {γ M₁ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁) :
    StrictMonoOn (shockVelRatio γ M₁) (Set.Iio M₁) := by
  intro a ha b hb hab
  have hγp : 0 < γ + 1 := by linarith
  have hxa : 0 < M₁ - a := sub_pos.mpr ha; have hxb : 0 < M₁ - b := sub_pos.mpr hb
  have heq : ∀ c : ℝ, c < M₁ → shockVelRatio γ M₁ c =
      1 - 2 * ((M₁ - c) - (M₁ - c)⁻¹) / ((γ + 1) * M₁) := fun c hc ↦ by
    have hxc : M₁ - c ≠ 0 := (sub_pos.mpr hc).ne'
    have h := shockVelRatio_sub_eq hγp.ne' hM₁.ne' hxc
    rw [show M₁ - (M₁ - c) = c by ring] at h; rw [h]; field_simp [hγp.ne', hM₁.ne', hxc]; ring
  have hinv : (M₁ - a)⁻¹ < (M₁ - b)⁻¹ := (inv_lt_inv₀ hxa hxb).mpr (sub_lt_sub_left hab M₁)
  rw [heq a ha, heq b hb]
  have hdiv := div_lt_div_of_pos_right (by linarith : 2 * ((M₁ - b) - (M₁ - b)⁻¹) <
    2 * ((M₁ - a) - (M₁ - a)⁻¹)) (by positivity : 0 < (γ + 1) * M₁)
  linarith

/-- Strict monotonicity of $M_2 \mapsto f_4(\gamma, M_1, M_2)$ on $(-\infty, M_1 - 1]$ for
$\gamma > 1$, $M_1 > 0$. -/
theorem strictMonoOn_shockVelRatio_M₂ {γ M₁ : ℝ} (hγ : 1 < γ) (hM₁ : 0 < M₁) :
    StrictMonoOn (shockVelRatio γ M₁) (Set.Iic (M₁ - 1)) :=
  (strictMonoOn_shockVelRatio_Iio hγ hM₁).mono (Set.Iic_subset_Iio.mpr (by linarith))

/-- Continuity of $M_2 \mapsto f_2(\gamma, M_1, M_2)$ on $(-\infty, M_1 - 1]$. -/
theorem continuousOn_shockPressureRatio {γ : ℝ} (M₁ : ℝ) :
    ContinuousOn (shockPressureRatio γ M₁) (Set.Iic (M₁ - 1)) := by
  rw [show shockPressureRatio γ M₁ = fun M₂ ↦ (2 * γ * (M₁ - M₂) ^ 2 - γ + 1) / (γ + 1) from
    funext fun M₂ ↦ shockPressureRatio_def γ M₁ M₂]
  exact (((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).sub
    continuous_const).add continuous_const).div_const _ |>.continuousOn

/-- Continuity of $M_2 \mapsto f_4(\gamma, M_1, M_2)$ on $(-\infty, M_1 - 1]$ for $\gamma > 1$. -/
theorem continuousOn_shockVelRatio {γ : ℝ} (hγ : 1 < γ) (M₁ : ℝ) :
    ContinuousOn (shockVelRatio γ M₁) (Set.Iic (M₁ - 1)) := by
  have hγp : 0 < γ + 1 := by linarith
  have hf3 : ContinuousOn (shockRelVelRatio γ M₁) (Set.Iic (M₁ - 1)) := by
    rw [show shockRelVelRatio γ M₁ =
      fun M₂ ↦ ((γ - 1) * (M₁ - M₂) ^ 2 + 2) / ((γ + 1) * (M₁ - M₂) ^ 2) from
      funext fun M₂ ↦ shockRelVelRatio_def γ M₁ M₂]
    refine ContinuousOn.div
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).add
        continuous_const).continuousOn
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn ?_
    intro M₂ hM₂; have hx : 1 ≤ M₁ - M₂ := by linarith [hM₂.out]
    exact (by positivity : 0 < (γ + 1) * (M₁ - M₂) ^ 2).ne'
  rw [show shockVelRatio γ M₁ =
    fun M₂ ↦ shockRelVelRatio γ M₁ M₂ + (M₂ / M₁) * (1 - shockRelVelRatio γ M₁ M₂) from
    funext fun M₂ ↦ shockVelRatio_def γ M₁ M₂]
  exact hf3.add ((continuous_id.div_const M₁).continuousOn.mul (continuousOn_const.sub hf3))

end RatioBoundsAndMonotonicity

/-! ### 5. `IsOneShock` Mach-Ratio and Reverse Mach Bridges -/

section IsOneShockBridge

private lemma jumpRH_prandtl_eq {γ s : ℝ} {sL sR : PrimState} (hL : IsPrimAdmissible γ sL)
    (hR : IsPrimAdmissible γ sR) (hrh : IsJumpRH γ s sL sR) (hvL : 0 < sL.u - s)
    (hvR : 0 < sR.u - s) (hne : sL.u ≠ sR.u) :
    sR.rho * (sR.u - s) = sL.rho * (sL.u - s) ∧
      sR.p - sL.p = sL.rho * (sL.u - s) * ((sL.u - s) - (sR.u - s)) ∧
      (γ + 1) * (sL.u - s) * (sR.u - s) =
        (γ - 1) * (sL.u - s) ^ 2 + 2 * sL.soundSpeed γ ^ 2 := by
  rcases (isPrimAdmissible_iff γ sL).mp hL with ⟨hγ, hρL, hpL⟩
  rcases (isPrimAdmissible_iff γ sR).mp hR with ⟨_, hρR, hpR⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  set aL := sL.soundSpeed γ; set aR := sR.soundSpeed γ
  set vL := sL.u - s; set vR := sR.u - s
  have haL_sq := sL.soundSpeed_sq hγ0.le hρL hpL.le
  have haR_sq := sR.soundSpeed_sq hγ0.le hρR hpR.le
  rw [isJumpRH_iff_components] at hrh; rcases hrh with ⟨hmass, hmom, hener⟩
  have hmass_v : sR.rho * vR = sL.rho * vL := by dsimp [vL, vR]; linarith
  have hmom_v : sR.rho * vR ^ 2 + sR.p = sL.rho * vL ^ 2 + sL.p := by
    have hcomb : (sR.rho * vR ^ 2 + sR.p) - (sL.rho * vL ^ 2 + sL.p) =
        ((sR.rho * sR.u ^ 2 + sR.p) - (sL.rho * sL.u ^ 2 + sL.p) -
          s * (sR.rho * sR.u - sL.rho * sL.u)) -
          s * ((sR.rho * sR.u - sL.rho * sL.u) - s * (sR.rho - sL.rho)) := by dsimp [vL, vR]; ring
    rw [hmom, hmass] at hcomb; linarith
  have hp_diff : sR.p - sL.p = sL.rho * vL * (vL - vR) := by
    calc sR.p - sL.p = sL.rho * vL ^ 2 - (sR.rho * vR) * vR := by linarith
      _ = sL.rho * vL ^ 2 - (sL.rho * vL) * vR := by rw [hmass_v]
      _ = sL.rho * vL * (vL - vR) := by ring
  have hener_v : (γ * sR.p / (γ - 1) + sR.rho * vR ^ 2 / 2) * vR =
      (γ * sL.p / (γ - 1) + sL.rho * vL ^ 2 / 2) * vL := by
    have hER : (sR.p / (γ - 1) + sR.rho * sR.u ^ 2 / 2 + sR.p) * sR.u -
        s * (sR.p / (γ - 1) + sR.rho * sR.u ^ 2 / 2) =
        (γ * sR.p / (γ - 1) + sR.rho * vR ^ 2 / 2) * vR + s * (sR.rho * vR ^ 2 + sR.p) +
          (s ^ 2 / 2) * (sR.rho * vR) := by dsimp [vR]; field_simp [hγ1.ne']; ring
    have hEL : (sL.p / (γ - 1) + sL.rho * sL.u ^ 2 / 2 + sL.p) * sL.u -
        s * (sL.p / (γ - 1) + sL.rho * sL.u ^ 2 / 2) =
        (γ * sL.p / (γ - 1) + sL.rho * vL ^ 2 / 2) * vL + s * (sR.rho * vR ^ 2 + sR.p) +
          (s ^ 2 / 2) * (sR.rho * vR) := by
      rw [hmom_v, hmass_v]; dsimp [vL]; field_simp [hγ1.ne']; ring
    linarith
  have hbernoulli : vR ^ 2 + 2 * aR ^ 2 / (γ - 1) = vL ^ 2 + 2 * aL ^ 2 / (γ - 1) := by
    rw [haL_sq, haR_sq]
    have hdiv : (γ * sR.p / (γ - 1) + sR.rho * vR ^ 2 / 2) * vR / (sR.rho * vR) =
        (γ * sL.p / (γ - 1) + sL.rho * vL ^ 2 / 2) * vL / (sL.rho * vL) := by rw [hener_v, hmass_v]
    field_simp [hρR.ne', hρL.ne', hvR.ne', hvL.ne', hγ1.ne'] at hdiv ⊢; linarith
  have hquad : (vR - vL) * ((γ + 1) * vL * vR - ((γ - 1) * vL ^ 2 + 2 * aL ^ 2)) = 0 := by
    have haR_elim : aR ^ 2 = aL ^ 2 * vR / vL + γ * vR * (vL - vR) := by
      rw [haR_sq, haL_sq, show sR.p = sL.p + sL.rho * vL * (vL - vR) by linarith,
        show sR.rho = sL.rho * vL / vR from (eq_div_iff hvR.ne').mpr hmass_v]
      field_simp [hρL.ne', hvL.ne', hvR.ne']
    rw [haR_elim] at hbernoulli
    have hmul := congrArg (fun t ↦ ((γ - 1) * vL) * t) hbernoulli
    field_simp [hγ1.ne', hvL.ne'] at hmul; linarith
  have hv_ne : vR - vL ≠ 0 := fun hdiff ↦ hne (by dsimp [vL, vR] at hdiff; linarith)
  exact ⟨hmass_v, hp_diff, by linarith [(mul_eq_zero.mp hquad).resolve_left hv_ne]⟩

private lemma jumpRH_ratios_of_pos {γ s : ℝ} {sL sR : PrimState} (hL : IsPrimAdmissible γ sL)
    (hR : IsPrimAdmissible γ sR) (hrh : IsJumpRH γ s sL sR) (hvL : 0 < sL.u - s)
    (hvR : 0 < sR.u - s) (hne : sL.u ≠ sR.u) (huL : 0 < sL.u) :
    let ML := sL.mach γ; let M_SL := s / sL.soundSpeed γ
    sR.rho / sL.rho = shockDensityRatio' γ ML M_SL ∧
      sR.p / sL.p = shockPressureRatio γ ML M_SL ∧
      (sR.u - s) / (sL.u - s) = shockRelVelRatio γ ML M_SL ∧
      sR.u / sL.u = shockVelRatio γ ML M_SL ∧
      sR.soundSpeed γ / sL.soundSpeed γ =
        Real.sqrt (shockPressureRatio γ ML M_SL) / Real.sqrt (shockDensityRatio' γ ML M_SL) ∧
      sR.signedMach γ = shockPostMach γ ML M_SL := by
  obtain ⟨hmass_v, hp_diff, hprandtl⟩ := jumpRH_prandtl_eq hL hR hrh hvL hvR hne
  rcases (isPrimAdmissible_iff γ sL).mp hL with ⟨hγ, hρL, hpL⟩
  rcases (isPrimAdmissible_iff γ sR).mp hR with ⟨_, hρR, hpR⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ; have hγp : 0 < γ + 1 := by linarith
  let aL := sL.soundSpeed γ; let aR := sR.soundSpeed γ
  let vL := sL.u - s; let vR := sR.u - s
  have haL : 0 < aL := sL.soundSpeed_pos hγ0 hρL hpL
  have haR : 0 < aR := sR.soundSpeed_pos hγ0 hρR hpR
  have haL_sq : aL ^ 2 = γ * sL.p / sL.rho := sL.soundSpeed_sq hγ0.le hρL hpL.le
  have haR_sq : aR ^ 2 = γ * sR.p / sR.rho := sR.soundSpeed_sq hγ0.le hρR hpR.le
  have hvL0 : vL ≠ 0 := hvL.ne'; have hvR0 : vR ≠ 0 := hvR.ne'
  let ML := sL.mach γ; let M_SL := s / aL; let x := ML - M_SL
  have hML : ML = sL.u / aL := by dsimp [ML]; rw [PrimState.mach_def, abs_of_pos huL]
  have hx_eq : x = vL / aL := by dsimp [x, M_SL, vL]; rw [hML]; ring
  have hx_pos : 0 < x := by rw [hx_eq]; exact div_pos hvL haL
  have hvL_eq : vL = x * aL := by rw [hx_eq]; field_simp [haL.ne']
  change sR.rho * vR = sL.rho * vL at hmass_v
  change sR.p - sL.p = sL.rho * vL * (vL - vR) at hp_diff
  change (γ + 1) * vL * vR = (γ - 1) * vL ^ 2 + 2 * aL ^ 2 at hprandtl
  have hf3 : vR / vL = shockRelVelRatio γ ML M_SL := by
    rw [shockRelVelRatio_def]
    change _ = ((γ - 1) * x ^ 2 + 2) / ((γ + 1) * x ^ 2)
    rw [div_eq_div_iff hvL0 (by positivity)]
    calc vR * ((γ + 1) * x ^ 2) = ((γ + 1) * vL * vR) * x / aL := by
          rw [hvL_eq]; field_simp [haL.ne']
      _ = ((γ - 1) * (x * aL) ^ 2 + 2 * aL ^ 2) * x / aL := by rw [hprandtl, hvL_eq]
      _ = ((γ - 1) * x ^ 2 + 2) * vL := by rw [hvL_eq]; field_simp [haL.ne']
  have hf1 : sR.rho / sL.rho = shockDensityRatio' γ ML M_SL := by
    have hρ_v : sR.rho / sL.rho = vL / vR := by
      rw [div_eq_div_iff hρL.ne' hvR0, mul_comm vL sL.rho]; exact hmass_v
    rw [hρ_v, show vL / vR = (vR / vL)⁻¹ by field_simp [hvL0, hvR0], hf3,
      shockRelVelRatio_def, shockDensityRatio_def', inv_div]
  have hf2 : sR.p / sL.p = shockPressureRatio γ ML M_SL := by
    have hρa : sL.rho * aL ^ 2 = γ * sL.p := by rw [haL_sq]; field_simp [hρL.ne']
    have hp_eq : sR.p / sL.p = 1 + (sL.rho * vL ^ 2 / sL.p) * (1 - vR / vL) := by
      have hdiff : sR.p - sL.p = sL.rho * vL ^ 2 * (1 - vR / vL) := by
        rw [hp_diff]; field_simp [hvL0]
      rw [show sR.p / sL.p = 1 + (sR.p - sL.p) / sL.p by field_simp [hpL.ne']; ring, hdiff]
      ring
    have hrv : sL.rho * vL ^ 2 / sL.p = γ * x ^ 2 := by
      rw [hvL_eq, mul_pow, show sL.rho * (x ^ 2 * aL ^ 2) = x ^ 2 * (sL.rho * aL ^ 2) by ring, hρa]
      field_simp [hpL.ne']
    rw [hp_eq, hrv, hf3, shockRelVelRatio_def, shockPressureRatio_def]
    change 1 + γ * x ^ 2 * (1 - ((γ - 1) * x ^ 2 + 2) / ((γ + 1) * x ^ 2)) = _
    field_simp [hγp.ne', hx_pos.ne']; ring
  have hf4 : sR.u / sL.u = shockVelRatio γ ML M_SL := by
    have hu_eq : sR.u / sL.u = (vR / vL) + (s / sL.u) * (1 - vR / vL) := by
      dsimp [vL, vR]; field_simp [huL.ne', hvL0]; ring
    rw [hu_eq, show s / sL.u = M_SL / ML by rw [hML]; dsimp [M_SL]; field_simp [haL.ne', huL.ne'],
      hf3, shockVelRatio_def]
  have hf1_pos : 0 < shockDensityRatio' γ ML M_SL := hf1 ▸ div_pos hρR hρL
  have hf2_pos : 0 < shockPressureRatio γ ML M_SL := hf2 ▸ div_pos hpR hpL
  have h2γ : 0 < 2 * γ * x ^ 2 - γ + 1 := by
    have hp := hf2_pos; rw [shockPressureRatio_def] at hp
    exact (div_pos_iff_of_pos_right hγp).mp hp
  have hrad : 0 < shockPostMachRadicand γ x := by
    rw [shockPostMachRadicand_eq_mul]; exact mul_pos (by positivity) h2γ
  have ha_ratio : aR / aL =
      Real.sqrt (shockPressureRatio γ ML M_SL) / Real.sqrt (shockDensityRatio' γ ML M_SL) := by
    have hsq : (aR / aL) ^ 2 = (Real.sqrt (shockPressureRatio γ ML M_SL) /
        Real.sqrt (shockDensityRatio' γ ML M_SL)) ^ 2 := by
      rw [div_pow, haR_sq, haL_sq, div_pow, Real.sq_sqrt hf2_pos.le, Real.sq_sqrt hf1_pos.le,
        ← hf1, ← hf2]
      field_simp [hγ0.ne', hρL.ne', hρR.ne', hpL.ne']
    exact (sq_eq_sq₀ (div_pos haR haL).le (by positivity)).mp hsq
  have hf5 : sR.signedMach γ = shockPostMach γ ML M_SL := by
    rw [PrimState.signedMach_def, shockPostMach_def]
    have hs_rel : sR.u / aR = ((sR.u / sL.u) * ML) / (aR / aL) := by
      rw [hML]; field_simp [huL.ne', haL.ne', haR.ne']
    have hML_pos : 0 < ML := by rw [hML]; exact div_pos huL haL
    have hf4_eq : shockVelRatio γ ML M_SL * ML =
        (((γ - 1) * ML + 2 * M_SL) * x + 2) / ((γ + 1) * x) := by
      have h := shockVelRatio_sub_eq hγp.ne' hML_pos.ne' hx_pos.ne'
      rw [show ML - x = M_SL by dsimp [x]; ring] at h
      rw [h]; dsimp [x]; field_simp [hγp.ne', hML_pos.ne', hx_pos.ne']; ring
    have ha_eq : Real.sqrt (shockPressureRatio γ ML M_SL) /
        Real.sqrt (shockDensityRatio' γ ML M_SL) =
        Real.sqrt (shockPostMachRadicand γ x) / ((γ + 1) * x) := by
      rw [← Real.sqrt_div hf2_pos.le, shockPressureRatio_def, shockDensityRatio_def']
      change Real.sqrt (((2 * γ * x ^ 2 - γ + 1) / (γ + 1)) /
        (((γ + 1) * x ^ 2) / ((γ - 1) * x ^ 2 + 2))) = _
      have harg : ((2 * γ * x ^ 2 - γ + 1) / (γ + 1)) /
          (((γ + 1) * x ^ 2) / ((γ - 1) * x ^ 2 + 2)) =
          shockPostMachRadicand γ x / ((γ + 1) * x) ^ 2 := by
        rw [shockPostMachRadicand_eq_mul]; field_simp [hγp.ne', hx_pos.ne']
      rw [harg, Real.sqrt_div hrad.le, Real.sqrt_sq (by positivity)]
    change sR.u / aR = _; rw [hs_rel, hf4, ha_ratio, hf4_eq, ha_eq]
    change _ = (((γ - 1) * ML + 2 * M_SL) * x + 2) / Real.sqrt (shockPostMachRadicand γ x)
    field_simp [hγp.ne', hx_pos.ne', (Real.sqrt_pos.mpr hrad).ne']
  exact ⟨hf1, hf2, hf3, hf4, ha_ratio, hf5⟩

private lemma isOneShock_jump_pos {γ s : ℝ} {s₁ s₄ : PrimState} (h : IsOneShock γ s s₁ s₄) :
    0 < s₁.u - s ∧ 0 < s₄.u - s ∧ s₁.u ≠ s₄.u ∧ IsJumpRH γ s s₄ s₁ := by
  rcases (isOneShock_iff γ s s₁ s₄).mp h with ⟨h₁, h₄, hrh, _, hLax₁⟩
  rcases (isPrimAdmissible_iff γ s₁).mp h₁ with ⟨hγ, hρ₁, hp₁⟩
  rcases (isPrimAdmissible_iff γ s₄).mp h₄ with ⟨_, hρ₄, _⟩
  have ha₁ := s₁.soundSpeed_pos (zero_lt_one.trans hγ) hρ₁ hp₁
  have hmass_v : s₄.rho * (s₄.u - s) = s₁.rho * (s₁.u - s) := by
    linarith [((isJumpRH_iff_components γ s s₁ s₄).mp hrh).1]
  have hv₁ : 0 < s₁.u - s := by linarith
  have hv₄ : 0 < s₄.u - s := (mul_pos_iff_of_pos_left hρ₄).mp (by rw [hmass_v]; positivity)
  have hrh_rev : IsJumpRH γ s s₄ s₁ := by
    rw [isJumpRH_iff] at hrh ⊢
    calc eulerFlux1D γ s₁ - eulerFlux1D γ s₄
        = -(eulerFlux1D γ s₄ - eulerFlux1D γ s₁) := by rw [neg_sub]
      _ = s • (consToFin (s₁.toCons γ) - consToFin (s₄.toCons γ)) := by
        rw [hrh, ← smul_neg, neg_sub]
  exact ⟨hv₁, hv₄, (isOneShock_u_lt h).ne', hrh_rev⟩

/-- Across any Lax 1-shock with $u_1 > 0$, $M_1 - M_{SL} > 1$ and the post-shock signed Mach
number equals $f_5(\gamma, M_1, M_{SL})$. -/
theorem isOneShock_signedMach_eq {γ s : ℝ} {s₁ s₄ : PrimState} (h : IsOneShock γ s s₁ s₄)
    (hu₁ : 0 < s₁.u) :
    1 < s₁.mach γ - s / s₁.soundSpeed γ ∧
      s₄.signedMach γ = shockPostMach γ (s₁.mach γ) (s / s₁.soundSpeed γ) := by
  rcases (isOneShock_iff γ s s₁ s₄).mp h with ⟨h₁, h₄, hrh, _, hLax₁⟩
  rcases (isPrimAdmissible_iff γ s₁).mp h₁ with ⟨hγ, hρ₁, hp₁⟩
  have ha₁ := s₁.soundSpeed_pos (zero_lt_one.trans hγ) hρ₁ hp₁
  have hgt1 : 1 < s₁.mach γ - s / s₁.soundSpeed γ := by
    rw [PrimState.mach_def, abs_of_pos hu₁, ← sub_div, one_lt_div ha₁]; linarith
  obtain ⟨hv₁, hv₄, hne, _⟩ := isOneShock_jump_pos h
  exact ⟨hgt1, (jumpRH_ratios_of_pos h₁ h₄ hrh hv₁ hv₄ hne hu₁).2.2.2.2.2⟩

/-- Relative-Mach Rankine–Hugoniot ratio bridge across a Lax 1-shock with $u_1 > 0$ and
$u_4 > 0$: expressing density, pressure, relative velocity, lab velocity, sound-speed, and
post-shock Mach ratios in terms of $f_1, \dots, f_5$. -/
theorem isOneShock_mach_ratios {γ s : ℝ} {s₁ s₄ : PrimState} (h : IsOneShock γ s s₁ s₄)
    (hu₁ : 0 < s₁.u) (hu₄ : 0 < s₄.u) :
    let M₁ := s₁.mach γ; let M_SL := s / s₁.soundSpeed γ
    1 < M₁ - M_SL ∧ s₄.rho / s₁.rho = shockDensityRatio' γ M₁ M_SL ∧
      s₄.p / s₁.p = shockPressureRatio γ M₁ M_SL ∧
      (s₄.u - s) / (s₁.u - s) = shockRelVelRatio γ M₁ M_SL ∧
      s₄.u / s₁.u = shockVelRatio γ M₁ M_SL ∧
      s₄.soundSpeed γ / s₁.soundSpeed γ =
        Real.sqrt (shockPressureRatio γ M₁ M_SL) / Real.sqrt (shockDensityRatio' γ M₁ M_SL) ∧
      s₄.mach γ = shockPostMach γ M₁ M_SL := by
  rcases (isOneShock_iff γ s s₁ s₄).mp h with ⟨h₁, h₄, hrh, _, _⟩
  obtain ⟨hv₁, hv₄, hne, _⟩ := isOneShock_jump_pos h
  obtain ⟨hf1, hf2, hf3, hf4, ha_ratio, hf5⟩ := jumpRH_ratios_of_pos h₁ h₄ hrh hv₁ hv₄ hne hu₁
  rw [← PrimState.mach_eq_signedMach_of_nonneg hu₄.le] at hf5
  exact ⟨(isOneShock_signedMach_eq h hu₁).1, hf1, hf2, hf3, hf4, ha_ratio, hf5⟩

/-- Reverse Mach identity across a Lax 1-shock with $u_1 > 0$ and $u_4 > 0$:
$M_1 = f_5(\gamma, M_4, s / a_4)$. -/
theorem isOneShock_reverse_mach {γ s : ℝ} {s₁ s₄ : PrimState} (h : IsOneShock γ s s₁ s₄)
    (hu₁ : 0 < s₁.u) (hu₄ : 0 < s₄.u) :
    s₁.mach γ = shockPostMach γ (s₄.mach γ) (s / s₄.soundSpeed γ) := by
  rcases (isOneShock_iff γ s s₁ s₄).mp h with ⟨h₁, h₄, _, _, _⟩
  obtain ⟨hv₁, hv₄, hne, hrh_rev⟩ := isOneShock_jump_pos h
  have hrev := (jumpRH_ratios_of_pos h₄ h₁ hrh_rev hv₄ hv₁ hne.symm hu₄).2.2.2.2.2
  rwa [← PrimState.mach_eq_signedMach_of_nonneg hu₁.le] at hrev

/-- Recovery of the normalized shock speed $s / a_1$ via `shockMachInv` across any Lax 1-shock
with $u_1 > 0$ and $u_4 > 0$. -/
theorem isOneShock_shockMachInv_eq {γ s : ℝ} {s₁ s₄ : PrimState} (h : IsOneShock γ s s₁ s₄)
    (hu₁ : 0 < s₁.u) (hu₄ : 0 < s₄.u) :
    shockMachInv γ (s₁.mach γ) (s₄.mach γ) = s / s₁.soundSpeed γ := by
  have h₁ := ((isOneShock_iff γ s s₁ s₄).mp h).1
  rcases (isPrimAdmissible_iff γ s₁).mp h₁ with ⟨hγ, hρ₁, hp₁⟩
  have hM₁ : 0 < s₁.mach γ := by
    rw [PrimState.mach_def, abs_of_pos hu₁]
    exact div_pos hu₁ (s₁.soundSpeed_pos (zero_lt_one.trans hγ) hρ₁ hp₁)
  have hrat := isOneShock_mach_ratios h hu₁ hu₄
  exact shockMachInv_eq hγ hM₁ (by linarith [hrat.1]) hrat.2.2.2.2.2.2.symm

end IsOneShockBridge

/-! ### 6. Diatomic Gas Witnesses ($\gamma = 7 / 5$) and Quartic Counterexample -/

section Witnesses

/-- Concrete stationary Lax 1-shock Mach-ratio witness for diatomic air ($\gamma = 7 / 5$)
matching `exists_isOneShock_witness` at $M_1 = 2$ and $M_{SL} = 0$. -/
theorem diatomic_shock_mach_witness :
    let s₁ : PrimState := ⟨1, 2, 5 / 7⟩; let s₄ : PrimState := ⟨8 / 3, 3 / 4, 45 / 14⟩
    s₁.soundSpeed (7 / 5) = 1 ∧ s₁.mach (7 / 5) = 2 ∧
      shockDensityRatio' (7 / 5) 2 0 = 8 / 3 ∧ shockPressureRatio (7 / 5) 2 0 = 9 / 2 ∧
      shockRelVelRatio (7 / 5) 2 0 = 3 / 8 ∧ shockVelRatio (7 / 5) 2 0 = 3 / 8 ∧
      shockPostMach (7 / 5) 2 0 = 1 / Real.sqrt 3 ∧ s₄.mach (7 / 5) = 1 / Real.sqrt 3 ∧
      shockMachInv (7 / 5) 2 (1 / Real.sqrt 3) = 0 ∧
      shockPostMach (7 / 5) (1 / Real.sqrt 3) 0 = 2 := by
  have hshock := exists_isOneShock_witness
  have hu₁ : (0 : ℝ) < ({ rho := 1, u := 2, p := 5 / 7 } : PrimState).u := by norm_num
  have hu₄ : (0 : ℝ) < ({ rho := 8 / 3, u := 3 / 4, p := 45 / 14 } : PrimState).u := by norm_num
  have ha₁ : ({ rho := 1, u := 2, p := 5 / 7 } : PrimState).soundSpeed (7 / 5) = 1 := by
    rw [PrimState.soundSpeed_def]; norm_num
  have hM₁ : ({ rho := 1, u := 2, p := 5 / 7 } : PrimState).mach (7 / 5) = 2 := by
    rw [PrimState.mach_def, ha₁]; norm_num
  have ha₄ : ({ rho := 8 / 3, u := 3 / 4, p := 45 / 14 } : PrimState).soundSpeed (7 / 5) =
      3 * Real.sqrt 3 / 4 := by
    rw [PrimState.soundSpeed_def]
    rw [show (7 / 5 : ℝ) * (45 / 14) / (8 / 3) = (3 / 4) ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hM₄ : ({ rho := 8 / 3, u := 3 / 4, p := 45 / 14 } : PrimState).mach (7 / 5) =
      1 / Real.sqrt 3 := by
    rw [PrimState.mach_def, ha₄]; norm_num
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  have hrat := isOneShock_mach_ratios hshock hu₁ hu₄
  have hrev := isOneShock_reverse_mach hshock hu₁ hu₄
  have hinv := isOneShock_shockMachInv_eq hshock hu₁ hu₄
  dsimp only at hrat hrev hinv
  rw [ha₁, hM₁, zero_div] at hrat hinv; rw [ha₄, hM₄, zero_div, hM₁] at hrev
  refine ⟨ha₁, hM₁, by rw [← hrat.2.1]; norm_num, by rw [← hrat.2.2.1]; norm_num,
    by rw [← hrat.2.2.2.1]; norm_num, by rw [← hrat.2.2.2.2.1]; norm_num,
    by rw [← hrat.2.2.2.2.2.2, hM₄], hM₄, by rwa [hM₄] at hinv, hrev.symm⟩

/-- Negative witness on $\gamma = 7 / 5$: at $M_1 = 1 / 2$ and $M_4 = 3 / 4$, there is no
$M_2 \le M_1 - 1$ satisfying $f_5(7 / 5, 1 / 2, M_2) = 3 / 4$. -/
theorem not_exists_shockPostMach_eq_witness :
    ¬ ∃ M₂ ≤ (1 / 2 : ℝ) - 1, shockPostMach (7 / 5) (1 / 2) M₂ = 3 / 4 := by
  rintro ⟨M₂, hM₂, heq⟩
  have hhi := ((existsUnique_shockPostMach_eq_iff (by norm_num) (by norm_num) (3 / 4)).mp
    ⟨M₂, ⟨hM₂, heq⟩, fun M₂' ⟨hM₂', heq'⟩ ↦
      (strictMonoOn_shockPostMach_Iic (by norm_num) (by norm_num)).injOn hM₂' hM₂
        (heq'.trans heq.symm)⟩).2
  norm_num at hhi

/-- Negative lower-bound witness on $\gamma = 7 / 5$: at $M_1 = 2$ and $M_4 = -2$, since
$-2 \le -\sqrt{25 / 7}$, there is no $M_2 \le 1$ satisfying $f_5(7 / 5, 2, M_2) = -2$. -/
theorem not_exists_shockPostMach_eq_lower_witness :
    ¬ ∃ M₂ ≤ (2 : ℝ) - 1, shockPostMach (7 / 5) 2 M₂ = -2 := by
  rintro ⟨M₂, hM₂, heq⟩
  have hlow := ((existsUnique_shockPostMach_eq_iff (by norm_num) (by norm_num) (-2)).mp
    ⟨M₂, ⟨hM₂, heq⟩, fun M₂' ⟨hM₂', heq'⟩ ↦
      (strictMonoOn_shockPostMach_Iic (by norm_num) (by norm_num)).injOn hM₂' hM₂
        (heq'.trans heq.symm)⟩).1
  have hlt := Real.sqrt_lt_sqrt (by norm_num)
    (by norm_num : (2 / ((7 / 5 : ℝ) * (7 / 5 - 1))) < 2 ^ 2)
  rw [Real.sqrt_sq (by norm_num)] at hlt; linarith

/-- Sharpness witness for the quartic sign condition: at $\gamma = 11 / 4$, $M_1 = 2 / 7$, and
$M_4 = 2 / 7$, both $x = 1$ (with $f_5 = 2 / 7$) and $x = 2$ (with $f_5 = -2 / 7$) lie in
$[1, \infty)$ and solve $A x^4 + B x^3 + C x^2 + D x + E = 0$. -/
theorem exists_two_quartic_roots_witness :
    let γ : ℝ := 11 / 4; let M₁ : ℝ := 2 / 7; let M₄ : ℝ := 2 / 7
    let Q := fun x : ℝ ↦
      (4 - 2 * γ * (γ - 1) * M₄ ^ 2) * x ^ 4 + (-4 * (γ + 1) * M₁) * x ^ 3 +
        ((γ + 1) ^ 2 * M₁ ^ 2 - 8 - (6 * γ - γ ^ 2 - 1) * M₄ ^ 2) * x ^ 2 +
        (4 * (γ + 1) * M₁) * x + (4 + 2 * (γ - 1) * M₄ ^ 2)
    1 < γ ∧ 0 < M₁ ∧ 0 ≤ M₄ ∧ M₄ ≤ M₁ ∧ Q 1 = 0 ∧ Q 2 = 0 ∧
      shockPostMach γ M₁ (M₁ - 1) = M₄ ∧ shockPostMach γ M₁ (M₁ - 2) = -M₄ := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    shockPostMach_sub_one (by norm_num) (2 / 7), ?_⟩
  rw [shockPostMach_sub_eq, shockPostMachRadicand_def]
  have hsqrt : Real.sqrt (2 * (11 / 4) * (11 / 4 - 1) * 2 ^ 4 +
      (6 * (11 / 4) - (11 / 4) ^ 2 - 1) * 2 ^ 2 - 2 * (11 / 4 - 1)) = 27 / 2 := by
    rw [show 2 * (11 / 4 : ℝ) * (11 / 4 - 1) * 2 ^ 4 +
      (6 * (11 / 4) - (11 / 4) ^ 2 - 1) * 2 ^ 2 - 2 * (11 / 4 - 1) = (27 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; norm_num

end Witnesses

end CompressibleEuler

end
end
