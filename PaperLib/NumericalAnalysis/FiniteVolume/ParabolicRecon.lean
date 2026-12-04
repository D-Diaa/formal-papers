/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Quadrature.Simpson

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Third-Order Parabolic Reconstruction, Desingularization, and Entropy-Fix Splitting

Reusable finite-volume and residual-distribution analytical primitives directly on canonical real
modules `[AddCommGroup E] [Module ℝ E]` and `ℝ`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Parabolic cell-average basis and interpolant**: `parabBasisLeft`, `parabBasisCenter`,
   `parabBasisRight`, partition of unity, moments `(0, 1, 0)`, derivatives, and `parabRecon` with
   dyadic evaluations (`1/2`, `1/4`, `3/4`), linearity, constant and quadratic reproduction,
   unit-interval average conservation, cubic sharpness, and duality with `Quadrature.simpsonAvg`.
2. **Parabolic derivative stencils**: `parabDerivLeft`, `parabDerivRight`, `parabDerivCenter`,
   linearity, affine and quadratic derivative exactness, agreement with `deriv (parabRecon ...)`,
   and cubic truncation sharpness.
3. **Threshold quotient desingularization**: `desingularize`, numerator linearity, product
   recovery `mul_desingularize_of_le`, sharp uniform bound `abs_desingularize_le`, and
   non-negativity.
4. **Smooth rational diffusion switch**: `smoothSwitch`, range `[0, 1)`, complementarity
   `one_sub_smoothSwitch`, monomial bound `smoothSwitch_le_pow` (under `0 ≤ C * η` and `Even m`),
   continuity, strict monotonicity on `[0, ∞)`, and limits at `0` and `+∞`.
5. **Harten–Yee entropy-fix modulus and upwind split weights**: `hartenYeeAbs`, `upwindWeightPos`,
   `upwindWeightNeg` with continuity, positivity `δ / 2 ≤ hartenYeeAbs δ lam`, vanishing
   characterization, simplex partition in `[0, 1]`, flux-splitting identities, and exact recovery
   of `max lam 0 / lam` and `min lam 0 / lam` outside `[-δ, δ]`.

## Main definitions

- `NumericalAnalysis.FiniteVolume.parabBasisLeft`,
  `NumericalAnalysis.FiniteVolume.parabBasisCenter`,
  `NumericalAnalysis.FiniteVolume.parabBasisRight`,
  `NumericalAnalysis.FiniteVolume.parabRecon`: quadratic point-average basis and third-order
  parabolic interpolant on `[0, 1]`.
- `NumericalAnalysis.FiniteVolume.parabDerivLeft`,
  `NumericalAnalysis.FiniteVolume.parabDerivRight`,
  `NumericalAnalysis.FiniteVolume.parabDerivCenter`: three-point parabolic endpoint and centered
  midpoint derivative stencils.
- `NumericalAnalysis.FiniteVolume.desingularize`: threshold quotient desingularization.
- `NumericalAnalysis.FiniteVolume.smoothSwitch`: rational smooth numerical diffusion switch
  `(C * η) ^ m / (1 + (C * η) ^ m)`.
- `NumericalAnalysis.FiniteVolume.hartenYeeAbs`,
  `NumericalAnalysis.FiniteVolume.upwindWeightPos`,
  `NumericalAnalysis.FiniteVolume.upwindWeightNeg`: Harten–Yee entropy-fix modulus and regularized
  upwind split weights.

## Main results

- `parabBasis_sum_eq_one`, `integral_parabBasisLeft`, `integral_parabBasisCenter`,
  `integral_parabBasisRight`, `parabRecon_quadratic`, `integral_parabRecon`,
  `simpsonAvg_midpoint_recovery`, `parabRecon_simpsonAvg_half`,
  `simpson_combination_parabRecon_half`.
- `avg_parabDerivLeft_parabDerivRight`, `parabDerivLeft_quadratic`, `parabDerivCenter_quadratic`,
  `parabDerivRight_quadratic`, `deriv_parabRecon_zero`, `deriv_parabRecon_half`,
  `deriv_parabRecon_one`.
- `mul_desingularize_of_le`, `abs_desingularize_le`, `desingularize_nonneg`.
- `smoothSwitch_nonneg`, `smoothSwitch_lt_one`, `one_sub_smoothSwitch`, `smoothSwitch_le_pow`,
  `strictMonoOn_smoothSwitch`, `tendsto_smoothSwitch_nhds_zero`, `tendsto_smoothSwitch_atTop`.
- `half_le_hartenYeeAbs`, `abs_le_hartenYeeAbs`, `hartenYeeAbs_eq_zero_iff`,
  `continuous_hartenYeeAbs`, `upwindWeightPos_add_upwindWeightNeg`, `upwindWeightPos_nonneg`,
  `upwindWeightPos_le_one`, `upwindWeightPos_eq_max_div`, `upwindWeightNeg_eq_min_div`,
  `continuous_upwindWeightPos`, `continuous_upwindWeightNeg`.

## References

- P. Colella and P. R. Woodward, "The Piecewise Parabolic Method (PPM) for gas-dynamical
  simulations", *Journal of Computational Physics* 54 (1984), 174–201,
  doi:10.1016/0021-9991(84)90143-8.
- T. Eymann and P. Roe, "Active Flux Schemes", *49th AIAA Aerospace Sciences Meeting* (2011),
  doi:10.2514/6.2011-382.
- R. Abgrall, "A Combination of Residual Distribution and the Active Flux Formulations...",
  *Communications on Applied Mathematics and Computation* 5 (2023), 370–402,
  doi:10.1007/s42967-021-00175-w.
- A. Harten, "High resolution schemes for hyperbolic conservation laws",
  *Journal of Computational Physics* 49 (1983), 357–393, doi:10.1016/0021-9991(83)90136-5.
- H. C. Yee, "Construction of explicit and implicit symmetric TVD schemes and their applications",
  *Journal of Computational Physics* 68 (1987), 151–179, doi:10.1016/0021-9991(87)90049-0.
- R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Univ. Press (2002),
  doi:10.1017/CBO9780511791253.
- J. S. Hesthaven, *Numerical Methods for Conservation Laws*, SIAM (2018),
  doi:10.1137/1.9781611975109.
-/

public section
noncomputable section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Third-Order Parabolic Basis and Cell-Average Interpolant -/

section ParabolicBasis

/-- Left-endpoint quadratic basis polynomial $\ell_0(\xi) = (1 - \xi)(1 - 3\xi)$ on $[0, 1]$. -/
@[expose] def parabBasisLeft (ξ : ℝ) : ℝ := (1 - ξ) * (1 - 3 * ξ)

/-- Cell-average quadratic basis polynomial $\ell_{1/2}(\xi) = 6\xi(1 - \xi)$ on $[0, 1]$. -/
@[expose] def parabBasisCenter (ξ : ℝ) : ℝ := 6 * ξ * (1 - ξ)

/-- Right-endpoint quadratic basis polynomial $\ell_1(\xi) = \xi(3\xi - 2)$ on $[0, 1]$. -/
@[expose] def parabBasisRight (ξ : ℝ) : ℝ := ξ * (3 * ξ - 2)

/-- Definitional expansion of `parabBasisLeft`. -/
theorem parabBasisLeft_def (ξ : ℝ) : parabBasisLeft ξ = (1 - ξ) * (1 - 3 * ξ) := rfl

/-- Definitional expansion of `parabBasisCenter`. -/
theorem parabBasisCenter_def (ξ : ℝ) : parabBasisCenter ξ = 6 * ξ * (1 - ξ) := rfl

/-- Definitional expansion of `parabBasisRight`. -/
theorem parabBasisRight_def (ξ : ℝ) : parabBasisRight ξ = ξ * (3 * ξ - 2) := rfl

/-- Left-endpoint value $\ell_0(0) = 1$ of `parabBasisLeft`. -/
@[simp, grind =] theorem parabBasisLeft_zero : parabBasisLeft 0 = 1 := by norm_num [parabBasisLeft]

/-- Left-endpoint value $\ell_{1/2}(0) = 0$ of `parabBasisCenter`. -/
@[simp, grind =] theorem parabBasisCenter_zero : parabBasisCenter 0 = 0 := by
  simp [parabBasisCenter]

/-- Left-endpoint value $\ell_1(0) = 0$ of `parabBasisRight`. -/
@[simp, grind =] theorem parabBasisRight_zero : parabBasisRight 0 = 0 := by simp [parabBasisRight]

/-- Right-endpoint value $\ell_0(1) = 0$ of `parabBasisLeft`. -/
@[simp, grind =] theorem parabBasisLeft_one : parabBasisLeft 1 = 0 := by simp [parabBasisLeft]

/-- Right-endpoint value $\ell_{1/2}(1) = 0$ of `parabBasisCenter`. -/
@[simp, grind =] theorem parabBasisCenter_one : parabBasisCenter 1 = 0 := by simp [parabBasisCenter]

/-- Right-endpoint value $\ell_1(1) = 1$ of `parabBasisRight`. -/
@[simp, grind =] theorem parabBasisRight_one : parabBasisRight 1 = 1 := by
  norm_num [parabBasisRight]

/-- Quarter-point value $\ell_0(1 / 4) = 3 / 16$ of `parabBasisLeft`. -/
@[grind =] theorem parabBasisLeft_quarter : parabBasisLeft (1 / 4) = 3 / 16 := by
  norm_num [parabBasisLeft]

/-- Quarter-point value $\ell_{1/2}(1 / 4) = 18 / 16$ of `parabBasisCenter`. -/
@[grind =] theorem parabBasisCenter_quarter : parabBasisCenter (1 / 4) = 18 / 16 := by
  norm_num [parabBasisCenter]

/-- Quarter-point value $\ell_1(1 / 4) = -5 / 16$ of `parabBasisRight`. -/
@[grind =] theorem parabBasisRight_quarter : parabBasisRight (1 / 4) = -5 / 16 := by
  norm_num [parabBasisRight]

/-- Midpoint value $\ell_0(1 / 2) = -1 / 4$ of `parabBasisLeft`. -/
@[grind =] theorem parabBasisLeft_half : parabBasisLeft (1 / 2) = -1 / 4 := by
  norm_num [parabBasisLeft]

/-- Midpoint value $\ell_{1/2}(1 / 2) = 3 / 2$ of `parabBasisCenter`. -/
@[grind =] theorem parabBasisCenter_half : parabBasisCenter (1 / 2) = 3 / 2 := by
  norm_num [parabBasisCenter]

/-- Midpoint value $\ell_1(1 / 2) = -1 / 4$ of `parabBasisRight`. -/
@[grind =] theorem parabBasisRight_half : parabBasisRight (1 / 2) = -1 / 4 := by
  norm_num [parabBasisRight]

/-- Three-quarter-point value $\ell_0(3 / 4) = -5 / 16$ of `parabBasisLeft`. -/
@[simp, grind =] theorem parabBasisLeft_three_quarter : parabBasisLeft (3 / 4) = -5 / 16 := by
  norm_num [parabBasisLeft]

/-- Three-quarter-point value $\ell_{1/2}(3 / 4) = 18 / 16$ of `parabBasisCenter`. -/
@[simp, grind =] theorem parabBasisCenter_three_quarter : parabBasisCenter (3 / 4) = 18 / 16 := by
  norm_num [parabBasisCenter]

/-- Three-quarter-point value $\ell_1(3 / 4) = 3 / 16$ of `parabBasisRight`. -/
@[simp, grind =] theorem parabBasisRight_three_quarter : parabBasisRight (3 / 4) = 3 / 16 := by
  norm_num [parabBasisRight]

/-- Reflection identity $\ell_0(1 - \xi) = \ell_1(\xi)$. -/
theorem parabBasisLeft_one_sub (ξ : ℝ) : parabBasisLeft (1 - ξ) = parabBasisRight ξ := by
  rw [parabBasisLeft_def, parabBasisRight_def]; ring

/-- Symmetry $\ell_{1/2}(1 - \xi) = \ell_{1/2}(\xi)$ about $\xi = 1 / 2$. -/
theorem parabBasisCenter_one_sub (ξ : ℝ) : parabBasisCenter (1 - ξ) = parabBasisCenter ξ := by
  rw [parabBasisCenter_def, parabBasisCenter_def]; ring

/-- Reflection identity $\ell_1(1 - \xi) = \ell_0(\xi)$. -/
theorem parabBasisRight_one_sub (ξ : ℝ) : parabBasisRight (1 - ξ) = parabBasisLeft ξ := by
  rw [parabBasisRight_def, parabBasisLeft_def]; ring

/-- Partition of unity for the reference quadratic point-average basis on $\mathbb{R}$. -/
theorem parabBasis_sum_eq_one (ξ : ℝ) :
    parabBasisLeft ξ + parabBasisCenter ξ + parabBasisRight ξ = 1 := by
  rw [parabBasisLeft_def, parabBasisCenter_def, parabBasisRight_def]; ring

private lemma ii_of_cont {F : Type*} [NormedAddCommGroup F] {g : ℝ → F} (hg : Continuous g) :
    IntervalIntegrable g MeasureTheory.volume 0 1 := hg.intervalIntegrable 0 1

/-- Zero unit-interval moment of the left endpoint basis polynomial $\ell_0$. -/
@[simp] theorem integral_parabBasisLeft : ∫ ξ in (0 : ℝ)..1, parabBasisLeft ξ = 0 := by
  rw [show parabBasisLeft = fun ξ : ℝ ↦ 1 - 4 * ξ + 3 * ξ ^ 2 by ext ξ; rw [parabBasisLeft]; ring,
    intervalIntegral.integral_add (ii_of_cont (by fun_prop)) (ii_of_cont (by fun_prop)),
    intervalIntegral.integral_sub (ii_of_cont (by fun_prop)) (ii_of_cont (by fun_prop)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]; norm_num

/-- Unit integral of the cell-average basis polynomial $\ell_{1/2}$ over $[0, 1]$. -/
@[simp] theorem integral_parabBasisCenter : ∫ ξ in (0 : ℝ)..1, parabBasisCenter ξ = 1 := by
  rw [show parabBasisCenter = fun ξ : ℝ ↦ 6 * ξ - 6 * ξ ^ 2 by ext ξ; rw [parabBasisCenter]; ring,
    intervalIntegral.integral_sub (ii_of_cont (by fun_prop)) (ii_of_cont (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]; norm_num

/-- Zero unit-interval moment of the right endpoint basis polynomial $\ell_1$. -/
@[simp] theorem integral_parabBasisRight : ∫ ξ in (0 : ℝ)..1, parabBasisRight ξ = 0 := by
  rw [show parabBasisRight = fun ξ : ℝ ↦ 3 * ξ ^ 2 - 2 * ξ by ext ξ; rw [parabBasisRight]; ring,
    intervalIntegral.integral_sub (ii_of_cont (by fun_prop)) (ii_of_cont (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id]; norm_num

/-- Pointwise derivative $\ell_0'(\xi) = 6\xi - 4$ of `parabBasisLeft`. -/
theorem hasDerivAt_parabBasisLeft (ξ : ℝ) : HasDerivAt parabBasisLeft (6 * ξ - 4) ξ := by
  have h := ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id' ξ)).mul
    ((hasDerivAt_const ξ (1 : ℝ)).sub ((hasDerivAt_id' ξ).const_mul (3 : ℝ)))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

/-- Pointwise derivative $\ell_{1/2}'(\xi) = 6 - 12\xi$ of `parabBasisCenter`. -/
theorem hasDerivAt_parabBasisCenter (ξ : ℝ) : HasDerivAt parabBasisCenter (6 - 12 * ξ) ξ := by
  have h := ((hasDerivAt_id' ξ).const_mul (6 : ℝ)).mul
    ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id' ξ))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

/-- Pointwise derivative $\ell_1'(\xi) = 6\xi - 2$ of `parabBasisRight`. -/
theorem hasDerivAt_parabBasisRight (ξ : ℝ) : HasDerivAt parabBasisRight (6 * ξ - 2) ξ := by
  have h := (hasDerivAt_id' ξ).mul
    (((hasDerivAt_id' ξ).const_mul (3 : ℝ)).sub (hasDerivAt_const ξ (2 : ℝ)))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

/-- Closed-form derivative of `parabBasisLeft` at every $\xi \in \mathbb{R}$. -/
theorem deriv_parabBasisLeft (ξ : ℝ) : deriv parabBasisLeft ξ = 6 * ξ - 4 :=
  (hasDerivAt_parabBasisLeft ξ).deriv

/-- Closed-form derivative of `parabBasisCenter` at every $\xi \in \mathbb{R}$. -/
theorem deriv_parabBasisCenter (ξ : ℝ) : deriv parabBasisCenter ξ = 6 - 12 * ξ :=
  (hasDerivAt_parabBasisCenter ξ).deriv

/-- Closed-form derivative of `parabBasisRight` at every $\xi \in \mathbb{R}$. -/
theorem deriv_parabBasisRight (ξ : ℝ) : deriv parabBasisRight ξ = 6 * ξ - 2 :=
  (hasDerivAt_parabBasisRight ξ).deriv

/-- Left-endpoint derivative $\ell_0'(0) = -4$ of `parabBasisLeft`. -/
@[simp, grind =] theorem deriv_parabBasisLeft_zero : deriv parabBasisLeft 0 = -4 := by
  norm_num [deriv_parabBasisLeft]

/-- Midpoint derivative $\ell_0'(1 / 2) = -1$ of `parabBasisLeft`. -/
@[grind =] theorem deriv_parabBasisLeft_half : deriv parabBasisLeft (1 / 2) = -1 := by
  norm_num [deriv_parabBasisLeft]

/-- Right-endpoint derivative $\ell_0'(1) = 2$ of `parabBasisLeft`. -/
@[simp, grind =] theorem deriv_parabBasisLeft_one : deriv parabBasisLeft 1 = 2 := by
  norm_num [deriv_parabBasisLeft]

/-- Left-endpoint derivative $\ell_{1/2}'(0) = 6$ of `parabBasisCenter`. -/
@[simp, grind =] theorem deriv_parabBasisCenter_zero : deriv parabBasisCenter 0 = 6 := by
  norm_num [deriv_parabBasisCenter]

/-- Midpoint derivative $\ell_{1/2}'(1 / 2) = 0$ of `parabBasisCenter`. -/
@[grind =] theorem deriv_parabBasisCenter_half : deriv parabBasisCenter (1 / 2) = 0 := by
  norm_num [deriv_parabBasisCenter]

/-- Right-endpoint derivative $\ell_{1/2}'(1) = -6$ of `parabBasisCenter`. -/
@[simp, grind =] theorem deriv_parabBasisCenter_one : deriv parabBasisCenter 1 = -6 := by
  norm_num [deriv_parabBasisCenter]

/-- Left-endpoint derivative $\ell_1'(0) = -2$ of `parabBasisRight`. -/
@[simp, grind =] theorem deriv_parabBasisRight_zero : deriv parabBasisRight 0 = -2 := by
  norm_num [deriv_parabBasisRight]

/-- Midpoint derivative $\ell_1'(1 / 2) = 1$ of `parabBasisRight`. -/
@[grind =] theorem deriv_parabBasisRight_half : deriv parabBasisRight (1 / 2) = 1 := by
  norm_num [deriv_parabBasisRight]

/-- Right-endpoint derivative $\ell_1'(1) = 4$ of `parabBasisRight`. -/
@[simp, grind =] theorem deriv_parabBasisRight_one : deriv parabBasisRight 1 = 4 := by
  norm_num [deriv_parabBasisRight]

end ParabolicBasis

section ParabolicReconModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Third-order parabolic interpolant $\ell_0(\xi) u_L + \ell_{1/2}(\xi) \bar{u} + \ell_1(\xi) u_R$
on $[0, 1]$ from endpoint values `uL`, `uR` and unit cell average `uAvg` in any real module `E`. -/
@[expose] def parabRecon (uL uAvg uR : E) (ξ : ℝ) : E :=
  parabBasisLeft ξ • uL + parabBasisCenter ξ • uAvg + parabBasisRight ξ • uR

/-- Definitional expansion of `parabRecon`. -/
theorem parabRecon_def (uL uAvg uR : E) (ξ : ℝ) : parabRecon uL uAvg uR ξ =
    parabBasisLeft ξ • uL + parabBasisCenter ξ • uAvg + parabBasisRight ξ • uR := rfl

/-- Left-endpoint interpolation `parabRecon uL uAvg uR 0 = uL`. -/
@[simp, grind =] theorem parabRecon_zero (uL uAvg uR : E) : parabRecon uL uAvg uR 0 = uL := by
  simp [parabRecon_def]

/-- Right-endpoint interpolation `parabRecon uL uAvg uR 1 = uR`. -/
@[simp, grind =] theorem parabRecon_one (uL uAvg uR : E) : parabRecon uL uAvg uR 1 = uR := by
  simp [parabRecon_def]

/-- Exact reproduction of constant states `parabRecon c c c ξ = c` for all `ξ : ℝ`. -/
@[simp, grind =] theorem parabRecon_const (c : E) (ξ : ℝ) : parabRecon c c c ξ = c := by
  rw [parabRecon_def, ← add_smul, ← add_smul, parabBasis_sum_eq_one, one_smul]

/-- Midpoint evaluation $\mathcal{P}(u_L, \bar{u}, u_R)(1/2) = \frac{3}{2}\bar{u} -
\frac{1}{4}(u_L + u_R)$. -/
theorem parabRecon_half (uL uAvg uR : E) :
    parabRecon uL uAvg uR (1 / 2) = (3 / 2 : ℝ) • uAvg - (1 / 4 : ℝ) • (uL + uR) := by
  rw [parabRecon_def, parabBasisLeft_half, parabBasisCenter_half, parabBasisRight_half]; module

/-- Quarter-point evaluation $\mathcal{P}(u_L, \bar{u}, u_R)(1/4) =
\frac{3}{16} u_L + \frac{18}{16}\bar{u} - \frac{5}{16} u_R$. -/
theorem parabRecon_quarter (uL uAvg uR : E) : parabRecon uL uAvg uR (1 / 4) =
    (3 / 16 : ℝ) • uL + (18 / 16 : ℝ) • uAvg - (5 / 16 : ℝ) • uR := by
  rw [parabRecon_def, parabBasisLeft_quarter, parabBasisCenter_quarter, parabBasisRight_quarter]
  module

/-- Three-quarter-point evaluation $\mathcal{P}(u_L, \bar{u}, u_R)(3/4) =
-\frac{5}{16} u_L + \frac{18}{16}\bar{u} + \frac{3}{16} u_R$. -/
theorem parabRecon_three_quarter (uL uAvg uR : E) : parabRecon uL uAvg uR (3 / 4) =
    -(5 / 16 : ℝ) • uL + (18 / 16 : ℝ) • uAvg + (3 / 16 : ℝ) • uR := by
  rw [parabRecon_def, parabBasisLeft_three_quarter, parabBasisCenter_three_quarter,
    parabBasisRight_three_quarter]; module

/-- Reflection symmetry of `parabRecon` across $\xi = 1 / 2$ swapping `uL` and `uR`. -/
theorem parabRecon_one_sub (uL uAvg uR : E) (ξ : ℝ) :
    parabRecon uL uAvg uR (1 - ξ) = parabRecon uR uAvg uL ξ := by
  rw [parabRecon_def, parabRecon_def, parabBasisLeft_one_sub, parabBasisCenter_one_sub,
    parabBasisRight_one_sub]; module

/-- Additivity of `parabRecon` in `(uL, uAvg, uR)`. -/
theorem parabRecon_add (uL uAvg uR vL vAvg vR : E) (ξ : ℝ) :
    parabRecon (uL + vL) (uAvg + vAvg) (uR + vR) ξ =
      parabRecon uL uAvg uR ξ + parabRecon vL vAvg vR ξ := by
  rw [parabRecon_def, parabRecon_def, parabRecon_def]; module

/-- Subtractivity of `parabRecon` in `(uL, uAvg, uR)`. -/
theorem parabRecon_sub (uL uAvg uR vL vAvg vR : E) (ξ : ℝ) :
    parabRecon (uL - vL) (uAvg - vAvg) (uR - vR) ξ =
      parabRecon uL uAvg uR ξ - parabRecon vL vAvg vR ξ := by
  rw [parabRecon_def, parabRecon_def, parabRecon_def]; module

/-- Real scalar homogeneity of `parabRecon` in `(uL, uAvg, uR)`. -/
theorem parabRecon_smul (r : ℝ) (uL uAvg uR : E) (ξ : ℝ) :
    parabRecon (r • uL) (r • uAvg) (r • uR) ξ = r • parabRecon uL uAvg uR ξ := by
  rw [parabRecon_def, parabRecon_def]; module

/-- Commutation of `parabRecon` with arbitrary $\mathbb{R}$-linear maps. -/
theorem parabRecon_map_linear {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (uL uAvg uR : E) (ξ : ℝ) :
    L (parabRecon uL uAvg uR ξ) = parabRecon (L uL) (L uAvg) (L uR) ξ := by simp [parabRecon_def]

/-- Inverse Simpson identity: $(u_L + 4\,\mathcal{P}(u_L, \bar{u}, u_R)(1/2) + u_R) / 6 = \bar{u}$.
-/
theorem simpson_combination_parabRecon_half (uL uAvg uR : E) :
    (1 / 6 : ℝ) • (uL + (4 : ℝ) • parabRecon uL uAvg uR (1 / 2) + uR) = uAvg := by
  rw [parabRecon_half]; module

/-- **Exact quadratic reproduction** on any real module `E`: for $f(t) = t^2 a + t b + c$ with unit
cell average $\bar{u} = \frac{1}{3} a + \frac{1}{2} b + c$, `parabRecon` reproduces $f(\xi)$. -/
theorem parabRecon_quadratic (a b c : E) (ξ : ℝ) :
    parabRecon c ((1 / 3 : ℝ) • a + (1 / 2 : ℝ) • b + c) (a + b + c) ξ =
      ξ ^ 2 • a + ξ • b + c := by
  rw [parabRecon_def, parabBasisLeft_def, parabBasisCenter_def, parabBasisRight_def]; module

end ParabolicReconModule

section ParabolicReconBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Unit-interval cell-average conservation** in any complete normed real vector space. -/
@[simp] theorem integral_parabRecon (uL uAvg uR : E) :
    ∫ ξ in (0 : ℝ)..1, parabRecon uL uAvg uR ξ = uAvg := by
  have hL := ii_of_cont (show Continuous fun ξ ↦ parabBasisLeft ξ • uL by
    unfold parabBasisLeft; fun_prop)
  have hC := ii_of_cont (show Continuous fun ξ ↦ parabBasisCenter ξ • uAvg by
    unfold parabBasisCenter; fun_prop)
  have hR := ii_of_cont (show Continuous fun ξ ↦ parabBasisRight ξ • uR by
    unfold parabBasisRight; fun_prop)
  simp only [parabRecon_def]
  rw [intervalIntegral.integral_add (hL.add hC) hR, intervalIntegral.integral_add hL hC,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, integral_parabBasisLeft, integral_parabBasisCenter,
    integral_parabBasisRight, zero_smul, one_smul, zero_smul, zero_add, add_zero]

/-- Exact quadratic reproduction directly from the Bochner integral of $t \mapsto t^2 a + t b + c$.
-/
theorem parabRecon_integral_quadratic (a b c : E) (ξ : ℝ) :
    parabRecon c (∫ t in (0 : ℝ)..1, (t ^ 2 • a + t • b + c)) (a + b + c) ξ =
      ξ ^ 2 • a + ξ • b + c := by
  have ha := ii_of_cont (show Continuous fun t : ℝ ↦ t ^ 2 • a by fun_prop)
  have hb := ii_of_cont (show Continuous fun t : ℝ ↦ t • b by fun_prop)
  have hc := ii_of_cont (show Continuous fun _ : ℝ ↦ c by fun_prop)
  have hint : ∫ t in (0 : ℝ)..1, (t ^ 2 • a + t • b + c) =
      (1 / 3 : ℝ) • a + (1 / 2 : ℝ) • b + c := by
    rw [intervalIntegral.integral_add (ha.add hb) hc, intervalIntegral.integral_add ha hb,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_const, integral_pow, integral_id]; norm_num
  rw [hint, parabRecon_quadratic]

end ParabolicReconBanach

section ParabolicSimpsonAndWitnesses

/-- **Simpson midpoint duality**: $\frac{3}{2}\,\mathrm{simpsonAvg}(f, a, b) -
\frac{1}{4}(f(a) + f(b)) = f((a + b) / 2)$ for all $f : \mathbb{R} \to \mathbb{R}$ and
$a, b \in \mathbb{R}$. -/
theorem simpsonAvg_midpoint_recovery (f : ℝ → ℝ) (a b : ℝ) :
    (3 / 2 : ℝ) * Quadrature.simpsonAvg f a b - (1 / 4 : ℝ) * (f a + f b) =
      f ((a + b) / 2) := by rw [Quadrature.simpsonAvg_def]; ring

/-- Evaluating `parabRecon (f a) (Quadrature.simpsonAvg f a b) (f b)` at $1 / 2$ recovers
`f ((a + b) / 2)`. -/
theorem parabRecon_simpsonAvg_half (f : ℝ → ℝ) (a b : ℝ) :
    parabRecon (f a) (Quadrature.simpsonAvg f a b) (f b) (1 / 2) = f ((a + b) / 2) := by
  rw [parabRecon_half, smul_eq_mul, smul_eq_mul, simpsonAvg_midpoint_recovery]

/-- Midpoint superconvergence witness on $t \mapsto t^3$ ($\bar{u} = 1 / 4$): exact at $1 / 2$. -/
theorem parabRecon_cube_half_eq : parabRecon (0 : ℝ) (1 / 4) 1 (1 / 2) = (1 / 2 : ℝ) ^ 3 := by
  rw [parabRecon_half]; norm_num

/-- Non-tautology witness on $t \mapsto t^3$: at $\xi = 1 / 4$, `parabRecon` gives $-1 / 32 \ne
1 / 64$. -/
theorem parabRecon_cube_quarter_ne :
    parabRecon (0 : ℝ) (1 / 4) 1 (1 / 4) = -1 / 32 ∧
      parabRecon (0 : ℝ) (1 / 4) 1 (1 / 4) ≠ (1 / 4 : ℝ) ^ 3 := by
  rw [parabRecon_quarter]; norm_num

end ParabolicSimpsonAndWitnesses

/-! ### 2. Third-Order Parabolic Endpoint and Midpoint Derivative Stencils -/

section ParabolicDerivativeStencils

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Left-endpoint parabolic derivative stencil $(\Delta x)^{-1}(-3 u_L + 4 u_{\mathrm{mid}} - u_R)$.
-/
@[expose] def parabDerivLeft (dx : ℝ) (uL uMid uR : E) : E :=
  dx⁻¹ • ((-3 : ℝ) • uL + (4 : ℝ) • uMid - uR)

/-- Right-endpoint parabolic derivative stencil $(\Delta x)^{-1}(u_L - 4 u_{\mathrm{mid}} + 3 u_R)$.
-/
@[expose] def parabDerivRight (dx : ℝ) (uL uMid uR : E) : E :=
  dx⁻¹ • (uL - (4 : ℝ) • uMid + (3 : ℝ) • uR)

/-- Cell-midpoint centered derivative stencil $(\Delta x)^{-1}(u_R - u_L)$. -/
@[expose] def parabDerivCenter (dx : ℝ) (uL uR : E) : E := dx⁻¹ • (uR - uL)

/-- Definitional expansion of `parabDerivLeft`. -/
theorem parabDerivLeft_def (dx : ℝ) (uL uMid uR : E) :
    parabDerivLeft dx uL uMid uR = dx⁻¹ • ((-3 : ℝ) • uL + (4 : ℝ) • uMid - uR) := rfl

/-- Definitional expansion of `parabDerivRight`. -/
theorem parabDerivRight_def (dx : ℝ) (uL uMid uR : E) :
    parabDerivRight dx uL uMid uR = dx⁻¹ • (uL - (4 : ℝ) • uMid + (3 : ℝ) • uR) := rfl

/-- Definitional expansion of `parabDerivCenter`. -/
theorem parabDerivCenter_def (dx : ℝ) (uL uR : E) :
    parabDerivCenter dx uL uR = dx⁻¹ • (uR - uL) := rfl

/-- Vanishing of `parabDerivLeft` on constant states. -/
@[simp, grind =] theorem parabDerivLeft_const (dx : ℝ) (c : E) : parabDerivLeft dx c c c = 0 := by
  rw [parabDerivLeft_def, show (-3 : ℝ) • c + (4 : ℝ) • c - c = 0 by module, smul_zero]

/-- Vanishing of `parabDerivRight` on constant states. -/
@[simp, grind =] theorem parabDerivRight_const (dx : ℝ) (c : E) : parabDerivRight dx c c c = 0 := by
  rw [parabDerivRight_def, show c - (4 : ℝ) • c + (3 : ℝ) • c = 0 by module, smul_zero]

/-- Vanishing of `parabDerivCenter` on constant states. -/
@[simp, grind =] theorem parabDerivCenter_const (dx : ℝ) (c : E) : parabDerivCenter dx c c = 0 := by
  simp [parabDerivCenter_def]

/-- Additivity of `parabDerivLeft` in `(uL, uMid, uR)`. -/
theorem parabDerivLeft_add (dx : ℝ) (uL uMid uR vL vMid vR : E) :
    parabDerivLeft dx (uL + vL) (uMid + vMid) (uR + vR) =
      parabDerivLeft dx uL uMid uR + parabDerivLeft dx vL vMid vR := by
  rw [parabDerivLeft_def, parabDerivLeft_def, parabDerivLeft_def]; module

/-- Additivity of `parabDerivRight` in `(uL, uMid, uR)`. -/
theorem parabDerivRight_add (dx : ℝ) (uL uMid uR vL vMid vR : E) :
    parabDerivRight dx (uL + vL) (uMid + vMid) (uR + vR) =
      parabDerivRight dx uL uMid uR + parabDerivRight dx vL vMid vR := by
  rw [parabDerivRight_def, parabDerivRight_def, parabDerivRight_def]; module

/-- Additivity of `parabDerivCenter` in `(uL, uR)`. -/
theorem parabDerivCenter_add (dx : ℝ) (uL uR vL vR : E) :
    parabDerivCenter dx (uL + vL) (uR + vR) =
      parabDerivCenter dx uL uR + parabDerivCenter dx vL vR := by
  rw [parabDerivCenter_def, parabDerivCenter_def, parabDerivCenter_def]; module

/-- Scalar homogeneity of `parabDerivLeft`. -/
theorem parabDerivLeft_smul (dx r : ℝ) (uL uMid uR : E) :
    parabDerivLeft dx (r • uL) (r • uMid) (r • uR) = r • parabDerivLeft dx uL uMid uR := by
  rw [parabDerivLeft_def, parabDerivLeft_def]; module

/-- Scalar homogeneity of `parabDerivRight`. -/
theorem parabDerivRight_smul (dx r : ℝ) (uL uMid uR : E) :
    parabDerivRight dx (r • uL) (r • uMid) (r • uR) = r • parabDerivRight dx uL uMid uR := by
  rw [parabDerivRight_def, parabDerivRight_def]; module

/-- Scalar homogeneity of `parabDerivCenter`. -/
theorem parabDerivCenter_smul (dx r : ℝ) (uL uR : E) :
    parabDerivCenter dx (r • uL) (r • uR) = r • parabDerivCenter dx uL uR := by
  rw [parabDerivCenter_def, parabDerivCenter_def]; module

/-- Arithmetic average of left and right endpoint derivative stencils equals `parabDerivCenter`. -/
theorem avg_parabDerivLeft_parabDerivRight (dx : ℝ) (uL uMid uR : E) :
    (1 / 2 : ℝ) • (parabDerivLeft dx uL uMid uR + parabDerivRight dx uL uMid uR) =
      parabDerivCenter dx uL uR := by
  rw [parabDerivLeft_def, parabDerivRight_def, parabDerivCenter_def]; module

/-- **Quadratic derivative exactness at the left endpoint** for $\Delta x \ne 0$. -/
theorem parabDerivLeft_quadratic {dx : ℝ} (hdx : dx ≠ 0) (c₂ c₁ c₀ : E) (x₀ : ℝ) :
    parabDerivLeft dx (x₀ ^ 2 • c₂ + x₀ • c₁ + c₀)
      ((x₀ + dx / 2) ^ 2 • c₂ + (x₀ + dx / 2) • c₁ + c₀)
      ((x₀ + dx) ^ 2 • c₂ + (x₀ + dx) • c₁ + c₀) = (2 * x₀) • c₂ + c₁ := by
  rw [parabDerivLeft_def]
  have hcomb :
      (-3 : ℝ) • (x₀ ^ 2 • c₂ + x₀ • c₁ + c₀) +
        (4 : ℝ) • ((x₀ + dx / 2) ^ 2 • c₂ + (x₀ + dx / 2) • c₁ + c₀) -
        ((x₀ + dx) ^ 2 • c₂ + (x₀ + dx) • c₁ + c₀) = dx • ((2 * x₀) • c₂ + c₁) := by module
  rw [hcomb, smul_smul, inv_mul_cancel₀ hdx, one_smul]

/-- **Quadratic derivative exactness at the cell midpoint** for $\Delta x \ne 0$. -/
theorem parabDerivCenter_quadratic {dx : ℝ} (hdx : dx ≠ 0) (c₂ c₁ c₀ : E) (x₀ : ℝ) :
    parabDerivCenter dx (x₀ ^ 2 • c₂ + x₀ • c₁ + c₀)
      ((x₀ + dx) ^ 2 • c₂ + (x₀ + dx) • c₁ + c₀) = (2 * (x₀ + dx / 2)) • c₂ + c₁ := by
  rw [parabDerivCenter_def]
  have hcomb :
      ((x₀ + dx) ^ 2 • c₂ + (x₀ + dx) • c₁ + c₀) - (x₀ ^ 2 • c₂ + x₀ • c₁ + c₀) =
        dx • ((2 * (x₀ + dx / 2)) • c₂ + c₁) := by module
  rw [hcomb, smul_smul, inv_mul_cancel₀ hdx, one_smul]

/-- **Quadratic derivative exactness at the right endpoint** for $\Delta x \ne 0$. -/
theorem parabDerivRight_quadratic {dx : ℝ} (hdx : dx ≠ 0) (c₂ c₁ c₀ : E) (x₀ : ℝ) :
    parabDerivRight dx (x₀ ^ 2 • c₂ + x₀ • c₁ + c₀)
      ((x₀ + dx / 2) ^ 2 • c₂ + (x₀ + dx / 2) • c₁ + c₀)
      ((x₀ + dx) ^ 2 • c₂ + (x₀ + dx) • c₁ + c₀) = (2 * (x₀ + dx)) • c₂ + c₁ := by
  rw [parabDerivRight_def]
  have hcomb :
      (x₀ ^ 2 • c₂ + x₀ • c₁ + c₀) -
        (4 : ℝ) • ((x₀ + dx / 2) ^ 2 • c₂ + (x₀ + dx / 2) • c₁ + c₀) +
        (3 : ℝ) • ((x₀ + dx) ^ 2 • c₂ + (x₀ + dx) • c₁ + c₀) =
        dx • ((2 * (x₀ + dx)) • c₂ + c₁) := by module
  rw [hcomb, smul_smul, inv_mul_cancel₀ hdx, one_smul]

/-- Affine derivative exactness of `parabDerivLeft` for $\Delta x \ne 0$. -/
theorem parabDerivLeft_affine {dx : ℝ} (hdx : dx ≠ 0) (m b : E) (x₀ : ℝ) :
    parabDerivLeft dx (x₀ • m + b) ((x₀ + dx / 2) • m + b) ((x₀ + dx) • m + b) = m := by
  simpa using parabDerivLeft_quadratic hdx (0 : E) m b x₀

/-- Affine derivative exactness of `parabDerivRight` for $\Delta x \ne 0$. -/
theorem parabDerivRight_affine {dx : ℝ} (hdx : dx ≠ 0) (m b : E) (x₀ : ℝ) :
    parabDerivRight dx (x₀ • m + b) ((x₀ + dx / 2) • m + b) ((x₀ + dx) • m + b) = m := by
  simpa using parabDerivRight_quadratic hdx (0 : E) m b x₀

/-- Affine derivative exactness of `parabDerivCenter` for $\Delta x \ne 0$. -/
theorem parabDerivCenter_affine {dx : ℝ} (hdx : dx ≠ 0) (m b : E) (x₀ : ℝ) :
    parabDerivCenter dx (x₀ • m + b) ((x₀ + dx) • m + b) = m := by
  simpa using parabDerivCenter_quadratic hdx (0 : E) m b x₀

end ParabolicDerivativeStencils

section ParabolicDerivBridge

private lemma hasDerivAt_parabRecon_real (uL uAvg uR ξ : ℝ) :
    HasDerivAt (parabRecon uL uAvg uR)
      ((6 * ξ - 4) * uL + (6 - 12 * ξ) * uAvg + (6 * ξ - 2) * uR) ξ := by
  rw [show parabRecon uL uAvg uR =
    fun t ↦ parabBasisLeft t * uL + parabBasisCenter t * uAvg + parabBasisRight t * uR by
    ext t; simp [parabRecon_def]]
  exact (((hasDerivAt_parabBasisLeft ξ).mul_const uL).add
    ((hasDerivAt_parabBasisCenter ξ).mul_const uAvg)).add
    ((hasDerivAt_parabBasisRight ξ).mul_const uR)

/-- Agreement of `deriv (parabRecon uL uAvg uR) 0` with `parabDerivLeft 1` on $\mathbb{R}$. -/
theorem deriv_parabRecon_zero (uL uAvg uR : ℝ) : deriv (parabRecon uL uAvg uR) 0 =
    parabDerivLeft 1 uL (parabRecon uL uAvg uR (1 / 2)) uR := by
  rw [(hasDerivAt_parabRecon_real uL uAvg uR 0).deriv, parabDerivLeft_def, parabRecon_half]
  simp only [smul_eq_mul]; ring

/-- Agreement of `deriv (parabRecon uL uAvg uR) (1 / 2)` with `parabDerivCenter 1` on $\mathbb{R}$.
-/
theorem deriv_parabRecon_half (uL uAvg uR : ℝ) :
    deriv (parabRecon uL uAvg uR) (1 / 2) = parabDerivCenter 1 uL uR := by
  rw [(hasDerivAt_parabRecon_real uL uAvg uR (1 / 2)).deriv, parabDerivCenter_def]
  simp only [smul_eq_mul]; ring

/-- Agreement of `deriv (parabRecon uL uAvg uR) 1` with `parabDerivRight 1` on $\mathbb{R}$. -/
theorem deriv_parabRecon_one (uL uAvg uR : ℝ) : deriv (parabRecon uL uAvg uR) 1 =
    parabDerivRight 1 uL (parabRecon uL uAvg uR (1 / 2)) uR := by
  rw [(hasDerivAt_parabRecon_real uL uAvg uR 1).deriv, parabDerivRight_def, parabRecon_half]
  simp only [smul_eq_mul]; ring

/-- Cubic truncation witness: on $p(x) = x^3$ over $[0, 1]$ ($p'(0) = 0$), `parabDerivLeft` yields
$-1 / 2 \ne 0$. -/
theorem parabDerivLeft_cube_unit : parabDerivLeft 1 (0 : ℝ) ((1 / 2 : ℝ) ^ 3) 1 = -1 / 2 := by
  norm_num [parabDerivLeft_def]

end ParabolicDerivBridge

/-! ### 3. Threshold Desingularization -/

section ThresholdDesingularization

/-- Threshold quotient desingularization returning `a / b` when `ε ≤ b` and `0` when `b < ε`. -/
@[expose] def desingularize (ε a b : ℝ) : ℝ := if ε ≤ b then a / b else 0

/-- Definitional expansion of `desingularize`. -/
theorem desingularize_def (ε a b : ℝ) : desingularize ε a b = if ε ≤ b then a / b else 0 := rfl

/-- Above the threshold (`ε ≤ b`), `desingularize` equals `a / b`. -/
theorem desingularize_of_le {ε b : ℝ} (h : ε ≤ b) (a : ℝ) : desingularize ε a b = a / b := by
  simp [desingularize_def, h]

/-- Strictly below the threshold (`b < ε`), `desingularize` vanishes. -/
theorem desingularize_of_lt {ε b : ℝ} (h : b < ε) (a : ℝ) : desingularize ε a b = 0 := by
  simp [desingularize_def, not_le.mpr h]

/-- Vanishing of `desingularize` when the numerator is `0`. -/
@[simp, grind =] theorem desingularize_zero_left (ε b : ℝ) : desingularize ε 0 b = 0 := by
  simp [desingularize_def]

/-- Oddness of `desingularize` in the numerator `a`. -/
theorem desingularize_neg_left (ε a b : ℝ) : desingularize ε (-a) b = -desingularize ε a b := by
  rw [desingularize_def, desingularize_def]; split_ifs <;> ring

/-- Additivity of `desingularize` in the numerator `a`. -/
theorem desingularize_add_left (ε a₁ a₂ b : ℝ) :
    desingularize ε (a₁ + a₂) b = desingularize ε a₁ b + desingularize ε a₂ b := by
  rw [desingularize_def, desingularize_def, desingularize_def]; split_ifs <;> ring

/-- Scalar homogeneity of `desingularize` in the numerator `a`. -/
theorem desingularize_mul_left (ε c a b : ℝ) :
    desingularize ε (c * a) b = c * desingularize ε a b := by
  rw [desingularize_def, desingularize_def]; split_ifs <;> ring

/-- Exact product recovery above threshold: if $0 < \varepsilon \le b$, then
$b \cdot \mathfrak{D}_\varepsilon(a, b) = a$. -/
theorem mul_desingularize_of_le {ε b : ℝ} (hε : 0 < ε) (hb : ε ≤ b) (a : ℝ) :
    b * desingularize ε a b = a := by
  rw [desingularize_of_le hb, mul_div_cancel₀ a (hε.trans_le hb).ne']

/-- **Sharp uniform magnitude bound**: $|\mathfrak{D}_\varepsilon(a, b)| \le |a| / \varepsilon$ for
$\varepsilon > 0$. -/
theorem abs_desingularize_le {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |desingularize ε a b| ≤ |a| / ε := by
  rw [desingularize_def]; split_ifs with hb
  · rw [abs_div, abs_of_pos (hε.trans_le hb)]
    exact div_le_div_of_nonneg_left (abs_nonneg a) hε hb
  · rw [abs_zero]; exact div_nonneg (abs_nonneg a) hε.le

/-- Sharpness of `abs_desingularize_le` at $b = \varepsilon > 0$. -/
theorem abs_desingularize_self_eq {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    |desingularize ε a ε| = |a| / ε := by rw [desingularize_of_le le_rfl, abs_div, abs_of_pos hε]

/-- Non-negativity of `desingularize` when $\varepsilon \ge 0$ and $a \ge 0$. -/
theorem desingularize_nonneg {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (b : ℝ) :
    0 ≤ desingularize ε a b := by
  rw [desingularize_def]; split_ifs with hb
  · exact div_nonneg ha (hε.trans hb)
  · exact le_rfl

/-- Zero-denominator and subthreshold suppression witness at $\varepsilon = 10^{-9}$. -/
theorem desingularize_witness_subthreshold :
    desingularize (10⁻¹ ^ 9) 1 0 = 0 ∧ desingularize (10⁻¹ ^ 9) 1 (10⁻¹ ^ 10) = 0 := by
  norm_num [desingularize_def]

/-- Superthreshold exact-division witness at $\varepsilon = 10^{-9}$. -/
theorem desingularize_witness_exact : desingularize (10⁻¹ ^ 9) 6 2 = 3 := by
  norm_num [desingularize_def]

end ThresholdDesingularization

/-! ### 4. Smooth Numerical Diffusion Switch Function -/

section SmoothDiffusionSwitch

/-- Rational smooth diffusion switch $\mathcal{H}_{C, m}(\eta) = \frac{(C\eta)^m}{1 + (C\eta)^m}$.
-/
@[expose] def smoothSwitch (C : ℝ) (m : ℕ) (η : ℝ) : ℝ := (C * η) ^ m / (1 + (C * η) ^ m)

/-- Definitional expansion of `smoothSwitch`. -/
theorem smoothSwitch_def (C : ℝ) (m : ℕ) (η : ℝ) :
    smoothSwitch C m η = (C * η) ^ m / (1 + (C * η) ^ m) := rfl

private lemma div_one_add_props {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u / (1 + u) ∧ u / (1 + u) < 1 ∧ 1 - u / (1 + u) = 1 / (1 + u) ∧ u / (1 + u) ≤ u := by
  have hden : 0 < 1 + u := by linarith
  refine ⟨div_nonneg hu hden.le, (div_lt_one hden).mpr (by linarith), ?_,
    div_le_of_le_mul₀ hden.le hu (by nlinarith)⟩
  field_simp [hden.ne']; ring

/-- Vanishing `smoothSwitch C m 0 = 0` at `η = 0` whenever `m ≠ 0`. -/
@[simp, grind =] theorem smoothSwitch_zero (C : ℝ) {m : ℕ} (hm : m ≠ 0) :
    smoothSwitch C m 0 = 0 := by rw [smoothSwitch_def, mul_zero, zero_pow hm, zero_div]

/-- Non-tautology witness at $m = 0$: `smoothSwitch C 0 η = 1 / 2`. -/
@[simp, grind =] theorem smoothSwitch_zero_exp (C η : ℝ) : smoothSwitch C 0 η = 1 / 2 := by
  norm_num [smoothSwitch_def]

/-- Complementarity $1 - \mathcal{H}_{C, m}(\eta) = (1 + (C\eta)^m)^{-1}$ when $1 + (C\eta)^m \ne
0$. -/
theorem one_sub_smoothSwitch {C : ℝ} {m : ℕ} {η : ℝ} (hden : 1 + (C * η) ^ m ≠ 0) :
    1 - smoothSwitch C m η = 1 / (1 + (C * η) ^ m) := by
  rw [smoothSwitch_def]; field_simp [hden]; ring

/-- Non-negativity of `smoothSwitch C m η` whenever $0 \le C\eta$. -/
theorem smoothSwitch_nonneg {C η : ℝ} (h : 0 ≤ C * η) (m : ℕ) : 0 ≤ smoothSwitch C m η :=
  (div_one_add_props (pow_nonneg h m)).1

/-- Strict upper bound `smoothSwitch C m η < 1` whenever $0 \le C\eta$. -/
theorem smoothSwitch_lt_one {C η : ℝ} (h : 0 ≤ C * η) (m : ℕ) : smoothSwitch C m η < 1 :=
  (div_one_add_props (pow_nonneg h m)).2.1

/-- Monomial upper bound `smoothSwitch C m η ≤ (C * η) ^ m` whenever $0 \le C\eta$. -/
theorem smoothSwitch_le_pow {C η : ℝ} (h : 0 ≤ C * η) (m : ℕ) :
    smoothSwitch C m η ≤ (C * η) ^ m := (div_one_add_props (pow_nonneg h m)).2.2.2

/-- Global non-negativity of `smoothSwitch C m η` when `Even m`. -/
theorem smoothSwitch_nonneg_of_even {m : ℕ} (hm : Even m) (C η : ℝ) : 0 ≤ smoothSwitch C m η :=
  (div_one_add_props (hm.pow_nonneg (C * η))).1

/-- Global strict upper bound `smoothSwitch C m η < 1` when `Even m`. -/
theorem smoothSwitch_lt_one_of_even {m : ℕ} (hm : Even m) (C η : ℝ) : smoothSwitch C m η < 1 :=
  (div_one_add_props (hm.pow_nonneg (C * η))).2.1

/-- Global monomial upper bound `smoothSwitch C m η ≤ (C * η) ^ m` when `Even m`. -/
theorem smoothSwitch_le_pow_of_even {m : ℕ} (hm : Even m) (C η : ℝ) :
    smoothSwitch C m η ≤ (C * η) ^ m := (div_one_add_props (hm.pow_nonneg (C * η))).2.2.2

/-- Saturation lower bound $1 - ((C\eta)^m)^{-1} \le \mathcal{H}_{C, m}(\eta)$ for $0 < C\eta$. -/
theorem one_sub_inv_pow_le_smoothSwitch {C η : ℝ} (h : 0 < C * η) (m : ℕ) :
    1 - ((C * η) ^ m)⁻¹ ≤ smoothSwitch C m η := by
  have hp : 0 < (C * η) ^ m := pow_pos h m
  have hcomp : 1 - smoothSwitch C m η = 1 / (1 + (C * η) ^ m) :=
    (div_one_add_props hp.le).2.2.1
  have hle : 1 / (1 + (C * η) ^ m) ≤ ((C * η) ^ m)⁻¹ := by
    rw [← one_div]; exact div_le_div_of_nonneg_left zero_le_one hp (by linarith)
  linarith

/-- Evenness of `smoothSwitch C m` in `η` when `Even m`. -/
theorem smoothSwitch_neg_of_even {m : ℕ} (hm : Even m) (C η : ℝ) :
    smoothSwitch C m (-η) = smoothSwitch C m η := by
  rw [smoothSwitch_def, smoothSwitch_def, mul_neg, hm.neg_pow]

/-- Global continuity of `smoothSwitch C m` on $\mathbb{R}$ when `Even m`. -/
theorem continuous_smoothSwitch_of_even {m : ℕ} (hm : Even m) (C : ℝ) :
    Continuous (smoothSwitch C m) := by
  rw [show smoothSwitch C m = fun η ↦ (C * η) ^ m / (1 + (C * η) ^ m) from rfl]
  exact Continuous.div (by fun_prop) (by fun_prop) fun η ↦ by linarith [hm.pow_nonneg (C * η)]

/-- **Strict monotonicity** of `smoothSwitch C m` on $[0, \infty)$ for $C > 0$ and $m > 0$. -/
theorem strictMonoOn_smoothSwitch {C : ℝ} {m : ℕ} (hC : 0 < C) (hm : 0 < m) :
    StrictMonoOn (smoothSwitch C m) (Set.Ici 0) := by
  intro η₁ hη₁ η₂ _ hlt
  have h1 : 0 ≤ C * η₁ := mul_nonneg hC.le hη₁
  have hpow : (C * η₁) ^ m < (C * η₂) ^ m :=
    pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hlt hC) h1 hm.ne'
  have hp1 : 0 ≤ (C * η₁) ^ m := pow_nonneg h1 m
  rw [smoothSwitch_def, smoothSwitch_def, div_lt_div_iff₀ (by linarith) (by linarith)]; linarith

/-- **Equilibrium-vicinity asymptotic vanishing**: $\lim_{\eta \to 0} \mathcal{H}_{C, m}(\eta) = 0$
for $m \ne 0$. -/
theorem tendsto_smoothSwitch_nhds_zero (C : ℝ) {m : ℕ} (hm : m ≠ 0) :
    Filter.Tendsto (smoothSwitch C m) (nhds 0) (nhds 0) := by
  have hcont : ContinuousAt (fun η : ℝ ↦ (C * η) ^ m / (1 + (C * η) ^ m)) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [mul_zero, zero_pow hm, add_zero]; exact one_ne_zero
  rw [show smoothSwitch C m = fun η : ℝ ↦ (C * η) ^ m / (1 + (C * η) ^ m) from rfl]
  simpa [hm] using hcont.tendsto

/-- **Large-gradient asymptotic saturation**: $\lim_{\eta \to +\infty} \mathcal{H}_{C, m}(\eta) = 1$
for $C > 0$ and $m > 0$. -/
theorem tendsto_smoothSwitch_atTop {C : ℝ} {m : ℕ} (hC : 0 < C) (hm : 0 < m) :
    Filter.Tendsto (smoothSwitch C m) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨max C⁻¹ ((ε⁻¹ + 1) / C), fun η hη ↦ ?_⟩
  have h1 : 1 ≤ C * η := by
    have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hη) hC.le
    rwa [mul_inv_cancel₀ hC.ne'] at this
  have h2 : ε⁻¹ + 1 ≤ C * η := by
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hη) hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at this
  have hpow : C * η ≤ (C * η) ^ m := le_self_pow₀ h1 hm.ne'
  have hpos : 0 < C * η := zero_lt_one.trans_le h1
  rw [Real.dist_eq, abs_of_neg (by linarith [smoothSwitch_lt_one hpos.le m]), neg_sub,
    one_sub_smoothSwitch (by linarith [pow_nonneg hpos.le m])]
  simpa using div_lt_div_of_pos_left one_pos (inv_pos.mpr hε) (by linarith : ε⁻¹ < 1 + (C * η) ^ m)

/-- Near-equilibrium suppression witness for $(C, m) = (6, 20)$ at $\eta = 1 / 12$. -/
theorem smoothSwitch_six_twenty_near_eq :
    0 ≤ smoothSwitch 6 20 (1 / 12) ∧ smoothSwitch 6 20 (1 / 12) ≤ (1 / 2 : ℝ) ^ 20 ∧
      smoothSwitch 6 20 (1 / 12) < 10⁻¹ ^ 6 := by
  have hnn : (0 : ℝ) ≤ 6 * (1 / 12) := by norm_num
  have hle : smoothSwitch 6 20 (1 / 12) ≤ (1 / 2 : ℝ) ^ 20 := by
    have h := smoothSwitch_le_pow hnn 20; norm_num at h ⊢; exact h
  exact ⟨smoothSwitch_nonneg hnn 20, hle, hle.trans_lt (by norm_num)⟩

/-- Away-from-equilibrium saturation witness for $(C, m) = (6, 20)$ at $\eta = 1$. -/
theorem smoothSwitch_six_twenty_shock :
    1 - 10⁻¹ ^ 15 < smoothSwitch 6 20 1 ∧ 1 - (6 : ℝ)⁻¹ ^ 20 ≤ smoothSwitch 6 20 1 ∧
      smoothSwitch 6 20 1 < 1 := by
  have hpos : (0 : ℝ) < 6 * 1 := by norm_num
  have hlo : 1 - (6 : ℝ)⁻¹ ^ 20 ≤ smoothSwitch 6 20 1 := by
    have h := one_sub_inv_pow_le_smoothSwitch hpos 20; norm_num at h ⊢; exact h
  exact ⟨lt_of_lt_of_le (by norm_num) hlo, hlo, smoothSwitch_lt_one hpos.le 20⟩

end SmoothDiffusionSwitch

/-! ### 5. Harten–Yee Entropy-Fix Modulus and Regularized Upwind Weights -/

section HartenYeeSplitting

/-- Harten–Yee entropy-fix regularized absolute value $|\lambda|_\delta$, equal to $|\lambda|$ when
$|\lambda| \ge \delta$ and $(\lambda^2 + \delta^2) / (2\delta)$ on $|\lambda| < \delta$. -/
@[expose] def hartenYeeAbs (δ lam : ℝ) : ℝ :=
  if δ ≤ |lam| then |lam| else (lam ^ 2 + δ ^ 2) / (2 * δ)

/-- Definitional expansion of `hartenYeeAbs`. -/
theorem hartenYeeAbs_def (δ lam : ℝ) :
    hartenYeeAbs δ lam = if δ ≤ |lam| then |lam| else (lam ^ 2 + δ ^ 2) / (2 * δ) := rfl

/-- Outside `[-δ, δ]`, `hartenYeeAbs` equals `|lam|`. -/
theorem hartenYeeAbs_of_le {δ lam : ℝ} (h : δ ≤ |lam|) : hartenYeeAbs δ lam = |lam| := by
  simp [hartenYeeAbs_def, h]

/-- Inside `(-δ, δ)`, `hartenYeeAbs` equals `(lam ^ 2 + δ ^ 2) / (2 * δ)`. -/
theorem hartenYeeAbs_of_lt {δ lam : ℝ} (h : |lam| < δ) :
    hartenYeeAbs δ lam = (lam ^ 2 + δ ^ 2) / (2 * δ) := by simp [hartenYeeAbs_def, not_le.mpr h]

/-- For $\delta \le 0$, `hartenYeeAbs δ lam = |lam|`. -/
theorem hartenYeeAbs_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) (lam : ℝ) : hartenYeeAbs δ lam = |lam| :=
  hartenYeeAbs_of_le (hδ.trans (abs_nonneg lam))

/-- At $\delta = 0$, `hartenYeeAbs 0 lam = |lam|`. -/
@[simp, grind =] theorem hartenYeeAbs_zero (lam : ℝ) : hartenYeeAbs 0 lam = |lam| :=
  hartenYeeAbs_of_nonpos le_rfl lam

/-- Evenness of `hartenYeeAbs δ` in `lam`. -/
@[simp, grind =] theorem hartenYeeAbs_neg (δ lam : ℝ) :
    hartenYeeAbs δ (-lam) = hartenYeeAbs δ lam := by
  rw [hartenYeeAbs_def, hartenYeeAbs_def, abs_neg, neg_sq]

/-- Invariance of `hartenYeeAbs δ` under taking absolute value of `lam`. -/
@[simp, grind =] theorem hartenYeeAbs_abs (δ lam : ℝ) :
    hartenYeeAbs δ |lam| = hartenYeeAbs δ lam := by
  rw [hartenYeeAbs_def, hartenYeeAbs_def, abs_abs, sq_abs]

/-- At zero wave speed and $\delta \ge 0$, `hartenYeeAbs δ 0 = δ / 2`. -/
theorem hartenYeeAbs_zero_right {δ : ℝ} (hδ : 0 ≤ δ) : hartenYeeAbs δ 0 = δ / 2 := by
  rcases hδ.eq_or_lt with rfl | hpos
  · simp
  · rw [hartenYeeAbs_of_lt (by simpa using hpos)]; field_simp [hpos.ne']; ring

/-- Matching at $\lambda = \delta \ge 0$: `hartenYeeAbs δ δ = δ`. -/
theorem hartenYeeAbs_self {δ : ℝ} (hδ : 0 ≤ δ) : hartenYeeAbs δ δ = δ := by
  rw [hartenYeeAbs_of_le (le_abs_self δ), abs_of_nonneg hδ]

private lemma hartenYee_quad_sub_abs {δ : ℝ} (hδ : 0 < δ) (lam : ℝ) :
    (lam ^ 2 + δ ^ 2) / (2 * δ) - |lam| = (|lam| - δ) ^ 2 / (2 * δ) := by
  have hsq : |lam| ^ 2 = lam ^ 2 := sq_abs lam
  field_simp [hδ.ne']; linarith

/-- **Universal domination**: $|\lambda| \le |\lambda|_\delta$ for all $\delta, \lambda \in
\mathbb{R}$. -/
theorem abs_le_hartenYeeAbs (δ lam : ℝ) : |lam| ≤ hartenYeeAbs δ lam := by
  rw [hartenYeeAbs_def]; split_ifs with h
  · exact le_rfl
  · have hδ : 0 < δ := (abs_nonneg lam).trans_lt (not_le.mp h)
    linarith [hartenYee_quad_sub_abs hδ lam,
      show 0 ≤ (|lam| - δ) ^ 2 / (2 * δ) from div_nonneg (sq_nonneg _) (by positivity)]

/-- Non-negativity of `hartenYeeAbs δ lam` for all $\delta, \lambda \in \mathbb{R}$. -/
theorem hartenYeeAbs_nonneg (δ lam : ℝ) : 0 ≤ hartenYeeAbs δ lam :=
  (abs_nonneg lam).trans (abs_le_hartenYeeAbs δ lam)

/-- Strictly inside `(-δ, δ)`, `|lam| < hartenYeeAbs δ lam`. -/
theorem abs_lt_hartenYeeAbs_of_lt {δ lam : ℝ} (h : |lam| < δ) : |lam| < hartenYeeAbs δ lam := by
  have hδ : 0 < δ := (abs_nonneg lam).trans_lt h
  rw [hartenYeeAbs_of_lt h]
  linarith [hartenYee_quad_sub_abs hδ lam, show 0 < (|lam| - δ) ^ 2 / (2 * δ) from
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)) (by positivity)]

/-- **Uniform positive lower bound**: $\delta / 2 \le |\lambda|_\delta$ for $\delta > 0$. -/
theorem half_le_hartenYeeAbs {δ : ℝ} (hδ : 0 < δ) (lam : ℝ) : δ / 2 ≤ hartenYeeAbs δ lam := by
  rw [hartenYeeAbs_def]; split_ifs with h
  · linarith
  · have hnn : 0 ≤ lam ^ 2 / (2 * δ) := div_nonneg (sq_nonneg lam) (by positivity)
    have hid : (lam ^ 2 + δ ^ 2) / (2 * δ) - δ / 2 = lam ^ 2 / (2 * δ) := by
      field_simp [hδ.ne']; ring
    linarith

/-- Strict positivity of `hartenYeeAbs δ lam` whenever $\delta > 0$. -/
theorem hartenYeeAbs_pos {δ : ℝ} (hδ : 0 < δ) (lam : ℝ) : 0 < hartenYeeAbs δ lam :=
  (half_pos hδ).trans_le (half_le_hartenYeeAbs hδ lam)

/-- Exact vanishing characterization: `hartenYeeAbs δ lam = 0` iff `δ ≤ 0` and `lam = 0`. -/
@[simp, grind =] theorem hartenYeeAbs_eq_zero_iff (δ lam : ℝ) :
    hartenYeeAbs δ lam = 0 ↔ δ ≤ 0 ∧ lam = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hδ, hlam⟩ ↦ by rw [hlam, hartenYeeAbs_of_nonpos hδ, abs_zero]⟩
  have hlam : lam = 0 := abs_nonpos_iff.mp ((abs_le_hartenYeeAbs δ lam).trans h0.le)
  exact ⟨by by_contra hpos; exact (hartenYeeAbs_pos (not_le.mp hpos) lam).ne' h0, hlam⟩

/-- **Global continuity** of $\lambda \mapsto |\lambda|_\delta$ on $\mathbb{R}$ for every $\delta$.
-/
theorem continuous_hartenYeeAbs (δ : ℝ) : Continuous (hartenYeeAbs δ) := by
  rw [show hartenYeeAbs δ =
    fun lam ↦ if δ ≤ |lam| then |lam| else (lam ^ 2 + δ ^ 2) / (2 * δ) from rfl]
  refine continuous_if_le continuous_const continuous_abs
    continuous_abs.continuousOn (by fun_prop) fun lam h ↦ ?_
  rcases eq_or_ne δ 0 with rfl | hne
  · rw [abs_eq_zero.mp h.symm]; norm_num
  · rw [← h, show lam ^ 2 = δ ^ 2 by rw [← sq_abs, ← h]]; field_simp [hne]; ring

/-- Positive Harten–Yee regularized upwind weight $(|\lambda|_\delta + \lambda) /
(2\,|\lambda|_\delta)$ ($1 / 2$ when $\delta \le 0$ and $\lambda = 0$). -/
@[expose] def upwindWeightPos (δ lam : ℝ) : ℝ :=
  if δ ≤ 0 ∧ lam = 0 then 1 / 2 else (hartenYeeAbs δ lam + lam) / (2 * hartenYeeAbs δ lam)

/-- Negative Harten–Yee regularized upwind weight $(|\lambda|_\delta - \lambda) /
(2\,|\lambda|_\delta)$ ($1 / 2$ when $\delta \le 0$ and $\lambda = 0$). -/
@[expose] def upwindWeightNeg (δ lam : ℝ) : ℝ :=
  if δ ≤ 0 ∧ lam = 0 then 1 / 2 else (hartenYeeAbs δ lam - lam) / (2 * hartenYeeAbs δ lam)

/-- Definitional expansion of `upwindWeightPos`. -/
theorem upwindWeightPos_def (δ lam : ℝ) : upwindWeightPos δ lam =
    if δ ≤ 0 ∧ lam = 0 then 1 / 2 else (hartenYeeAbs δ lam + lam) / (2 * hartenYeeAbs δ lam) := rfl

/-- Definitional expansion of `upwindWeightNeg`. -/
theorem upwindWeightNeg_def (δ lam : ℝ) : upwindWeightNeg δ lam =
    if δ ≤ 0 ∧ lam = 0 then 1 / 2 else (hartenYeeAbs δ lam - lam) / (2 * hartenYeeAbs δ lam) := rfl

/-- Smooth quotient representation of `upwindWeightPos` for $\delta > 0$. -/
theorem upwindWeightPos_of_pos {δ : ℝ} (hδ : 0 < δ) (lam : ℝ) :
    upwindWeightPos δ lam = (hartenYeeAbs δ lam + lam) / (2 * hartenYeeAbs δ lam) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hδ h.1.not_gt

/-- Smooth quotient representation of `upwindWeightNeg` for $\delta > 0$. -/
theorem upwindWeightNeg_of_pos {δ : ℝ} (hδ : 0 < δ) (lam : ℝ) :
    upwindWeightNeg δ lam = (hartenYeeAbs δ lam - lam) / (2 * hartenYeeAbs δ lam) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hδ h.1.not_gt

/-- Quotient representation of `upwindWeightPos` for $\lambda \ne 0$. -/
theorem upwindWeightPos_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (δ : ℝ) :
    upwindWeightPos δ lam = (hartenYeeAbs δ lam + lam) / (2 * hartenYeeAbs δ lam) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h.2 hlam

/-- Quotient representation of `upwindWeightNeg` for $\lambda \ne 0$. -/
theorem upwindWeightNeg_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (δ : ℝ) :
    upwindWeightNeg δ lam = (hartenYeeAbs δ lam - lam) / (2 * hartenYeeAbs δ lam) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h.2 hlam

/-- Value of `upwindWeightPos` at zero wave speed: `upwindWeightPos δ 0 = 1 / 2`. -/
@[simp, grind =] theorem upwindWeightPos_zero_right (δ : ℝ) : upwindWeightPos δ 0 = 1 / 2 := by
  rw [upwindWeightPos_def]; split_ifs with h
  · rfl
  · field_simp [(hartenYeeAbs_eq_zero_iff δ 0).not.mpr h]; ring

/-- Value of `upwindWeightNeg` at zero wave speed: `upwindWeightNeg δ 0 = 1 / 2`. -/
@[simp, grind =] theorem upwindWeightNeg_zero_right (δ : ℝ) : upwindWeightNeg δ 0 = 1 / 2 := by
  rw [upwindWeightNeg_def]; split_ifs with h
  · rfl
  · field_simp [(hartenYeeAbs_eq_zero_iff δ 0).not.mpr h]; ring

/-- Sign-reversal symmetry `upwindWeightPos δ (-lam) = upwindWeightNeg δ lam`. -/
@[simp, grind =] theorem upwindWeightPos_neg (δ lam : ℝ) :
    upwindWeightPos δ (-lam) = upwindWeightNeg δ lam := by
  simp only [upwindWeightPos_def, upwindWeightNeg_def, neg_eq_zero, hartenYeeAbs_neg,
    sub_eq_add_neg]

/-- Sign-reversal symmetry `upwindWeightNeg δ (-lam) = upwindWeightPos δ lam`. -/
@[simp, grind =] theorem upwindWeightNeg_neg (δ lam : ℝ) :
    upwindWeightNeg δ (-lam) = upwindWeightPos δ lam := by
  simpa using (upwindWeightPos_neg δ (-lam)).symm

/-- **Partition of unity**: `upwindWeightPos δ lam + upwindWeightNeg δ lam = 1`. -/
@[simp, grind =] theorem upwindWeightPos_add_upwindWeightNeg (δ lam : ℝ) :
    upwindWeightPos δ lam + upwindWeightNeg δ lam = 1 := by
  rw [upwindWeightPos_def, upwindWeightNeg_def]; split_ifs with h
  · norm_num
  · field_simp [(hartenYeeAbs_eq_zero_iff δ lam).not.mpr h]; ring

/-- Complementarity `upwindWeightNeg δ lam = 1 - upwindWeightPos δ lam`. -/
theorem upwindWeightNeg_eq_one_sub (δ lam : ℝ) :
    upwindWeightNeg δ lam = 1 - upwindWeightPos δ lam := by
  linarith [upwindWeightPos_add_upwindWeightNeg δ lam]

/-- Non-negativity of `upwindWeightPos δ lam` for all $\delta, \lambda \in \mathbb{R}$. -/
theorem upwindWeightPos_nonneg (δ lam : ℝ) : 0 ≤ upwindWeightPos δ lam := by
  rw [upwindWeightPos_def]; split_ifs
  · norm_num
  · have hnn := hartenYeeAbs_nonneg δ lam
    have hlo : -hartenYeeAbs δ lam ≤ lam := neg_le_of_abs_le (abs_le_hartenYeeAbs δ lam)
    exact div_nonneg (by linarith) (by positivity)

/-- Non-negativity of `upwindWeightNeg δ lam` for all $\delta, \lambda \in \mathbb{R}$. -/
theorem upwindWeightNeg_nonneg (δ lam : ℝ) : 0 ≤ upwindWeightNeg δ lam := by
  rw [← upwindWeightPos_neg]; exact upwindWeightPos_nonneg δ (-lam)

/-- Upper bound `upwindWeightPos δ lam ≤ 1` for all $\delta, \lambda \in \mathbb{R}$. -/
theorem upwindWeightPos_le_one (δ lam : ℝ) : upwindWeightPos δ lam ≤ 1 := by
  linarith [upwindWeightPos_add_upwindWeightNeg δ lam, upwindWeightNeg_nonneg δ lam]

/-- Upper bound `upwindWeightNeg δ lam ≤ 1` for all $\delta, \lambda \in \mathbb{R}$. -/
theorem upwindWeightNeg_le_one (δ lam : ℝ) : upwindWeightNeg δ lam ≤ 1 := by
  linarith [upwindWeightPos_add_upwindWeightNeg δ lam, upwindWeightPos_nonneg δ lam]

/-- Regularized positive wave-speed recovery $(|\lambda|_\delta + \lambda) / 2$. -/
theorem hartenYeeAbs_mul_upwindWeightPos (δ lam : ℝ) :
    hartenYeeAbs δ lam * upwindWeightPos δ lam = (hartenYeeAbs δ lam + lam) / 2 := by
  rw [upwindWeightPos_def]; split_ifs with h
  · rcases h with ⟨hδ, rfl⟩; rw [hartenYeeAbs_of_nonpos hδ]; norm_num
  · field_simp [(hartenYeeAbs_eq_zero_iff δ lam).not.mpr h]

/-- Regularized negative wave-speed recovery $(|\lambda|_\delta - \lambda) / 2$. -/
theorem hartenYeeAbs_mul_upwindWeightNeg (δ lam : ℝ) :
    hartenYeeAbs δ lam * upwindWeightNeg δ lam = (hartenYeeAbs δ lam - lam) / 2 := by
  rw [← upwindWeightPos_neg, ← hartenYeeAbs_neg δ lam, hartenYeeAbs_mul_upwindWeightPos,
    hartenYeeAbs_neg, sub_eq_add_neg]

/-- Exact wave-speed decomposition $|\lambda|_\delta\,(w_\delta^+(\lambda) - w_\delta^-(\lambda)) =
\lambda$. -/
theorem hartenYeeAbs_mul_upwindWeight_sub (δ lam : ℝ) :
    hartenYeeAbs δ lam * (upwindWeightPos δ lam - upwindWeightNeg δ lam) = lam := by
  rw [mul_sub, hartenYeeAbs_mul_upwindWeightPos, hartenYeeAbs_mul_upwindWeightNeg]; ring

/-- Outside `[-δ, δ]` for `0 < lam`, `upwindWeightPos δ lam = 1`. -/
theorem upwindWeightPos_eq_one_of_pos {δ lam : ℝ} (hδ : δ ≤ |lam|) (hlam : 0 < lam) :
    upwindWeightPos δ lam = 1 := by
  rw [upwindWeightPos_of_ne_zero hlam.ne', hartenYeeAbs_of_le hδ, abs_of_pos hlam]
  field_simp [hlam.ne']; ring

/-- Outside `[-δ, δ]` for `0 < lam`, `upwindWeightNeg δ lam = 0`. -/
theorem upwindWeightNeg_eq_zero_of_pos {δ lam : ℝ} (hδ : δ ≤ |lam|) (hlam : 0 < lam) :
    upwindWeightNeg δ lam = 0 := by
  rw [upwindWeightNeg_eq_one_sub, upwindWeightPos_eq_one_of_pos hδ hlam, sub_self]

/-- Outside `[-δ, δ]` for `lam < 0`, `upwindWeightPos δ lam = 0`. -/
theorem upwindWeightPos_eq_zero_of_neg {δ lam : ℝ} (hδ : δ ≤ |lam|) (hlam : lam < 0) :
    upwindWeightPos δ lam = 0 := by
  rw [upwindWeightPos_of_ne_zero hlam.ne, hartenYeeAbs_of_le hδ, abs_of_neg hlam]; ring

/-- Outside `[-δ, δ]` for `lam < 0`, `upwindWeightNeg δ lam = 1`. -/
theorem upwindWeightNeg_eq_one_of_neg {δ lam : ℝ} (hδ : δ ≤ |lam|) (hlam : lam < 0) :
    upwindWeightNeg δ lam = 1 := by
  rw [upwindWeightNeg_eq_one_sub, upwindWeightPos_eq_zero_of_neg hδ hlam, sub_zero]

/-- Consistency with $\max(\lambda, 0) / \lambda$ when $\delta \le |\lambda|$ and $\lambda \ne 0$.
-/
theorem upwindWeightPos_eq_max_div {δ lam : ℝ} (hδ : δ ≤ |lam|) (hlam : lam ≠ 0) :
    upwindWeightPos δ lam = max lam 0 / lam := by
  rcases hlam.lt_or_gt with hneg | hpos
  · rw [upwindWeightPos_eq_zero_of_neg hδ hneg, max_eq_right hneg.le, zero_div]
  · rw [upwindWeightPos_eq_one_of_pos hδ hpos, max_eq_left hpos.le, div_self hlam]

/-- Consistency with $\min(\lambda, 0) / \lambda$ when $\delta \le |\lambda|$ and $\lambda \ne 0$.
-/
theorem upwindWeightNeg_eq_min_div {δ lam : ℝ} (hδ : δ ≤ |lam|) (hlam : lam ≠ 0) :
    upwindWeightNeg δ lam = min lam 0 / lam := by
  rcases hlam.lt_or_gt with hneg | hpos
  · rw [upwindWeightNeg_eq_one_of_neg hδ hneg, min_eq_left hneg.le, div_self hlam]
  · rw [upwindWeightNeg_eq_zero_of_pos hδ hpos, min_eq_right hpos.le, zero_div]

/-- Strictly inside `(-δ, δ)`, `upwindWeightPos δ lam ∈ Set.Ioo 0 1`. -/
theorem upwindWeightPos_mem_Ioo_of_abs_lt {δ lam : ℝ} (h : |lam| < δ) :
    upwindWeightPos δ lam ∈ Set.Ioo 0 1 := by
  have hδ : 0 < δ := (abs_nonneg lam).trans_lt h
  have hposA : 0 < hartenYeeAbs δ lam := hartenYeeAbs_pos hδ lam
  have hltA : |lam| < hartenYeeAbs δ lam := abs_lt_hartenYeeAbs_of_lt h
  have hlo : -hartenYeeAbs δ lam < lam := neg_lt_of_abs_lt hltA
  have hhi : lam < hartenYeeAbs δ lam := lt_of_abs_lt hltA
  rw [Set.mem_Ioo, upwindWeightPos_of_pos hδ]
  exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Strictly inside `(-δ, δ)`, `upwindWeightNeg δ lam ∈ Set.Ioo 0 1`. -/
theorem upwindWeightNeg_mem_Ioo_of_abs_lt {δ lam : ℝ} (h : |lam| < δ) :
    upwindWeightNeg δ lam ∈ Set.Ioo 0 1 := by
  rw [← upwindWeightPos_neg]; exact upwindWeightPos_mem_Ioo_of_abs_lt (by simpa using h)

/-- Global continuity of `upwindWeightPos δ` on $\mathbb{R}$ for $\delta > 0$. -/
theorem continuous_upwindWeightPos {δ : ℝ} (hδ : 0 < δ) : Continuous (upwindWeightPos δ) := by
  rw [show upwindWeightPos δ =
    fun lam ↦ (hartenYeeAbs δ lam + lam) / (2 * hartenYeeAbs δ lam) by
    ext lam; exact upwindWeightPos_of_pos hδ lam]
  exact ((continuous_hartenYeeAbs δ).add continuous_id).div
    (continuous_const.mul (continuous_hartenYeeAbs δ))
    (fun lam ↦ mul_ne_zero two_ne_zero (hartenYeeAbs_pos hδ lam).ne')

/-- Global continuity of `upwindWeightNeg δ` on $\mathbb{R}$ for $\delta > 0$. -/
theorem continuous_upwindWeightNeg {δ : ℝ} (hδ : 0 < δ) : Continuous (upwindWeightNeg δ) := by
  rw [show upwindWeightNeg δ = fun lam ↦ 1 - upwindWeightPos δ lam by
    ext lam; exact upwindWeightNeg_eq_one_sub δ lam]
  exact continuous_const.sub (continuous_upwindWeightPos hδ)

/-- Subthreshold smoothing witness at $(\delta, \lambda) = (1, 1 / 2)$. -/
theorem hartenYee_subthreshold_witness :
    hartenYeeAbs 1 (1 / 2) = 5 / 8 ∧ upwindWeightPos 1 (1 / 2) = 9 / 10 ∧
      upwindWeightNeg 1 (1 / 2) = 1 / 10 := by
  norm_num [hartenYeeAbs_def, upwindWeightPos_def, upwindWeightNeg_def]

/-- Superthreshold exact-upwind witness at $(\delta, \lambda) = (1, 2)$. -/
theorem hartenYee_superthreshold_witness :
    hartenYeeAbs 1 2 = 2 ∧ upwindWeightPos 1 2 = 1 ∧ upwindWeightNeg 1 2 = 0 := by
  norm_num [hartenYeeAbs_def, upwindWeightPos_def, upwindWeightNeg_def]

end HartenYeeSplitting

end NumericalAnalysis.FiniteVolume
