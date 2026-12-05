module

public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Entropy-Conservative and Entropy-Dissipative Semi-Discrete Finite-Difference Schemes

Reusable infrastructure for Tadmor's entropy-conservative (EC) and entropy-stable (ES)
semi-discrete conservative finite-difference schemes, two-state discrete jump and logarithmic-mean
calculus, the Ismail–Roe sixth-order inverse logarithmic mean approximation, LeFloch–Mercier–Rohde
fourth-order EC stencil fluxes, and Fjordholm–Mishra–Tadmor high-order ES fluxes with Barth-scaled
Roe matrix diffusion and sign-preserving reconstructed entropy-variable jumps.

## Main declarations

- **Two-state jump, arithmetic mean, and discrete jump calculus**: `stateJump`, `stateAvg`,
  `stateJump_mul`, `stateJump_sq`, `stateJump_inv`, `stateJump_pow_inv`, `stateJump_div_sq`,
  `stateJump_div_eq`, `stateJump_log_eq_div_logMean`, `stateJump_log_abs_of_neg`.
- **Ismail–Roe sixth-order inverse logarithmic mean approximation**: `ismailRoeZeta`,
  `ismailRoeInvLogMean`, `ismailRoeInvLogMean_self`, `ismailRoeInvLogMean_comm`,
  `ismailRoeInvLogMean_pos`, `abs_ismailRoeZeta_lt_one`, `inv_logMean_eq_div_stateAvg`,
  `ismailRoeInvLogMean_le_inv_logMean`, `abs_inv_logMean_sub_ismailRoeInvLogMean_le`.
- **Tadmor semi-discrete conservative finite-difference schemes**: `fdConsRHS`,
  `tadmorNumEntropyFlux`, `tadmorNumEntropyFlux_self`, `tadmorNumEntropyFlux_comm`,
  `dotProduct_sub_eq_tadmorNumEntropyFlux_sub`, `hasDerivAt_entropy_fdCons_of_tadmor`,
  `hasDerivAt_entropy_fdCons_ec`, `deriv_entropy_fdCons_ec_add_eq_zero`,
  `deriv_entropy_fdCons_es_le`, `deriv_entropy_fdCons_entropyStableFlux_eq`,
  `hasDerivAt_sum_fdCons_periodic`, `hasDerivAt_sum_entropy_fdCons_ec_periodic`,
  `deriv_sum_entropy_fdCons_es_periodic_nonpos`,
  `hasDerivAt_sum_entropy_fdCons_entropyStableFlux_periodic`.
- **LeFloch–Mercier–Rohde fourth-order EC flux and Barth-scaled reconstructed high-order ES flux**:
  `leFlochFourthOrderFlux`, `leFlochFourthOrderEntropyFlux`, `leFlochFourthOrderFlux_const`,
  `leFlochFourthOrderEntropyFlux_const`, `leFlochFourthOrderFlux_sub_prev`,
  `leFlochFourthOrderEntropyFlux_sub_prev`, `hasDerivAt_entropy_leFlochFourthOrder_of_tadmor`,
  `hasDerivAt_entropy_leFlochFourthOrder_ec`,
  `hasDerivAt_sum_entropy_leFlochFourthOrder_ec_periodic`, `roeEntropyDiffusion`,
  `isSymm_roeEntropyDiffusion`, `posSemidef_roeEntropyDiffusion`, `posDef_roeEntropyDiffusion`,
  `dotProduct_roeEntropyDiffusion_reconstructed_nonneg`, `highOrderESFlux`,
  `highOrderESEntropyFlux`, `hasDerivAt_entropy_highOrderES_leFloch`,
  `deriv_entropy_highOrderES_leFloch_le`, `deriv_sum_entropy_highOrderES_leFloch_periodic_nonpos`.
- **Inviscid Burgers and Ismail–Roe sharpness witnesses**: `ismailRoeInvLogMean_one_three`,
  `abs_inv_logMean_sub_ismailRoeInvLogMean_one_three_le`, `tadmorNumEntropyFlux_burgersECFlux`,
  `burgersPeriodic4`, `leFlochFourthOrderFlux_burgers_ne_twoPoint`,
  `leFlochFourthOrderRHS_burgers_ne_zero`, `hasDerivAt_sum_entropy_burgers_leFloch_periodic`,
  `deriv_sum_entropy_burgers_highOrderES_neg`, `deriv_sum_entropy_burgers_highOrderES_signViol_pos`.
-/

@[expose] public section

open scoped Matrix
open NumericalAnalysis.SummationByParts
namespace NumericalAnalysis
/-! ### 1. Two-State Jump, Arithmetic Mean, and Discrete Jump Calculus -/
section StateJump
/-- Two-state interface jump `⟦a⟧ = aR - aL` from left state `aL` to right state `aR`. -/
def stateJump {α : Type*} [Sub α] (aL aR : α) : α := aR - aL

theorem stateJump_def {α : Type*} [Sub α] (aL aR : α) : stateJump aL aR = aR - aL := rfl

@[simp, grind =]
theorem stateJump_apply {α : Type*} [Sub α] (aL aR : α) : stateJump aL aR = aR - aL := rfl
section Group
variable {α : Type*} [AddCommGroup α]
/-- On equal states, `stateJump a a = 0`. -/
theorem stateJump_self (a : α) : stateJump a a = 0 := sub_self a

/-- Swapping left and right states negates `stateJump`. -/
theorem stateJump_swap (aL aR : α) : stateJump aR aL = -stateJump aL aR := (neg_sub aR aL).symm

/-- Additivity of `stateJump`. -/
theorem stateJump_add (aL aR bL bR : α) :
    stateJump (aL + bL) (aR + bR) = stateJump aL aR + stateJump bL bR := by
  simp only [stateJump_apply]; abel

/-- Subtraction linearity of `stateJump`. -/
theorem stateJump_sub (aL aR bL bR : α) :
    stateJump (aL - bL) (aR - bR) = stateJump aL aR - stateJump bL bR := by
  simp only [stateJump_apply]; abel

/-- Negation linearity of `stateJump`. -/
theorem stateJump_neg (aL aR : α) : stateJump (-aL) (-aR) = -stateJump aL aR := by
  simp only [stateJump_apply]; abel
end Group
/-- Scalar-multiplication linearity of `stateJump`. -/
theorem stateJump_smul {R α : Type*} [Semiring R] [AddCommGroup α] [Module R α]
    (c : R) (aL aR : α) : stateJump (c • aL) (c • aR) = c • stateJump aL aR := by
  rw [stateJump_apply, stateJump_apply, smul_sub]

/-- Constant-factor linearity of `stateJump` in a ring. -/
theorem stateJump_const_mul {R : Type*} [Ring R] (c aL aR : R) :
    stateJump (c * aL) (c * aR) = c * stateJump aL aR := by
  rw [stateJump_apply, stateJump_apply, mul_sub]
end StateJump
section StateAvgAndCalculus
/-- Two-state arithmetic mean `ā = (aL + aR) / 2` of real scalars `aL, aR`. -/
noncomputable def stateAvg (aL aR : ℝ) : ℝ := (aL + aR) / 2

theorem stateAvg_def (aL aR : ℝ) : stateAvg aL aR = (aL + aR) / 2 := rfl

@[simp, grind =]
theorem stateAvg_apply (aL aR : ℝ) : stateAvg aL aR = (aL + aR) / 2 := rfl

/-- On equal states, `stateAvg a a = a`. -/
theorem stateAvg_self (a : ℝ) : stateAvg a a = a := by rw [stateAvg_apply]; ring

/-- Symmetry of the two-state arithmetic mean: `stateAvg aL aR = stateAvg aR aL`. -/
theorem stateAvg_comm (aL aR : ℝ) : stateAvg aL aR = stateAvg aR aL := by
  rw [stateAvg_apply, stateAvg_apply, add_comm]

/-- Additivity of `stateAvg`. -/
theorem stateAvg_add (aL aR bL bR : ℝ) :
    stateAvg (aL + bL) (aR + bR) = stateAvg aL aR + stateAvg bL bR := by
  simp only [stateAvg_apply]; ring

/-- Subtraction linearity of `stateAvg`. -/
theorem stateAvg_sub (aL aR bL bR : ℝ) :
    stateAvg (aL - bL) (aR - bR) = stateAvg aL aR - stateAvg bL bR := by
  simp only [stateAvg_apply]; ring

/-- Negation linearity of `stateAvg`. -/
theorem stateAvg_neg (aL aR : ℝ) : stateAvg (-aL) (-aR) = -stateAvg aL aR := by
  simp only [stateAvg_apply]; ring

/-- Constant-factor linearity of `stateAvg`. -/
theorem stateAvg_const_mul (c aL aR : ℝ) :
    stateAvg (c * aL) (c * aR) = c * stateAvg aL aR := by
  simp only [stateAvg_apply]; ring

/-- Strict positivity of `stateAvg aL aR` when `0 < aL` and `0 < aR`. -/
theorem stateAvg_pos {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) : 0 < stateAvg aL aR := by
  rw [stateAvg_apply]; linarith

/-- Strict negativity of `stateAvg aL aR` when `aL < 0` and `aR < 0`. -/
theorem stateAvg_neg_of_neg {aL aR : ℝ} (haL : aL < 0) (haR : aR < 0) : stateAvg aL aR < 0 := by
  rw [stateAvg_apply]; linarith

/-- Discrete Leibniz product rule: `⟦a * b⟧ = ā * ⟦b⟧ + b̄ * ⟦a⟧`. -/
theorem stateJump_mul (aL aR bL bR : ℝ) :
    stateJump (aL * bL) (aR * bR) =
      stateAvg aL aR * stateJump bL bR + stateAvg bL bR * stateJump aL aR := by
  simp only [stateJump_apply, stateAvg_apply]; ring

/-- Discrete square jump rule: `⟦a²⟧ = 2 * ā * ⟦a⟧`. -/
theorem stateJump_sq (aL aR : ℝ) :
    stateJump (aL ^ 2) (aR ^ 2) = 2 * stateAvg aL aR * stateJump aL aR := by
  simp only [stateJump_apply, stateAvg_apply]; ring

/-- Discrete reciprocal jump rule:
`⟦a⁻¹⟧ = -(a⁻¹)̄ / ā * ⟦a⟧` whenever `aL ≠ 0`, `aR ≠ 0`, and `stateAvg aL aR ≠ 0`. -/
theorem stateJump_inv {aL aR : ℝ} (haL : aL ≠ 0) (haR : aR ≠ 0) (havg : stateAvg aL aR ≠ 0) :
    stateJump aL⁻¹ aR⁻¹ = -(stateAvg aL⁻¹ aR⁻¹ / stateAvg aL aR) * stateJump aL aR := by
  have hsum : aL + aR ≠ 0 := fun h0 ↦ havg (by rw [stateAvg_apply, h0, zero_div])
  simp only [stateJump_apply, stateAvg_apply]; field_simp; ring

/-- Discrete power-reciprocal jump rule:
`⟦(a ^ n)⁻¹⟧ = -⟦a ^ n⟧ * ((a ^ n)⁻¹)̄ / (a ^ n)̄`. -/
theorem stateJump_pow_inv {aL aR : ℝ} (n : ℕ) (haL : aL ≠ 0) (haR : aR ≠ 0)
    (havg : stateAvg (aL ^ n) (aR ^ n) ≠ 0) :
    stateJump ((aL ^ n)⁻¹) ((aR ^ n)⁻¹) =
      -stateJump (aL ^ n) (aR ^ n) *
        (stateAvg ((aL ^ n)⁻¹) ((aR ^ n)⁻¹) / stateAvg (aL ^ n) (aR ^ n)) := by
  rw [stateJump_inv (pow_ne_zero n haL) (pow_ne_zero n haR) havg]; ring

/-- Discrete reciprocal-square quotient jump rule:
`⟦b / B²⟧ = (⟦b⟧ - 2 * B̄ * (b / B²)̄ * ⟦B⟧) / (B²)̄`. -/
theorem stateJump_div_sq {bL bR BL BR : ℝ} (hBL : BL ≠ 0) (hBR : BR ≠ 0)
    (havgB2 : stateAvg (BL ^ 2) (BR ^ 2) ≠ 0) :
    stateJump (bL / BL ^ 2) (bR / BR ^ 2) =
      (stateJump bL bR - 2 * stateAvg BL BR * stateAvg (bL / BL ^ 2) (bR / BR ^ 2) *
        stateJump BL BR) / stateAvg (BL ^ 2) (BR ^ 2) := by
  have hbL_eq : bL = (bL / BL ^ 2) * BL ^ 2 := (div_mul_cancel₀ bL (pow_ne_zero 2 hBL)).symm
  have hbR_eq : bR = (bR / BR ^ 2) * BR ^ 2 := (div_mul_cancel₀ bR (pow_ne_zero 2 hBR)).symm
  have hprod : stateJump bL bR =
      stateAvg (bL / BL ^ 2) (bR / BR ^ 2) * stateJump (BL ^ 2) (BR ^ 2) +
        stateAvg (BL ^ 2) (BR ^ 2) * stateJump (bL / BL ^ 2) (bR / BR ^ 2) := by
    conv_lhs => rw [hbL_eq, hbR_eq]
    exact stateJump_mul _ _ _ _
  rw [stateJump_sq] at hprod; rw [eq_div_iff havgB2]; linarith

/-- Discrete general quotient jump rule:
`⟦a / b⟧ = ⟦a⟧ * (b⁻¹)̄ - ⟦b⟧ * ((b⁻¹)̄ / b̄) * ā`. -/
theorem stateJump_div_eq {aL aR bL bR : ℝ} (hbL : bL ≠ 0) (hbR : bR ≠ 0)
    (havgB : stateAvg bL bR ≠ 0) :
    stateJump (aL / bL) (aR / bR) =
      stateJump aL aR * stateAvg bL⁻¹ bR⁻¹ -
        stateJump bL bR * (stateAvg bL⁻¹ bR⁻¹ / stateAvg bL bR) * stateAvg aL aR := by
  simp only [div_eq_mul_inv]; rw [stateJump_mul, stateJump_inv hbL hbR havgB]; ring

/-- Logarithmic jump identity on `(0, ∞)²`: `⟦log a⟧ = ⟦a⟧ / Real.logMean aL aR`. -/
theorem stateJump_log_eq_div_logMean {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    stateJump (Real.log aL) (Real.log aR) = stateJump aL aR / Real.logMean aL aR := by
  rw [stateJump_apply, stateJump_apply, eq_div_iff (Real.logMean_pos haL haR).ne',
    Real.logMean_comm aL aR]
  exact Real.sub_log_mul_logMean haR haL

/-- Signed logarithmic jump identity on `(-∞, 0)²`:
`⟦log |a|⟧ = -⟦a⟧ / Real.logMean (-aL) (-aR)`. -/
theorem stateJump_log_abs_of_neg {aL aR : ℝ} (haL : aL < 0) (haR : aR < 0) :
    stateJump (Real.log |aL|) (Real.log |aR|) = -stateJump aL aR / Real.logMean (-aL) (-aR) := by
  rw [abs_of_neg haL, abs_of_neg haR,
    stateJump_log_eq_div_logMean (neg_pos.mpr haL) (neg_pos.mpr haR), stateJump_neg]

end StateAvgAndCalculus

/-! ### 2. Ismail–Roe Sixth-Order Inverse Logarithmic Mean Approximation -/

section IsmailRoe

/-- Ismail–Roe normalized jump parameter `ζ(aL, aR) = (aR - aL) / (aR + aL)`. -/
noncomputable def ismailRoeZeta (aL aR : ℝ) : ℝ := (aR - aL) / (aR + aL)

theorem ismailRoeZeta_def (aL aR : ℝ) : ismailRoeZeta aL aR = (aR - aL) / (aR + aL) := rfl

@[simp, grind =]
theorem ismailRoeZeta_apply (aL aR : ℝ) : ismailRoeZeta aL aR = (aR - aL) / (aR + aL) := rfl

@[grind =]
theorem ismailRoeZeta_self (a : ℝ) : ismailRoeZeta a a = 0 := by simp [ismailRoeZeta_apply]

theorem ismailRoeZeta_swap (aL aR : ℝ) : ismailRoeZeta aR aL = -ismailRoeZeta aL aR := by
  rw [ismailRoeZeta_apply, ismailRoeZeta_apply, add_comm aL aR]; ring

/-- For strictly positive states `0 < aL` and `0 < aR`, `|ismailRoeZeta aL aR| < 1`. -/
theorem abs_ismailRoeZeta_lt_one {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    |ismailRoeZeta aL aR| < 1 := by
  rw [ismailRoeZeta_apply, abs_div, abs_of_pos (add_pos haR haL), div_lt_one (add_pos haR haL),
    abs_lt]
  constructor <;> linarith

/-- Ismail–Roe (2009) sixth-order accurate polynomial approximation to `(Real.logMean aL aR)⁻¹`
for positive states:
`(1 + ζ² / 3 + ζ⁴ / 5 + ζ⁶ / 7) / stateAvg aL aR`, where `ζ = ismailRoeZeta aL aR`. -/
noncomputable def ismailRoeInvLogMean (aL aR : ℝ) : ℝ :=
  (1 + (ismailRoeZeta aL aR) ^ 2 / 3 + (ismailRoeZeta aL aR) ^ 4 / 5 +
    (ismailRoeZeta aL aR) ^ 6 / 7) / stateAvg aL aR

theorem ismailRoeInvLogMean_def (aL aR : ℝ) :
    ismailRoeInvLogMean aL aR =
      (1 + (ismailRoeZeta aL aR) ^ 2 / 3 + (ismailRoeZeta aL aR) ^ 4 / 5 +
        (ismailRoeZeta aL aR) ^ 6 / 7) / stateAvg aL aR := rfl

@[simp, grind =]
theorem ismailRoeInvLogMean_apply (aL aR : ℝ) :
    ismailRoeInvLogMean aL aR =
      (1 + (ismailRoeZeta aL aR) ^ 2 / 3 + (ismailRoeZeta aL aR) ^ 4 / 5 +
        (ismailRoeZeta aL aR) ^ 6 / 7) / stateAvg aL aR := rfl

/-- Diagonal evaluation `ismailRoeInvLogMean a a = a⁻¹`. -/
@[grind =]
theorem ismailRoeInvLogMean_self (a : ℝ) : ismailRoeInvLogMean a a = a⁻¹ := by
  rw [ismailRoeInvLogMean_apply, ismailRoeZeta_self, stateAvg_self]; ring

/-- Exact diagonal reciprocal consistency `a * ismailRoeInvLogMean a a = 1` for `a ≠ 0`. -/
theorem mul_ismailRoeInvLogMean_self {a : ℝ} (ha : a ≠ 0) : a * ismailRoeInvLogMean a a = 1 := by
  rw [ismailRoeInvLogMean_self, mul_inv_cancel₀ ha]

/-- Symmetry `ismailRoeInvLogMean aL aR = ismailRoeInvLogMean aR aL`. -/
theorem ismailRoeInvLogMean_comm (aL aR : ℝ) :
    ismailRoeInvLogMean aL aR = ismailRoeInvLogMean aR aL := by
  rw [ismailRoeInvLogMean_apply, ismailRoeInvLogMean_apply, ismailRoeZeta_swap aR aL,
    stateAvg_comm aL aR]; ring

/-- Strict positivity `0 < ismailRoeInvLogMean aL aR` for `0 < aL` and `0 < aR`. -/
theorem ismailRoeInvLogMean_pos {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    0 < ismailRoeInvLogMean aL aR := by
  rw [ismailRoeInvLogMean_apply]; refine div_pos ?_ (stateAvg_pos haL haR); positivity

/-- Exact representation of `(Real.logMean aL aR)⁻¹` in terms of `ζ = ismailRoeZeta aL aR` and
`stateAvg aL aR` on `(0, ∞)²`. -/
theorem inv_logMean_eq_div_stateAvg {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    (Real.logMean aL aR)⁻¹ =
      (if aL = aR then 1
        else Real.log ((1 + ismailRoeZeta aL aR) / (1 - ismailRoeZeta aL aR)) /
          (2 * ismailRoeZeta aL aR)) / stateAvg aL aR := by
  by_cases hEq : aL = aR
  · subst hEq; simp [one_div]
  · simp only [hEq, ↓reduceIte]
    have hsum : 0 < aR + aL := add_pos haR haL
    have hdiff : aR - aL ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
    have hratio : (1 + ismailRoeZeta aL aR) / (1 - ismailRoeZeta aL aR) = aR / aL := by
      rw [ismailRoeZeta_apply]; field_simp [hsum.ne', haL.ne']; ring
    have hprod : 2 * ismailRoeZeta aL aR * stateAvg aL aR = aR - aL := by
      rw [ismailRoeZeta_apply, stateAvg_apply, add_comm aL aR]; field_simp [hsum.ne']
    have hlog := stateJump_log_eq_div_logMean haL haR
    rw [stateJump_apply, stateJump_apply] at hlog
    rw [hratio, Real.log_div haR.ne' haL.ne', div_div, hprod, hlog]
    field_simp [hdiff, (Real.logMean_pos haL haR).ne']

private noncomputable def ismailRoeOddRem (t : ℝ) : ℝ :=
  (Real.log (1 + t) - Real.log (1 - t)) / 2 - (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)

private lemma hasDerivAt_ismailRoeOddRem {t : ℝ} (ht : |t| < 1) :
    HasDerivAt ismailRoeOddRem (t ^ 8 / (1 - t ^ 2)) t := by
  have hlt := abs_lt.mp ht
  have hpos1 : 0 < 1 + t := by linarith
  have hpos2 : 0 < 1 - t := by linarith
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_add 1).log hpos1.ne'
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t := by
    simpa [neg_div, one_div] using ((hasDerivAt_id t).const_sub 1).log hpos2.ne'
  have hdlog : HasDerivAt (fun s : ℝ ↦ (Real.log (1 + s) - Real.log (1 - s)) / 2)
      (((1 + t)⁻¹ - -(1 - t)⁻¹) / 2) t := (hd1.fun_sub hd2).div_const 2
  have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
    convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
  have h5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5) (t ^ 4) t := by
    convert (hasDerivAt_pow 5 t).div_const 5 using 1; ring
  have h7 : HasDerivAt (fun s : ℝ ↦ s ^ 7 / 7) (t ^ 6) t := by
    convert (hasDerivAt_pow 7 t).div_const 7 using 1; ring
  have hdpoly : HasDerivAt (fun s : ℝ ↦ s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7)
      (1 + t ^ 2 + t ^ 4 + t ^ 6) t := (((hasDerivAt_id t).fun_add h3).fun_add h5).fun_add h7
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hderiv_eq : (((1 + t)⁻¹ - -(1 - t)⁻¹) / 2 - (1 + t ^ 2 + t ^ 4 + t ^ 6)) =
      t ^ 8 / (1 - t ^ 2) := by
    field_simp [hpos1.ne', hpos2.ne', h1mt2]; ring
  rw [← hderiv_eq]
  exact hdlog.fun_sub hdpoly

private lemma ismailRoeOddRem_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ ismailRoeOddRem x ∧ ismailRoeOddRem x ≤ x ^ 9 / (9 * (1 - x ^ 2)) := by
  have hx2_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) x, |s| < 1 := fun s hs ↦ by
    rw [abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 hx1
  have hmono_lo : MonotoneOn ismailRoeOddRem (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun s hs ↦ (hasDerivAt_ismailRoeOddRem (hmem s hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hasDerivAt_ismailRoeOddRem
        (hmem s (interior_subset hs))).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hsIcc := interior_subset hs
        rw [(hasDerivAt_ismailRoeOddRem (hmem s hsIcc)).deriv]
        have hs2 : 0 < 1 - s ^ 2 := by have habs := abs_lt.mp (hmem s hsIcc); nlinarith
        exact div_nonneg (by positivity) hs2.le
  have h0 : ismailRoeOddRem 0 = 0 := by simp [ismailRoeOddRem]
  have hlo : 0 ≤ ismailRoeOddRem x := by
    simpa [h0] using hmono_lo (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  let upper : ℝ → ℝ := fun s ↦ s ^ 9 / (9 * (1 - x ^ 2)) - ismailRoeOddRem s
  have hdu : ∀ s ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt upper (s ^ 8 / (1 - x ^ 2) - s ^ 8 / (1 - s ^ 2)) s := fun s hs ↦ by
    have hp9 : HasDerivAt (fun u : ℝ ↦ u ^ 9 / (9 * (1 - x ^ 2))) (s ^ 8 / (1 - x ^ 2)) s := by
      convert (hasDerivAt_pow 9 s).div_const (9 * (1 - x ^ 2)) using 1
      field_simp [hx2_pos.ne']; ring
    exact hp9.sub (hasDerivAt_ismailRoeOddRem (hmem s hs))
  have hmono_hi : MonotoneOn upper (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun s hs ↦ (hdu s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hdu s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hsIcc := interior_subset hs
        rw [(hdu s hsIcc).deriv]
        exact sub_nonneg.mpr
          (div_le_div_of_nonneg_left (by positivity) hx2_pos (by nlinarith [hsIcc.1, hsIcc.2]))
  have hhi0 : upper 0 = 0 := by simp [upper, h0]
  have hhi : 0 ≤ upper x := by
    simpa [hhi0] using hmono_hi (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  exact ⟨hlo, sub_nonneg.mp hhi⟩

private lemma inv_logMean_sub_ismailRoeInvLogMean_bounds {aL aR : ℝ}
    (haL : 0 < aL) (haR : 0 < aR) :
    0 ≤ (Real.logMean aL aR)⁻¹ - ismailRoeInvLogMean aL aR ∧
      (Real.logMean aL aR)⁻¹ - ismailRoeInvLogMean aL aR ≤
        (ismailRoeZeta aL aR) ^ 8 /
          (9 * (1 - (ismailRoeZeta aL aR) ^ 2) * stateAvg aL aR) := by
  by_cases hEq : aL = aR
  · subst hEq; simp
  · set ζ := ismailRoeZeta aL aR
    set x := |ζ|
    have hζ_abs : x < 1 := abs_ismailRoeZeta_lt_one haL haR
    have hζ_ne : ζ ≠ 0 := by
      rw [show ζ = (aR - aL) / (aR + aL) from rfl]
      exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hEq)) (add_pos haR haL).ne'
    have hx_pos : 0 < x := abs_pos.mpr hζ_ne
    have hx2 : x ^ 2 = ζ ^ 2 := sq_abs ζ
    have hx4 : x ^ 4 = ζ ^ 4 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]; ring
    have hx6 : x ^ 6 = ζ ^ 6 := by rw [show x ^ 6 = (x ^ 2) ^ 3 by ring, hx2]; ring
    have hx8 : x ^ 8 = ζ ^ 8 := by rw [show x ^ 8 = (x ^ 4) ^ 2 by ring, hx4]; ring
    have hlog_even : Real.log ((1 + ζ) / (1 - ζ)) / (2 * ζ) =
        (Real.log (1 + x) - Real.log (1 - x)) / (2 * x) := by
      rcases le_or_gt 0 ζ with hζ0 | hζ0
      · have hx_eq : x = ζ := abs_of_nonneg hζ0
        have hlt : 0 < 1 - ζ := sub_pos.mpr (by rwa [← hx_eq])
        rw [hx_eq, Real.log_div (by linarith : (0 : ℝ) < 1 + ζ).ne' hlt.ne']
      · have hx_eq : x = -ζ := abs_of_neg hζ0
        have hlt_ζ : 0 < 1 - ζ := by linarith [abs_lt.mp hζ_abs]
        have hgt_ζ : 0 < 1 + ζ := by linarith [abs_lt.mp hζ_abs]
        rw [Real.log_div hgt_ζ.ne' hlt_ζ.ne', hx_eq, show 1 + -ζ = 1 - ζ by ring,
          show 1 - -ζ = 1 + ζ by ring]
        field_simp [hζ_ne]; ring
    have hdiff_eq : (Real.logMean aL aR)⁻¹ - ismailRoeInvLogMean aL aR =
        ismailRoeOddRem x / (x * stateAvg aL aR) := by
      rw [inv_logMean_eq_div_stateAvg haL haR, ite_eq_right_iff.mpr (fun h ↦ absurd h hEq),
        ismailRoeInvLogMean_apply]
      change Real.log ((1 + ζ) / (1 - ζ)) / (2 * ζ) / stateAvg aL aR -
          (1 + ζ ^ 2 / 3 + ζ ^ 4 / 5 + ζ ^ 6 / 7) / stateAvg aL aR =
        ismailRoeOddRem x / (x * stateAvg aL aR)
      rw [hlog_even, ← hx2, ← hx4, ← hx6, ismailRoeOddRem]
      field_simp [hx_pos.ne', (stateAvg_pos haL haR).ne']
    have hbds := ismailRoeOddRem_bounds hx_pos.le hζ_abs
    have havg_pos : 0 < stateAvg aL aR := stateAvg_pos haL haR
    have hden_pos : 0 < x * stateAvg aL aR := mul_pos hx_pos havg_pos
    rw [hdiff_eq]
    refine ⟨div_nonneg hbds.1 hden_pos.le, ?_⟩
    calc ismailRoeOddRem x / (x * stateAvg aL aR)
        ≤ (x ^ 9 / (9 * (1 - x ^ 2))) / (x * stateAvg aL aR) :=
          div_le_div_of_nonneg_right hbds.2 hden_pos.le
      _ = x ^ 8 / (9 * (1 - x ^ 2) * stateAvg aL aR) := by
          have hx2_ne : 1 - x ^ 2 ≠ 0 := by nlinarith
          field_simp [hx_pos.ne', havg_pos.ne', hx2_ne]
      _ = ζ ^ 8 / (9 * (1 - ζ ^ 2) * stateAvg aL aR) := by rw [hx8, hx2]

/-- For `0 < aL` and `0 < aR`, `ismailRoeInvLogMean aL aR` underestimates `(Real.logMean aL aR)⁻¹`:
`ismailRoeInvLogMean aL aR ≤ (Real.logMean aL aR)⁻¹`. -/
theorem ismailRoeInvLogMean_le_inv_logMean {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    ismailRoeInvLogMean aL aR ≤ (Real.logMean aL aR)⁻¹ :=
  sub_nonneg.mp (inv_logMean_sub_ismailRoeInvLogMean_bounds haL haR).1

/-- Explicit eighth-order accuracy bound for the Ismail–Roe inverse logarithmic mean approximation
on `(0, ∞)²`:
`|(Real.logMean aL aR)⁻¹ - ismailRoeInvLogMean aL aR| ≤ ζ⁸ / (9 * (1 - ζ²) * stateAvg aL aR)`. -/
theorem abs_inv_logMean_sub_ismailRoeInvLogMean_le {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    |(Real.logMean aL aR)⁻¹ - ismailRoeInvLogMean aL aR| ≤
      (ismailRoeZeta aL aR) ^ 8 /
        (9 * (1 - (ismailRoeZeta aL aR) ^ 2) * stateAvg aL aR) := by
  have hbds := inv_logMean_sub_ismailRoeInvLogMean_bounds haL haR
  rw [abs_of_nonneg hbds.1]; exact hbds.2

end IsmailRoe

/-! ### 3. Tadmor Semi-Discrete Conservative Finite-Difference Schemes -/

section TadmorSemiDiscrete
variable {m : ℕ}

/-- Semi-discrete conservative finite-difference right-hand side
`-(dx⁻¹) • (fNum (u i) (u (i + 1)) - fNum (u (i - 1)) (u i))` on a uniform grid of spacing `dx`. -/
noncomputable def fdConsRHS (dx : ℝ)
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : ℤ → Fin m → ℝ) (i : ℤ) : Fin m → ℝ :=
  -(dx⁻¹) • (fNum (u i) (u (i + 1)) - fNum (u (i - 1)) (u i))

theorem fdConsRHS_def (dx : ℝ) (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : ℤ → Fin m → ℝ) (i : ℤ) :
    fdConsRHS dx fNum u i = -(dx⁻¹) • (fNum (u i) (u (i + 1)) - fNum (u (i - 1)) (u i)) := rfl

@[simp, grind =]
theorem fdConsRHS_apply (dx : ℝ) (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : ℤ → Fin m → ℝ) (i : ℤ) (c : Fin m) :
    fdConsRHS dx fNum u i c = -(dx⁻¹) * (fNum (u i) (u (i + 1)) c - fNum (u (i - 1)) (u i) c) :=
  rfl

/-- On a spatially constant grid state, `fdConsRHS` vanishes identically. -/
theorem fdConsRHS_const (dx : ℝ) (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : Fin m → ℝ) (i : ℤ) : fdConsRHS dx fNum (fun _ ↦ u₀) i = 0 := by
  rw [fdConsRHS_def, sub_self, smul_zero]

/-- Tadmor's two-point numerical entropy flux
`F̂(uL, uR) = ((2⁻¹ : ℝ) • (w uL + w uR)) ⬝ᵥ fNum uL uR - stateAvg (ψ uL) (ψ uR)`
associated with physical flux `f`, entropy flux `F_ent`, entropy variables `w`, and numerical
flux `fNum`. -/
noncomputable def tadmorNumEntropyFlux (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F_ent : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (uL uR : Fin m → ℝ) : ℝ :=
  ((2⁻¹ : ℝ) • (w uL + w uR)) ⬝ᵥ fNum uL uR -
    stateAvg (fluxPotential f F_ent w uL) (fluxPotential f F_ent w uR)

theorem tadmorNumEntropyFlux_def (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F_ent : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) :
    tadmorNumEntropyFlux f F_ent w fNum = fun uL uR ↦
      ((2⁻¹ : ℝ) • (w uL + w uR)) ⬝ᵥ fNum uL uR -
        stateAvg (fluxPotential f F_ent w uL) (fluxPotential f F_ent w uR) := rfl

@[simp, grind =]
theorem tadmorNumEntropyFlux_apply (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F_ent : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (uL uR : Fin m → ℝ) :
    tadmorNumEntropyFlux f F_ent w fNum uL uR =
      ((2⁻¹ : ℝ) • (w uL + w uR)) ⬝ᵥ fNum uL uR -
        stateAvg (fluxPotential f F_ent w uL) (fluxPotential f F_ent w uR) := rfl

section
variable {Ω : Set (Fin m → ℝ)} {dx t : ℝ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
  {S F_ent : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}

/-- Consistency of `tadmorNumEntropyFlux` with the physical entropy flux `F_ent` whenever `fNum`
is consistent with `f` on `Ω`. -/
theorem tadmorNumEntropyFlux_self {fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hcons : IsConsistentFlux Ω f fNum) {u : Fin m → ℝ} (hu : u ∈ Ω) :
    tadmorNumEntropyFlux f F_ent w fNum u u = F_ent u := by
  rw [tadmorNumEntropyFlux_apply, hcons.apply hu, stateAvg_self, ← two_smul ℝ (w u), smul_smul,
    inv_mul_cancel₀ (by norm_num), one_smul]
  exact dotProduct_sub_fluxPotential f F_ent w u

/-- Symmetry of `tadmorNumEntropyFlux` on `Ω` whenever `fNum` is symmetric on `Ω`. -/
theorem tadmorNumEntropyFlux_comm {fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hsym : IsSymmetricFlux Ω fNum) {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    tadmorNumEntropyFlux f F_ent w fNum uL uR = tadmorNumEntropyFlux f F_ent w fNum uR uL := by
  rw [tadmorNumEntropyFlux_apply, tadmorNumEntropyFlux_apply, hsym.apply huL huR,
    add_comm (w uL) (w uR), stateAvg_comm]

/-- Exact cellwise algebraic identity decomposing `w(u_i) ⬝ᵥ (fNum_{i+1/2} - fNum_{i-1/2})` into
the numerical entropy-flux difference `F̂_{i+1/2} - F̂_{i-1/2}` minus half the sum of the two
adjacent Tadmor interface residuals. -/
theorem dotProduct_sub_eq_tadmorNumEntropyFlux_sub (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F_ent : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (u : ℤ → Fin m → ℝ) (i : ℤ) :
    w (u i) ⬝ᵥ (fNum (u i) (u (i + 1)) - fNum (u (i - 1)) (u i)) =
      (tadmorNumEntropyFlux f F_ent w fNum (u i) (u (i + 1)) -
        tadmorNumEntropyFlux f F_ent w fNum (u (i - 1)) (u i)) -
        (2⁻¹ : ℝ) *
          (((w (u (i + 1)) - w (u i)) ⬝ᵥ fNum (u i) (u (i + 1)) -
              (fluxPotential f F_ent w (u (i + 1)) - fluxPotential f F_ent w (u i))) +
            ((w (u i) - w (u (i - 1))) ⬝ᵥ fNum (u (i - 1)) (u i) -
              (fluxPotential f F_ent w (u i) - fluxPotential f F_ent w (u (i - 1))))) := by
  simp only [tadmorNumEntropyFlux_apply, stateAvg_apply, dotProduct_sub, smul_dotProduct,
    add_dotProduct, sub_dotProduct, smul_eq_mul]; ring

/-- Cellwise semi-discrete entropy balance for any two-point numerical flux `fNum`, retaining the
two exact adjacent Tadmor interface residuals. -/
theorem hasDerivAt_entropy_fdCons_general {fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : ℝ → ℤ → Fin m → ℝ} {i : ℤ}
    (hode : HasDerivAt (fun τ ↦ u τ i) (fdConsRHS dx fNum (u t) i) t)
    (hS : DifferentiableAt ℝ S (u t i))
    (hw : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ S (u τ i))
      (-((tadmorNumEntropyFlux f F_ent w fNum (u t i) (u t (i + 1)) -
          tadmorNumEntropyFlux f F_ent w fNum (u t (i - 1)) (u t i)) / dx) +
        (((w (u t (i + 1)) - w (u t i)) ⬝ᵥ fNum (u t i) (u t (i + 1)) -
            (fluxPotential f F_ent w (u t (i + 1)) - fluxPotential f F_ent w (u t i))) +
          ((w (u t i) - w (u t (i - 1))) ⬝ᵥ fNum (u t (i - 1)) (u t i) -
            (fluxPotential f F_ent w (u t i) - fluxPotential f F_ent w (u t (i - 1))))) /
          (2 * dx)) t := by
  convert hasDerivAt_comp_of_gradient hode hS hw using 1
  rw [fdConsRHS_def, dotProduct_smul, smul_eq_mul,
    dotProduct_sub_eq_tadmorNumEntropyFlux_sub f F_ent w fNum (u t) i]; ring

/-- Pairwise-Tadmor semi-discrete entropy conservation theorem: assuming Tadmor's identity only on
the two interfaces `(u t (i - 1), u t i)` and `(u t i, u t (i + 1))`, cell `i` satisfies the exact
semi-discrete entropy conservation law. -/
theorem hasDerivAt_entropy_fdCons_of_tadmor {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : ℝ → ℤ → Fin m → ℝ} {i : ℤ}
    (htadL : (w (u t i) - w (u t (i - 1))) ⬝ᵥ fEC (u t (i - 1)) (u t i) =
      fluxPotential f F_ent w (u t i) - fluxPotential f F_ent w (u t (i - 1)))
    (htadR : (w (u t (i + 1)) - w (u t i)) ⬝ᵥ fEC (u t i) (u t (i + 1)) =
      fluxPotential f F_ent w (u t (i + 1)) - fluxPotential f F_ent w (u t i))
    (hode : HasDerivAt (fun τ ↦ u τ i) (fdConsRHS dx fEC (u t) i) t)
    (hS : DifferentiableAt ℝ S (u t i))
    (hw : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ S (u τ i))
      (-((tadmorNumEntropyFlux f F_ent w fEC (u t i) (u t (i + 1)) -
          tadmorNumEntropyFlux f F_ent w fEC (u t (i - 1)) (u t i)) / dx)) t := by
  have hd := hasDerivAt_entropy_fdCons_general (f := f) (F_ent := F_ent) hode hS hw
  rw [htadL, htadR] at hd; simpa using hd

/-- Semi-discrete FD entropy conservation theorem (Tadmor 2003): for an entropy-conservative flux
`fEC` on `Ω`, `d/dt S(u_i(t)) = -(F̂_{i+1/2} - F̂_{i-1/2}) / dx`. -/
theorem hasDerivAt_entropy_fdCons_ec {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : ℝ → ℤ → Fin m → ℝ} {i : ℤ} (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hu_prev : u t (i - 1) ∈ Ω) (hu_curr : u t i ∈ Ω) (hu_next : u t (i + 1) ∈ Ω)
    (hode : HasDerivAt (fun τ ↦ u τ i) (fdConsRHS dx fEC (u t) i) t)
    (hS : DifferentiableAt ℝ S (u t i))
    (hw : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ S (u τ i))
      (-((tadmorNumEntropyFlux f F_ent w fEC (u t i) (u t (i + 1)) -
          tadmorNumEntropyFlux f F_ent w fEC (u t (i - 1)) (u t i)) / dx)) t :=
  hasDerivAt_entropy_fdCons_of_tadmor (hEC.tadmor_eq_right_sub_left hu_prev hu_curr)
    (hEC.tadmor_eq_right_sub_left hu_curr hu_next) hode hS hw

/-- Conservation-form `deriv` equality for an entropy-conservative FD scheme:
`deriv (fun τ ↦ S (u τ i)) t + (F̂_{i+1/2} - F̂_{i-1/2}) / dx = 0`. -/
theorem deriv_entropy_fdCons_ec_add_eq_zero {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : ℝ → ℤ → Fin m → ℝ} {i : ℤ} (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hu_prev : u t (i - 1) ∈ Ω) (hu_curr : u t i ∈ Ω) (hu_next : u t (i + 1) ∈ Ω)
    (hode : HasDerivAt (fun τ ↦ u τ i) (fdConsRHS dx fEC (u t) i) t)
    (hS : DifferentiableAt ℝ S (u t i))
    (hw : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    deriv (fun τ ↦ S (u τ i)) t +
      (tadmorNumEntropyFlux f F_ent w fEC (u t i) (u t (i + 1)) -
        tadmorNumEntropyFlux f F_ent w fEC (u t (i - 1)) (u t i)) / dx = 0 := by
  rw [(hasDerivAt_entropy_fdCons_ec hEC hu_prev hu_curr hu_next hode hS hw).deriv]; ring

/-- Semi-discrete FD entropy dissipation inequality: if `0 < dx` and `fES` is entropy-stable on
`Ω`, then `deriv (fun τ ↦ S (u τ i)) t + (F̂_{i+1/2} - F̂_{i-1/2}) / dx ≤ 0`. -/
theorem deriv_entropy_fdCons_es_le {fES : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : ℝ → ℤ → Fin m → ℝ} {i : ℤ} (hdx : 0 < dx) (hES : IsEntropyStableFlux Ω f F_ent w fES)
    (hu_prev : u t (i - 1) ∈ Ω) (hu_curr : u t i ∈ Ω) (hu_next : u t (i + 1) ∈ Ω)
    (hode : HasDerivAt (fun τ ↦ u τ i) (fdConsRHS dx fES (u t) i) t)
    (hS : DifferentiableAt ℝ S (u t i))
    (hw : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    deriv (fun τ ↦ S (u τ i)) t +
      (tadmorNumEntropyFlux f F_ent w fES (u t i) (u t (i + 1)) -
        tadmorNumEntropyFlux f F_ent w fES (u t (i - 1)) (u t i)) / dx ≤ 0 := by
  rw [(hasDerivAt_entropy_fdCons_general (f := f) (F_ent := F_ent) hode hS hw).deriv]
  have hL := hES.entropy_ineq hu_prev hu_curr
  have hR := hES.entropy_ineq hu_curr hu_next
  have hdiv :
      (((w (u t (i + 1)) - w (u t i)) ⬝ᵥ fES (u t i) (u t (i + 1)) -
          (fluxPotential f F_ent w (u t (i + 1)) - fluxPotential f F_ent w (u t i))) +
        ((w (u t i) - w (u t (i - 1))) ⬝ᵥ fES (u t (i - 1)) (u t i) -
          (fluxPotential f F_ent w (u t i) - fluxPotential f F_ent w (u t (i - 1))))) /
        (2 * dx) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- Exact cellwise entropy dissipation rate for `fES = entropyStableFlux w fEC D` built from an
entropy-conservative flux `fEC` and matrix dissipation `D`. -/
theorem hasDerivAt_entropy_fdCons_entropyStableFlux
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {D : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {u : ℝ → ℤ → Fin m → ℝ} {i : ℤ} (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hu_prev : u t (i - 1) ∈ Ω) (hu_curr : u t i ∈ Ω) (hu_next : u t (i + 1) ∈ Ω)
    (hode : HasDerivAt (fun τ ↦ u τ i) (fdConsRHS dx (entropyStableFlux w fEC D) (u t) i) t)
    (hS : DifferentiableAt ℝ S (u t i))
    (hw : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ S (u τ i))
      (-((tadmorNumEntropyFlux f F_ent w (entropyStableFlux w fEC D) (u t i) (u t (i + 1)) -
          tadmorNumEntropyFlux f F_ent w (entropyStableFlux w fEC D) (u t (i - 1)) (u t i)) / dx) -
        (((w (u t (i + 1)) - w (u t i)) ⬝ᵥ
            (D (u t i) (u t (i + 1)) *ᵥ (w (u t (i + 1)) - w (u t i)))) +
          ((w (u t i) - w (u t (i - 1))) ⬝ᵥ
            (D (u t (i - 1)) (u t i) *ᵥ (w (u t i) - w (u t (i - 1)))))) / (4 * dx)) t := by
  convert hasDerivAt_entropy_fdCons_general (f := f) (F_ent := F_ent) hode hS hw using 1
  rw [entropyStableFlux_dotProduct_eq D hEC hu_prev hu_curr,
    entropyStableFlux_dotProduct_eq D hEC hu_curr hu_next]; ring

/-- Conservation-form `deriv` dissipation equality for `fES = entropyStableFlux w fEC D`. -/
theorem deriv_entropy_fdCons_entropyStableFlux_eq
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {D : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {u : ℝ → ℤ → Fin m → ℝ} {i : ℤ} (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hu_prev : u t (i - 1) ∈ Ω) (hu_curr : u t i ∈ Ω) (hu_next : u t (i + 1) ∈ Ω)
    (hode : HasDerivAt (fun τ ↦ u τ i) (fdConsRHS dx (entropyStableFlux w fEC D) (u t) i) t)
    (hS : DifferentiableAt ℝ S (u t i))
    (hw : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    deriv (fun τ ↦ S (u τ i)) t +
      (tadmorNumEntropyFlux f F_ent w (entropyStableFlux w fEC D) (u t i) (u t (i + 1)) -
        tadmorNumEntropyFlux f F_ent w (entropyStableFlux w fEC D) (u t (i - 1)) (u t i)) / dx =
      -((((w (u t (i + 1)) - w (u t i)) ⬝ᵥ
            (D (u t i) (u t (i + 1)) *ᵥ (w (u t (i + 1)) - w (u t i)))) +
          ((w (u t i) - w (u t (i - 1))) ⬝ᵥ
            (D (u t (i - 1)) (u t i) *ᵥ (w (u t i) - w (u t (i - 1)))))) / (4 * dx)) := by
  rw [(hasDerivAt_entropy_fdCons_entropyStableFlux hEC hu_prev hu_curr hu_next hode hS hw).deriv]
  ring

/-! #### Periodic `N`-Cell Telescoping and Global Conservation / Entropy Laws -/

private lemma sum_Ico_zmod_sub_prev {G : Type*} [AddCommGroup G] (N : ℕ) (g : ℤ → G) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), (g i - g (i - 1)) =
      if N = 0 then 0 else g ((N : ℤ) - 1) - g (-1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hIco : Finset.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert (n : ℤ) (Finset.Ico (0 : ℤ) (n : ℤ)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [Nat.succ_ne_zero, hn, ↓reduceIte, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]; abel

private lemma sum_Ico_sub_prev_eq_zero {G : Type*} [AddCommGroup G] {N : ℕ} {g : ℤ → G}
    (hper : ∀ i : ℤ, g (i + (N : ℤ)) = g i) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), (g i - g (i - 1)) = 0 := by
  rw [sum_Ico_zmod_sub_prev]
  split_ifs with hN
  · rfl
  · have h := hper (-1)
    rw [show (-1 : ℤ) + (N : ℤ) = (N : ℤ) - 1 by omega] at h; rw [h, sub_self]

/-- Algebraic periodic conservation of `fdConsRHS` over `Finset.Ico 0 (N : ℤ)` for any `N`-periodic
state `u`. -/
theorem sum_fdConsRHS_periodic_eq_zero {N : ℕ}
    {fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} {u : ℤ → Fin m → ℝ}
    (hper : ∀ i : ℤ, u (i + (N : ℤ)) = u i) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), fdConsRHS dx fNum u i = 0 := by
  simp_rw [fdConsRHS_def, ← Finset.smul_sum]
  let g : ℤ → Fin m → ℝ := fun i ↦ fNum (u i) (u (i + 1))
  have hflux_per : ∀ i : ℤ, g (i + (N : ℤ)) = g i := fun i ↦ by
    dsimp [g]; rw [hper i, show i + (N : ℤ) + 1 = (i + 1) + (N : ℤ) by omega, hper (i + 1)]
  have hsum : (∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      (fNum (u i) (u (i + 1)) - fNum (u (i - 1)) (u i))) =
      ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), (g i - g (i - 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [g, show i - 1 + 1 = i by omega]
  rw [hsum, sum_Ico_sub_prev_eq_zero hflux_per, smul_zero]

/-- Periodic `N`-cell total discrete mass conservation under `fdConsRHS`. -/
theorem hasDerivAt_sum_fdCons_periodic {N : ℕ}
    {fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} {u : ℝ → ℤ → Fin m → ℝ}
    (hper : ∀ i : ℤ, u t (i + (N : ℤ)) = u t i)
    (hode : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      HasDerivAt (fun τ ↦ u τ i) (fdConsRHS dx fNum (u t) i) t) :
    HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), u τ i) 0 t := by
  have hsum := HasDerivAt.fun_sum hode
  rwa [sum_fdConsRHS_periodic_eq_zero hper] at hsum

private lemma sum_tadmorNumEntropyFlux_diff_periodic {N : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F_ent : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    {u : ℤ → Fin m → ℝ} (hper : ∀ i : ℤ, u (i + (N : ℤ)) = u i) :
    (∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      (tadmorNumEntropyFlux f F_ent w fNum (u i) (u (i + 1)) -
        tadmorNumEntropyFlux f F_ent w fNum (u (i - 1)) (u i)) / dx) = 0 := by
  let g : ℤ → ℝ := fun i ↦ tadmorNumEntropyFlux f F_ent w fNum (u i) (u (i + 1))
  have hper_g : ∀ i : ℤ, g (i + (N : ℤ)) = g i := fun i ↦ by
    dsimp [g]; rw [hper i, show i + (N : ℤ) + 1 = (i + 1) + (N : ℤ) by omega, hper (i + 1)]
  rw [← Finset.sum_div]
  have hsum : (∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      (tadmorNumEntropyFlux f F_ent w fNum (u i) (u (i + 1)) -
        tadmorNumEntropyFlux f F_ent w fNum (u (i - 1)) (u i))) =
      ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), (g i - g (i - 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [g, show i - 1 + 1 = i by omega]
  rw [hsum, sum_Ico_sub_prev_eq_zero hper_g, zero_div]

/-- Periodic `N`-cell total discrete entropy conservation for an entropy-conservative flux `fEC`. -/
theorem hasDerivAt_sum_entropy_fdCons_ec_periodic {N : ℕ}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} {u : ℝ → ℤ → Fin m → ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hper : ∀ i : ℤ, u t (i + (N : ℤ)) = u t i) (hu : ∀ i : ℤ, u t i ∈ Ω)
    (hode : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      HasDerivAt (fun τ ↦ u τ i) (fdConsRHS dx fEC (u t) i) t)
    (hS : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), DifferentiableAt ℝ S (u t i))
    (hw : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), S (u τ i)) 0 t := by
  have hcell : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      HasDerivAt (fun τ ↦ S (u τ i))
        (-((tadmorNumEntropyFlux f F_ent w fEC (u t i) (u t (i + 1)) -
            tadmorNumEntropyFlux f F_ent w fEC (u t (i - 1)) (u t i)) / dx)) t :=
    fun i hi ↦ hasDerivAt_entropy_fdCons_ec hEC (hu (i - 1)) (hu i) (hu (i + 1))
      (hode i hi) (hS i hi) (hw i hi)
  have hsum := HasDerivAt.fun_sum hcell
  rwa [Finset.sum_neg_distrib, sum_tadmorNumEntropyFlux_diff_periodic f F_ent w fEC hper,
    neg_zero] at hsum

/-- Periodic `N`-cell total discrete entropy dissipation (`deriv ≤ 0`) for an entropy-stable flux
`fES` with `0 < dx`. -/
theorem deriv_sum_entropy_fdCons_es_periodic_nonpos {N : ℕ}
    {fES : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} {u : ℝ → ℤ → Fin m → ℝ}
    (hdx : 0 < dx) (hES : IsEntropyStableFlux Ω f F_ent w fES)
    (hper : ∀ i : ℤ, u t (i + (N : ℤ)) = u t i) (hu : ∀ i : ℤ, u t i ∈ Ω)
    (hode : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      HasDerivAt (fun τ ↦ u τ i) (fdConsRHS dx fES (u t) i) t)
    (hS : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), DifferentiableAt ℝ S (u t i))
    (hw : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    deriv (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), S (u τ i)) t ≤ 0 := by
  have hcell : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      HasDerivAt (fun τ ↦ S (u τ i)) (deriv (fun τ ↦ S (u τ i)) t) t := fun i hi ↦ by
    have hd := hasDerivAt_entropy_fdCons_general (f := f) (F_ent := F_ent)
      (hode i hi) (hS i hi) (hw i hi)
    rwa [hd.deriv]
  rw [(HasDerivAt.fun_sum hcell).deriv]
  have hsum_le :
      (∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
        (deriv (fun τ ↦ S (u τ i)) t +
          (tadmorNumEntropyFlux f F_ent w fES (u t i) (u t (i + 1)) -
            tadmorNumEntropyFlux f F_ent w fES (u t (i - 1)) (u t i)) / dx)) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦
      deriv_entropy_fdCons_es_le hdx hES (hu (i - 1)) (hu i) (hu (i + 1))
        (hode i hi) (hS i hi) (hw i hi)
  rw [Finset.sum_add_distrib, sum_tadmorNumEntropyFlux_diff_periodic f F_ent w fES hper,
    add_zero] at hsum_le
  exact hsum_le

/-- Exact periodic `N`-cell total entropy dissipation identity for `entropyStableFlux w fEC D`:
`d/dt ∑_{i=0}^{N-1} S(u_i) = -(∑_{i=0}^{N-1} ⟦w⟧_{i+1/2} ⬝ᵥ (D_{i+1/2} *ᵥ ⟦w⟧_{i+1/2})) / (2 * dx)`.
-/
theorem hasDerivAt_sum_entropy_fdCons_entropyStableFlux_periodic {N : ℕ}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {D : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {u : ℝ → ℤ → Fin m → ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hper : ∀ i : ℤ, u t (i + (N : ℤ)) = u t i) (hu : ∀ i : ℤ, u t i ∈ Ω)
    (hode : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      HasDerivAt (fun τ ↦ u τ i) (fdConsRHS dx (entropyStableFlux w fEC D) (u t) i) t)
    (hS : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), DifferentiableAt ℝ S (u t i))
    (hw : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), S (u τ i))
      (-((∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
          (w (u t (i + 1)) - w (u t i)) ⬝ᵥ
            (D (u t i) (u t (i + 1)) *ᵥ (w (u t (i + 1)) - w (u t i)))) / (2 * dx))) t := by
  let fES := entropyStableFlux w fEC D
  let Q : ℤ → ℝ := fun j ↦
    (w (u t (j + 1)) - w (u t j)) ⬝ᵥ (D (u t j) (u t (j + 1)) *ᵥ (w (u t (j + 1)) - w (u t j)))
  have hcell : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      HasDerivAt (fun τ ↦ S (u τ i))
        (-((tadmorNumEntropyFlux f F_ent w fES (u t i) (u t (i + 1)) -
            tadmorNumEntropyFlux f F_ent w fES (u t (i - 1)) (u t i)) / dx) -
          (Q i + Q (i - 1)) / (4 * dx)) t := fun i hi ↦ by
    have hd := hasDerivAt_entropy_fdCons_entropyStableFlux hEC (hu (i - 1)) (hu i) (hu (i + 1))
      (hode i hi) (hS i hi) (hw i hi)
    have hidx : i - 1 + 1 = i := by omega
    convert hd using 2; simp [Q, hidx]
  convert HasDerivAt.fun_sum hcell using 1
  have hperQ : ∀ i : ℤ, Q (i + (N : ℤ)) = Q i := fun i ↦ by
    dsimp [Q]; rw [hper i, show i + (N : ℤ) + 1 = (i + 1) + (N : ℤ) by omega, hper (i + 1)]
  have hQsum :
      (∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), (Q i + Q (i - 1))) =
        2 * ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), Q i := by
    have hsplit : ∀ i : ℤ, Q i + Q (i - 1) = 2 * Q i - (Q i - Q (i - 1)) := fun i ↦ by ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Ico_sub_prev_eq_zero hperQ, sub_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    sum_tadmorNumEntropyFlux_diff_periodic f F_ent w fES hper, neg_zero, zero_sub,
    ← Finset.sum_div, hQsum]; ring

end
end TadmorSemiDiscrete

/-! ### 4. LeFloch–Mercier–Rohde Fourth-Order EC Flux and Reconstructed High-Order ES Flux -/

section LeFlochAndReconstructedES
variable {m : ℕ}

/-- LeFloch–Mercier–Rohde (2002) fourth-order numerical flux at interface `i + 1/2`:
`(4 / 3) • fEC(u_i, u_{i+1}) - (1 / 6) • (fEC(u_{i-1}, u_{i+1}) + fEC(u_i, u_{i+2}))`. -/
noncomputable def leFlochFourthOrderFlux (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : ℤ → Fin m → ℝ) (i : ℤ) : Fin m → ℝ :=
  (4 / 3 : ℝ) • fEC (u i) (u (i + 1)) -
    (6⁻¹ : ℝ) • (fEC (u (i - 1)) (u (i + 1)) + fEC (u i) (u (i + 2)))

theorem leFlochFourthOrderFlux_def (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : ℤ → Fin m → ℝ) (i : ℤ) :
    leFlochFourthOrderFlux fEC u i =
      (4 / 3 : ℝ) • fEC (u i) (u (i + 1)) -
        (6⁻¹ : ℝ) • (fEC (u (i - 1)) (u (i + 1)) + fEC (u i) (u (i + 2))) := rfl

@[simp, grind =]
theorem leFlochFourthOrderFlux_apply (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : ℤ → Fin m → ℝ) (i : ℤ) (c : Fin m) :
    leFlochFourthOrderFlux fEC u i c =
      (4 / 3 : ℝ) * fEC (u i) (u (i + 1)) c -
        (6⁻¹ : ℝ) * (fEC (u (i - 1)) (u (i + 1)) c + fEC (u i) (u (i + 2)) c) := rfl

/-- Companion LeFloch–Mercier–Rohde fourth-order numerical entropy flux at interface `i + 1/2`. -/
noncomputable def leFlochFourthOrderEntropyFlux (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F_ent : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (u : ℤ → Fin m → ℝ) (i : ℤ) : ℝ :=
  (4 / 3 : ℝ) * tadmorNumEntropyFlux f F_ent w fEC (u i) (u (i + 1)) -
    (6⁻¹ : ℝ) *
      (tadmorNumEntropyFlux f F_ent w fEC (u (i - 1)) (u (i + 1)) +
        tadmorNumEntropyFlux f F_ent w fEC (u i) (u (i + 2)))

theorem leFlochFourthOrderEntropyFlux_def (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F_ent : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (u : ℤ → Fin m → ℝ) (i : ℤ) :
    leFlochFourthOrderEntropyFlux f F_ent w fEC u i =
      (4 / 3 : ℝ) * tadmorNumEntropyFlux f F_ent w fEC (u i) (u (i + 1)) -
        (6⁻¹ : ℝ) *
          (tadmorNumEntropyFlux f F_ent w fEC (u (i - 1)) (u (i + 1)) +
            tadmorNumEntropyFlux f F_ent w fEC (u i) (u (i + 2))) := rfl

@[simp, grind =]
theorem leFlochFourthOrderEntropyFlux_apply (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F_ent : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (u : ℤ → Fin m → ℝ) (i : ℤ) :
    leFlochFourthOrderEntropyFlux f F_ent w fEC u i =
      (4 / 3 : ℝ) * tadmorNumEntropyFlux f F_ent w fEC (u i) (u (i + 1)) -
        (6⁻¹ : ℝ) *
          (tadmorNumEntropyFlux f F_ent w fEC (u (i - 1)) (u (i + 1)) +
            tadmorNumEntropyFlux f F_ent w fEC (u i) (u (i + 2))) := rfl

section
variable {Ω : Set (Fin m → ℝ)} {dx t : ℝ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
  {S F_ent : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
  {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}

/-- Constant-state consistency of `leFlochFourthOrderFlux`. -/
theorem leFlochFourthOrderFlux_const (hcons : IsConsistentFlux Ω f fEC)
    {u₀ : Fin m → ℝ} (hu₀ : u₀ ∈ Ω) (i : ℤ) :
    leFlochFourthOrderFlux fEC (fun _ ↦ u₀) i = f u₀ := by
  ext c; rw [leFlochFourthOrderFlux_apply, hcons.apply hu₀]; ring

/-- Constant-state consistency of `leFlochFourthOrderEntropyFlux`. -/
theorem leFlochFourthOrderEntropyFlux_const (hcons : IsConsistentFlux Ω f fEC)
    {u₀ : Fin m → ℝ} (hu₀ : u₀ ∈ Ω) (i : ℤ) :
    leFlochFourthOrderEntropyFlux f F_ent w fEC (fun _ ↦ u₀) i = F_ent u₀ := by
  rw [leFlochFourthOrderEntropyFlux_apply, tadmorNumEntropyFlux_self hcons hu₀]; ring

/-- Exact stencil difference cancellation of `leFlochFourthOrderFlux`: the straddling term
`fEC (u (i - 1)) (u (i + 1))` cancels identically between interfaces `i + 1/2` and `i - 1/2`. -/
theorem leFlochFourthOrderFlux_sub_prev (u : ℤ → Fin m → ℝ) (i : ℤ) :
    leFlochFourthOrderFlux fEC u i - leFlochFourthOrderFlux fEC u (i - 1) =
      (4 / 3 : ℝ) • (fEC (u i) (u (i + 1)) - fEC (u (i - 1)) (u i)) -
        (6⁻¹ : ℝ) • (fEC (u i) (u (i + 2)) - fEC (u (i - 2)) (u i)) := by
  ext c
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, leFlochFourthOrderFlux_apply,
    show i - 1 + 1 = i by omega, show i - 1 - 1 = i - 2 by omega,
    show i - 1 + 2 = i + 1 by omega]; ring

/-- Exact stencil difference cancellation of `leFlochFourthOrderEntropyFlux`. -/
theorem leFlochFourthOrderEntropyFlux_sub_prev (u : ℤ → Fin m → ℝ) (i : ℤ) :
    leFlochFourthOrderEntropyFlux f F_ent w fEC u i -
        leFlochFourthOrderEntropyFlux f F_ent w fEC u (i - 1) =
      (4 / 3 : ℝ) *
          (tadmorNumEntropyFlux f F_ent w fEC (u i) (u (i + 1)) -
            tadmorNumEntropyFlux f F_ent w fEC (u (i - 1)) (u i)) -
        (6⁻¹ : ℝ) *
          (tadmorNumEntropyFlux f F_ent w fEC (u i) (u (i + 2)) -
            tadmorNumEntropyFlux f F_ent w fEC (u (i - 2)) (u i)) := by
  simp only [leFlochFourthOrderEntropyFlux_apply, show i - 1 + 1 = i by omega,
    show i - 1 - 1 = i - 2 by omega, show i - 1 + 2 = i + 1 by omega]; ring

private lemma dotProduct_leFloch_sub_of_tadmor {u : ℤ → Fin m → ℝ} {i : ℤ}
    (htad1L : (w (u i) - w (u (i - 1))) ⬝ᵥ fEC (u (i - 1)) (u i) =
      fluxPotential f F_ent w (u i) - fluxPotential f F_ent w (u (i - 1)))
    (htad1R : (w (u (i + 1)) - w (u i)) ⬝ᵥ fEC (u i) (u (i + 1)) =
      fluxPotential f F_ent w (u (i + 1)) - fluxPotential f F_ent w (u i))
    (htad2L : (w (u i) - w (u (i - 2))) ⬝ᵥ fEC (u (i - 2)) (u i) =
      fluxPotential f F_ent w (u i) - fluxPotential f F_ent w (u (i - 2)))
    (htad2R : (w (u (i + 2)) - w (u i)) ⬝ᵥ fEC (u i) (u (i + 2)) =
      fluxPotential f F_ent w (u (i + 2)) - fluxPotential f F_ent w (u i)) :
    w (u i) ⬝ᵥ (leFlochFourthOrderFlux fEC u i - leFlochFourthOrderFlux fEC u (i - 1)) =
      leFlochFourthOrderEntropyFlux f F_ent w fEC u i -
        leFlochFourthOrderEntropyFlux f F_ent w fEC u (i - 1) := by
  have hid1 := dotProduct_sub_eq_tadmorNumEntropyFlux_sub f F_ent w fEC u i
  rw [htad1L, htad1R] at hid1
  have hid2 := dotProduct_sub_eq_tadmorNumEntropyFlux_sub f F_ent w fEC (fun k ↦ u (i + 2 * k)) 0
  rw [show i + 2 * (0 : ℤ) = i by omega, show i + 2 * ((0 : ℤ) + 1) = i + 2 by omega,
    show i + 2 * ((0 : ℤ) - 1) = i - 2 by omega, htad2L, htad2R] at hid2
  rw [leFlochFourthOrderFlux_sub_prev, leFlochFourthOrderEntropyFlux_sub_prev, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hid1, hid2]; ring

/-- Stencil-local Tadmor version of fourth-order cellwise semi-discrete entropy conservation:
requiring Tadmor's identity only on the four pairs `(u_{i-1}, u_i)`, `(u_i, u_{i+1})`,
`(u_{i-2}, u_i)`, and `(u_i, u_{i+2})`. -/
theorem hasDerivAt_entropy_leFlochFourthOrder_of_tadmor {u : ℝ → ℤ → Fin m → ℝ} {i : ℤ}
    (htad1L : (w (u t i) - w (u t (i - 1))) ⬝ᵥ fEC (u t (i - 1)) (u t i) =
      fluxPotential f F_ent w (u t i) - fluxPotential f F_ent w (u t (i - 1)))
    (htad1R : (w (u t (i + 1)) - w (u t i)) ⬝ᵥ fEC (u t i) (u t (i + 1)) =
      fluxPotential f F_ent w (u t (i + 1)) - fluxPotential f F_ent w (u t i))
    (htad2L : (w (u t i) - w (u t (i - 2))) ⬝ᵥ fEC (u t (i - 2)) (u t i) =
      fluxPotential f F_ent w (u t i) - fluxPotential f F_ent w (u t (i - 2)))
    (htad2R : (w (u t (i + 2)) - w (u t i)) ⬝ᵥ fEC (u t i) (u t (i + 2)) =
      fluxPotential f F_ent w (u t (i + 2)) - fluxPotential f F_ent w (u t i))
    (hode : HasDerivAt (fun τ ↦ u τ i)
      (-(dx⁻¹) • (leFlochFourthOrderFlux fEC (u t) i -
        leFlochFourthOrderFlux fEC (u t) (i - 1))) t)
    (hS : DifferentiableAt ℝ S (u t i))
    (hw : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ S (u τ i))
      (-((leFlochFourthOrderEntropyFlux f F_ent w fEC (u t) i -
          leFlochFourthOrderEntropyFlux f F_ent w fEC (u t) (i - 1)) / dx)) t := by
  convert hasDerivAt_comp_of_gradient hode hS hw using 1
  rw [dotProduct_smul, smul_eq_mul, dotProduct_leFloch_sub_of_tadmor htad1L htad1R htad2L htad2R]
  ring

/-- Fourth-order cellwise semi-discrete entropy conservation theorem (LeFloch, Mercier & Rohde
2002): `d/dt S(u_i) + (F̂⁴_{i+1/2} - F̂⁴_{i-1/2}) / dx = 0` when `fEC` is entropy-conservative
on `Ω`. -/
theorem hasDerivAt_entropy_leFlochFourthOrder_ec {u : ℝ → ℤ → Fin m → ℝ} {i : ℤ}
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hu_m2 : u t (i - 2) ∈ Ω) (hu_m1 : u t (i - 1) ∈ Ω) (hu_0 : u t i ∈ Ω)
    (hu_p1 : u t (i + 1) ∈ Ω) (hu_p2 : u t (i + 2) ∈ Ω)
    (hode : HasDerivAt (fun τ ↦ u τ i)
      (-(dx⁻¹) • (leFlochFourthOrderFlux fEC (u t) i -
        leFlochFourthOrderFlux fEC (u t) (i - 1))) t)
    (hS : DifferentiableAt ℝ S (u t i))
    (hw : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ S (u τ i))
      (-((leFlochFourthOrderEntropyFlux f F_ent w fEC (u t) i -
          leFlochFourthOrderEntropyFlux f F_ent w fEC (u t) (i - 1)) / dx)) t :=
  hasDerivAt_entropy_leFlochFourthOrder_of_tadmor
    (hEC.tadmor_eq_right_sub_left hu_m1 hu_0) (hEC.tadmor_eq_right_sub_left hu_0 hu_p1)
    (hEC.tadmor_eq_right_sub_left hu_m2 hu_0) (hEC.tadmor_eq_right_sub_left hu_0 hu_p2)
    hode hS hw

private lemma leFlochFourthOrderEntropyFlux_periodic {N : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F_ent : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) {u : ℤ → Fin m → ℝ}
    (hper : ∀ i : ℤ, u (i + (N : ℤ)) = u i) (i : ℤ) :
    leFlochFourthOrderEntropyFlux f F_ent w fEC u (i + (N : ℤ)) =
      leFlochFourthOrderEntropyFlux f F_ent w fEC u i := by
  simp only [leFlochFourthOrderEntropyFlux_apply,
    show i + (N : ℤ) - 1 = (i - 1) + (N : ℤ) by omega,
    show i + (N : ℤ) + 1 = (i + 1) + (N : ℤ) by omega,
    show i + (N : ℤ) + 2 = (i + 2) + (N : ℤ) by omega, hper]

/-- Periodic `N`-cell total discrete entropy conservation for `leFlochFourthOrderFlux`. -/
theorem hasDerivAt_sum_entropy_leFlochFourthOrder_ec_periodic {N : ℕ} {u : ℝ → ℤ → Fin m → ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hper : ∀ i : ℤ, u t (i + (N : ℤ)) = u t i) (hu : ∀ i : ℤ, u t i ∈ Ω)
    (hode : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      HasDerivAt (fun τ ↦ u τ i)
        (-(dx⁻¹) • (leFlochFourthOrderFlux fEC (u t) i -
          leFlochFourthOrderFlux fEC (u t) (i - 1))) t)
    (hS : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), DifferentiableAt ℝ S (u t i))
    (hw : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), S (u τ i)) 0 t := by
  have hcell : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      HasDerivAt (fun τ ↦ S (u τ i))
        (-((leFlochFourthOrderEntropyFlux f F_ent w fEC (u t) i -
            leFlochFourthOrderEntropyFlux f F_ent w fEC (u t) (i - 1)) / dx)) t :=
    fun i hi ↦ hasDerivAt_entropy_leFlochFourthOrder_ec hEC
      (hu (i - 2)) (hu (i - 1)) (hu i) (hu (i + 1)) (hu (i + 2))
      (hode i hi) (hS i hi) (hw i hi)
  have hsum := HasDerivAt.fun_sum hcell
  rw [Finset.sum_neg_distrib, ← Finset.sum_div,
    sum_Ico_sub_prev_eq_zero (leFlochFourthOrderEntropyFlux_periodic f F_ent w fEC hper),
    zero_div, neg_zero] at hsum
  exact hsum
end

/-! #### Fjordholm–Mishra–Tadmor Barth-Scaled Roe Diffusion & Reconstructed ES Fluxes -/

/-- Barth-scaled Roe entropy diffusion matrix `Rtilde * diagonal (fun k ↦ |eigSpeed k|) * Rtildeᵀ`
(Fjordholm, Mishra & Tadmor 2012). -/
def roeEntropyDiffusion (Rtilde : Matrix (Fin m) (Fin m) ℝ)
    (eigSpeed : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Rtilde * Matrix.diagonal (fun k ↦ |eigSpeed k|) * Rtildeᵀ

theorem roeEntropyDiffusion_def (Rtilde : Matrix (Fin m) (Fin m) ℝ) (eigSpeed : Fin m → ℝ) :
    roeEntropyDiffusion Rtilde eigSpeed =
      Rtilde * Matrix.diagonal (fun k ↦ |eigSpeed k|) * Rtildeᵀ := rfl

/-- Bilinear form identity for `roeEntropyDiffusion`:
`x ⬝ᵥ (D *ᵥ y) = ∑ k, |eigSpeed k| * (Rtildeᵀ *ᵥ x) k * (Rtildeᵀ *ᵥ y) k`. -/
theorem dotProduct_roeEntropyDiffusion_mulVec (Rtilde : Matrix (Fin m) (Fin m) ℝ)
    (eigSpeed : Fin m → ℝ) (x y : Fin m → ℝ) :
    x ⬝ᵥ (roeEntropyDiffusion Rtilde eigSpeed *ᵥ y) =
      ∑ k : Fin m, |eigSpeed k| * (Rtildeᵀ *ᵥ x) k * (Rtildeᵀ *ᵥ y) k := by
  rw [roeEntropyDiffusion_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- `roeEntropyDiffusion Rtilde eigSpeed` is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_roeEntropyDiffusion (Rtilde : Matrix (Fin m) (Fin m) ℝ)
    (eigSpeed : Fin m → ℝ) : (roeEntropyDiffusion Rtilde eigSpeed).IsSymm := by
  rw [Matrix.IsSymm, roeEntropyDiffusion_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- `roeEntropyDiffusion Rtilde eigSpeed` is positive semidefinite (`Matrix.PosSemidef`). -/
theorem posSemidef_roeEntropyDiffusion (Rtilde : Matrix (Fin m) (Fin m) ℝ)
    (eigSpeed : Fin m → ℝ) : (roeEntropyDiffusion Rtilde eigSpeed).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_roeEntropyDiffusion Rtilde eigSpeed)) fun x ↦ ?_
  simp only [star_trivial, dotProduct_roeEntropyDiffusion_mulVec]
  exact Finset.sum_nonneg fun k _ ↦ by
    have hsq : 0 ≤ (Rtildeᵀ *ᵥ x) k * (Rtildeᵀ *ᵥ x) k := mul_self_nonneg _
    nlinarith [abs_nonneg (eigSpeed k)]

/-- `roeEntropyDiffusion Rtilde eigSpeed` is strictly positive definite (`Matrix.PosDef`) whenever
`Rtilde` is invertible (`IsUnit Rtilde`) and every characteristic speed is nonzero. -/
theorem posDef_roeEntropyDiffusion {Rtilde : Matrix (Fin m) (Fin m) ℝ}
    {eigSpeed : Fin m → ℝ} (hR : IsUnit Rtilde) (heig : ∀ k : Fin m, eigSpeed k ≠ 0) :
    (roeEntropyDiffusion Rtilde eigSpeed).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_roeEntropyDiffusion Rtilde eigSpeed)) fun x hx ↦ ?_
  simp only [star_trivial, dotProduct_roeEntropyDiffusion_mulVec]
  have hRt : IsUnit Rtildeᵀ := (Matrix.isUnit_transpose Rtilde).mpr hR
  have hne : Rtildeᵀ *ᵥ x ≠ 0 := fun h0 ↦
    hx (Matrix.mulVec_injective_iff_isUnit.mpr hRt (by simpa using h0))
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin m, (Rtildeᵀ *ᵥ x) k₀ ≠ 0 := Function.ne_iff.mp hne
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · have hsq : 0 ≤ (Rtildeᵀ *ᵥ x) k * (Rtildeᵀ *ᵥ x) k := mul_self_nonneg _
    nlinarith [abs_nonneg (eigSpeed k)]
  · have habs : 0 < |eigSpeed k₀| := abs_pos.mpr (heig k₀)
    have hsq : 0 < (Rtildeᵀ *ᵥ x) k₀ * (Rtildeᵀ *ᵥ x) k₀ := mul_self_pos.mpr hk₀
    nlinarith

/-- Fjordholm–Mishra–Tadmor reconstructed jump dissipation lemma: if the scaled entropy-variable
jumps `Rtildeᵀ *ᵥ dw` and `Rtildeᵀ *ᵥ dwhat` have matching signs componentwise, then
`0 ≤ dw ⬝ᵥ (roeEntropyDiffusion Rtilde eigSpeed *ᵥ dwhat)`. -/
theorem dotProduct_roeEntropyDiffusion_reconstructed_nonneg
    (Rtilde : Matrix (Fin m) (Fin m) ℝ) (eigSpeed : Fin m → ℝ) {dw dwhat : Fin m → ℝ}
    (hsign : ∀ k : Fin m, 0 ≤ (Rtildeᵀ *ᵥ dw) k * (Rtildeᵀ *ᵥ dwhat) k) :
    0 ≤ dw ⬝ᵥ (roeEntropyDiffusion Rtilde eigSpeed *ᵥ dwhat) := by
  rw [dotProduct_roeEntropyDiffusion_mulVec]
  exact Finset.sum_nonneg fun k _ ↦ by
    rw [mul_assoc]; exact mul_nonneg (abs_nonneg (eigSpeed k)) (hsign k)

/-- High-order reconstructed entropy-stable FD numerical flux:
`fEC_ho u i - (2⁻¹ : ℝ) • (D_mat i *ᵥ dwRec i)`. -/
noncomputable def highOrderESFlux (fEC_ho : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ)
    (D_mat : ℤ → Matrix (Fin m) (Fin m) ℝ) (dwRec : ℤ → Fin m → ℝ)
    (u : ℤ → Fin m → ℝ) (i : ℤ) : Fin m → ℝ :=
  fEC_ho u i - (2⁻¹ : ℝ) • (D_mat i *ᵥ dwRec i)

theorem highOrderESFlux_def (fEC_ho : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ)
    (D_mat : ℤ → Matrix (Fin m) (Fin m) ℝ) (dwRec : ℤ → Fin m → ℝ)
    (u : ℤ → Fin m → ℝ) (i : ℤ) :
    highOrderESFlux fEC_ho D_mat dwRec u i = fEC_ho u i - (2⁻¹ : ℝ) • (D_mat i *ᵥ dwRec i) := rfl

@[simp, grind =]
theorem highOrderESFlux_apply (fEC_ho : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ)
    (D_mat : ℤ → Matrix (Fin m) (Fin m) ℝ) (dwRec : ℤ → Fin m → ℝ)
    (u : ℤ → Fin m → ℝ) (i : ℤ) (c : Fin m) :
    highOrderESFlux fEC_ho D_mat dwRec u i c = fEC_ho u i c - (2⁻¹ : ℝ) * (D_mat i *ᵥ dwRec i) c :=
  rfl

/-- Companion numerical entropy flux for `highOrderESFlux`:
`F̂_ho u i - (4⁻¹ : ℝ) * ((w (u i) + w (u (i + 1))) ⬝ᵥ (D_mat i *ᵥ dwRec i))`. -/
noncomputable def highOrderESEntropyFlux (F_ho : (ℤ → Fin m → ℝ) → ℤ → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (D_mat : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (dwRec : ℤ → Fin m → ℝ) (u : ℤ → Fin m → ℝ) (i : ℤ) : ℝ :=
  F_ho u i - (4⁻¹ : ℝ) * ((w (u i) + w (u (i + 1))) ⬝ᵥ (D_mat i *ᵥ dwRec i))

theorem highOrderESEntropyFlux_def (F_ho : (ℤ → Fin m → ℝ) → ℤ → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (D_mat : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (dwRec : ℤ → Fin m → ℝ) (u : ℤ → Fin m → ℝ) (i : ℤ) :
    highOrderESEntropyFlux F_ho w D_mat dwRec u i =
      F_ho u i - (4⁻¹ : ℝ) * ((w (u i) + w (u (i + 1))) ⬝ᵥ (D_mat i *ᵥ dwRec i)) := rfl

@[simp, grind =]
theorem highOrderESEntropyFlux_apply (F_ho : (ℤ → Fin m → ℝ) → ℤ → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (D_mat : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (dwRec : ℤ → Fin m → ℝ) (u : ℤ → Fin m → ℝ) (i : ℤ) :
    highOrderESEntropyFlux F_ho w D_mat dwRec u i =
      F_ho u i - (4⁻¹ : ℝ) * ((w (u i) + w (u (i + 1))) ⬝ᵥ (D_mat i *ᵥ dwRec i)) := rfl

section
variable {Ω : Set (Fin m → ℝ)} {dx t : ℝ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
  {S F_ent : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
  {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}

/-- Exact cellwise semi-discrete entropy balance for `highOrderESFlux` built on
`leFlochFourthOrderFlux`. -/
theorem hasDerivAt_entropy_highOrderES_leFloch
    {D_mat : ℤ → Matrix (Fin m) (Fin m) ℝ} {dwRec : ℤ → Fin m → ℝ}
    {u : ℝ → ℤ → Fin m → ℝ} {i : ℤ} (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hu_m2 : u t (i - 2) ∈ Ω) (hu_m1 : u t (i - 1) ∈ Ω) (hu_0 : u t i ∈ Ω)
    (hu_p1 : u t (i + 1) ∈ Ω) (hu_p2 : u t (i + 2) ∈ Ω)
    (hode : HasDerivAt (fun τ ↦ u τ i)
      (-(dx⁻¹) • (highOrderESFlux (leFlochFourthOrderFlux fEC) D_mat dwRec (u t) i -
        highOrderESFlux (leFlochFourthOrderFlux fEC) D_mat dwRec (u t) (i - 1))) t)
    (hS : DifferentiableAt ℝ S (u t i))
    (hw : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ S (u τ i))
      (-((highOrderESEntropyFlux (leFlochFourthOrderEntropyFlux f F_ent w fEC)
            w D_mat dwRec (u t) i -
          highOrderESEntropyFlux (leFlochFourthOrderEntropyFlux f F_ent w fEC)
            w D_mat dwRec (u t) (i - 1)) / dx) -
        (((w (u t (i + 1)) - w (u t i)) ⬝ᵥ (D_mat i *ᵥ dwRec i)) +
          ((w (u t i) - w (u t (i - 1))) ⬝ᵥ (D_mat (i - 1) *ᵥ dwRec (i - 1)))) / (4 * dx)) t := by
  convert hasDerivAt_comp_of_gradient hode hS hw using 1
  have h4 := dotProduct_leFloch_sub_of_tadmor
    (hEC.tadmor_eq_right_sub_left hu_m1 hu_0) (hEC.tadmor_eq_right_sub_left hu_0 hu_p1)
    (hEC.tadmor_eq_right_sub_left hu_m2 hu_0) (hEC.tadmor_eq_right_sub_left hu_0 hu_p2)
  have hsub :
      highOrderESFlux (leFlochFourthOrderFlux fEC) D_mat dwRec (u t) i -
        highOrderESFlux (leFlochFourthOrderFlux fEC) D_mat dwRec (u t) (i - 1) =
      (leFlochFourthOrderFlux fEC (u t) i - leFlochFourthOrderFlux fEC (u t) (i - 1)) -
        (2⁻¹ : ℝ) • (D_mat i *ᵥ dwRec i - D_mat (i - 1) *ᵥ dwRec (i - 1)) := by
    ext c; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, highOrderESFlux_apply]; ring
  rw [hsub, dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul, h4,
    highOrderESEntropyFlux_apply, highOrderESEntropyFlux_apply, show i - 1 + 1 = i by omega]
  simp only [dotProduct_sub, add_dotProduct, sub_dotProduct]; ring

/-- Cellwise semi-discrete entropy dissipation theorem for `highOrderESFlux` combining
`leFlochFourthOrderFlux`, Barth-scaled Roe diffusion `roeEntropyDiffusion`, and sign-preserving
reconstructed entropy-variable jumps (`0 < dx`). -/
theorem deriv_entropy_highOrderES_leFloch_le
    {Rtilde : ℤ → Matrix (Fin m) (Fin m) ℝ} {eigSpeed : ℤ → Fin m → ℝ}
    {dwRec : ℤ → Fin m → ℝ} {u : ℝ → ℤ → Fin m → ℝ} {i : ℤ}
    (hdx : 0 < dx) (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hu_m2 : u t (i - 2) ∈ Ω) (hu_m1 : u t (i - 1) ∈ Ω) (hu_0 : u t i ∈ Ω)
    (hu_p1 : u t (i + 1) ∈ Ω) (hu_p2 : u t (i + 2) ∈ Ω)
    (hsign_curr : ∀ k : Fin m,
      0 ≤ ((Rtilde i)ᵀ *ᵥ (w (u t (i + 1)) - w (u t i))) k * ((Rtilde i)ᵀ *ᵥ dwRec i) k)
    (hsign_prev : ∀ k : Fin m,
      0 ≤ ((Rtilde (i - 1))ᵀ *ᵥ (w (u t i) - w (u t (i - 1)))) k *
        ((Rtilde (i - 1))ᵀ *ᵥ dwRec (i - 1)) k)
    (hode : HasDerivAt (fun τ ↦ u τ i)
      (-(dx⁻¹) •
        (highOrderESFlux (leFlochFourthOrderFlux fEC)
            (fun j ↦ roeEntropyDiffusion (Rtilde j) (eigSpeed j)) dwRec (u t) i -
          highOrderESFlux (leFlochFourthOrderFlux fEC)
            (fun j ↦ roeEntropyDiffusion (Rtilde j) (eigSpeed j)) dwRec (u t) (i - 1))) t)
    (hS : DifferentiableAt ℝ S (u t i))
    (hw : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    deriv (fun τ ↦ S (u τ i)) t +
      (highOrderESEntropyFlux (leFlochFourthOrderEntropyFlux f F_ent w fEC) w
          (fun j ↦ roeEntropyDiffusion (Rtilde j) (eigSpeed j)) dwRec (u t) i -
        highOrderESEntropyFlux (leFlochFourthOrderEntropyFlux f F_ent w fEC) w
          (fun j ↦ roeEntropyDiffusion (Rtilde j) (eigSpeed j)) dwRec (u t) (i - 1)) / dx ≤ 0 := by
  rw [(hasDerivAt_entropy_highOrderES_leFloch hEC hu_m2 hu_m1 hu_0 hu_p1 hu_p2 hode hS hw).deriv]
  have hd1 := dotProduct_roeEntropyDiffusion_reconstructed_nonneg (Rtilde i) (eigSpeed i) hsign_curr
  have hd2 := dotProduct_roeEntropyDiffusion_reconstructed_nonneg
    (Rtilde (i - 1)) (eigSpeed (i - 1)) hsign_prev
  have hdiv : 0 ≤
      (((w (u t (i + 1)) - w (u t i)) ⬝ᵥ
          (roeEntropyDiffusion (Rtilde i) (eigSpeed i) *ᵥ dwRec i)) +
        ((w (u t i) - w (u t (i - 1))) ⬝ᵥ
          (roeEntropyDiffusion (Rtilde (i - 1)) (eigSpeed (i - 1)) *ᵥ dwRec (i - 1)))) /
        (4 * dx) := div_nonneg (add_nonneg hd1 hd2) (by linarith)
  linarith

private lemma highOrderESEntropyFlux_leFloch_periodic {N : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F_ent : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    {D_mat : ℤ → Matrix (Fin m) (Fin m) ℝ} {dwRec : ℤ → Fin m → ℝ} {u : ℤ → Fin m → ℝ}
    (hper_u : ∀ i : ℤ, u (i + (N : ℤ)) = u i)
    (hper_D : ∀ i : ℤ, D_mat (i + (N : ℤ)) *ᵥ dwRec (i + (N : ℤ)) = D_mat i *ᵥ dwRec i)
    (i : ℤ) :
    highOrderESEntropyFlux (leFlochFourthOrderEntropyFlux f F_ent w fEC) w D_mat dwRec u
        (i + (N : ℤ)) =
      highOrderESEntropyFlux (leFlochFourthOrderEntropyFlux f F_ent w fEC) w D_mat dwRec u i := by
  rw [highOrderESEntropyFlux_apply, highOrderESEntropyFlux_apply,
    leFlochFourthOrderEntropyFlux_periodic f F_ent w fEC hper_u i, hper_u i,
    show i + (N : ℤ) + 1 = (i + 1) + (N : ℤ) by omega, hper_u (i + 1), hper_D i]

/-- Periodic `N`-cell total discrete entropy dissipation (`deriv ≤ 0`) for `highOrderESFlux` built
on `leFlochFourthOrderFlux` and `roeEntropyDiffusion` under sign-preserving jump reconstruction. -/
theorem deriv_sum_entropy_highOrderES_leFloch_periodic_nonpos {N : ℕ}
    {Rtilde : ℤ → Matrix (Fin m) (Fin m) ℝ} {eigSpeed : ℤ → Fin m → ℝ}
    {dwRec : ℤ → Fin m → ℝ} {u : ℝ → ℤ → Fin m → ℝ}
    (hdx : 0 < dx) (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hper_u : ∀ i : ℤ, u t (i + (N : ℤ)) = u t i)
    (hper_D : ∀ i : ℤ,
      roeEntropyDiffusion (Rtilde (i + (N : ℤ))) (eigSpeed (i + (N : ℤ))) *ᵥ
        dwRec (i + (N : ℤ)) =
      roeEntropyDiffusion (Rtilde i) (eigSpeed i) *ᵥ dwRec i)
    (hu : ∀ i : ℤ, u t i ∈ Ω)
    (hsign : ∀ j : ℤ, ∀ k : Fin m,
      0 ≤ ((Rtilde j)ᵀ *ᵥ (w (u t (j + 1)) - w (u t j))) k * ((Rtilde j)ᵀ *ᵥ dwRec j) k)
    (hode : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      HasDerivAt (fun τ ↦ u τ i)
        (-(dx⁻¹) •
          (highOrderESFlux (leFlochFourthOrderFlux fEC)
              (fun j ↦ roeEntropyDiffusion (Rtilde j) (eigSpeed j)) dwRec (u t) i -
            highOrderESFlux (leFlochFourthOrderFlux fEC)
              (fun j ↦ roeEntropyDiffusion (Rtilde j) (eigSpeed j)) dwRec (u t) (i - 1))) t)
    (hS : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), DifferentiableAt ℝ S (u t i))
    (hw : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    deriv (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), S (u τ i)) t ≤ 0 := by
  let D_mat : ℤ → Matrix (Fin m) (Fin m) ℝ := fun j ↦ roeEntropyDiffusion (Rtilde j) (eigSpeed j)
  let F_es : ℤ → ℝ :=
    highOrderESEntropyFlux (leFlochFourthOrderEntropyFlux f F_ent w fEC) w D_mat dwRec (u t)
  have hcell : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      HasDerivAt (fun τ ↦ S (u τ i)) (deriv (fun τ ↦ S (u τ i)) t) t := fun i hi ↦ by
    have hd := hasDerivAt_entropy_highOrderES_leFloch hEC
      (hu (i - 2)) (hu (i - 1)) (hu i) (hu (i + 1)) (hu (i + 2))
      (hode i hi) (hS i hi) (hw i hi)
    rwa [hd.deriv]
  rw [(HasDerivAt.fun_sum hcell).deriv]
  have htel : (∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), (F_es i - F_es (i - 1)) / dx) = 0 := by
    rw [← Finset.sum_div, sum_Ico_sub_prev_eq_zero
      (highOrderESEntropyFlux_leFloch_periodic f F_ent w fEC hper_u hper_D), zero_div]
  have hsum_le :
      (∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
        (deriv (fun τ ↦ S (u τ i)) t + (F_es i - F_es (i - 1)) / dx)) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ by
      have hprev := hsign (i - 1)
      rw [show i - 1 + 1 = i by omega] at hprev
      exact deriv_entropy_highOrderES_leFloch_le hdx hEC
        (hu (i - 2)) (hu (i - 1)) (hu i) (hu (i + 1)) (hu (i + 2))
        (hsign i) hprev (hode i hi) (hS i hi) (hw i hi)
  rw [Finset.sum_add_distrib, htel, add_zero] at hsum_le
  exact hsum_le
end

end LeFlochAndReconstructedES

/-! ### 5. Inviscid Burgers and Ismail–Roe Non-Vacuity / Sharpness Witnesses -/

section BurgersAndIsmailRoeWitnesses

/-- Exact rational evaluation of `ismailRoeInvLogMean 1 3 = 7379 / 13440`. -/
theorem ismailRoeInvLogMean_one_three : ismailRoeInvLogMean 1 3 = 7379 / 13440 := by
  rw [ismailRoeInvLogMean_apply, ismailRoeZeta_apply, stateAvg_apply]; norm_num

/-- Concrete quantitative error bound `|(Real.logMean 1 3)⁻¹ - 7379 / 13440| ≤ 1 / 3456` at
`(1, 3)` (`ζ = 1 / 2`). -/
theorem abs_inv_logMean_sub_ismailRoeInvLogMean_one_three_le :
    |(Real.logMean 1 3)⁻¹ - 7379 / 13440| ≤ 1 / 3456 := by
  rw [← ismailRoeInvLogMean_one_three]
  refine (abs_inv_logMean_sub_ismailRoeInvLogMean_le (by norm_num) (by norm_num)).trans ?_
  rw [ismailRoeZeta_apply, stateAvg_apply]; norm_num

/-- Closed-form Tadmor numerical entropy flux for Burgers' EC flux `burgersECFlux` with square
entropy (`w = id`): `F̂(uL, uR) = uL 0 * uR 0 * (uL 0 + uR 0) / 6`. -/
theorem tadmorNumEntropyFlux_burgersECFlux (uL uR : Fin 1 → ℝ) :
    tadmorNumEntropyFlux burgersFlux burgersEntropyFlux id burgersECFlux uL uR =
      uL 0 * uR 0 * (uL 0 + uR 0) / 6 := by
  rw [tadmorNumEntropyFlux_apply, fluxPotential_burgers, fluxPotential_burgers, stateAvg_apply]
  simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Pi.smul_apply, Pi.add_apply, id_eq, smul_eq_mul, burgersECFlux_apply]
  ring

/-- Nonconstant `4`-periodic state profile on `Fin 1 → ℝ` taking values `(0, 1, 2, 1)` modulo `4`.
-/
def burgersPeriodic4 (i : ℤ) : Fin 1 → ℝ :=
  fun _ ↦ if i % 4 = 0 then 0 else if i % 4 = 1 then 1 else if i % 4 = 2 then 2 else 1

theorem burgersPeriodic4_def (i : ℤ) :
    burgersPeriodic4 i = fun _ ↦
      if i % 4 = 0 then 0 else if i % 4 = 1 then 1 else if i % 4 = 2 then 2 else 1 := rfl

@[simp, grind =]
theorem burgersPeriodic4_apply (i : ℤ) (c : Fin 1) :
    burgersPeriodic4 i c =
      if i % 4 = 0 then 0 else if i % 4 = 1 then 1 else if i % 4 = 2 then 2 else 1 := rfl

/-- Exact `4`-periodicity of `burgersPeriodic4`. -/
theorem burgersPeriodic4_periodic (i : ℤ) :
    burgersPeriodic4 (i + (4 : ℕ)) = burgersPeriodic4 i := by
  ext c; have hmod : (i + (4 : ℤ)) % 4 = i % 4 := by omega
  simp only [burgersPeriodic4_apply, Nat.cast_ofNat, hmod]

/-- Non-triviality witness: on `burgersPeriodic4`, the fourth-order LeFloch–Mercier–Rohde flux at
interface `0` differs strictly from the two-point Tadmor flux `burgersECFlux`. -/
theorem leFlochFourthOrderFlux_burgers_ne_twoPoint :
    leFlochFourthOrderFlux burgersECFlux burgersPeriodic4 0 ≠
      burgersECFlux (burgersPeriodic4 0) (burgersPeriodic4 1) := by
  intro hEq
  have h := congr_fun hEq 0
  simp only [leFlochFourthOrderFlux_apply, burgersECFlux_apply, burgersPeriodic4_apply] at h
  norm_num at h

/-- Non-stationarity witness: the fourth-order conservative Burgers right-hand side on
`burgersPeriodic4` at cell `1` (`dx = 1`) is nonzero (`= -4 / 3`). -/
theorem leFlochFourthOrderRHS_burgers_ne_zero :
    -((1 : ℝ)⁻¹) • (leFlochFourthOrderFlux burgersECFlux burgersPeriodic4 1 -
      leFlochFourthOrderFlux burgersECFlux burgersPeriodic4 (1 - 1)) ≠ 0 := by
  intro hEq
  have h := congr_fun hEq 0
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
    leFlochFourthOrderFlux_apply, burgersECFlux_apply, burgersPeriodic4_apply] at h
  norm_num at h

private lemma hasDerivAt_linearTrajectory {m : ℕ} (u₀ rhs : ℤ → Fin m → ℝ) (i : ℤ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ u₀ i + τ • rhs i) (rhs i) t := by
  rw [hasDerivAt_pi]; intro c
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    ((hasDerivAt_id t).smul_const (rhs i c)).const_add (u₀ i c)

/-- Intended-domain non-vacuity witness: along the genuine nonconstant `4`-periodic Burgers
trajectory driven by `leFlochFourthOrderFlux`, total `4`-cell discrete square entropy has zero
time derivative at `t = 0`. -/
theorem hasDerivAt_sum_entropy_burgers_leFloch_periodic :
    let rhs : ℤ → Fin 1 → ℝ := fun i ↦
      -((1 : ℝ)⁻¹) • (leFlochFourthOrderFlux burgersECFlux burgersPeriodic4 i -
        leFlochFourthOrderFlux burgersECFlux burgersPeriodic4 (i - 1))
    let u : ℝ → ℤ → Fin 1 → ℝ := fun τ i ↦ burgersPeriodic4 i + τ • rhs i
    HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) (4 : ℕ), burgersEntropy (u τ i)) 0 0 := by
  intro rhs u
  have hu0 : ∀ i : ℤ, u 0 i = burgersPeriodic4 i := fun i ↦ by simp [u]
  refine hasDerivAt_sum_entropy_leFlochFourthOrder_ec_periodic (dx := 1)
    isEntropyConservativeFlux_burgersECFlux ?_ (fun _ ↦ Set.mem_univ _) ?_ ?_ ?_
  · intro i; rw [hu0, hu0, burgersPeriodic4_periodic]
  · intro i _
    have hd := hasDerivAt_linearTrajectory burgersPeriodic4 rhs i 0
    simpa only [u, rhs, hu0] using hd
  · intro i _; exact (hasFDerivAt_burgersEntropy (u 0 i)).differentiableAt
  · intro i _ v; exact fderiv_burgersEntropy (u 0 i) v

private lemma deriv_sum_entropy_burgers_highOrderES_eval (sgn : ℝ) :
    let dw : ℤ → Fin 1 → ℝ := fun j ↦ sgn • (burgersPeriodic4 (j + 1) - burgersPeriodic4 j)
    let fHO := highOrderESFlux (leFlochFourthOrderFlux burgersECFlux)
      (fun _ ↦ roeEntropyDiffusion 1 (fun _ ↦ 1)) dw
    let rhs : ℤ → Fin 1 → ℝ := fun i ↦ -((1 : ℝ)⁻¹) • (fHO burgersPeriodic4 i -
      fHO burgersPeriodic4 (i - 1))
    let u : ℝ → ℤ → Fin 1 → ℝ := fun τ i ↦ burgersPeriodic4 i + τ • rhs i
    deriv (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) (4 : ℕ), burgersEntropy (u τ i)) 0 = -2 * sgn := by
  intro dw fHO rhs u
  have hu0 : ∀ i : ℤ, u 0 i = burgersPeriodic4 i := fun i ↦ by simp [u]
  let F_es : ℤ → ℝ := highOrderESEntropyFlux
    (leFlochFourthOrderEntropyFlux burgersFlux burgersEntropyFlux id burgersECFlux) id
    (fun _ ↦ roeEntropyDiffusion 1 (fun _ ↦ 1)) dw (u 0)
  have hcell : ∀ i ∈ Finset.Ico (0 : ℤ) (4 : ℕ),
      HasDerivAt (fun τ ↦ burgersEntropy (u τ i))
        (-((F_es i - F_es (i - 1)) / 1) -
          (((id (u 0 (i + 1)) - id (u 0 i)) ⬝ᵥ
              (roeEntropyDiffusion 1 (fun _ ↦ 1) *ᵥ dw i)) +
            ((id (u 0 i) - id (u 0 (i - 1))) ⬝ᵥ
              (roeEntropyDiffusion 1 (fun _ ↦ 1) *ᵥ dw (i - 1)))) / (4 * 1)) 0 := fun i _ ↦ by
    refine hasDerivAt_entropy_highOrderES_leFloch isEntropyConservativeFlux_burgersECFlux
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) ?_
      (hasFDerivAt_burgersEntropy (u 0 i)).differentiableAt (fderiv_burgersEntropy (u 0 i))
    have hd := hasDerivAt_linearTrajectory burgersPeriodic4 rhs i 0
    simpa only [u, rhs, fHO, hu0] using hd
  rw [(HasDerivAt.fun_sum hcell).deriv]
  have hper_dw : ∀ i : ℤ, dw (i + (4 : ℕ)) = dw i := fun i ↦ by
    dsimp [dw]
    have hp1 : i + ((4 : ℕ) : ℤ) + 1 = (i + 1) + ((4 : ℕ) : ℤ) := by omega
    have h1 := burgersPeriodic4_periodic (i + 1)
    have h0 := burgersPeriodic4_periodic i
    change sgn • (burgersPeriodic4 (i + ((4 : ℕ) : ℤ) + 1) -
        burgersPeriodic4 (i + ((4 : ℕ) : ℤ))) =
      sgn • (burgersPeriodic4 (i + 1) - burgersPeriodic4 i)
    rw [hp1, h1, h0]
  have hperF : ∀ i : ℤ, F_es (i + (4 : ℕ)) = F_es i := fun i ↦ by
    have h4 :
        leFlochFourthOrderEntropyFlux burgersFlux burgersEntropyFlux id burgersECFlux (u 0)
            (i + (4 : ℕ)) =
          leFlochFourthOrderEntropyFlux burgersFlux burgersEntropyFlux id burgersECFlux (u 0) i :=
      leFlochFourthOrderEntropyFlux_periodic burgersFlux burgersEntropyFlux id burgersECFlux
        (fun j ↦ by rw [hu0, hu0, burgersPeriodic4_periodic]) i
    have h0 := burgersPeriodic4_periodic i
    have h1 := burgersPeriodic4_periodic (i + 1)
    have hp1 : i + ((4 : ℕ) : ℤ) + 1 = (i + 1) + ((4 : ℕ) : ℤ) := by omega
    change highOrderESEntropyFlux
        (leFlochFourthOrderEntropyFlux burgersFlux burgersEntropyFlux id burgersECFlux) id
        (fun _ ↦ roeEntropyDiffusion 1 (fun _ ↦ 1)) dw (u 0) (i + ((4 : ℕ) : ℤ)) =
      highOrderESEntropyFlux
        (leFlochFourthOrderEntropyFlux burgersFlux burgersEntropyFlux id burgersECFlux) id
        (fun _ ↦ roeEntropyDiffusion 1 (fun _ ↦ 1)) dw (u 0) i
    rw [highOrderESEntropyFlux_apply, highOrderESEntropyFlux_apply, h4, hu0, hu0, hu0, hu0,
      h0, hp1, h1, hper_dw]
  have htel : (∑ i ∈ Finset.Ico (0 : ℤ) (4 : ℕ), (F_es i - F_es (i - 1)) / 1) = 0 := by
    rw [← Finset.sum_div, sum_Ico_sub_prev_eq_zero hperF, zero_div]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, htel, neg_zero, zero_sub,
    show Finset.Ico (0 : ℤ) (4 : ℕ) = {0, 1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, or_self,
    not_false_eq_true, zero_ne_one, Finset.sum_singleton,
    (by decide : (0 : ℤ) ≠ 2), (by decide : (0 : ℤ) ≠ 3),
    (by decide : (1 : ℤ) ≠ 2), (by decide : (1 : ℤ) ≠ 3), (by decide : (2 : ℤ) ≠ 3),
    hu0, id_eq, dotProduct_roeEntropyDiffusion_mulVec, Matrix.transpose_one, Matrix.one_mulVec,
    Finset.univ_unique, Fin.default_eq_zero, dw, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    burgersPeriodic4_apply]
  norm_num; ring

/-- Strict dissipation witness: adding Barth-scaled Roe diffusion (`Rtilde = 1`, `eigSpeed = 1`)
with sign-preserving jump `dwRec i = burgersPeriodic4 (i + 1) - burgersPeriodic4 i` produces a
strictly negative `4`-cell periodic Burgers entropy rate (`< 0`). -/
theorem deriv_sum_entropy_burgers_highOrderES_neg :
    let dw : ℤ → Fin 1 → ℝ := fun j ↦ burgersPeriodic4 (j + 1) - burgersPeriodic4 j
    let fHO := highOrderESFlux (leFlochFourthOrderFlux burgersECFlux)
      (fun _ ↦ roeEntropyDiffusion 1 (fun _ ↦ 1)) dw
    let rhs : ℤ → Fin 1 → ℝ := fun i ↦ -((1 : ℝ)⁻¹) • (fHO burgersPeriodic4 i -
      fHO burgersPeriodic4 (i - 1))
    let u : ℝ → ℤ → Fin 1 → ℝ := fun τ i ↦ burgersPeriodic4 i + τ • rhs i
    deriv (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) (4 : ℕ), burgersEntropy (u τ i)) 0 < 0 := by
  have h := deriv_sum_entropy_burgers_highOrderES_eval 1
  simp only [one_smul] at h; linarith

/-- Hypothesis-sharpness counterexample: reversing the reconstructed jump sign
`dwRec i = -(burgersPeriodic4 (i + 1) - burgersPeriodic4 i)` violates sign preservation and causes
strictly positive `4`-cell periodic Burgers entropy anti-dissipation (`> 0`). -/
theorem deriv_sum_entropy_burgers_highOrderES_signViol_pos :
    let dwBad : ℤ → Fin 1 → ℝ := fun j ↦ -(burgersPeriodic4 (j + 1) - burgersPeriodic4 j)
    let fHO := highOrderESFlux (leFlochFourthOrderFlux burgersECFlux)
      (fun _ ↦ roeEntropyDiffusion 1 (fun _ ↦ 1)) dwBad
    let rhs : ℤ → Fin 1 → ℝ := fun i ↦ -((1 : ℝ)⁻¹) • (fHO burgersPeriodic4 i -
      fHO burgersPeriodic4 (i - 1))
    let u : ℝ → ℤ → Fin 1 → ℝ := fun τ i ↦ burgersPeriodic4 i + τ • rhs i
    0 < deriv (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) (4 : ℕ), burgersEntropy (u τ i)) 0 := by
  have h := deriv_sum_entropy_burgers_highOrderES_eval (-1)
  simp only [neg_one_smul] at h; linarith

end BurgersAndIsmailRoeWitnesses
end NumericalAnalysis
