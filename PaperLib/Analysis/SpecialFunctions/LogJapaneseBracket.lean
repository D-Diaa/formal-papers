/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Holder.Algebra

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Topology.MetricSpace.Holder

/-!
# Log-Japanese-Bracket Weights, Hölder Derivatives, and Power Integrability

Smooth log-Japanese-bracket weights `ℓ_r(v) = r * log √(1 + ‖v‖²) = (r / 2) * log (1 + ‖v‖²)` on
`EuclideanSpace ℝ (Fin d)`, explicit smooth partial derivatives through order three with uniform
dimension-free bounds, bounded `HolderSpace α` representatives for every `α ≤ 1`, and Lebesgue
integrability of `(√(1 + ‖v‖²))^{-r}` for `r > d`. All results are proved under standard Lean
axioms.

## Main definitions

- `PaperLib.Analysis.SpecialFunctions.logJapaneseBracket`: smooth weight
  `ℓ_r(v) = r * Real.log (Real.sqrt (1 + ‖v‖ ^ 2))`.
- `PaperLib.Analysis.SpecialFunctions.dLogJapaneseBracket`,
  `PaperLib.Analysis.SpecialFunctions.d2LogJapaneseBracket`,
  `PaperLib.Analysis.SpecialFunctions.d3LogJapaneseBracket`: explicit smooth first-, second-, and
  third-order coordinate partial derivatives of `logJapaneseBracket r`.
- `PaperLib.Analysis.SpecialFunctions.invOneAddSqHolder`,
  `PaperLib.Analysis.SpecialFunctions.coordInvOneAddSqHolder`,
  `PaperLib.Analysis.SpecialFunctions.dLogJapaneseBracketHolder`,
  `PaperLib.Analysis.SpecialFunctions.d2LogJapaneseBracketHolder`,
  `PaperLib.Analysis.SpecialFunctions.d3LogJapaneseBracketHolder`: bounded `HolderSpace α`
  representatives for every `α ≤ 1`.

## Main results

- `PaperLib.Analysis.SpecialFunctions.logJapaneseBracket_eq_half_log`,
  `PaperLib.Analysis.SpecialFunctions.exp_logJapaneseBracket`,
  `PaperLib.Analysis.SpecialFunctions.exp_neg_logJapaneseBracket`,
  `PaperLib.Analysis.SpecialFunctions.contDiff_logJapaneseBracket`: algebraic identities and `C^∞`
  smoothness of `logJapaneseBracket r`.
- `PaperLib.Analysis.SpecialFunctions.abs_dLogJapaneseBracket_le`,
  `PaperLib.Analysis.SpecialFunctions.abs_d2LogJapaneseBracket_le`,
  `PaperLib.Analysis.SpecialFunctions.abs_d3LogJapaneseBracket_le`: global uniform bounds `|r|`,
  `2 * |r|`, and `14 * |r|` on first, second, and third partial derivatives.
- `PaperLib.Analysis.SpecialFunctions.fderiv_logJapaneseBracket_single`,
  `PaperLib.Analysis.SpecialFunctions.fderiv_fderiv_logJapaneseBracket_single`,
  `PaperLib.Analysis.SpecialFunctions.hasDerivAt_dLogJapaneseBracket`,
  `PaperLib.Analysis.SpecialFunctions.hasDerivAt_d2LogJapaneseBracket`: Fréchet and coordinate
  directional derivative formulas through third order.
- `PaperLib.Analysis.SpecialFunctions.integrable_japaneseBracket_rpow_neg`: Lebesgue integrability
  of `(√(1 + ‖v‖²))^{-r}` on `ℝ^d` whenever `r > d`.

## References

- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  DOI:10.1007/978-3-642-61497-2.
- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, AMS, 1996,
  DOI:10.1090/gsm/012.
- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, DOI:10.1007/978-0-387-70914-7.
-/

noncomputable section

namespace PaperLib.Analysis.SpecialFunctions

open Filter MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal

/-! ### Smooth log-Japanese-bracket weights and partial derivatives -/

section SmoothWeight

/-- Smooth log-Japanese-bracket weight `ℓ_r(v) = r * log √(1 + ‖v‖²) = (r / 2) * log (1 + ‖v‖²)`.
-/
public def logJapaneseBracket {d : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  r * Real.log (Real.sqrt (1 + ‖v‖ ^ 2))

/-- Evaluation formula for `logJapaneseBracket r v` as `r * Real.log (Real.sqrt (1 + ‖v‖ ^ 2))`. -/
public theorem logJapaneseBracket_apply {d : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    logJapaneseBracket r v = r * Real.log (Real.sqrt (1 + ‖v‖ ^ 2)) := by
  rw [logJapaneseBracket]

/-- Express `logJapaneseBracket r v` without the square root as `(r / 2) * log (1 + ‖v‖²)`. -/
public theorem logJapaneseBracket_eq_half_log {d : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    logJapaneseBracket r v = (r / 2) * Real.log (1 + ‖v‖ ^ 2) := by
  rw [logJapaneseBracket, Real.log_sqrt (by positivity)]
  ring

/-- The exponential of `logJapaneseBracket r v` equals the power `√(1 + ‖v‖²)^r`. -/
public theorem exp_logJapaneseBracket {d : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Real.exp (logJapaneseBracket r v) = Real.sqrt (1 + ‖v‖ ^ 2) ^ r := by
  rw [logJapaneseBracket, Real.rpow_def_of_pos (Real.sqrt_pos.mpr (by positivity)), mul_comm]

/-- The exponential of `-logJapaneseBracket r v` equals the reciprocal power `√(1 + ‖v‖²)^{-r}`. -/
public theorem exp_neg_logJapaneseBracket {d : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-logJapaneseBracket r v) = Real.sqrt (1 + ‖v‖ ^ 2) ^ (-r) := by
  rw [show -logJapaneseBracket r v = logJapaneseBracket (-r) v by simp [logJapaneseBracket],
    exp_logJapaneseBracket]

/-- The log-Japanese-bracket weight `logJapaneseBracket r` is `C^∞` on `ℝ^d`. -/
public theorem contDiff_logJapaneseBracket {d : ℕ} (r : ℝ) :
    ContDiff ℝ ∞ (logJapaneseBracket (d := d) r) := by
  have heq : logJapaneseBracket (d := d) r = fun v ↦ (r / 2) * Real.log (1 + ‖v‖ ^ 2) :=
    funext (logJapaneseBracket_eq_half_log r)
  rw [heq]
  have hsq : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖v‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact contDiff_const.mul (hsq.log fun v ↦ by positivity)

private def invOneAddSq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ := (1 + ‖v‖ ^ 2)⁻¹

private def coordInvOneAddSq {d : ℕ} (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v i * invOneAddSq v

private theorem abs_invOneAddSq_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    |invOneAddSq v| ≤ 1 := by
  rw [invOneAddSq, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖v‖])

private theorem abs_coordInvOneAddSq_le {d : ℕ} (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    |coordInvOneAddSq i v| ≤ 1 := by
  rw [coordInvOneAddSq, invOneAddSq, abs_mul,
    abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2))]
  have h1 : |v i| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have h2 : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
  calc |v i| * (1 + ‖v‖ ^ 2)⁻¹ ≤ (1 + ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

private theorem hasFDerivAt_one_add_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ v) v := by
  have h := (((contDiff_norm_sq (n := 1) ℝ (E := EuclideanSpace ℝ (Fin d))).differentiable
    one_ne_zero v).hasFDerivAt).const_add (1 : ℝ)
  rw [fderiv_norm_sq_apply] at h
  have h2 : (2 : ℕ) • innerSL ℝ v = (2 : ℝ) • innerSL ℝ v := by
    ext x; simp [two_smul]
  rwa [h2] at h

private theorem hasFDerivAt_invOneAddSq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (invOneAddSq (d := d))
      ((-2 * invOneAddSq v ^ 2) • (innerSL ℝ v)) v := by
  have hinv := (hasDerivAt_inv (by positivity : (1 + ‖v‖ ^ 2 : ℝ) ≠ 0)).comp_hasFDerivAt v
    (hasFDerivAt_one_add_norm_sq v)
  have heq : -((1 + ‖v‖ ^ 2) ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ v) =
      (-2 * invOneAddSq v ^ 2) • innerSL ℝ v := by
    ext h
    simp [invOneAddSq]
    ring
  rw [heq] at hinv
  exact hinv

private theorem hasFDerivAt_coordInvOneAddSq {d : ℕ} (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (coordInvOneAddSq i)
      (invOneAddSq v • (EuclideanSpace.proj i) +
        (v i * (-2 * invOneAddSq v ^ 2)) • (innerSL ℝ v)) v := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.mul (hasFDerivAt_invOneAddSq v)
  have heq : (EuclideanSpace.proj (𝕜 := ℝ) i) v • (-2 * invOneAddSq v ^ 2) • innerSL ℝ v +
      invOneAddSq v • EuclideanSpace.proj (𝕜 := ℝ) i =
      invOneAddSq v • EuclideanSpace.proj (𝕜 := ℝ) i +
        (v i * (-2 * invOneAddSq v ^ 2)) • innerSL ℝ v := by
    ext h'
    simp [PiLp.proj_apply]
    ring
  rw [heq] at h
  exact h

private theorem norm_fderiv_invOneAddSq_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (invOneAddSq (d := d)) v‖ ≤ 2 := by
  rw [(hasFDerivAt_invOneAddSq v).fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_two, abs_of_nonneg (sq_nonneg _), innerSL_apply_norm]
  have h1 : invOneAddSq v ≤ 1 := by
    rw [invOneAddSq]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖v‖])
  have h2 : invOneAddSq v * ‖v‖ ≤ 1 := by
    rw [invOneAddSq]
    have hle : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
    calc (1 + ‖v‖ ^ 2)⁻¹ * ‖v‖ ≤ (1 + ‖v‖ ^ 2)⁻¹ * (1 + ‖v‖ ^ 2) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hpos : 0 ≤ invOneAddSq v := by rw [invOneAddSq]; positivity
  nlinarith [sq_nonneg (invOneAddSq v), norm_nonneg v]

private theorem norm_fderiv_coordInvOneAddSq_le {d : ℕ} (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (coordInvOneAddSq i) v‖ ≤ 3 := by
  rw [(hasFDerivAt_coordInvOneAddSq i v).fderiv]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖invOneAddSq v • EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |invOneAddSq v| * ‖EuclideanSpace.proj (𝕜 := ℝ) i‖
        ≤ 1 * 1 := mul_le_mul (abs_invOneAddSq_le v)
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
            simpa [one_mul, PiLp.proj_apply] using PiLp.norm_apply_le w i)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 : ‖(v i * (-2 * invOneAddSq v ^ 2)) • innerSL ℝ v‖ ≤ 2 := by
    rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_two, abs_of_nonneg (sq_nonneg (invOneAddSq v))]
    have ha : |v i| * invOneAddSq v ≤ 1 := by
      have := abs_coordInvOneAddSq_le i v
      simpa [coordInvOneAddSq, abs_mul, abs_of_pos (show 0 < invOneAddSq v by
        rw [invOneAddSq]; positivity)] using this
    have hb : invOneAddSq v * ‖v‖ ≤ 1 := by
      rw [invOneAddSq]
      have hle : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
      calc (1 + ‖v‖ ^ 2)⁻¹ * ‖v‖ ≤ (1 + ‖v‖ ^ 2)⁻¹ * (1 + ‖v‖ ^ 2) := by gcongr
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hpos2 : 0 ≤ invOneAddSq v * ‖v‖ := by rw [invOneAddSq]; positivity
    calc |v i| * (2 * invOneAddSq v ^ 2) * ‖v‖
        = 2 * ((|v i| * invOneAddSq v) * (invOneAddSq v * ‖v‖)) := by ring
      _ ≤ 2 * (1 * 1) := mul_le_mul_of_nonneg_left (mul_le_mul ha hb hpos2 zero_le_one) zero_le_two
      _ = 2 := by ring
  linarith

/-- Explicit first partial derivative `∂_i ℓ_r(v) = r * v_i / (1 + ‖v‖²)` of
`logJapaneseBracket r`. -/
public def dLogJapaneseBracket {d : ℕ} (r : ℝ) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  r * coordInvOneAddSq i v

/-- Explicit second partial derivative `∂_i ∂_j ℓ_r(v)` of `logJapaneseBracket r`. -/
public def d2LogJapaneseBracket {d : ℕ} (r : ℝ) (i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  r * ((if i = j then invOneAddSq v else 0) -
    2 * (coordInvOneAddSq i v * coordInvOneAddSq j v))

/-- Explicit third partial derivative `∂_k ∂_i ∂_j ℓ_r(v)` of `logJapaneseBracket r`. -/
public def d3LogJapaneseBracket {d : ℕ} (r : ℝ) (k i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let q := invOneAddSq v
  let p : Fin d → ℝ := fun a ↦ coordInvOneAddSq a v
  let dp : Fin d → Fin d → ℝ := fun a b ↦ (if a = b then q else 0) - 2 * (p a * p b)
  r * ((if i = j then -2 * (p k * q) else 0) -
    2 * (dp i k * p j + p i * dp j k))

/-- Pointwise formula for the first partial derivative `dLogJapaneseBracket r i v`. -/
public theorem dLogJapaneseBracket_apply {d : ℕ} (r : ℝ) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    dLogJapaneseBracket r i v = r * (v i * (1 + ‖v‖ ^ 2)⁻¹) := by
  simp [dLogJapaneseBracket, coordInvOneAddSq, invOneAddSq]

/-- Pointwise formula for the second partial derivative `d2LogJapaneseBracket r i j v`. -/
public theorem d2LogJapaneseBracket_apply {d : ℕ} (r : ℝ) (i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    d2LogJapaneseBracket r i j v =
      r * ((if i = j then (1 : ℝ) else 0) * (1 + ‖v‖ ^ 2)⁻¹ -
        2 * v i * v j * ((1 + ‖v‖ ^ 2)⁻¹) ^ 2) := by
  simp only [d2LogJapaneseBracket, coordInvOneAddSq, invOneAddSq]
  split_ifs <;> ring

/-- Global uniform bound `|∂_i ℓ_r(v)| ≤ |r|` on first partial derivatives. -/
public theorem abs_dLogJapaneseBracket_le {d : ℕ} (r : ℝ) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    |dLogJapaneseBracket r i v| ≤ |r| := by
  rw [dLogJapaneseBracket, abs_mul]
  simpa using mul_le_mul_of_nonneg_left (abs_coordInvOneAddSq_le i v) (abs_nonneg r)

/-- Global uniform bound `|∂_i ∂_j ℓ_r(v)| ≤ 2 * |r|` on second partial derivatives. -/
public theorem abs_d2LogJapaneseBracket_le {d : ℕ} (r : ℝ) (i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    |d2LogJapaneseBracket r i j v| ≤ 2 * |r| := by
  rw [d2LogJapaneseBracket_apply, abs_mul]
  have hsq : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hinv_pos : 0 < (1 + ‖v‖ ^ 2)⁻¹ := inv_pos.mpr hsq
  have hinv1 : (1 + ‖v‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖v‖])
  have h2 : |2 * v i * v j * ((1 + ‖v‖ ^ 2)⁻¹) ^ 2| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (a := (2 : ℝ)) zero_lt_two,
      abs_of_nonneg (a := ((1 + ‖v‖ ^ 2)⁻¹) ^ 2) (sq_nonneg ((1 + ‖v‖ ^ 2)⁻¹))]
    have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    have hprod : 2 * |v i| * |v j| ≤ 2 * ‖v‖ ^ 2 := by
      have : |v i| * |v j| ≤ ‖v‖ * ‖v‖ := mul_le_mul hvi hvj (abs_nonneg _) (norm_nonneg _)
      nlinarith
    rw [inv_pow, mul_inv_le_iff₀ (sq_pos_of_pos hsq)]
    nlinarith [sq_nonneg (‖v‖ ^ 2 - 1)]
  have hkd : |(if i = j then (1 : ℝ) else 0) * (1 + ‖v‖ ^ 2)⁻¹| ≤ 1 := by
    split_ifs <;> simp [abs_of_pos hinv_pos, hinv1]
  have hsub : |(if i = j then (1 : ℝ) else 0) * (1 + ‖v‖ ^ 2)⁻¹ -
      2 * v i * v j * ((1 + ‖v‖ ^ 2)⁻¹) ^ 2| ≤ 2 := by
    calc _ ≤ |(if i = j then (1 : ℝ) else 0) * (1 + ‖v‖ ^ 2)⁻¹| +
            |2 * v i * v j * ((1 + ‖v‖ ^ 2)⁻¹) ^ 2| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hkd h2
      _ = 2 := by norm_num
  calc |r| * |(if i = j then (1 : ℝ) else 0) * (1 + ‖v‖ ^ 2)⁻¹ -
          2 * v i * v j * ((1 + ‖v‖ ^ 2)⁻¹) ^ 2|
      ≤ |r| * 2 := mul_le_mul_of_nonneg_left hsub (abs_nonneg r)
    _ = 2 * |r| := mul_comm _ _

/-- Global uniform bound `|∂_k ∂_i ∂_j ℓ_r(v)| ≤ 14 * |r|` on third partial derivatives. -/
public theorem abs_d3LogJapaneseBracket_le {d : ℕ} (r : ℝ) (k i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    |d3LogJapaneseBracket r k i j v| ≤ 14 * |r| := by
  have hq : |invOneAddSq v| ≤ 1 := abs_invOneAddSq_le v
  have hp : ∀ a, |coordInvOneAddSq a v| ≤ 1 := fun a ↦ abs_coordInvOneAddSq_le a v
  have hdp : ∀ a b, |(if a = b then invOneAddSq v else 0) -
      2 * (coordInvOneAddSq a v * coordInvOneAddSq b v)| ≤ 3 := fun a b ↦ by
    have h1 : |if a = b then invOneAddSq v else 0| ≤ 1 := by
      split_ifs <;> simp [hq]
    have h2 : |coordInvOneAddSq a v * coordInvOneAddSq b v| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (hp a) (hp b) (abs_nonneg _) zero_le_one
    calc _ ≤ |if a = b then invOneAddSq v else 0| +
            |2 * (coordInvOneAddSq a v * coordInvOneAddSq b v)| := abs_sub _ _
      _ = |if a = b then invOneAddSq v else 0| +
            2 * |coordInvOneAddSq a v * coordInvOneAddSq b v| := by
          rw [abs_mul, abs_of_pos (a := (2 : ℝ)) zero_lt_two]
      _ ≤ 1 + 2 * 1 := by linarith
      _ = 3 := by norm_num
  rw [d3LogJapaneseBracket, abs_mul]
  dsimp only
  have hterm1 : |if i = j then -2 * (coordInvOneAddSq k v * invOneAddSq v) else 0| ≤ 2 := by
    split_ifs
    · rw [abs_mul, abs_neg, abs_of_pos (a := (2 : ℝ)) zero_lt_two, abs_mul]
      have h1 : |coordInvOneAddSq k v| * |invOneAddSq v| ≤ 1 := by
        simpa using mul_le_mul (hp k) hq (abs_nonneg _) zero_le_one
      linarith
    · norm_num
  have hterm2 : |((if i = k then invOneAddSq v else 0) -
      2 * (coordInvOneAddSq i v * coordInvOneAddSq k v)) * coordInvOneAddSq j v| ≤ 3 := by
    rw [abs_mul]
    simpa using mul_le_mul (hdp i k) (hp j) (abs_nonneg _) (by norm_num)
  have hterm3 : |coordInvOneAddSq i v * ((if j = k then invOneAddSq v else 0) -
      2 * (coordInvOneAddSq j v * coordInvOneAddSq k v))| ≤ 3 := by
    rw [abs_mul]
    simpa using mul_le_mul (hp i) (hdp j k) (abs_nonneg _) zero_le_one
  have hinner : |(if i = j then -2 * (coordInvOneAddSq k v * invOneAddSq v) else 0) -
      2 * (((if i = k then invOneAddSq v else 0) -
            2 * (coordInvOneAddSq i v * coordInvOneAddSq k v)) * coordInvOneAddSq j v +
          coordInvOneAddSq i v * ((if j = k then invOneAddSq v else 0) -
            2 * (coordInvOneAddSq j v * coordInvOneAddSq k v)))| ≤ 14 := by
    calc _ ≤ |if i = j then -2 * (coordInvOneAddSq k v * invOneAddSq v) else 0| +
            |2 * (((if i = k then invOneAddSq v else 0) -
                  2 * (coordInvOneAddSq i v * coordInvOneAddSq k v)) * coordInvOneAddSq j v +
                coordInvOneAddSq i v * ((if j = k then invOneAddSq v else 0) -
                  2 * (coordInvOneAddSq j v * coordInvOneAddSq k v)))| := abs_sub _ _
      _ = |if i = j then -2 * (coordInvOneAddSq k v * invOneAddSq v) else 0| +
            2 * |((if i = k then invOneAddSq v else 0) -
                  2 * (coordInvOneAddSq i v * coordInvOneAddSq k v)) * coordInvOneAddSq j v +
                coordInvOneAddSq i v * ((if j = k then invOneAddSq v else 0) -
                  2 * (coordInvOneAddSq j v * coordInvOneAddSq k v))| := by
          rw [abs_mul, abs_of_pos (a := (2 : ℝ)) zero_lt_two]
      _ ≤ 2 + 2 * (3 + 3) := by
          have := (abs_add_le _ _).trans (add_le_add hterm2 hterm3)
          linarith
      _ = 14 := by norm_num
  calc |r| * _ ≤ |r| * 14 := mul_le_mul_of_nonneg_left hinner (abs_nonneg r)
    _ = 14 * |r| := mul_comm _ _

/-- The Fréchet derivative of `logJapaneseBracket r` along `e_i` equals `dLogJapaneseBracket`. -/
public theorem fderiv_logJapaneseBracket_single {d : ℕ} (r : ℝ) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (logJapaneseBracket r) v (EuclideanSpace.single i 1) =
      dLogJapaneseBracket r i v := by
  have heq : logJapaneseBracket (d := d) r = fun w ↦ (r / 2) * Real.log (1 + ‖w‖ ^ 2) :=
    funext (logJapaneseBracket_eq_half_log r)
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (r / 2) * Real.log (1 + ‖w‖ ^ 2))
      ((r / 2) • (((1 + ‖v‖ ^ 2)⁻¹) • ((2 : ℝ) • innerSL ℝ v))) v :=
    ((hasFDerivAt_one_add_norm_sq v).log (by positivity)).const_mul (r / 2)
  rw [heq, h1.fderiv]
  simp only [_root_.smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, smul_eq_mul, dLogJapaneseBracket, coordInvOneAddSq, invOneAddSq]
  ring

/-- The second Fréchet derivative of `logJapaneseBracket r` along `(e_i, e_j)` equals
`d2LogJapaneseBracket`. -/
public theorem fderiv_fderiv_logJapaneseBracket_single {d : ℕ} (r : ℝ) (i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (logJapaneseBracket r)) v
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      d2LogJapaneseBracket r i j v := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (logJapaneseBracket r) w (EuclideanSpace.single j 1)) =
      fun w ↦ r * coordInvOneAddSq j w :=
    funext fun w ↦ by
      simpa [dLogJapaneseBracket] using fderiv_logJapaneseBracket_single r j w
  have hdiff : HasFDerivAt (fun w ↦ fderiv ℝ (logJapaneseBracket r) w (EuclideanSpace.single j 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (fderiv ℝ (fderiv ℝ (logJapaneseBracket r)) v)) v := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp v
        (((contDiff_logJapaneseBracket r).fderiv_right (m := 1) (by simp)).differentiable
          one_ne_zero v).hasFDerivAt
  have hdiff2 : HasFDerivAt (fun w ↦ r * coordInvOneAddSq j w)
      (r • (invOneAddSq v • EuclideanSpace.proj j +
        (v j * (-2 * invOneAddSq v ^ 2)) • innerSL ℝ v)) v :=
    (hasFDerivAt_coordInvOneAddSq j v).const_mul r
  rw [hfun] at hdiff
  have heq := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    (hdiff.unique hdiff2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    _root_.smul_apply, _root_.add_apply, PiLp.proj_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, smul_eq_mul] at heq
  rw [heq]
  simp only [d2LogJapaneseBracket, coordInvOneAddSq]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, PiLp.single_apply]
    ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, ↓reduceIte, PiLp.single_apply, hji]
    ring

/-- The directional derivative of `dLogJapaneseBracket r i` along `e_k` at `v` equals
`d2LogJapaneseBracket r k i v`. -/
public theorem hasDerivAt_dLogJapaneseBracket {d : ℕ} (r : ℝ) (k i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ dLogJapaneseBracket r i (v + s • EuclideanSpace.single k 1))
      (d2LogJapaneseBracket r k i v) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ v + s • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add v
  have hv0 : HasFDerivAt (fun y ↦ r * coordInvOneAddSq i y)
      (r • (invOneAddSq v • EuclideanSpace.proj i +
        (v i * (-2 * invOneAddSq v ^ 2)) • innerSL ℝ v))
      (v + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
    simpa using (hasFDerivAt_coordInvOneAddSq i v).const_mul r
  have h2 := hv0.comp_hasDerivAt (0 : ℝ) h1
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [dLogJapaneseBracket]
  · simp only [_root_.smul_apply, _root_.add_apply, PiLp.proj_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, conj_trivial, smul_eq_mul, d2LogJapaneseBracket,
      coordInvOneAddSq]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, PiLp.single_apply]
      ring
    · have hik : i ≠ k := Ne.symm hki
      simp only [hki, ↓reduceIte, PiLp.single_apply, hik]
      ring

/-- The directional derivative of `d2LogJapaneseBracket r i j` along `e_k` at `v` equals
`d3LogJapaneseBracket r k i j v`. -/
public theorem hasDerivAt_d2LogJapaneseBracket {d : ℕ} (r : ℝ) (k i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ d2LogJapaneseBracket r i j (v + s • EuclideanSpace.single k 1))
      (d3LogJapaneseBracket r k i j v) 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ v + s • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add v
  have hq : HasDerivAt (fun s : ℝ ↦ invOneAddSq (v + s • EuclideanSpace.single k 1))
      (-2 * coordInvOneAddSq k v * invOneAddSq v) 0 := by
    have hv0 : HasFDerivAt (invOneAddSq (d := d))
        ((-2 * invOneAddSq v ^ 2) • innerSL ℝ v)
        (v + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
      simpa using hasFDerivAt_invOneAddSq v
    have h := hv0.comp_hasDerivAt (0 : ℝ) hlin
    refine h.congr_deriv ?_
    simp [coordInvOneAddSq, EuclideanSpace.inner_single_right, conj_trivial]; ring
  have hp : ∀ a : Fin d,
      HasDerivAt (fun s : ℝ ↦ coordInvOneAddSq a (v + s • EuclideanSpace.single k 1))
        ((if a = k then invOneAddSq v else 0) - 2 * coordInvOneAddSq a v * coordInvOneAddSq k v)
        0 := fun a ↦ by
    have hv0 : HasFDerivAt (coordInvOneAddSq a)
        (invOneAddSq v • EuclideanSpace.proj a +
          (v a * (-2 * invOneAddSq v ^ 2)) • innerSL ℝ v)
        (v + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
      simpa using hasFDerivAt_coordInvOneAddSq a v
    have h := hv0.comp_hasDerivAt (0 : ℝ) hlin
    refine h.congr_deriv ?_
    simp only [_root_.add_apply, _root_.smul_apply, PiLp.proj_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, conj_trivial, smul_eq_mul, coordInvOneAddSq]
    by_cases hak : a = k
    · subst hak
      simp only [↓reduceIte, PiLp.single_apply]
      ring
    · simp only [hak, ↓reduceIte, PiLp.single_apply]
      ring
  have hterm1 : HasDerivAt
      (fun s : ℝ ↦ (if i = j then invOneAddSq (v + s • EuclideanSpace.single k 1) else 0))
      (if i = j then -2 * coordInvOneAddSq k v * invOneAddSq v else 0) 0 := by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact hq
    · simp only [hij, ↓reduceIte]; exact hasDerivAt_const 0 0
  have hterm2 := ((hp i).mul (hp j)).const_mul (2 : ℝ)
  have hall := (hterm1.sub hterm2).const_mul r
  refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · by_cases hij : i = j <;> simp [hij, d2LogJapaneseBracket]
  · simp only [d3LogJapaneseBracket, zero_smul, add_zero]
    congr 1
    split_ifs <;> ring

end SmoothWeight

/-! ### Bounded Hölder representatives and power integrability -/

section HolderAndIntegrability

private theorem memHolder_of_bounded_lipschitz {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] {α : ℝ≥0} (hα : α ≤ 1)
    (f : X → Y) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M) {K : ℝ≥0} (hK : LipschitzWith K f) :
    MemHolder α (BoundedContinuousFunction.ofNormedAddCommGroup f hK.continuous M hM) := by
  let D : ℝ≥0 := ⟨2 * M, mul_nonneg zero_le_two hM0⟩
  have hH : HolderOnWith (K * (1 : ℝ≥0) ^ (1 - (α : ℝ)) +
      D * (1 : ℝ≥0) ^ (-(α : ℝ))) α f univ :=
    HolderOnWith.of_le_of_dist_le (s := univ) (β := 1) (δ := 1) (K := K) (D := D)
      (fun x _ y _ _ ↦ by simpa using hK.dist_le_mul x y)
      (fun x _ y _ ↦ by
        change dist (f x) (f y) ≤ 2 * M
        linarith [dist_le_norm_add_norm (f x) (f y), hM x, hM y])
      hα one_pos
  exact (holderOnWith_univ.mp hH).memHolder

private def holderSpaceOfBoundedLipschitz {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0} (hα : α ≤ 1)
    (f : X → Y) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M)
    {K : ℝ≥0} (hK : LipschitzWith K f) : HolderSpace α X Y :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup f hK.continuous M hM)
    (memHolder_of_bounded_lipschitz hα f hM0 hM hK)

/-- `(1 + ‖v‖²)⁻¹` as a `HolderSpace α` element on `ℝ^d` for any `α ≤ 1`. -/
public def invOneAddSqHolder {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) :
    HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ :=
  holderSpaceOfBoundedLipschitz hα invOneAddSq zero_le_one
    (fun v ↦ by simpa [Real.norm_eq_abs] using abs_invOneAddSq_le v)
    (lipschitzWith_of_nnNorm_fderiv_le (C := 2)
      (fun v ↦ (hasFDerivAt_invOneAddSq v).differentiableAt)
      fun v ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact_mod_cast norm_fderiv_invOneAddSq_le v)

/-- Pointwise evaluation of `invOneAddSqHolder`. -/
@[simp]
public theorem invOneAddSqHolder_apply {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    invOneAddSqHolder hα v = (1 + ‖v‖ ^ 2)⁻¹ :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ v

/-- Coordinate ratio `v_i / (1 + ‖v‖²)` as a `HolderSpace α` element on `ℝ^d` for any `α ≤ 1`. -/
public def coordInvOneAddSqHolder {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) (i : Fin d) :
    HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ :=
  holderSpaceOfBoundedLipschitz hα (coordInvOneAddSq i) zero_le_one
    (fun v ↦ by simpa [Real.norm_eq_abs] using abs_coordInvOneAddSq_le i v)
    (lipschitzWith_of_nnNorm_fderiv_le (C := 3)
      (fun v ↦ (hasFDerivAt_coordInvOneAddSq i v).differentiableAt)
      fun v ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact_mod_cast norm_fderiv_coordInvOneAddSq_le i v)

/-- Pointwise evaluation of `coordInvOneAddSqHolder`. -/
@[simp]
public theorem coordInvOneAddSqHolder_apply {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    coordInvOneAddSqHolder hα i v = v i * (1 + ‖v‖ ^ 2)⁻¹ :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ v

/-- First partial derivative `∂_i ℓ_r` as a `HolderSpace α` element for any `α ≤ 1`. -/
public def dLogJapaneseBracketHolder {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) (r : ℝ) (i : Fin d) :
    HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ :=
  r • coordInvOneAddSqHolder hα i

/-- Second partial derivative `∂_i ∂_j ℓ_r` as a `HolderSpace α` element for any `α ≤ 1`. -/
public def d2LogJapaneseBracketHolder {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) (r : ℝ) (i j : Fin d) :
    HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ :=
  r • ((if i = j then invOneAddSqHolder hα else 0) -
    (2 : ℝ) • (coordInvOneAddSqHolder hα i * coordInvOneAddSqHolder hα j))

/-- Third partial derivative `∂_k ∂_i ∂_j ℓ_r` as a `HolderSpace α` element for any `α ≤ 1`. -/
public def d3LogJapaneseBracketHolder {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) (r : ℝ) (k i j : Fin d) :
    HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ :=
  let q := invOneAddSqHolder (d := d) hα
  let p := coordInvOneAddSqHolder (d := d) hα
  let dp : Fin d → Fin d → HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ :=
    fun a b ↦ (if a = b then q else 0) - (2 : ℝ) • (p a * p b)
  r • ((if i = j then (-2 : ℝ) • (p k * q) else 0) -
    (2 : ℝ) • (dp i k * p j + p i * dp j k))

/-- Pointwise evaluation of `dLogJapaneseBracketHolder` agrees with `dLogJapaneseBracket`. -/
@[simp]
public theorem dLogJapaneseBracketHolder_apply {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) (r : ℝ) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    dLogJapaneseBracketHolder hα r i v = dLogJapaneseBracket r i v := by
  simp [dLogJapaneseBracketHolder, dLogJapaneseBracket, coordInvOneAddSq, invOneAddSq]

/-- Pointwise evaluation of `d2LogJapaneseBracketHolder` agrees with `d2LogJapaneseBracket`. -/
@[simp]
public theorem d2LogJapaneseBracketHolder_apply {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) (r : ℝ)
    (i j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    d2LogJapaneseBracketHolder hα r i j v = d2LogJapaneseBracket r i j v := by
  simp only [d2LogJapaneseBracketHolder, d2LogJapaneseBracket, HolderSpace.smul_apply,
    HolderSpace.sub_apply, HolderSpace.mul_apply, coordInvOneAddSqHolder_apply,
    coordInvOneAddSq, smul_eq_mul]
  split_ifs <;> simp [invOneAddSq]

/-- Pointwise evaluation of `d3LogJapaneseBracketHolder` agrees with `d3LogJapaneseBracket`. -/
@[simp]
public theorem d3LogJapaneseBracketHolder_apply {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) (r : ℝ)
    (k i j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    d3LogJapaneseBracketHolder hα r k i j v = d3LogJapaneseBracket r k i j v := by
  simp only [d3LogJapaneseBracketHolder, d3LogJapaneseBracket, HolderSpace.smul_apply,
    HolderSpace.sub_apply, HolderSpace.add_apply, HolderSpace.mul_apply, smul_eq_mul]
  congr 1
  split_ifs <;> simp [coordInvOneAddSq, invOneAddSq]

/-- `√(1 + ‖v‖²)^{-r}` is integrable on `ℝ^d` whenever `r > d`. -/
public theorem integrable_japaneseBracket_rpow_neg {d : ℕ} {r : ℝ} (hr : (d : ℝ) < r) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (1 + ‖v‖ ^ 2) ^ (-r)) volume := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < r := by
    simpa [finrank_euclideanSpace_fin] using hr
  refine (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin d))
    (μ := volume) hfin).congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1; ring

end HolderAndIntegrability

end PaperLib.Analysis.SpecialFunctions
