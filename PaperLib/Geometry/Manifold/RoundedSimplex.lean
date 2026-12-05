module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# A'Campo Smoothing Functions, Rounded Simplices, and Hybrid Coordinates

This module develops the analytic and geometric primitives underlying A'Campo spaces: the
corner-rounding bijection `η`, its flat inverse `η⁻¹` and derivative `ζ`, the rounded simplex `Δ`
and its open stratification, the hybrid coordinate `v̌_t(s)`, and the algebraic and differential
comparison identities under coordinate rescaling.

## Main definitions

* `PaperLib.ACampoSpace.acampoEta`: `η(s) = (1 - log s)⁻¹` for `s > 0`, `0` for `s ≤ 0`.
* `PaperLib.ACampoSpace.acampoEtaInv`: `η⁻¹(u) = exp (1 - u⁻¹)` for `u > 0`, `0` for `u ≤ 0`.
* `PaperLib.ACampoSpace.acampoZeta`: `ζ(u) = u⁻² * exp (1 - u⁻¹)` for `u > 0`, `0` for `u ≤ 0`.
* `PaperLib.ACampoSpace.acampoIteratedPoly`: recursive polynomial family expressing the higher
  derivatives of `acampoEtaInv` on `(0, ∞)`.
* `PaperLib.ACampoSpace.roundedSimplex`, `PaperLib.ACampoSpace.roundedSimplexFace`,
  `PaperLib.ACampoSpace.roundedSimplexOpen`: the rounded simplex `Δ_ι`, its closed faces, and
  its open stratification by support.
* `PaperLib.ACampoSpace.roundedSimplexEquivStdSimplex` and
  `PaperLib.ACampoSpace.roundedSimplexHomeomorphStdSimplex`: explicit bijection and homeomorphism
  with Mathlib's canonical `Convexity.StdSimplex ℝ ι`.
* `PaperLib.ACampoSpace.hybridCoord`: `v̌_t(s) = s - η(t * s⁻¹)`.
* `PaperLib.ACampoSpace.acampoRho` and `PaperLib.ACampoSpace.acampoSigma`: Jacobian and
  discrepancy weights `ρ(t, u) = (t + u²)⁻¹` and `σ(t, u) = t² + t * u²`.

## Main results

* Analytic properties and flatness of `η`, `η⁻¹`, and `ζ`:
  * `PaperLib.ACampoSpace.hasDerivAt_acampoEta`, `PaperLib.ACampoSpace.hasDerivAt_acampoEtaInv`,
    `PaperLib.ACampoSpace.hasDerivAt_acampoEtaInv_zero`,
    `PaperLib.ACampoSpace.contDiff_acampoEtaInv`, `PaperLib.ACampoSpace.contDiff_acampoZeta`,
    `PaperLib.ACampoSpace.iteratedDeriv_acampoEtaInv`,
    `PaperLib.ACampoSpace.tendsto_inv_pow_mul_acampoEtaInv`,
    `PaperLib.ACampoSpace.tendsto_inv_pow_mul_acampoZeta`.
* Stratification and topology of `roundedSimplex`:
  * `PaperLib.ACampoSpace.isCompact_roundedSimplex`,
    `PaperLib.ACampoSpace.existsUnique_mem_roundedSimplexOpen`,
    `PaperLib.ACampoSpace.iUnion_roundedSimplexOpen_eq`.
* Hybrid coordinate monotonicity, Fréchet derivatives, inversion, and rescaling estimates:
  * `PaperLib.ACampoSpace.hasDerivAt_hybridCoord`,
    `PaperLib.ACampoSpace.strictMonoOn_hybridCoord`, `PaperLib.ACampoSpace.image_hybridCoord_Ici`.
  * `PaperLib.ACampoSpace.acampoEta_div_eq`, `PaperLib.ACampoSpace.acampoRho_acampoEta_div_eq`,
    `PaperLib.ACampoSpace.acampoEtaDeriv_mul_acampoZeta_eq`,
    `PaperLib.ACampoSpace.acampoEtaDeriv_mul_acampoZeta_le`.
  * `PaperLib.ACampoSpace.hasFDerivAt_acampoRadial`,
    `PaperLib.ACampoSpace.hasFDerivAt_acampoRatio`,
    `PaperLib.ACampoSpace.hasFDerivAt_acampoEtaRatio`,
    `PaperLib.ACampoSpace.hasFDerivAt_hybridCoord_comp`,
    `PaperLib.ACampoSpace.smul_eq_acampoRho_of_hybrid_diff`,
    `PaperLib.ACampoSpace.diff_ratio_eq_neg_acampoRho`,
    `PaperLib.ACampoSpace.diff_etaRatio_eq_neg_acampoRho`.
  * `PaperLib.ACampoSpace.abs_weighted_add_div_le_max`,
    `PaperLib.ACampoSpace.abs_weighted_add_div_le`,
    `PaperLib.ACampoSpace.radialLogCoord_rescaled_eq`,
    `PaperLib.ACampoSpace.acampoEta_rescaled_sub`,
    `PaperLib.ACampoSpace.hybridCoord_rescaled_sub`,
    `PaperLib.ACampoSpace.abs_hybridCoord_rescaled_sub_div_acampoSigma_le`,
    `PaperLib.ACampoSpace.hasFDerivAt_rescaled_t_sub`,
    `PaperLib.ACampoSpace.hasFDerivAt_rescaled_u_sub`.
* Low-dimensional examples of the rounded simplex on `Fin 1` and `Fin 2`.

## References

* N. A'Campo, *La fonction zêta d'une monodromie*, Comment. Math. Helv. **50** (1975), 233–248,
  doi:10.1007/BF02565748.
* K. Kato and C. Nakayama, *Log Betti cohomology, log étale cohomology, and log de Rham cohomology
  of log schemes over C*, Kodai Math. J. **22** (1999), 161–186, doi:10.2996/kmj/1138044041.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics **218**,
  Springer, 2012, doi:10.1007/978-1-4419-9982-5.
-/

public section

open Filter Polynomial Real Set Topology

namespace PaperLib.ACampoSpace

/-! ### 1. A'Campo smoothing functions -/

/-- The A'Campo smoothing function `η(s) = (1 - log s)⁻¹` for `s > 0` and `η(s) = 0` for
`s ≤ 0`. On `[0, exp 1)`, it is strictly increasing onto `[0, ∞)` and restricts to a continuous
bijection `[0, 1] → [0, 1]`. -/
@[expose] noncomputable def acampoEta (s : ℝ) : ℝ :=
  if 0 < s then (1 - Real.log s)⁻¹ else 0

/-- The inverse of the A'Campo smoothing function: `η⁻¹(u) = exp (1 - u⁻¹)` for `u > 0` and
`η⁻¹(u) = 0` for `u ≤ 0`. On `ℝ` it is smooth (`C^∞`) and flat to all orders at `0`, equaling
`exp 1 * expNegInvGlue u`. -/
@[expose] noncomputable def acampoEtaInv (u : ℝ) : ℝ :=
  if 0 < u then Real.exp (1 - u⁻¹) else 0

/-- The derivative of `acampoEtaInv`: `ζ(u) = u⁻² * exp (1 - u⁻¹)` for `u > 0` and `ζ(u) = 0`
for `u ≤ 0`. On `ℝ` it is smooth (`C^∞`) and flat to all orders at `0`. -/
@[expose] noncomputable def acampoZeta (u : ℝ) : ℝ :=
  if 0 < u then u⁻¹ ^ 2 * Real.exp (1 - u⁻¹) else 0

lemma acampoEta_def (s : ℝ) : acampoEta s = if 0 < s then (1 - Real.log s)⁻¹ else 0 := rfl

lemma acampoEtaInv_def (u : ℝ) : acampoEtaInv u = if 0 < u then Real.exp (1 - u⁻¹) else 0 := rfl

lemma acampoZeta_def (u : ℝ) :
    acampoZeta u = if 0 < u then u⁻¹ ^ 2 * Real.exp (1 - u⁻¹) else 0 := rfl

lemma acampoEta_of_nonpos {s : ℝ} (hs : s ≤ 0) : acampoEta s = 0 := by
  simp [acampoEta, not_lt.mpr hs]

lemma acampoEta_of_pos {s : ℝ} (hs : 0 < s) : acampoEta s = (1 - Real.log s)⁻¹ := by
  simp [acampoEta, hs]

@[simp] lemma acampoEta_zero : acampoEta 0 = 0 := acampoEta_of_nonpos le_rfl

@[simp] lemma acampoEta_one : acampoEta 1 = 1 := by simp [acampoEta]

lemma acampoEtaInv_of_nonpos {u : ℝ} (hu : u ≤ 0) : acampoEtaInv u = 0 := by
  simp [acampoEtaInv, not_lt.mpr hu]

lemma acampoEtaInv_of_pos {u : ℝ} (hu : 0 < u) : acampoEtaInv u = Real.exp (1 - u⁻¹) := by
  simp [acampoEtaInv, hu]

@[simp] lemma acampoEtaInv_zero : acampoEtaInv 0 = 0 := acampoEtaInv_of_nonpos le_rfl

@[simp] lemma acampoEtaInv_one : acampoEtaInv 1 = 1 := by simp [acampoEtaInv]

lemma acampoZeta_of_nonpos {u : ℝ} (hu : u ≤ 0) : acampoZeta u = 0 := by
  simp [acampoZeta, not_lt.mpr hu]

lemma acampoZeta_of_pos {u : ℝ} (hu : 0 < u) :
    acampoZeta u = u⁻¹ ^ 2 * Real.exp (1 - u⁻¹) := by
  simp [acampoZeta, hu]

@[simp] lemma acampoZeta_zero : acampoZeta 0 = 0 := acampoZeta_of_nonpos le_rfl

@[simp] lemma acampoZeta_one : acampoZeta 1 = 1 := by simp [acampoZeta]

/-- Global identification of `acampoEtaInv` as a constant multiple of Mathlib's `expNegInvGlue`. -/
theorem acampoEtaInv_eq_exp_mul_expNegInvGlue (u : ℝ) :
    acampoEtaInv u = Real.exp 1 * expNegInvGlue u := by
  by_cases hu : 0 < u
  · rw [acampoEtaInv_of_pos hu, expNegInvGlue,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu),
      ← Real.exp_add, sub_eq_add_neg]
  · rw [acampoEtaInv_of_nonpos (not_lt.mp hu), expNegInvGlue.zero_of_nonpos (not_lt.mp hu),
      mul_zero]

/-- On all of `ℝ`, `acampoZeta u = u⁻² * acampoEtaInv u`. -/
theorem acampoZeta_eq_inv_sq_mul_acampoEtaInv (u : ℝ) :
    acampoZeta u = u⁻¹ ^ 2 * acampoEtaInv u := by
  by_cases hu : 0 < u
  · rw [acampoZeta_of_pos hu, acampoEtaInv_of_pos hu]
  · rw [acampoZeta_of_nonpos (not_lt.mp hu), acampoEtaInv_of_nonpos (not_lt.mp hu), mul_zero]

/-- Positivity of `1 - log s` on `(0, exp 1)`. -/
lemma one_sub_log_pos {s : ℝ} (hs0 : 0 < s) (hse : s < Real.exp 1) : 0 < 1 - Real.log s := by
  have hlog : Real.log s < 1 := by rw [← Real.log_exp 1]; exact Real.log_lt_log hs0 hse
  linarith

/-- Nonvanishing of `1 - log s` for `s > 0` with `s ≠ exp 1`. -/
lemma one_sub_log_ne_zero {s : ℝ} (hs0 : 0 < s) (hse : s ≠ Real.exp 1) : 1 - Real.log s ≠ 0 := by
  intro h; have hlog : Real.log s = 1 := by linarith
  exact hse (by rw [← Real.exp_log hs0, hlog])

/-- Positivity of `acampoEta` on `(0, exp 1)`. -/
theorem acampoEta_pos {s : ℝ} (hs0 : 0 < s) (hse : s < Real.exp 1) : 0 < acampoEta s := by
  rw [acampoEta_of_pos hs0]; exact inv_pos.mpr (one_sub_log_pos hs0 hse)

/-- Nonnegativity of `acampoEta` on `(-∞, exp 1)`. -/
theorem acampoEta_nonneg {s : ℝ} (hse : s < Real.exp 1) : 0 ≤ acampoEta s := by
  by_cases hs0 : 0 < s
  · exact (acampoEta_pos hs0 hse).le
  · rw [acampoEta_of_nonpos (not_lt.mp hs0)]

/-- Upper bound `acampoEta s ≤ 1` for all `s ≤ 1`. -/
theorem acampoEta_le_one {s : ℝ} (hs : s ≤ 1) : acampoEta s ≤ 1 := by
  by_cases hs0 : 0 < s
  · rw [acampoEta_of_pos hs0]
    exact inv_le_one_of_one_le₀ (by linarith [Real.log_nonpos hs0.le hs])
  · rw [acampoEta_of_nonpos (not_lt.mp hs0)]; exact zero_le_one

/-- `acampoEta` maps `[0, 1]` into `[0, 1]`. -/
theorem acampoEta_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    acampoEta s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨acampoEta_nonneg (lt_of_le_of_lt hs.2 (Real.one_lt_exp_iff.mpr zero_lt_one)),
    acampoEta_le_one hs.2⟩

/-- For `s < exp 1`, `acampoEta s = 0` iff `s ≤ 0`. -/
theorem acampoEta_eq_zero_iff {s : ℝ} (hse : s < Real.exp 1) : acampoEta s = 0 ↔ s ≤ 0 :=
  ⟨fun h ↦ by by_contra hs; exact (acampoEta_pos (not_le.mp hs) hse).ne' h, acampoEta_of_nonpos⟩

/-- For `s < exp 1`, `0 < acampoEta s` iff `0 < s`. -/
theorem acampoEta_pos_iff {s : ℝ} (hse : s < Real.exp 1) : 0 < acampoEta s ↔ 0 < s :=
  ⟨fun h ↦ by by_contra hs; rw [acampoEta_of_nonpos (not_lt.mp hs)] at h; exact lt_irrefl 0 h,
    fun hs ↦ acampoEta_pos hs hse⟩

/-- Positivity of `acampoEtaInv` on `(0, ∞)`. -/
theorem acampoEtaInv_pos {u : ℝ} (hu : 0 < u) : 0 < acampoEtaInv u := by
  rw [acampoEtaInv_of_pos hu]; exact Real.exp_pos _

/-- Nonnegativity of `acampoEtaInv` on `ℝ`. -/
theorem acampoEtaInv_nonneg (u : ℝ) : 0 ≤ acampoEtaInv u := by
  by_cases hu : 0 < u
  · exact (acampoEtaInv_pos hu).le
  · rw [acampoEtaInv_of_nonpos (not_lt.mp hu)]

/-- Strict upper bound `acampoEtaInv u < exp 1` on `ℝ`. -/
theorem acampoEtaInv_lt_exp_one (u : ℝ) : acampoEtaInv u < Real.exp 1 := by
  by_cases hu : 0 < u
  · rw [acampoEtaInv_of_pos hu]; exact Real.exp_lt_exp.mpr (by linarith [inv_pos.mpr hu])
  · rw [acampoEtaInv_of_nonpos (not_lt.mp hu)]; exact Real.exp_pos 1

/-- Upper bound `acampoEtaInv u ≤ 1` iff `u ≤ 1`. -/
theorem acampoEtaInv_le_one_iff {u : ℝ} : acampoEtaInv u ≤ 1 ↔ u ≤ 1 := by
  constructor
  · intro h; by_contra hu; push Not at hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    rw [acampoEtaInv_of_pos hu0] at h
    have hexp : 1 < Real.exp (1 - u⁻¹) :=
      Real.one_lt_exp_iff.mpr (by linarith [inv_lt_one_of_one_lt₀ hu])
    linarith
  · intro hu; by_cases hu0 : 0 < u
    · rw [acampoEtaInv_of_pos hu0]
      exact Real.exp_le_one_iff.mpr (by linarith [(one_le_inv₀ hu0).mpr hu])
    · rw [acampoEtaInv_of_nonpos (not_lt.mp hu0)]; exact zero_le_one

/-- `acampoEtaInv` maps `[0, 1]` into `[0, 1]`. -/
theorem acampoEtaInv_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    acampoEtaInv u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨acampoEtaInv_nonneg u, acampoEtaInv_le_one_iff.mpr hu.2⟩

@[simp]
lemma acampoEtaInv_eq_zero_iff {u : ℝ} : acampoEtaInv u = 0 ↔ u ≤ 0 := by
  rw [acampoEtaInv_eq_exp_mul_expNegInvGlue, mul_eq_zero, or_iff_right (Real.exp_pos 1).ne',
    expNegInvGlue.zero_iff_nonpos]

lemma acampoEtaInv_pos_iff {u : ℝ} : 0 < acampoEtaInv u ↔ 0 < u :=
  ⟨fun h ↦ by by_contra hu; rw [acampoEtaInv_of_nonpos (not_lt.mp hu)] at h; exact lt_irrefl 0 h,
    acampoEtaInv_pos⟩

/-- Positivity of `acampoZeta` on `(0, ∞)`. -/
theorem acampoZeta_pos {u : ℝ} (hu : 0 < u) : 0 < acampoZeta u := by
  rw [acampoZeta_of_pos hu]; positivity

/-- Nonnegativity of `acampoZeta` on `ℝ`. -/
theorem acampoZeta_nonneg (u : ℝ) : 0 ≤ acampoZeta u := by
  by_cases hu : 0 < u
  · exact (acampoZeta_pos hu).le
  · rw [acampoZeta_of_nonpos (not_lt.mp hu)]

@[simp]
lemma acampoZeta_eq_zero_iff {u : ℝ} : acampoZeta u = 0 ↔ u ≤ 0 :=
  ⟨fun h ↦ by by_contra hu; exact (acampoZeta_pos (not_le.mp hu)).ne' h, acampoZeta_of_nonpos⟩

/-- Right inverse identity `η(η⁻¹(u)) = u` for all `u ≥ 0`. -/
theorem acampoEta_acampoEtaInv {u : ℝ} (hu : 0 ≤ u) : acampoEta (acampoEtaInv u) = u := by
  rcases eq_or_lt_of_le hu with rfl | hu0
  · simp
  · rw [acampoEtaInv_of_pos hu0, acampoEta_of_pos (Real.exp_pos _), Real.log_exp]; simp

/-- Left inverse identity `η⁻¹(η(s)) = s` for all `s ∈ [0, exp 1)`. -/
theorem acampoEtaInv_acampoEta {s : ℝ} (hs0 : 0 ≤ s) (hse : s < Real.exp 1) :
    acampoEtaInv (acampoEta s) = s := by
  rcases eq_or_lt_of_le hs0 with rfl | hsp
  · simp
  · rw [acampoEtaInv_of_pos (acampoEta_pos hsp hse), acampoEta_of_pos hsp, inv_inv]
    have hsub : 1 - (1 - Real.log s) = Real.log s := by ring
    rw [hsub, Real.exp_log hsp]

/-- Evaluation of `acampoZeta` at `acampoEta s`: `ζ(η(s)) = s * (1 - log s)²` for
`s ∈ (0, exp 1)`. -/
theorem acampoZeta_acampoEta {s : ℝ} (hs0 : 0 < s) (hse : s < Real.exp 1) :
    acampoZeta (acampoEta s) = s * (1 - Real.log s) ^ 2 := by
  rw [acampoZeta_eq_inv_sq_mul_acampoEtaInv, acampoEtaInv_acampoEta hs0.le hse,
    acampoEta_of_pos hs0, inv_inv, mul_comm]

/-- `acampoEta` is strictly increasing on `[0, exp 1)`. -/
theorem strictMonoOn_acampoEta : StrictMonoOn acampoEta (Set.Ico 0 (Real.exp 1)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁p
  · rw [acampoEta_zero]; exact acampoEta_pos hlt hs₂.2
  · have hs₂p : 0 < s₂ := lt_trans hs₁p hlt
    rw [acampoEta_of_pos hs₁p, acampoEta_of_pos hs₂p]
    exact inv_strictAnti₀ (one_sub_log_pos hs₂p hs₂.2)
      (by linarith [Real.log_lt_log hs₁p hlt])

/-- `acampoEta` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_acampoEta_Icc : StrictMonoOn acampoEta (Set.Icc (0 : ℝ) 1) :=
  strictMonoOn_acampoEta.mono (fun _ hx ↦
    ⟨hx.1, lt_of_le_of_lt hx.2 (Real.one_lt_exp_iff.mpr zero_lt_one)⟩)

/-- `acampoEtaInv` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_acampoEtaInv : StrictMonoOn acampoEtaInv (Set.Ici (0 : ℝ)) := by
  intro u₁ hu₁ u₂ _hu₂ hlt
  rcases eq_or_lt_of_le hu₁ with rfl | hu₁p
  · rw [acampoEtaInv_zero]; exact acampoEtaInv_pos hlt
  · have hu₂p : 0 < u₂ := lt_trans hu₁p hlt
    rw [acampoEtaInv_of_pos hu₁p, acampoEtaInv_of_pos hu₂p]
    exact Real.exp_lt_exp.mpr (by linarith [inv_strictAnti₀ hu₁p hlt])

/-- `acampoEtaInv` is monotone on `ℝ`. -/
theorem monotone_acampoEtaInv : Monotone acampoEtaInv := by
  intro u₁ u₂ hle
  rw [acampoEtaInv_eq_exp_mul_expNegInvGlue, acampoEtaInv_eq_exp_mul_expNegInvGlue]
  exact mul_le_mul_of_nonneg_left (expNegInvGlue.monotone hle) (Real.exp_pos 1).le

/-- Exact derivative of `acampoEta`: `η'(s) = η(s)² * s⁻¹` for every `s > 0` with `s ≠ exp 1`. -/
theorem hasDerivAt_acampoEta {s : ℝ} (hs0 : 0 < s) (hse : s ≠ Real.exp 1) :
    HasDerivAt acampoEta (acampoEta s ^ 2 * s⁻¹) s := by
  have hne : 1 - Real.log s ≠ 0 := one_sub_log_ne_zero hs0 hse
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.log x) (-s⁻¹) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_log hs0.ne')).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ (1 - Real.log x)⁻¹) (-(-s⁻¹) / (1 - Real.log s) ^ 2) s :=
    h1.inv hne
  have heq : (fun x ↦ (1 - Real.log x)⁻¹) =ᶠ[𝓝 s] acampoEta := by
    filter_upwards [lt_mem_nhds hs0] with x hx; exact (acampoEta_of_pos hx).symm
  convert h2.congr_of_eventuallyEq heq.symm using 1
  rw [acampoEta_of_pos hs0]; field_simp

/-- Right-hand limit `η(s) → 0` as `s → 0⁺`. -/
theorem tendsto_acampoEta_nhdsGT_zero : Tendsto acampoEta (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun s ↦ 1 - Real.log s) (𝓝[>] 0) atTop := by
    have hneg : Tendsto (fun s ↦ -Real.log s) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop hneg).congr fun s ↦ by ring
  refine (tendsto_inv_atTop_zero.comp hlog).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs; exact (acampoEta_of_pos hs).symm

/-- `acampoEta` is continuous on `(-∞, exp 1)`. -/
theorem continuousOn_acampoEta : ContinuousOn acampoEta (Set.Iio (Real.exp 1)) := by
  intro s hs
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
    filter_upwards [gt_mem_nhds hneg] with x hx; exact (acampoEta_of_nonpos hx.le).symm
  · rw [ContinuousWithinAt, acampoEta_zero]
    have hle : Tendsto acampoEta (𝓝[≤] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx; exact (acampoEta_of_nonpos hx).symm
    have hboth : Tendsto acampoEta (𝓝 0) (𝓝 0) := by
      have hunion : (𝓝[≤] (0 : ℝ)) ⊔ (𝓝[>] (0 : ℝ)) = 𝓝 0 := by
        rw [← nhdsWithin_union, Set.Iic_union_Ioi, nhdsWithin_univ]
      have hsup : Tendsto acampoEta ((𝓝[≤] (0 : ℝ)) ⊔ (𝓝[>] (0 : ℝ))) (𝓝 0) :=
        hle.sup tendsto_acampoEta_nhdsGT_zero
      rwa [hunion] at hsup
    exact hboth.mono_left nhdsWithin_le_nhds
  · exact (hasDerivAt_acampoEta hpos (ne_of_lt hs)).continuousAt.continuousWithinAt

/-- `acampoEta` is continuous at `0`. -/
theorem continuousAt_acampoEta_zero : ContinuousAt acampoEta 0 :=
  continuousOn_acampoEta.continuousAt (Iio_mem_nhds (Real.exp_pos 1))

/-- `acampoEta` is continuous on `[0, 1]`. -/
theorem continuousOn_acampoEta_Icc : ContinuousOn acampoEta (Set.Icc (0 : ℝ) 1) :=
  continuousOn_acampoEta.mono (fun _ hx ↦
    lt_of_le_of_lt hx.2 (Real.one_lt_exp_iff.mpr zero_lt_one))

/-- Exact derivative of `acampoEtaInv` at every point `u : ℝ`: `(η⁻¹)'(u) = ζ(u)`. -/
theorem hasDerivAt_acampoEtaInv (u : ℝ) : HasDerivAt acampoEtaInv (acampoZeta u) u := by
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u).const_mul (Real.exp 1)
  have hfun : (fun x ↦ Real.exp 1 * ((1 : ℝ[X]).eval x⁻¹ * expNegInvGlue x)) = acampoEtaInv := by
    ext x; simp [acampoEtaInv_eq_exp_mul_expNegInvGlue]
  rw [hfun] at h
  convert h using 1
  rw [acampoZeta_eq_inv_sq_mul_acampoEtaInv, acampoEtaInv_eq_exp_mul_expNegInvGlue]
  simp only [Polynomial.derivative_one, sub_zero, mul_one, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- Flatness of `acampoEtaInv` at `0`: `(η⁻¹)'(0) = 0`. -/
theorem hasDerivAt_acampoEtaInv_zero : HasDerivAt acampoEtaInv 0 0 := by
  simpa using hasDerivAt_acampoEtaInv 0

/-- `acampoEtaInv` is infinitely smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_acampoEtaInv : ContDiff ℝ (⊤ : ℕ∞) acampoEtaInv := by
  have hfun : acampoEtaInv = fun u ↦ Real.exp 1 * expNegInvGlue u :=
    funext acampoEtaInv_eq_exp_mul_expNegInvGlue
  rw [hfun]
  exact contDiff_const.mul expNegInvGlue.contDiff

/-- `acampoEtaInv` is continuous on `ℝ`. -/
theorem continuous_acampoEtaInv : Continuous acampoEtaInv := contDiff_acampoEtaInv.continuous

/-- `acampoZeta` is infinitely smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_acampoZeta : ContDiff ℝ (⊤ : ℕ∞) acampoZeta := by
  have hfun : acampoZeta = deriv acampoEtaInv := by
    ext u; exact (hasDerivAt_acampoEtaInv u).deriv.symm
  rw [hfun]
  exact (contDiff_infty_iff_deriv.mp contDiff_acampoEtaInv).2

/-- `acampoZeta` is continuous on `ℝ`. -/
theorem continuous_acampoZeta : Continuous acampoZeta := contDiff_acampoZeta.continuous

/-- Rapid decay of `acampoEtaInv` at `0⁺`: `u⁻ᵏ * η⁻¹(u) → 0` for every `k : ℕ`. -/
theorem tendsto_inv_pow_mul_acampoEtaInv (k : ℕ) :
    Tendsto (fun u ↦ u⁻¹ ^ k * acampoEtaInv u) (𝓝[>] 0) (𝓝 0) := by
  have h := (expNegInvGlue.tendsto_polynomial_inv_mul_zero (X ^ k)).const_mul (Real.exp 1)
  rw [mul_zero] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr fun u ↦ ?_
  rw [acampoEtaInv_eq_exp_mul_expNegInvGlue]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]; ring

/-- Rapid decay of `acampoZeta` at `0⁺`: `u⁻ᵏ * ζ(u) → 0` for every `k : ℕ`. -/
theorem tendsto_inv_pow_mul_acampoZeta (k : ℕ) :
    Tendsto (fun u ↦ u⁻¹ ^ k * acampoZeta u) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_inv_pow_mul_acampoEtaInv (k + 2)).congr fun u ↦ ?_
  rw [acampoZeta_eq_inv_sq_mul_acampoEtaInv, pow_add]; ring

/-- Polynomials `p_l ∈ ℝ[X]` recursively defined by `p_0 = 1` and
`p_{l+1}(X) = (p_l(X) + p_l'(X)) * (1 - X)²`, expressing the `l`-th derivative of `acampoEtaInv`
on `(0, ∞)` as `(η⁻¹)^{(l)}(u) = η⁻¹(u) * p_l(log (η⁻¹(u)))` (equivalently, setting
`P_l(Y) = p_l(1 - Y)` gives `P_{l+1}(Y) = Y² * (P_l(Y) - P_l'(Y))` evaluated at `u⁻¹`). -/
@[expose] noncomputable def acampoIteratedPoly : ℕ → ℝ[X]
  | 0 => 1
  | l + 1 => (acampoIteratedPoly l + Polynomial.derivative (acampoIteratedPoly l)) * (1 - X) ^ 2

@[simp] lemma acampoIteratedPoly_zero : acampoIteratedPoly 0 = 1 := rfl

lemma acampoIteratedPoly_succ (l : ℕ) :
    acampoIteratedPoly (l + 1) =
      (acampoIteratedPoly l + Polynomial.derivative (acampoIteratedPoly l)) * (1 - X) ^ 2 := rfl

/-- On `(0, ∞)`, the `l`-th derivative of `acampoEtaInv` equals
`acampoEtaInv u * (acampoIteratedPoly l).eval (log (acampoEtaInv u))`. -/
theorem iteratedDeriv_acampoEtaInv (l : ℕ) {u : ℝ} (hu : 0 < u) :
    iteratedDeriv l acampoEtaInv u =
      acampoEtaInv u * (acampoIteratedPoly l).eval (Real.log (acampoEtaInv u)) := by
  induction l generalizing u with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv l acampoEtaInv =ᶠ[𝓝 u]
        fun x ↦ Real.exp (1 - x⁻¹) * (acampoIteratedPoly l).eval (1 - x⁻¹) := by
      filter_upwards [lt_mem_nhds hu] with x hx
      rw [ih hx, acampoEtaInv_of_pos hx, Real.log_exp]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x⁻¹) (u⁻¹ ^ 2) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_inv hu.ne')).congr_deriv (by ring)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (1 - x⁻¹))
        (Real.exp (1 - u⁻¹) * u⁻¹ ^ 2) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (1 - u⁻¹)).comp u hsub
    have hpoly : HasDerivAt (fun x : ℝ ↦ (acampoIteratedPoly l).eval (1 - x⁻¹))
        ((Polynomial.derivative (acampoIteratedPoly l)).eval (1 - u⁻¹) * u⁻¹ ^ 2) u := by
      simpa [Function.comp_def] using ((acampoIteratedPoly l).hasDerivAt (1 - u⁻¹)).comp u hsub
    have hmul := (hexp.mul hpoly).congr_deriv rfl
    have heq_mul : ((fun x : ℝ ↦ Real.exp (1 - x⁻¹)) *
        fun x : ℝ ↦ (acampoIteratedPoly l).eval (1 - x⁻¹)) =
        fun x : ℝ ↦ Real.exp (1 - x⁻¹) * (acampoIteratedPoly l).eval (1 - x⁻¹) := rfl
    rw [heq_mul] at hmul
    rw [heq.deriv_eq, hmul.deriv, acampoEtaInv_of_pos hu, Real.log_exp, acampoIteratedPoly_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    ring

/-- All derivatives of `acampoEtaInv` vanish at `0`. -/
theorem iteratedDeriv_acampoEtaInv_zero (l : ℕ) : iteratedDeriv l acampoEtaInv 0 = 0 := by
  have hfun : acampoEtaInv = fun u ↦ Real.exp 1 * expNegInvGlue u :=
    funext acampoEtaInv_eq_exp_mul_expNegInvGlue
  rw [hfun]
  have hzero : iteratedDeriv l (fun u ↦ Real.exp 1 * expNegInvGlue u) =ᶠ[𝓝[<] 0] 0 := by
    have hopen : ∀ x < (0 : ℝ),
        iteratedDeriv l (fun u ↦ Real.exp 1 * expNegInvGlue u) x = 0 := by
      intro x hx
      have hev : (fun u ↦ Real.exp 1 * expNegInvGlue u) =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
        filter_upwards [gt_mem_nhds hx] with y hy
        simp [expNegInvGlue.zero_of_nonpos hy.le]
      rw [hev.iteratedDeriv_eq l]; simp [iteratedDeriv_const_zero]
    filter_upwards [self_mem_nhdsWithin] with x hx; exact hopen x hx
  have hcont : Continuous (iteratedDeriv l (fun u ↦ Real.exp 1 * expNegInvGlue u)) :=
    (contDiff_const.mul (expNegInvGlue.contDiff (n := (⊤ : ℕ∞)))).continuous_iteratedDeriv l
      (by simp)
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hzero.symm)

/-! ### 2. The rounded simplex and its open stratification -/

/-- The rounded simplex `Δ_ι ⊆ ℝ^ι`, defined as the set of vectors with nonnegative coordinates
whose `acampoEtaInv`-images sum to `1`. -/
@[expose] def roundedSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, acampoEtaInv (u i) = 1}

/-- The closed face of `roundedSimplex ι` supported on `J ⊆ ι`. -/
@[expose] def roundedSimplexFace {ι : Type*} [Fintype ι] (J : Set ι) : Set (ι → ℝ) :=
  {u ∈ roundedSimplex ι | ∀ i, i ∉ J → u i = 0}

/-- The open stratum of `roundedSimplex ι` consisting of points whose strictly positive
coordinates are precisely `J`. -/
@[expose] def roundedSimplexOpen {ι : Type*} [Fintype ι] (J : Set ι) : Set (ι → ℝ) :=
  {u ∈ roundedSimplex ι | ∀ i, 0 < u i ↔ i ∈ J}

lemma mem_roundedSimplex_iff {ι : Type*} [Fintype ι] {u : ι → ℝ} :
    u ∈ roundedSimplex ι ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, acampoEtaInv (u i) = 1 := Iff.rfl

lemma mem_roundedSimplexFace_iff {ι : Type*} [Fintype ι] {J : Set ι} {u : ι → ℝ} :
    u ∈ roundedSimplexFace J ↔ u ∈ roundedSimplex ι ∧ ∀ i, i ∉ J → u i = 0 := Iff.rfl

lemma mem_roundedSimplexOpen_iff {ι : Type*} [Fintype ι] {J : Set ι} {u : ι → ℝ} :
    u ∈ roundedSimplexOpen J ↔ u ∈ roundedSimplex ι ∧ ∀ i, 0 < u i ↔ i ∈ J := Iff.rfl

/-- Every coordinate of a point in `roundedSimplex ι` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_roundedSimplex {ι : Type*} [Fintype ι]
    {u : ι → ℝ} (hu : u ∈ roundedSimplex ι) (i : ι) : u i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hu.1 i, acampoEtaInv_le_one_iff.mp ?_⟩
  rw [← hu.2]
  exact Finset.single_le_sum (fun j _ ↦ acampoEtaInv_nonneg (u j)) (Finset.mem_univ i)

/-- Explicit bijection between `roundedSimplex ι` and Mathlib's canonical standard simplex
`Convexity.StdSimplex ℝ ι`, applying `acampoEtaInv` coordinatewise with inverse applying
`acampoEta` coordinatewise. -/
@[expose] noncomputable def roundedSimplexEquivStdSimplex (ι : Type*) [Fintype ι] :
    roundedSimplex ι ≃ Convexity.StdSimplex ℝ ι where
  toFun u :=
    { weights := Finsupp.equivFunOnFinite.symm (fun i ↦ acampoEtaInv (u.1 i))
      nonneg := fun i ↦ by simpa using acampoEtaInv_nonneg (u.1 i)
      total := by simpa [Finsupp.sum_fintype] using u.2.2 }
  invFun w :=
    ⟨fun i ↦ acampoEta (w.weights i),
      fun i ↦ acampoEta_nonneg
        (lt_of_le_of_lt (w.weights_apply_le_one i) (Real.one_lt_exp_iff.mpr zero_lt_one)),
      by
        have hterm : ∀ i, acampoEtaInv (acampoEta (w.weights i)) = w.weights i := fun i ↦
          acampoEtaInv_acampoEta (w.weights_nonneg i)
            (lt_of_le_of_lt (w.weights_apply_le_one i) (Real.one_lt_exp_iff.mpr zero_lt_one))
        simp [hterm]⟩
  left_inv u := by ext i; exact acampoEta_acampoEtaInv (u.2.1 i)
  right_inv w := by
    ext i
    simp [acampoEtaInv_acampoEta (w.weights_nonneg i)
      (lt_of_le_of_lt (w.weights_apply_le_one i) (Real.one_lt_exp_iff.mpr zero_lt_one))]

@[simp] lemma roundedSimplexEquivStdSimplex_apply_weights {ι : Type*} [Fintype ι]
    (u : roundedSimplex ι) (i : ι) :
    (roundedSimplexEquivStdSimplex ι u).weights i = acampoEtaInv (u.1 i) := rfl

@[simp] lemma roundedSimplexEquivStdSimplex_symm_apply_coe {ι : Type*} [Fintype ι]
    (w : Convexity.StdSimplex ℝ ι) (i : ι) :
    ((roundedSimplexEquivStdSimplex ι).symm w).1 i = acampoEta (w.weights i) := rfl

/-- Explicit homeomorphism between `roundedSimplex ι` and `Convexity.StdSimplex ℝ ι`. -/
@[expose] noncomputable def roundedSimplexHomeomorphStdSimplex (ι : Type*) [Fintype ι] :
    roundedSimplex ι ≃ₜ Convexity.StdSimplex ℝ ι where
  toEquiv := roundedSimplexEquivStdSimplex ι
  continuous_toFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    exact continuous_acampoEtaInv.comp ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact continuousOn_acampoEta.comp_continuous
      (Convexity.StdSimplex.continuous_weights_apply ℝ i)
      (fun w ↦ lt_of_le_of_lt (w.weights_apply_le_one i)
        (Real.one_lt_exp_iff.mpr zero_lt_one))

@[simp] lemma roundedSimplexHomeomorphStdSimplex_toEquiv (ι : Type*) [Fintype ι] :
    (roundedSimplexHomeomorphStdSimplex ι).toEquiv = roundedSimplexEquivStdSimplex ι := rfl

/-- The rounded simplex `roundedSimplex ι` is compact. -/
theorem isCompact_roundedSimplex (ι : Type*) [Fintype ι] : IsCompact (roundedSimplex ι) := by
  have : CompactSpace (roundedSimplex ι) :=
    (roundedSimplexHomeomorphStdSimplex ι).symm.compactSpace
  exact isCompact_iff_compactSpace.mpr this

/-- The rounded simplex `roundedSimplex ι` is closed in `ι → ℝ`. -/
theorem isClosed_roundedSimplex (ι : Type*) [Fintype ι] : IsClosed (roundedSimplex ι) :=
  (isCompact_roundedSimplex ι).isClosed

/-- Characterization of `roundedSimplex ι` as the coordinatewise `acampoEta`-image of
`Convexity.StdSimplex ℝ ι`. -/
theorem roundedSimplex_eq_range_acampoEta (ι : Type*) [Fintype ι] :
    roundedSimplex ι = Set.range (fun w : Convexity.StdSimplex ℝ ι ↦
      fun i ↦ acampoEta (w.weights i)) := by
  ext u
  constructor
  · intro hu
    refine ⟨roundedSimplexEquivStdSimplex ι ⟨u, hu⟩, ?_⟩
    funext i; exact acampoEta_acampoEtaInv (hu.1 i)
  · rintro ⟨w, rfl⟩; exact ((roundedSimplexEquivStdSimplex ι).symm w).2

/-- The open stratum `roundedSimplexOpen J` is contained in `roundedSimplexFace J`. -/
theorem roundedSimplexOpen_subset_face {ι : Type*} [Fintype ι] (J : Set ι) :
    roundedSimplexOpen J ⊆ roundedSimplexFace J := by
  intro u hu
  refine ⟨hu.1, fun i hi ↦ ?_⟩
  exact le_antisymm (not_lt.mp fun hpos ↦ hi ((hu.2 i).mp hpos)) (hu.1.1 i)

/-- Every point of an open stratum `roundedSimplexOpen J` forces `J` to be nonempty. -/
theorem nonempty_of_mem_roundedSimplexOpen {ι : Type*} [Fintype ι] {J : Set ι} {u : ι → ℝ}
    (hu : u ∈ roundedSimplexOpen J) : J.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
  have hzero : ∀ i, u i = 0 := fun i ↦
    le_antisymm (not_lt.mp (by simpa using (hu.2 i).mp)) (hu.1.1 i)
  have hsum : ∑ i, acampoEtaInv (u i) = 0 := by simp [hzero]
  linarith [hu.1.2]

/-- Distinct open strata of `roundedSimplex ι` are disjoint. -/
theorem roundedSimplexOpen_pairwiseDisjoint (ι : Type*) [Fintype ι] :
    Set.PairwiseDisjoint (Set.univ : Set (Set ι)) (roundedSimplexOpen (ι := ι)) := by
  intro J₁ _ J₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro u hu₁ hu₂; apply hne; ext i; rw [← hu₁.2 i, hu₂.2 i]

/-- Every point of `roundedSimplex ι` belongs to a unique open stratum `roundedSimplexOpen J`,
and that support set `J` is nonempty. -/
theorem existsUnique_mem_roundedSimplexOpen {ι : Type*} [Fintype ι] {u : ι → ℝ}
    (hu : u ∈ roundedSimplex ι) : ∃! J : Set ι, J.Nonempty ∧ u ∈ roundedSimplexOpen J := by
  let J : Set ι := {i | 0 < u i}
  have huJ : u ∈ roundedSimplexOpen J := ⟨hu, fun _ ↦ Iff.rfl⟩
  refine ⟨J, ⟨nonempty_of_mem_roundedSimplexOpen huJ, huJ⟩, ?_⟩
  rintro K ⟨_, huK⟩; ext i; exact (huK.2 i).symm

/-- Disjoint union decomposition of `roundedSimplex ι` into its nonempty open strata. -/
theorem iUnion_roundedSimplexOpen_eq (ι : Type*) [Fintype ι] :
    (⋃ (J : Set ι) (_ : J.Nonempty), roundedSimplexOpen J) = roundedSimplex ι := by
  ext u; simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨J, _, hu⟩; exact hu.1
  · intro hu; obtain ⟨J, ⟨hJ, huJ⟩, _⟩ := existsUnique_mem_roundedSimplexOpen hu
    exact ⟨J, hJ, huJ⟩

/-- Every closed face `roundedSimplexFace J` is the union of the open strata indexed by
nonempty subsets of `J`. -/
theorem roundedSimplexFace_eq_iUnion_open {ι : Type*} [Fintype ι] (J : Set ι) :
    roundedSimplexFace J =
      ⋃ (K : Set ι) (_ : K.Nonempty) (_ : K ⊆ J), roundedSimplexOpen K := by
  ext u; simp only [Set.mem_iUnion]
  constructor
  · intro hu
    obtain ⟨K, ⟨hK, huK⟩, _⟩ := existsUnique_mem_roundedSimplexOpen hu.1
    refine ⟨K, hK, fun i hi ↦ ?_, huK⟩
    by_contra hiJ; linarith [(huK.2 i).mpr hi, hu.2 i hiJ]
  · rintro ⟨K, _, hKJ, huK⟩
    exact ⟨huK.1, fun i hiJ ↦ (roundedSimplexOpen_subset_face K huK).2 i (fun hiK ↦ hiJ (hKJ hiK))⟩

/-! ### 3. Hybrid coordinate and comparison identities -/

/-- The A'Campo hybrid coordinate function `v̌_t(s) = s - η(t * s⁻¹)`. For `t > 0`, on `[t, ∞)`
it is strictly increasing with derivative `1 + η(t * s⁻¹)² * s⁻¹ > 1` and image `[t - 1, ∞)`. -/
@[expose] noncomputable def hybridCoord (t s : ℝ) : ℝ := s - acampoEta (t * s⁻¹)

lemma hybridCoord_def (t s : ℝ) : hybridCoord t s = s - acampoEta (t * s⁻¹) := rfl

lemma hybridCoord_eq_sub_acampoEta_div (t s : ℝ) :
    hybridCoord t s = s - acampoEta (t / s) := by rw [hybridCoord, div_eq_mul_inv]

@[simp] lemma hybridCoord_self {t : ℝ} (ht : t ≠ 0) : hybridCoord t t = t - 1 := by
  simp [hybridCoord, mul_inv_cancel₀ ht]

/-- Exact derivative of `hybridCoord t` at `s ≥ t > 0`:
`(v̌_t)'(s) = 1 + η(t * s⁻¹)² * s⁻¹ = 1 + η'(t * s⁻¹) * t * s⁻²`. -/
theorem hasDerivAt_hybridCoord {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    HasDerivAt (hybridCoord t) (1 + acampoEta (t * s⁻¹) ^ 2 * s⁻¹) s := by
  have hs0 : 0 < s := lt_of_lt_of_le ht hs
  have hw0 : 0 < t * s⁻¹ := mul_pos ht (inv_pos.mpr hs0)
  have hw1 : t * s⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hs0, one_mul]; exact hs
  have hwe : t * s⁻¹ ≠ Real.exp 1 := (lt_of_le_of_lt hw1 (Real.one_lt_exp_iff.mpr zero_lt_one)).ne
  have hinner : HasDerivAt (fun x : ℝ ↦ t * x⁻¹) (-(t * (s ^ 2)⁻¹)) s := by
    simpa [mul_neg] using (hasDerivAt_inv hs0.ne').const_mul t
  have hcomp : HasDerivAt (fun x : ℝ ↦ acampoEta (t * x⁻¹))
      ((acampoEta (t * s⁻¹) ^ 2 * (t * s⁻¹)⁻¹) * (-(t * (s ^ 2)⁻¹))) s :=
    HasDerivAt.comp s (hasDerivAt_acampoEta hw0 hwe) hinner
  have hsub : HasDerivAt (fun x : ℝ ↦ x - acampoEta (t * x⁻¹))
      (1 - (acampoEta (t * s⁻¹) ^ 2 * (t * s⁻¹)⁻¹) * (-(t * (s ^ 2)⁻¹))) s :=
    ((hasDerivAt_id s).sub hcomp).congr_deriv (by ring)
  refine hsub.congr_deriv ?_
  field_simp [hw0.ne', hs0.ne']; ring

/-- The derivative of `hybridCoord t` at `s ≥ t > 0` is strictly greater than `1`. -/
theorem one_lt_hybridCoord_deriv {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    1 < 1 + acampoEta (t * s⁻¹) ^ 2 * s⁻¹ := by
  have hs0 : 0 < s := lt_of_lt_of_le ht hs
  have hw0 : 0 < t * s⁻¹ := mul_pos ht (inv_pos.mpr hs0)
  have hw1 : t * s⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hs0, one_mul]; exact hs
  have heta : 0 < acampoEta (t * s⁻¹) :=
    acampoEta_pos hw0 (lt_of_le_of_lt hw1 (Real.one_lt_exp_iff.mpr zero_lt_one))
  linarith [show 0 < acampoEta (t * s⁻¹) ^ 2 * s⁻¹ by positivity]

/-- For `t > 0`, `hybridCoord t` is strictly increasing on `[t, ∞)`. -/
theorem strictMonoOn_hybridCoord {t : ℝ} (ht : 0 < t) :
    StrictMonoOn (hybridCoord t) (Set.Ici t) := by
  intro s₁ hs₁ s₂ _hs₂ hlt
  have hs₁0 : 0 < s₁ := lt_of_lt_of_le ht hs₁
  have hs₂0 : 0 < s₂ := lt_trans hs₁0 hlt
  have hw₁ : t * s₁⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hs₁0, one_mul]; exact hs₁
  have hw₂0 : 0 < t * s₂⁻¹ := mul_pos ht (inv_pos.mpr hs₂0)
  have hwlt : t * s₂⁻¹ < t * s₁⁻¹ := mul_lt_mul_of_pos_left (inv_strictAnti₀ hs₁0 hlt) ht
  have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hetalt : acampoEta (t * s₂⁻¹) < acampoEta (t * s₁⁻¹) :=
    strictMonoOn_acampoEta ⟨hw₂0.le, lt_trans hwlt (lt_of_le_of_lt hw₁ hexp)⟩
      ⟨(lt_trans hw₂0 hwlt).le, lt_of_le_of_lt hw₁ hexp⟩ hwlt
  rw [hybridCoord, hybridCoord]; linarith

/-- For `t > 0`, `hybridCoord t` is continuous on `[t, ∞)`. -/
theorem continuousOn_hybridCoord {t : ℝ} (ht : 0 < t) :
    ContinuousOn (hybridCoord t) (Set.Ici t) :=
  fun _ hs ↦ (hasDerivAt_hybridCoord ht hs).continuousAt.continuousWithinAt

/-- For `t > 0`, `hybridCoord t s → +∞` as `s → +∞`. -/
theorem tendsto_hybridCoord_atTop {t : ℝ} (ht : 0 < t) : Tendsto (hybridCoord t) atTop atTop := by
  have hsub : Tendsto (fun s : ℝ ↦ s - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  refine tendsto_atTop_mono' atTop ?_ hsub
  filter_upwards [eventually_ge_atTop t] with s hs
  have hs0 : 0 < s := lt_of_lt_of_le ht hs
  have hw1 : t * s⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hs0, one_mul]; exact hs
  rw [hybridCoord]; linarith [acampoEta_le_one hw1]

/-- For `t > 0`, the image of `[t, ∞)` under `hybridCoord t` is `[t - 1, ∞)`. -/
theorem image_hybridCoord_Ici {t : ℝ} (ht : 0 < t) :
    hybridCoord t '' Set.Ici t = Set.Ici (t - 1) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    rw [Set.mem_Ici, ← hybridCoord_self ht.ne']
    exact (strictMonoOn_hybridCoord ht).monotoneOn (Set.mem_Ici.mpr le_rfl) hs hs
  · have hmem : Set.Ici (hybridCoord t t) ⊆ hybridCoord t '' Set.Ici t :=
      intermediate_value_Ici (continuousOn_hybridCoord ht) (tendsto_hybridCoord_atTop ht)
    rwa [hybridCoord_self ht.ne'] at hmem

/-- The A'Campo Jacobian scaling weight `ρ(t, u) = (t + u²)⁻¹`. -/
@[expose] noncomputable def acampoRho (t u : ℝ) : ℝ := (t + u ^ 2)⁻¹

/-- The A'Campo discrepancy scaling weight `σ(t, u) = t² + t * u²`. -/
@[expose] def acampoSigma (t u : ℝ) : ℝ := t ^ 2 + t * u ^ 2

lemma acampoRho_def (t u : ℝ) : acampoRho t u = (t + u ^ 2)⁻¹ := rfl

lemma acampoSigma_def (t u : ℝ) : acampoSigma t u = t ^ 2 + t * u ^ 2 := rfl

/-- Positivity of `acampoRho t u` when `t > 0`. -/
theorem acampoRho_pos {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 < acampoRho t u := by
  rw [acampoRho]; positivity

/-- Nonnegativity of `acampoRho t u` when `t ≥ 0`. -/
theorem acampoRho_nonneg {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : 0 ≤ acampoRho t u := by
  rw [acampoRho]; positivity

/-- Positivity of `acampoSigma t u` when `t > 0`. -/
theorem acampoSigma_pos {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 < acampoSigma t u := by
  rw [acampoSigma]; positivity

/-- Nonnegativity of `acampoSigma t u` when `t ≥ 0`. -/
theorem acampoSigma_nonneg {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : 0 ≤ acampoSigma t u := by
  rw [acampoSigma]; positivity

/-- Exact algebraic relation `σ(t, u) = t * ρ(t, u)⁻¹` on all of `ℝ × ℝ`. -/
theorem acampoSigma_eq_mul_inv_acampoRho (t u : ℝ) :
    acampoSigma t u = t * (acampoRho t u)⁻¹ := by rw [acampoSigma, acampoRho, inv_inv]; ring

/-- Exact cancellation `ρ(t, u) * σ(t, u) = t` whenever `t + u² ≠ 0`. -/
theorem acampoRho_mul_acampoSigma {t u : ℝ} (h : t + u ^ 2 ≠ 0) :
    acampoRho t u * acampoSigma t u = t := by
  rw [acampoSigma_eq_mul_inv_acampoRho, acampoRho, inv_inv]; field_simp

/-- Exact cancellation `σ(t, u) * t⁻¹ * ρ(t, u) = 1` whenever `t ≠ 0` and `t + u² ≠ 0`. -/
theorem acampoSigma_mul_inv_mul_acampoRho {t u : ℝ} (ht : t ≠ 0) (h : t + u ^ 2 ≠ 0) :
    acampoSigma t u * t⁻¹ * acampoRho t u = 1 := by rw [acampoSigma, acampoRho]; field_simp

/-- Exact identity `ρ(t, u) * (1 + t⁻¹ * u²) = t⁻¹` whenever `t ≠ 0` and `t + u² ≠ 0`. -/
theorem acampoRho_mul_one_add_inv_mul_sq {t u : ℝ} (ht : t ≠ 0) (h : t + u ^ 2 ≠ 0) :
    acampoRho t u * (1 + t⁻¹ * u ^ 2) = t⁻¹ := by rw [acampoRho]; field_simp

/-- Positivity of `1 + η(t) * log tᵢ` when `0 < t ≤ tᵢ` and `t < exp 1`. -/
theorem one_add_acampoEta_mul_log_pos {t tᵢ : ℝ}
    (ht : 0 < t) (hle : t ≤ tᵢ) (hte : t < Real.exp 1) : 0 < 1 + acampoEta t * Real.log tᵢ := by
  have htᵢ : 0 < tᵢ := lt_of_lt_of_le ht hle
  have hg : 0 < acampoEta t := acampoEta_pos ht hte
  have h1 : 1 - Real.log t + Real.log tᵢ = 1 - Real.log (t / tᵢ) := by
    rw [Real.log_div ht.ne' htᵢ.ne']; ring
  have hdiv : t / tᵢ < Real.exp 1 :=
    lt_of_le_of_lt ((div_le_one htᵢ).mpr hle) (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hpos : 0 < 1 - Real.log (t / tᵢ) := one_sub_log_pos (div_pos ht htᵢ) hdiv
  have hprod : 1 + acampoEta t * Real.log tᵢ = acampoEta t * (1 - Real.log (t / tᵢ)) := by
    rw [← h1, acampoEta_of_pos ht]
    have hne : 1 - Real.log t ≠ 0 := (one_sub_log_pos ht hte).ne'
    field_simp
  rw [hprod]; exact mul_pos hg hpos

/-- Algebraic formula `η(t / tᵢ) = η(t) * (1 + η(t) * log tᵢ)⁻¹` for `0 < t ≤ tᵢ` and
`t < exp 1`. -/
theorem acampoEta_div_eq {t tᵢ : ℝ}
    (ht : 0 < t) (hle : t ≤ tᵢ) (hte : t < Real.exp 1) :
    acampoEta (t / tᵢ) = acampoEta t * (1 + acampoEta t * Real.log tᵢ)⁻¹ := by
  have htᵢ : 0 < tᵢ := lt_of_lt_of_le ht hle
  have hne_t : 1 - Real.log t ≠ 0 := (one_sub_log_pos ht hte).ne'
  have hlog : Real.log (t / tᵢ) = Real.log t - Real.log tᵢ := Real.log_div ht.ne' htᵢ.ne'
  rw [acampoEta_of_pos (div_pos ht htᵢ), acampoEta_of_pos ht, hlog]
  have hrew : 1 + (1 - Real.log t)⁻¹ * Real.log tᵢ =
      (1 - (Real.log t - Real.log tᵢ)) * (1 - Real.log t)⁻¹ := by
    field_simp [hne_t]; ring
  rw [hrew, mul_inv, inv_inv, mul_left_comm, inv_mul_cancel₀ hne_t, mul_one]

/-- Expression of `acampoRho tᵢ (η(t / tᵢ))` in terms of `g = η(t)` and `tᵢ`. -/
theorem acampoRho_acampoEta_div_eq {t tᵢ : ℝ}
    (ht : 0 < t) (hle : t ≤ tᵢ) (hte : t < Real.exp 1) :
    acampoRho tᵢ (acampoEta (t / tᵢ)) =
      (1 + acampoEta t * Real.log tᵢ) ^ 2 *
        (tᵢ * (1 + acampoEta t * Real.log tᵢ) ^ 2 + acampoEta t ^ 2)⁻¹ := by
  have htᵢ : 0 < tᵢ := lt_of_lt_of_le ht hle
  have hd : 0 < 1 + acampoEta t * Real.log tᵢ := one_add_acampoEta_mul_log_pos ht hle hte
  have hdenom : 0 < tᵢ * (1 + acampoEta t * Real.log tᵢ) ^ 2 + acampoEta t ^ 2 := by positivity
  rw [acampoRho, acampoEta_div_eq ht hle hte]; field_simp [hd.ne', hdenom.ne']

/-- Product identity `η'(t / tᵢ) * ζ(η(t)) = tᵢ * (1 + η(t) * log tᵢ)⁻²` for `0 < t ≤ tᵢ` and
`t < exp 1`. -/
theorem acampoEtaDeriv_mul_acampoZeta_eq {t tᵢ : ℝ}
    (ht : 0 < t) (hle : t ≤ tᵢ) (hte : t < Real.exp 1) :
    (acampoEta (t / tᵢ) ^ 2 * (t / tᵢ)⁻¹) * acampoZeta (acampoEta t) =
      tᵢ * ((1 + acampoEta t * Real.log tᵢ) ^ 2)⁻¹ := by
  have htᵢ : 0 < tᵢ := lt_of_lt_of_le ht hle
  have hg : 0 < acampoEta t := acampoEta_pos ht hte
  have hd : 0 < 1 + acampoEta t * Real.log tᵢ := one_add_acampoEta_mul_log_pos ht hle hte
  rw [acampoEta_div_eq ht hle hte, acampoZeta_eq_inv_sq_mul_acampoEtaInv,
    acampoEtaInv_acampoEta ht.le hte]
  field_simp

/-- Explicit `tᵢ^ε`-growth bound for `η'(t / tᵢ) * ζ(η(t))`: for every `ε ∈ (0, 1)` and
`0 < t ≤ tᵢ ≤ 1`, writing `δ = (1 - ε) / 2`, we have
`η'(t / tᵢ) * ζ(η(t)) ≤ (1 + (δ * exp 1)⁻¹)² * tᵢ^ε`. -/
theorem acampoEtaDeriv_mul_acampoZeta_le {ε t tᵢ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 0 < t) (hle : t ≤ tᵢ) (htᵢ1 : tᵢ ≤ 1) :
    (acampoEta (t / tᵢ) ^ 2 * (t / tᵢ)⁻¹) * acampoZeta (acampoEta t) ≤
      (1 + (((1 - ε) / 2) * Real.exp 1)⁻¹) ^ 2 * tᵢ ^ ε := by
  have htᵢ : 0 < tᵢ := lt_of_lt_of_le ht hle
  have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hte : t < Real.exp 1 := lt_of_le_of_lt (le_trans hle htᵢ1) hexp
  have hw0 : 0 < t / tᵢ := div_pos ht htᵢ
  have hw1 : t / tᵢ ≤ 1 := (div_le_one htᵢ).mpr hle
  have hwe : t / tᵢ < Real.exp 1 := lt_of_le_of_lt hw1 hexp
  have hlogtᵢ : Real.log tᵢ ≤ 0 := Real.log_nonpos htᵢ.le htᵢ1
  have hu_pos : 0 < acampoEta (t / tᵢ) := acampoEta_pos hw0 hwe
  have hu_le : acampoEta (t / tᵢ) ≤ 1 := acampoEta_le_one hw1
  have hfactor : (1 + acampoEta t * Real.log tᵢ)⁻¹ = 1 - acampoEta (t / tᵢ) * Real.log tᵢ := by
    have hlog : Real.log (t / tᵢ) = Real.log t - Real.log tᵢ := Real.log_div ht.ne' htᵢ.ne'
    have hne_t : 1 - Real.log t ≠ 0 := (one_sub_log_pos ht hte).ne'
    have hne_w : 1 - (Real.log t - Real.log tᵢ) ≠ 0 := by
      rw [← hlog]; exact (one_sub_log_pos hw0 hwe).ne'
    rw [acampoEta_of_pos ht, acampoEta_of_pos hw0, hlog]
    have hdiv_d : 1 + (1 - Real.log t)⁻¹ * Real.log tᵢ =
        (1 - (Real.log t - Real.log tᵢ)) * (1 - Real.log t)⁻¹ := by field_simp; ring
    have hmul_w : 1 - (1 - (Real.log t - Real.log tᵢ))⁻¹ * Real.log tᵢ =
        (1 - Real.log t) * (1 - (Real.log t - Real.log tᵢ))⁻¹ := by field_simp; ring
    rw [hdiv_d, hmul_w, mul_inv, inv_inv, mul_comm]
  rw [acampoEtaDeriv_mul_acampoZeta_eq ht hle hte, ← inv_pow, hfactor]
  set δ : ℝ := (1 - ε) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hpow : tᵢ = tᵢ ^ ε * (tᵢ ^ δ) ^ 2 := by
    rw [← Real.rpow_natCast (tᵢ ^ δ) 2, ← Real.rpow_mul htᵢ.le, ← Real.rpow_add htᵢ]
    have hexp2 : ε + δ * ((2 : ℕ) : ℝ) = 1 := by dsimp [δ]; ring
    rw [hexp2, Real.rpow_one]
  have hδ_pos : 0 < tᵢ ^ δ := Real.rpow_pos_of_pos htᵢ δ
  have hlog_bound : tᵢ ^ δ * (-Real.log tᵢ) ≤ (δ * Real.exp 1)⁻¹ := by
    have harg : 0 < (Real.exp 1 * tᵢ ^ δ)⁻¹ := by positivity
    have hle_exp := Real.log_le_sub_one_of_pos harg
    rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hδ_pos.ne', Real.log_exp,
      Real.log_rpow htᵢ] at hle_exp
    have hmul : δ * (-Real.log tᵢ) ≤ (Real.exp 1 * tᵢ ^ δ)⁻¹ := by linarith
    have hstep : (δ * Real.exp 1) * (tᵢ ^ δ * (-Real.log tᵢ)) ≤ 1 := by
      have h1 : (Real.exp 1 * tᵢ ^ δ) * (δ * (-Real.log tᵢ)) ≤
          (Real.exp 1 * tᵢ ^ δ) * (Real.exp 1 * tᵢ ^ δ)⁻¹ :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      rw [mul_inv_cancel₀ (by positivity)] at h1; linarith
    have hpos_δe : 0 < δ * Real.exp 1 := mul_pos hδ (Real.exp_pos 1)
    exact (mul_le_mul_iff_right₀ hpos_δe).mp
      (by rwa [mul_inv_cancel₀ hpos_δe.ne'])
  have hbase_nonneg : 0 ≤ tᵢ ^ δ * (1 - acampoEta (t / tᵢ) * Real.log tᵢ) := by
    have h1 : 0 ≤ -acampoEta (t / tᵢ) * Real.log tᵢ := by nlinarith
    exact mul_nonneg hδ_pos.le (by linarith)
  have hbase_le : tᵢ ^ δ * (1 - acampoEta (t / tᵢ) * Real.log tᵢ) ≤ 1 + (δ * Real.exp 1)⁻¹ := by
    have hδ_le_one : tᵢ ^ δ ≤ 1 := Real.rpow_le_one htᵢ.le htᵢ1 hδ.le
    have h1 : -acampoEta (t / tᵢ) * Real.log tᵢ ≤ -Real.log tᵢ := by nlinarith
    have h2 : tᵢ ^ δ * (1 - acampoEta (t / tᵢ) * Real.log tᵢ) ≤
        tᵢ ^ δ + tᵢ ^ δ * (-Real.log tᵢ) := by nlinarith
    linarith
  calc tᵢ * (1 - acampoEta (t / tᵢ) * Real.log tᵢ) ^ 2
      = (tᵢ ^ ε * (tᵢ ^ δ) ^ 2) * (1 - acampoEta (t / tᵢ) * Real.log tᵢ) ^ 2 := by
        rw [← hpow]
    _ = tᵢ ^ ε * (tᵢ ^ δ * (1 - acampoEta (t / tᵢ) * Real.log tᵢ)) ^ 2 := by ring
    _ ≤ tᵢ ^ ε * (1 + (δ * Real.exp 1)⁻¹) ^ 2 := by gcongr
    _ = (1 + (δ * Real.exp 1)⁻¹) ^ 2 * tᵢ ^ ε := by ring

/-! #### Fréchet derivatives and Jacobian inversion -/

section Differentials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet derivative of the radial coordinate `r(y) = exp (-(m * tᵢ(y))⁻¹)`:
`dr = m⁻¹ * tᵢ⁻² * r • dtᵢ`. -/
theorem hasFDerivAt_acampoRadial {m : ℝ} (hm : m ≠ 0) {tᵢ : E → ℝ} {dtᵢ : E →L[ℝ] ℝ} {x : E}
    (htᵢ_pos : tᵢ x ≠ 0) (htᵢ : HasFDerivAt tᵢ dtᵢ x) :
    HasFDerivAt (fun y ↦ Real.exp (-(m * tᵢ y)⁻¹))
      ((m⁻¹ * (tᵢ x)⁻¹ ^ 2 * Real.exp (-(m * tᵢ x)⁻¹)) • dtᵢ) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(m * s)⁻¹))
      (m⁻¹ * (tᵢ x)⁻¹ ^ 2 * Real.exp (-(m * tᵢ x)⁻¹)) (tᵢ x) := by
    have hmul : HasDerivAt (fun s : ℝ ↦ m * s) m (tᵢ x) := by
      simpa using (hasDerivAt_id (tᵢ x)).const_mul m
    have hinv := (hmul.inv (mul_ne_zero hm htᵢ_pos)).neg.congr_deriv
      (show -(-m / (m * tᵢ x) ^ 2) = m⁻¹ * (tᵢ x)⁻¹ ^ 2 by field_simp)
    simpa [Function.comp_def, mul_comm] using hinv.exp
  exact h1.comp_hasFDerivAt x htᵢ

/-- Fréchet derivative of the tropical ratio `w(y) = η⁻¹(g(y)) / tᵢ(y)`:
`dw = -(w * tᵢ⁻¹) • dtᵢ + (tᵢ⁻¹ * ζ(g)) • dg`. -/
theorem hasFDerivAt_acampoRatio {tᵢ g : E → ℝ} {dtᵢ dg : E →L[ℝ] ℝ} {x : E}
    (htᵢ_ne : tᵢ x ≠ 0) (htᵢ : HasFDerivAt tᵢ dtᵢ x) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun y ↦ acampoEtaInv (g y) / tᵢ y)
      ((-((acampoEtaInv (g x) / tᵢ x) * (tᵢ x)⁻¹)) • dtᵢ +
        ((tᵢ x)⁻¹ * acampoZeta (g x)) • dg) x := by
  have hnum := (hasDerivAt_acampoEtaInv (g x)).comp_hasFDerivAt x hg
  have hinv := (hasDerivAt_inv htᵢ_ne).comp_hasFDerivAt x htᵢ
  have hprod : HasFDerivAt (fun y ↦ acampoEtaInv (g y) * (tᵢ y)⁻¹)
      (acampoEtaInv (g x) • (-(tᵢ x ^ 2)⁻¹ • dtᵢ) + (tᵢ x)⁻¹ • (acampoZeta (g x) • dg)) x :=
    hnum.mul hinv
  refine (hprod.congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)
  ext v; simp; field_simp

/-- Fréchet derivative of `u(y) = η(η⁻¹(g(y)) / tᵢ(y))`:
`du = -(tᵢ⁻¹ * u²) • dtᵢ + (tᵢ⁻¹ * (u² * w⁻¹) * ζ(g)) • dg`. -/
theorem hasFDerivAt_acampoEtaRatio {tᵢ g : E → ℝ} {dtᵢ dg : E →L[ℝ] ℝ} {x : E}
    (htᵢ_pos : 0 < tᵢ x) (hg_pos : 0 < g x)
    (hwe : acampoEtaInv (g x) / tᵢ x ≠ Real.exp 1)
    (htᵢ : HasFDerivAt tᵢ dtᵢ x) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun y ↦ acampoEta (acampoEtaInv (g y) / tᵢ y))
      ((-((tᵢ x)⁻¹ * acampoEta (acampoEtaInv (g x) / tᵢ x) ^ 2)) • dtᵢ +
        ((tᵢ x)⁻¹ *
          (acampoEta (acampoEtaInv (g x) / tᵢ x) ^ 2 * (acampoEtaInv (g x) / tᵢ x)⁻¹) *
          acampoZeta (g x)) • dg) x := by
  have hw_pos : 0 < acampoEtaInv (g x) / tᵢ x := div_pos (acampoEtaInv_pos hg_pos) htᵢ_pos
  have hu := (hasDerivAt_acampoEta hw_pos hwe).comp_hasFDerivAt x
    (hasFDerivAt_acampoRatio htᵢ_pos.ne' htᵢ hg)
  refine hu.congr_fderiv ?_
  ext v
  have hne_w : acampoEtaInv (g x) / tᵢ x ≠ 0 := hw_pos.ne'
  have hne_t : tᵢ x ≠ 0 := htᵢ_pos.ne'
  have heta : acampoEtaInv (g x) ≠ 0 := (acampoEtaInv_pos hg_pos).ne'
  simp; field_simp [hne_w, hne_t, heta]

/-- Fréchet derivative of the hybrid coordinate `v(y) = tᵢ(y) - η(η⁻¹(g(y)) / tᵢ(y))`:
`dv = (1 + tᵢ⁻¹ * u²) • dtᵢ - (tᵢ⁻¹ * (u² * w⁻¹) * ζ(g)) • dg`. -/
theorem hasFDerivAt_hybridCoord_comp {tᵢ g : E → ℝ} {dtᵢ dg : E →L[ℝ] ℝ} {x : E}
    (htᵢ_pos : 0 < tᵢ x) (hg_pos : 0 < g x)
    (hwe : acampoEtaInv (g x) / tᵢ x ≠ Real.exp 1)
    (htᵢ : HasFDerivAt tᵢ dtᵢ x) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun y ↦ tᵢ y - acampoEta (acampoEtaInv (g y) / tᵢ y))
      ((1 + (tᵢ x)⁻¹ * acampoEta (acampoEtaInv (g x) / tᵢ x) ^ 2) • dtᵢ -
        ((tᵢ x)⁻¹ *
          (acampoEta (acampoEtaInv (g x) / tᵢ x) ^ 2 * (acampoEtaInv (g x) / tᵢ x)⁻¹) *
          acampoZeta (g x)) • dg) x := by
  refine (htᵢ.sub (hasFDerivAt_acampoEtaRatio htᵢ_pos hg_pos hwe htᵢ hg)).congr_fderiv ?_
  ext v; simp; ring

end Differentials

section ModuleInversion

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Linear inversion solving `dv = (1 + tᵢ⁻¹ * u²) • dtᵢ - (tᵢ⁻¹ * (u² * w⁻¹) * t') • dg` for
`dtᵢ`: `dtᵢ = ρ(tᵢ, u) • (tᵢ • dv + (u² * w⁻¹ * t') • dg)`. -/
theorem smul_eq_acampoRho_of_hybrid_diff {tᵢ u w t' : ℝ} {dtᵢ dv dg : V}
    (htᵢ : tᵢ ≠ 0) (hsum : tᵢ + u ^ 2 ≠ 0)
    (hdv : dv = (1 + tᵢ⁻¹ * u ^ 2) • dtᵢ - (tᵢ⁻¹ * (u ^ 2 * w⁻¹) * t') • dg) :
    dtᵢ = acampoRho tᵢ u • (tᵢ • dv + (u ^ 2 * w⁻¹ * t') • dg) := by
  have h1 : tᵢ • dv + (u ^ 2 * w⁻¹ * t') • dg = (tᵢ + u ^ 2) • dtᵢ := by
    rw [hdv, smul_sub, smul_smul, smul_smul]
    have hc1 : tᵢ * (1 + tᵢ⁻¹ * u ^ 2) = tᵢ + u ^ 2 := by field_simp
    have hc2 : tᵢ * (tᵢ⁻¹ * (u ^ 2 * w⁻¹) * t') = u ^ 2 * w⁻¹ * t' := by field_simp
    rw [hc1, hc2, sub_add_cancel]
  rw [h1, smul_smul, acampoRho, inv_mul_cancel₀ hsum, one_smul]

/-- Expressing `dw = -(w * tᵢ⁻¹) • dtᵢ + (tᵢ⁻¹ * t') • dg` in terms of `(dv, dg)`:
`dw = -ρ(tᵢ, u) • (w • dv - t' • dg)`. -/
theorem diff_ratio_eq_neg_acampoRho {tᵢ u w t' : ℝ} {dtᵢ dv dg dw : V}
    (htᵢ : tᵢ ≠ 0) (hw : w ≠ 0) (hsum : tᵢ + u ^ 2 ≠ 0)
    (hdv : dv = (1 + tᵢ⁻¹ * u ^ 2) • dtᵢ - (tᵢ⁻¹ * (u ^ 2 * w⁻¹) * t') • dg)
    (hdw : dw = (-(w * tᵢ⁻¹)) • dtᵢ + (tᵢ⁻¹ * t') • dg) :
    dw = -(acampoRho tᵢ u • (w • dv - t' • dg)) := by
  have hdt := smul_eq_acampoRho_of_hybrid_diff htᵢ hsum hdv
  have hρ : acampoRho tᵢ u = (tᵢ + u ^ 2)⁻¹ := rfl
  have hcoeff1 : -(w * tᵢ⁻¹) * (acampoRho tᵢ u * tᵢ) = -(acampoRho tᵢ u * w) := by field_simp
  have hcoeff2 : -(w * tᵢ⁻¹) * (acampoRho tᵢ u * (u ^ 2 * w⁻¹ * t')) + tᵢ⁻¹ * t' =
      acampoRho tᵢ u * t' := by rw [hρ]; field_simp; ring
  rw [hdw, hdt]
  simp only [smul_add, smul_smul, sub_eq_add_neg, neg_add, smul_neg, neg_neg]
  rw [add_assoc, ← add_smul, hcoeff2, hcoeff1, neg_smul]

/-- Expressing `du = -(tᵢ⁻¹ * u²) • dtᵢ + (tᵢ⁻¹ * (u² * w⁻¹) * t') • dg` in terms of `(dv, dg)`:
`du = -ρ(tᵢ, u) • (u² • dv - (u² * w⁻¹ * t') • dg)`. -/
theorem diff_etaRatio_eq_neg_acampoRho {tᵢ u w t' : ℝ} {dtᵢ dv dg du : V}
    (htᵢ : tᵢ ≠ 0) (hsum : tᵢ + u ^ 2 ≠ 0)
    (hdv : dv = (1 + tᵢ⁻¹ * u ^ 2) • dtᵢ - (tᵢ⁻¹ * (u ^ 2 * w⁻¹) * t') • dg)
    (hdu : du = (-(tᵢ⁻¹ * u ^ 2)) • dtᵢ + (tᵢ⁻¹ * (u ^ 2 * w⁻¹) * t') • dg) :
    du = -(acampoRho tᵢ u • (u ^ 2 • dv - (u ^ 2 * w⁻¹ * t') • dg)) := by
  have hdt := smul_eq_acampoRho_of_hybrid_diff htᵢ hsum hdv
  have hρ : acampoRho tᵢ u = (tᵢ + u ^ 2)⁻¹ := rfl
  have hcoeff1 : -(tᵢ⁻¹ * u ^ 2) * (acampoRho tᵢ u * tᵢ) = -(acampoRho tᵢ u * u ^ 2) := by
    field_simp
  have hcoeff2 : -(tᵢ⁻¹ * u ^ 2) * (acampoRho tᵢ u * (u ^ 2 * w⁻¹ * t')) +
      tᵢ⁻¹ * (u ^ 2 * w⁻¹) * t' = acampoRho tᵢ u * (u ^ 2 * w⁻¹ * t') := by
    rw [hρ]; field_simp; ring
  rw [hdu, hdt]
  simp only [smul_add, smul_smul, sub_eq_add_neg, neg_add, smul_neg, neg_neg]
  rw [add_assoc, ← add_smul, hcoeff2, hcoeff1, neg_smul]

end ModuleInversion

/-! #### Weighted average inequality and coordinate rescaling comparison identities -/

/-- Convex-combination bound: for `a, b ≥ 0` with `a + b > 0` and any `x, y ∈ ℝ`,
`|a * x + b * y| / (a + b) ≤ max |x| |y|`. -/
theorem abs_weighted_add_div_le_max {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    |a * x + b * y| / (a + b) ≤ max |x| |y| := by
  rw [div_le_iff₀ hab]
  calc |a * x + b * y|
      ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * max |x| |y| + b * max |x| |y| :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max |x| |y| * (a + b) := by ring

/-- Weighted average bound: for `a, b ≥ 0` with `a + b > 0` and any `x, y ∈ ℝ`,
`|a * x + b * y| / (a + b) ≤ |x| + |y|`. -/
theorem abs_weighted_add_div_le {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    |a * x + b * y| / (a + b) ≤ |x| + |y| :=
  (abs_weighted_add_div_le_max ha hb hab).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg y)) (le_add_of_nonneg_left (abs_nonneg x)))

/-- Under a positive radial rescaling `r' = μ * r` (`μ > 0`, `r > 0`, `r < 1`, `μ * r < 1`) with
multiplicity `m > 0`, letting `tᵢ = -(m * log r)⁻¹`, `tᵢ' = -(m * log (μ * r))⁻¹`, and
`a = -m * log μ`, we have `0 < 1 + a * tᵢ` and `tᵢ' = tᵢ * (1 + a * tᵢ)⁻¹`. -/
theorem radialLogCoord_rescaled_eq {m r μ : ℝ}
    (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1) (hμ : 0 < μ) (hμr1 : μ * r < 1) :
    let tᵢ := -(m * Real.log r)⁻¹
    let tᵢ' := -(m * Real.log (μ * r))⁻¹
    let a := -m * Real.log μ
    0 < 1 + a * tᵢ ∧ tᵢ' = tᵢ * (1 + a * tᵢ)⁻¹ := by
  dsimp only
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  have hlogμr : Real.log (μ * r) < 0 := Real.log_neg (mul_pos hμ hr0) hμr1
  have hsplit : m * Real.log (μ * r) = m * Real.log μ + m * Real.log r := by
    rw [Real.log_mul hμ.ne' hr0.ne']; ring
  have hlin : 1 + (-m * Real.log μ) * (-(m * Real.log r)⁻¹) =
      (m * Real.log (μ * r)) * (m * Real.log r)⁻¹ := by
    rw [hsplit]; field_simp [hm.ne', hlogr.ne]; ring
  have hpos : 0 < 1 + (-m * Real.log μ) * (-(m * Real.log r)⁻¹) := by
    rw [hlin]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hm hlogμr)
      (inv_lt_zero.mpr (mul_neg_of_pos_of_neg hm hlogr))
  refine ⟨hpos, ?_⟩
  rw [hlin]; field_simp [hm.ne', hlogr.ne, hlogμr.ne]

/-- Difference of logarithmic radial coordinates under `tᵢ' = tᵢ * (1 + a * tᵢ)⁻¹`:
`tᵢ - tᵢ' = a * tᵢ² / (1 + a * tᵢ)`. -/
theorem radialLogCoord_sub_rescaled {tᵢ a : ℝ} (h : 1 + a * tᵢ ≠ 0) :
    tᵢ - tᵢ * (1 + a * tᵢ)⁻¹ = a * tᵢ ^ 2 / (1 + a * tᵢ) := by
  have h' : 1 + tᵢ * a ≠ 0 := by rwa [mul_comm]
  field_simp; ring

/-- Difference of `acampoEta` coordinates under rescaling `w' = w * (1 + a * tᵢ)`:
`η(w * (1 + a * tᵢ)) - η(w) = u² * log (1 + a * tᵢ) / (1 - u * log (1 + a * tᵢ))`,
where `u = η(w)`, whenever `0 < w < exp 1`, `0 < 1 + a * tᵢ`, and `w * (1 + a * tᵢ) < exp 1`. -/
theorem acampoEta_rescaled_sub {w a tᵢ : ℝ}
    (hw0 : 0 < w) (hwe : w < Real.exp 1)
    (h1 : 0 < 1 + a * tᵢ) (hw'e : w * (1 + a * tᵢ) < Real.exp 1) :
    0 < 1 - acampoEta w * Real.log (1 + a * tᵢ) ∧
    acampoEta (w * (1 + a * tᵢ)) - acampoEta w =
      acampoEta w ^ 2 * Real.log (1 + a * tᵢ) /
        (1 - acampoEta w * Real.log (1 + a * tᵢ)) := by
  have hu_pos : 0 < acampoEta w := acampoEta_pos hw0 hwe
  have hw'0 : 0 < w * (1 + a * tᵢ) := mul_pos hw0 h1
  have hlog_w : 0 < 1 - Real.log w := one_sub_log_pos hw0 hwe
  have hlog_w' : 0 < 1 - Real.log (w * (1 + a * tᵢ)) := one_sub_log_pos hw'0 hw'e
  have hdenom : 1 - acampoEta w * Real.log (1 + a * tᵢ) =
      acampoEta w * (1 - Real.log (w * (1 + a * tᵢ))) := by
    rw [acampoEta_of_pos hw0, Real.log_mul hw0.ne' h1.ne']
    have hne : 1 - Real.log w ≠ 0 := hlog_w.ne'
    field_simp [hne]; ring
  have hdenom_pos : 0 < 1 - acampoEta w * Real.log (1 + a * tᵢ) := by
    rw [hdenom]; exact mul_pos hu_pos hlog_w'
  refine ⟨hdenom_pos, ?_⟩
  have hlogmul : Real.log (w * (1 + a * tᵢ)) = Real.log w + Real.log (1 + a * tᵢ) :=
    Real.log_mul hw0.ne' h1.ne'
  rw [acampoEta_of_pos hw'0, acampoEta_of_pos hw0, hlogmul]
  have hne1 : 1 - Real.log w ≠ 0 := hlog_w.ne'
  have hne2 : 1 - (Real.log w + Real.log (1 + a * tᵢ)) ≠ 0 := by
    simpa [hlogmul] using hlog_w'.ne'
  have hne3 : 1 - (1 - Real.log w)⁻¹ * Real.log (1 + a * tᵢ) ≠ 0 := by
    simpa [acampoEta_of_pos hw0] using hdenom_pos.ne'
  have hrew : 1 - (1 - Real.log w)⁻¹ * Real.log (1 + a * tᵢ) =
      (1 - (Real.log w + Real.log (1 + a * tᵢ))) * (1 - Real.log w)⁻¹ := by
    field_simp [hne1]; ring
  rw [hrew]
  field_simp [hne1, hne2, hne3]
  ring

/-- Comparison identity for hybrid coordinates `v = tᵢ - η(w)` and
`v' = tᵢ' - η(w')` under `tᵢ' = tᵢ * (1 + a * tᵢ)⁻¹` and `w' = w * (1 + a * tᵢ)`:
`v - v' = a * tᵢ² / (1 + a * tᵢ) + u² * log (1 + a * tᵢ) / (1 - u * log (1 + a * tᵢ))`. -/
theorem hybridCoord_rescaled_sub {tᵢ w a : ℝ}
    (hw0 : 0 < w) (hwe : w < Real.exp 1)
    (h1 : 0 < 1 + a * tᵢ) (hw'e : w * (1 + a * tᵢ) < Real.exp 1) :
    (tᵢ - acampoEta w) - (tᵢ * (1 + a * tᵢ)⁻¹ - acampoEta (w * (1 + a * tᵢ))) =
      a * tᵢ ^ 2 / (1 + a * tᵢ) +
        acampoEta w ^ 2 * Real.log (1 + a * tᵢ) /
          (1 - acampoEta w * Real.log (1 + a * tᵢ)) := by
  have ht := radialLogCoord_sub_rescaled (tᵢ := tᵢ) (a := a) h1.ne'
  have hu := (acampoEta_rescaled_sub hw0 hwe h1 hw'e).2
  linarith

/-- Elementary logarithm comparison: for `x > -1`, `|log (1 + x)| ≤ |x| * max 1 (1 + x)⁻¹`. -/
private lemma abs_log_one_add_le {x : ℝ} (hx : 0 < 1 + x) :
    |Real.log (1 + x)| ≤ |x| * max 1 (1 + x)⁻¹ := by
  rcases le_or_gt 0 x with hge | hlt
  · have hlog0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hlog0, abs_of_nonneg hge]
    calc Real.log (1 + x) ≤ (1 + x) - 1 := Real.log_le_sub_one_of_pos hx
      _ = x * 1 := by ring
      _ ≤ x * max 1 (1 + x)⁻¹ := mul_le_mul_of_nonneg_left (le_max_left _ _) hge
  · have hlog0 : Real.log (1 + x) < 0 := Real.log_neg hx (by linarith)
    rw [abs_of_neg hlog0, abs_of_neg hlt]
    have hinv : -Real.log (1 + x) = Real.log (1 + x)⁻¹ := (Real.log_inv (1 + x)).symm
    have hle : Real.log (1 + x)⁻¹ ≤ (1 + x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    have hsub : (1 + x)⁻¹ - 1 = (-x) * (1 + x)⁻¹ := by field_simp [hx.ne']; ring
    calc -Real.log (1 + x) ≤ (-x) * (1 + x)⁻¹ := by linarith
      _ ≤ (-x) * max 1 (1 + x)⁻¹ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)

/-- `σ`-weighted comparison estimate for `|v - v'| / σ(tᵢ, η(w))` under rescaling. -/
theorem abs_hybridCoord_rescaled_sub_div_acampoSigma_le {tᵢ w a : ℝ}
    (htᵢ : 0 < tᵢ) (hw0 : 0 < w) (hwe : w < Real.exp 1)
    (h1 : 0 < 1 + a * tᵢ) (hw'e : w * (1 + a * tᵢ) < Real.exp 1) :
    |(tᵢ - acampoEta w) - (tᵢ * (1 + a * tᵢ)⁻¹ - acampoEta (w * (1 + a * tᵢ)))| /
        acampoSigma tᵢ (acampoEta w) ≤
      |a| / (1 + a * tᵢ) +
        |a| * max 1 (1 + a * tᵢ)⁻¹ / (1 - acampoEta w * Real.log (1 + a * tᵢ)) := by
  have hdiff := hybridCoord_rescaled_sub hw0 hwe h1 hw'e
  have hdenom : 0 < 1 - acampoEta w * Real.log (1 + a * tᵢ) :=
    (acampoEta_rescaled_sub hw0 hwe h1 hw'e).1
  set u := acampoEta w
  set b := a / (1 + a * tᵢ)
  set h := Real.log (1 + a * tᵢ) / (tᵢ * (1 - u * Real.log (1 + a * tᵢ)))
  have hsplit : (tᵢ - u) - (tᵢ * (1 + a * tᵢ)⁻¹ - acampoEta (w * (1 + a * tᵢ))) =
      tᵢ ^ 2 * b + (tᵢ * u ^ 2) * h := by
    rw [hdiff]; dsimp only [u, b, h]
    have htne : tᵢ ≠ 0 := htᵢ.ne'; have h1ne : 1 + a * tᵢ ≠ 0 := h1.ne'
    have hdne : 1 - acampoEta w * Real.log (1 + a * tᵢ) ≠ 0 := hdenom.ne'
    field_simp
  rw [hsplit, acampoSigma]
  have hstep := abs_weighted_add_div_le (a := tᵢ ^ 2) (b := tᵢ * u ^ 2) (x := b) (y := h)
    (by positivity) (by positivity) (by positivity)
  have hb_eq : |b| = |a| / (1 + a * tᵢ) := by dsimp only [b]; rw [abs_div, abs_of_pos h1]
  have hh_le : |h| ≤ |a| * max 1 (1 + a * tᵢ)⁻¹ / (1 - u * Real.log (1 + a * tᵢ)) := by
    dsimp only [h]; rw [abs_div, abs_mul, abs_of_pos htᵢ, abs_of_pos hdenom]
    have hlog := abs_log_one_add_le (x := a * tᵢ) h1
    rw [abs_mul, abs_of_pos htᵢ] at hlog
    rw [div_le_div_iff₀ (mul_pos htᵢ hdenom) hdenom]
    calc |Real.log (1 + a * tᵢ)| * (1 - u * Real.log (1 + a * tᵢ))
        ≤ (|a| * tᵢ * max 1 (1 + a * tᵢ)⁻¹) * (1 - u * Real.log (1 + a * tᵢ)) :=
          mul_le_mul_of_nonneg_right hlog hdenom.le
      _ = |a| * max 1 (1 + a * tᵢ)⁻¹ * (tᵢ * (1 - u * Real.log (1 + a * tᵢ))) := by ring
  linarith

section RescaledDifferentials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact Fréchet derivative of `y ↦ a(y) * tᵢ(y)² / (1 + a(y) * tᵢ(y))`:
`d(tᵢ - tᵢ') = (a * tᵢ * (2 + a * tᵢ) / (1 + a * tᵢ)²) • dtᵢ + (tᵢ² / (1 + a * tᵢ)²) • da`. -/
theorem hasFDerivAt_rescaled_t_sub {a tᵢ : E → ℝ} {da dtᵢ : E →L[ℝ] ℝ} {x : E}
    (h1 : 1 + a x * tᵢ x ≠ 0) (ha : HasFDerivAt a da x) (htᵢ : HasFDerivAt tᵢ dtᵢ x) :
    HasFDerivAt (fun y ↦ a y * tᵢ y ^ 2 / (1 + a y * tᵢ y))
      ((a x * tᵢ x * (2 + a x * tᵢ x) / (1 + a x * tᵢ x) ^ 2) • dtᵢ +
        (tᵢ x ^ 2 / (1 + a x * tᵢ x) ^ 2) • da) x := by
  have hsq : HasFDerivAt (fun y ↦ tᵢ y ^ 2) ((2 * tᵢ x) • dtᵢ) x := by
    simpa [pow_one] using htᵢ.pow 2
  have hnum := ha.mul hsq
  have hden : HasFDerivAt (fun y ↦ 1 + a y * tᵢ y) (a x • dtᵢ + tᵢ x • da) x := by
    refine ((hasFDerivAt_const (1 : ℝ) x).add (ha.mul htᵢ)).congr_fderiv ?_
    ext v; simp
  have hinv := (hasDerivAt_inv h1).comp_hasFDerivAt x hden
  have hprod := hnum.mul hinv
  refine (hprod.congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)
  ext v; simp; field_simp; ring

/-- Exact Fréchet derivative of
`y ↦ uᵢ(y)² * log (1 + a(y) * tᵢ(y)) / (1 - uᵢ(y) * log (1 + a(y) * tᵢ(y)))`,
with `L = log (1 + a x * tᵢ x)` and `D = 1 - uᵢ x * L`. -/
theorem hasFDerivAt_rescaled_u_sub {a tᵢ uᵢ : E → ℝ} {da dtᵢ duᵢ : E →L[ℝ] ℝ} {x : E}
    (h1 : 0 < 1 + a x * tᵢ x)
    (hD : 1 - uᵢ x * Real.log (1 + a x * tᵢ x) ≠ 0)
    (ha : HasFDerivAt a da x) (htᵢ : HasFDerivAt tᵢ dtᵢ x) (huᵢ : HasFDerivAt uᵢ duᵢ x) :
    let L := Real.log (1 + a x * tᵢ x)
    let D := 1 - uᵢ x * L
    HasFDerivAt
      (fun y ↦ uᵢ y ^ 2 * Real.log (1 + a y * tᵢ y) /
        (1 - uᵢ y * Real.log (1 + a y * tᵢ y)))
      ((uᵢ x * L * (2 - uᵢ x * L) / D ^ 2) • duᵢ +
        (a x * uᵢ x ^ 2 / ((1 + a x * tᵢ x) * D ^ 2)) • dtᵢ +
        (tᵢ x * uᵢ x ^ 2 / ((1 + a x * tᵢ x) * D ^ 2)) • da) x := by
  dsimp only
  have hprod : HasFDerivAt (fun y ↦ 1 + a y * tᵢ y) (a x • dtᵢ + tᵢ x • da) x := by
    refine ((hasFDerivAt_const (1 : ℝ) x).add (ha.mul htᵢ)).congr_fderiv ?_
    ext v; simp
  have hL : HasFDerivAt (fun y ↦ Real.log (1 + a y * tᵢ y))
      ((1 + a x * tᵢ x)⁻¹ • (a x • dtᵢ + tᵢ x • da)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log h1.ne').comp_hasFDerivAt x hprod
  have hu2 : HasFDerivAt (fun y ↦ uᵢ y ^ 2) ((2 * uᵢ x) • duᵢ) x := by
    simpa [pow_one] using huᵢ.pow 2
  have hnum := hu2.mul hL
  have hden : HasFDerivAt (fun y ↦ 1 - uᵢ y * Real.log (1 + a y * tᵢ y))
      (-(uᵢ x • ((1 + a x * tᵢ x)⁻¹ • (a x • dtᵢ + tᵢ x • da)) +
        Real.log (1 + a x * tᵢ x) • duᵢ)) x := by
    refine ((hasFDerivAt_const (1 : ℝ) x).sub (huᵢ.mul hL)).congr_fderiv ?_
    ext v; simp
  have hinv := (hasDerivAt_inv hD).comp_hasFDerivAt x hden
  have hquot := hnum.mul hinv
  refine (hquot.congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)
  ext v
  simp only [Pi.mul_apply, smul_add, neg_add_rev, smul_neg, neg_smul, neg_neg,
    Function.comp_apply, add_apply, smul_apply, smul_eq_mul]
  have h1ne : 1 + a x * tᵢ x ≠ 0 := h1.ne'
  set L := Real.log (1 + a x * tᵢ x)
  set D := 1 - uᵢ x * L
  have hD' : D ≠ 0 := hD
  field_simp
  ring

end RescaledDifferentials

/-! ### 4. Concrete `[Nontrivial]` witnesses and explicit evaluations -/

/-- Explicit evaluation `acampoEta (exp (-1)) = 1 / 2`. -/
theorem acampoEta_exp_neg_one : acampoEta (Real.exp (-1)) = 1 / 2 := by
  rw [acampoEta_of_pos (Real.exp_pos _), Real.log_exp]; norm_num

/-- Explicit evaluation `acampoEtaInv (1 / 2) = exp (-1)`. -/
theorem acampoEtaInv_half : acampoEtaInv (1 / 2) = Real.exp (-1) := by
  rw [acampoEtaInv_of_pos (by norm_num)]; norm_num

/-- Explicit evaluation `acampoZeta (1 / 2) = 4 * exp (-1)`. -/
theorem acampoZeta_half : acampoZeta (1 / 2) = 4 * Real.exp (-1) := by
  rw [acampoZeta_of_pos (by norm_num)]; norm_num

/-- Every nonempty finite index type has a nonempty rounded simplex. -/
@[expose] instance instNonemptyRoundedSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    Nonempty (roundedSimplex ι) :=
  ⟨(roundedSimplexEquivStdSimplex ι).symm (Classical.arbitrary _)⟩

/-- Every nontrivial finite index type has a nontrivial rounded simplex. -/
@[expose] instance instNontrivialRoundedSimplex (ι : Type*) [Fintype ι] [Nontrivial ι] :
    Nontrivial (roundedSimplex ι) :=
  (roundedSimplexEquivStdSimplex ι).symm.injective.nontrivial

/-- The `0`-dimensional rounded simplex `roundedSimplex (Fin 1)` is the singleton `{fun _ ↦ 1}`. -/
theorem roundedSimplex_fin_one : roundedSimplex (Fin 1) = {fun _ ↦ (1 : ℝ)} := by
  ext u
  simp only [mem_roundedSimplex_iff, Set.mem_singleton_iff, Fin.sum_univ_one]
  constructor
  · rintro ⟨hu0, hsum⟩; funext i; fin_cases i
    have h1 : acampoEta (acampoEtaInv (u 0)) = acampoEta 1 := congrArg acampoEta hsum
    rwa [acampoEta_acampoEtaInv (hu0 0), acampoEta_one] at h1
  · rintro rfl; exact ⟨fun _ ↦ zero_le_one, acampoEtaInv_one⟩

/-- Concrete point in `roundedSimplex (Fin 1)`. -/
theorem const_one_mem_roundedSimplex_fin_one :
    (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ roundedSimplex (Fin 1) := by
  rw [roundedSimplex_fin_one]; rfl

/-- Concrete vertex `![1, 0]` lies in the open stratum `roundedSimplexOpen {0}` of
`roundedSimplex (Fin 2)`. -/
theorem vertex_zero_mem_roundedSimplexOpen_fin_two :
    (![1, 0] : Fin 2 → ℝ) ∈ roundedSimplexOpen ({0} : Set (Fin 2)) := by
  refine ⟨⟨Fin.forall_fin_two.mpr ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
  · simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp

/-- Concrete vertex `![0, 1]` lies in the open stratum `roundedSimplexOpen {1}` of
`roundedSimplex (Fin 2)`. -/
theorem vertex_one_mem_roundedSimplexOpen_fin_two :
    (![0, 1] : Fin 2 → ℝ) ∈ roundedSimplexOpen ({1} : Set (Fin 2)) := by
  refine ⟨⟨Fin.forall_fin_two.mpr ⟨le_rfl, zero_le_one⟩, ?_⟩, ?_⟩
  · simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp

/-- Concrete interior point `![η(1/2), η(1/2)]` lies in the top open stratum
`roundedSimplexOpen Set.univ` of `roundedSimplex (Fin 2)`. -/
theorem midpoint_mem_roundedSimplexOpen_fin_two :
    (![acampoEta (1 / 2), acampoEta (1 / 2)] : Fin 2 → ℝ) ∈
      roundedSimplexOpen (Set.univ : Set (Fin 2)) := by
  have hhalf_lt : (1 / 2 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hpos : 0 < acampoEta (1 / 2) := acampoEta_pos (by norm_num) hhalf_lt
  refine ⟨⟨Fin.forall_fin_two.mpr ⟨hpos.le, hpos.le⟩, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      acampoEtaInv_acampoEta (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf_lt]
    norm_num
  · intro i; fin_cases i <;> simpa using hpos

/-- Explicit nontriviality witness for `roundedSimplex (Fin 2)` using the two distinct vertices
`![1, 0]` and `![0, 1]`. -/
theorem nontrivial_roundedSimplex_fin_two : ∃ x y : roundedSimplex (Fin 2), x ≠ y := by
  refine ⟨⟨![1, 0], vertex_zero_mem_roundedSimplexOpen_fin_two.1⟩,
    ⟨![0, 1], vertex_one_mem_roundedSimplexOpen_fin_two.1⟩, ?_⟩
  intro h
  have h0 : (![1, 0] : Fin 2 → ℝ) 0 = (![0, 1] : Fin 2 → ℝ) 0 :=
    congrFun (congrArg Subtype.val h) 0
  norm_num at h0

/-- Negative membership witness on `[Nontrivial]` carrier `Fin 2 → ℝ`: the zero vector does not
belong to `roundedSimplex (Fin 2)`. -/
theorem zero_not_mem_roundedSimplex_fin_two : (0 : Fin 2 → ℝ) ∉ roundedSimplex (Fin 2) := by
  intro h; have hsum := h.2; simp at hsum

/-- Negative membership witness on `[Nontrivial]` carrier `Fin 2 → ℝ`: `![1, 1]` does not belong
to `roundedSimplex (Fin 2)`. -/
theorem ones_not_mem_roundedSimplex_fin_two : (![1, 1] : Fin 2 → ℝ) ∉ roundedSimplex (Fin 2) := by
  intro h; have hsum := h.2; simp [Fin.sum_univ_two] at hsum

end PaperLib.ACampoSpace
