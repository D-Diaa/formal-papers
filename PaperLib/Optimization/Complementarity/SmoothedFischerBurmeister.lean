module

public import PaperLib.Optimization.Complementarity.FischerBurmeister
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smoothed Fischer–Burmeister Complementarity Functions and Merit Functionals

This module develops the Kanzow (1996) / Chen–Chen–Kanzow (2000) smoothed Fischer–Burmeister
complementarity function `Complementarity.smoothedFischerBurmeister`, together with its vector lift
`Complementarity.smoothedFischerBurmeisterVec` and squared merit functional
`Complementarity.smoothedFischerBurmeisterMerit`, extending the unsmoothed theory in
`PaperLib/Optimization/Complementarity/FischerBurmeister.lean`:

1. **Scalar smoothed Fischer–Burmeister map**: definition
   `φ_μ(a, b) = √(a ^ 2 + b ^ 2 + 2 * μ) - (a + b)`, reduction to `fischerBurmeister` at `μ = 0`,
   symmetry, sign characterizations, exact positive-parameter root equivalence
   (`0 < a ∧ 0 < b ∧ a * b = μ`), uniform `√(2 * μ)` approximation to `fischerBurmeister`, and
   convergence as `μ → 0⁺`.
2. **Higher smoothness, exact derivatives, and global gradient Lipschitzness**: arbitrary-order
   `ContDiff ℝ n` regularity (including `C^ω` / `C^∞`) for `0 < μ`, exact Fréchet and partial
   derivative formulas (including the negated-argument complementarity form `(u, -g)`), strict
   derivative bounds in `(-2, 0)` (and `(0, 2)` for the negated second argument), global
   `(1 + √2)`-Lipschitz continuity of `φ_μ`, and global `(1 / √(2 * μ))`-Lipschitz continuity of
   `fderiv ℝ φ_μ` on `EuclideanSpace ℝ (Fin 2)`.
3. **Vector map and merit functional**: coordinatewise vector lift `smoothedFischerBurmeisterVec`
   with positive-parameter root characterization, explicit `ℓ²` error bound
   `√(Fintype.card ι * (2 * μ))`, and `Tendsto` convergence as `μ → 0⁺`; squared merit functional
   `smoothedFischerBurmeisterMerit` with nonnegativity, zero-merit equivalence, convergence as
   `μ → 0⁺`, and `ContDiff` / `HasFDerivAt` regularity on `EuclideanSpace ℝ ι` and `(ι → ℝ)`.
4. **Separation witnesses**: explicit `Fin 2` and scalar witnesses demonstrating positive-parameter
   interior roots (`(1, 1)` at `μ = 1`), exclusion of boundary roots (`(1, 0)` for `μ > 0`), and
   origin Fréchet differentiability contrast with `not_differentiableAt_fischerBurmeister_zero`.

## Main declarations

- Scalar map & approximation: `Complementarity.smoothedFischerBurmeister`,
  `Complementarity.smoothedFischerBurmeister_def`,
  `Complementarity.smoothedFischerBurmeister_zero_param`,
  `Complementarity.smoothedFischerBurmeister_comm`,
  `Complementarity.smoothedFischerBurmeister_zero_left`,
  `Complementarity.smoothedFischerBurmeister_zero_right`,
  `Complementarity.smoothedFischerBurmeister_zero_zero`,
  `Complementarity.smoothedFischerBurmeister_nonpos_of_nonneg_of_nonpos`,
  `Complementarity.smoothedFischerBurmeister_nonpos_of_nonneg_of_le_mul`,
  `Complementarity.smoothedFischerBurmeister_le_zero_iff`,
  `Complementarity.smoothedFischerBurmeister_lt_zero_iff`,
  `Complementarity.smoothedFischerBurmeister_nonneg_of_mul_le`,
  `Complementarity.smoothedFischerBurmeister_pos_of_nonpos_left`,
  `Complementarity.smoothedFischerBurmeister_pos_of_nonpos_right`,
  `Complementarity.smoothedFischerBurmeister_pos_iff`,
  `Complementarity.smoothedFischerBurmeister_eq_zero_iff_of_nonneg`,
  `Complementarity.smoothedFischerBurmeister_eq_zero_iff`,
  `Complementarity.smoothedFischerBurmeister_mono_param`,
  `Complementarity.fischerBurmeister_le_smoothedFischerBurmeister`,
  `Complementarity.smoothedFischerBurmeister_sub_fischerBurmeister_nonneg`,
  `Complementarity.smoothedFischerBurmeister_sub_fischerBurmeister_le`,
  `Complementarity.abs_smoothedFischerBurmeister_sub_fischerBurmeister_le`,
  `Complementarity.continuous_smoothedFischerBurmeister_triple`,
  `Complementarity.continuous_smoothedFischerBurmeister`,
  `Complementarity.tendsto_smoothedFischerBurmeister_nhds_zero`,
  `Complementarity.tendsto_smoothedFischerBurmeister_nhdsGT_zero`.
- Smoothness, derivatives, and Lipschitz bounds:
  `Complementarity.contDiffAt_smoothedFischerBurmeister_comp`,
  `Complementarity.contDiff_smoothedFischerBurmeister_comp`,
  `Complementarity.contDiff_smoothedFischerBurmeister_prod`,
  `Complementarity.contDiffAt_smoothedFischerBurmeister_prod`,
  `Complementarity.contDiff_smoothedFischerBurmeister_euclidean`,
  `Complementarity.contDiffAt_smoothedFischerBurmeister_euclidean`,
  `Complementarity.differentiable_smoothedFischerBurmeister_euclidean`,
  `Complementarity.contDiffAt_smoothedFischerBurmeister_triple`,
  `Complementarity.hasFDerivAt_smoothedFischerBurmeister_comp`,
  `Complementarity.hasFDerivAt_smoothedFischerBurmeister_neg_right_comp`,
  `Complementarity.hasDerivAt_smoothedFischerBurmeister_left`,
  `Complementarity.hasDerivAt_smoothedFischerBurmeister_right`,
  `Complementarity.deriv_smoothedFischerBurmeister_left`,
  `Complementarity.deriv_smoothedFischerBurmeister_right`,
  `Complementarity.hasDerivAt_smoothedFischerBurmeister_neg_right_left`,
  `Complementarity.hasDerivAt_smoothedFischerBurmeister_neg_right_right`,
  `Complementarity.hasFDerivAt_smoothedFischerBurmeister_prod`,
  `Complementarity.hasFDerivAt_smoothedFischerBurmeister_euclidean`,
  `Complementarity.fderiv_smoothedFischerBurmeister_euclidean`,
  `Complementarity.fderiv_smoothedFischerBurmeister_euclidean_apply`,
  `Complementarity.abs_div_sqrt_add_sq_lt_one`,
  `Complementarity.partial_smoothedFischerBurmeister_mem_Ioo`,
  `Complementarity.partial_smoothedFischerBurmeister_nonpos`,
  `Complementarity.neg_two_le_partial_smoothedFischerBurmeister`,
  `Complementarity.partial_smoothedFischerBurmeister_neg_right_mem_Ioo`,
  `Complementarity.lipschitzWith_smoothedFischerBurmeister_euclidean`,
  `Complementarity.norm_fderiv_smoothedFischerBurmeister_euclidean_sub_le`,
  `Complementarity.lipschitzWith_fderiv_smoothedFischerBurmeister_euclidean`,
  `Complementarity.lipschitzWith_fderiv_smoothedFischerBurmeister_prod`.
- Vector map & merit functional: `Complementarity.smoothedFischerBurmeisterVec`,
  `Complementarity.smoothedFischerBurmeisterVec_def`,
  `Complementarity.smoothedFischerBurmeisterVec_apply`,
  `Complementarity.smoothedFischerBurmeisterVec_zero_param`,
  `Complementarity.smoothedFischerBurmeisterVec_comm`,
  `Complementarity.smoothedFischerBurmeisterVec_eq_zero_iff`,
  `Complementarity.smoothedFischerBurmeisterVec_eq_zero_iff_of_nonneg`,
  `Complementarity.norm_smoothedFischerBurmeisterVec_sub_fischerBurmeisterVec_le`,
  `Complementarity.norm_smoothedFischerBurmeisterVec_const_sub_fischerBurmeisterVec_le`,
  `Complementarity.tendsto_smoothedFischerBurmeisterVec_nhdsGT_zero`,
  `Complementarity.tendsto_smoothedFischerBurmeisterVec_euclidean_nhdsGT_zero`,
  `Complementarity.contDiffAt_smoothedFischerBurmeisterVec_euclidean`,
  `Complementarity.contDiff_smoothedFischerBurmeisterVec_euclidean`,
  `Complementarity.smoothedFischerBurmeisterMerit`,
  `Complementarity.smoothedFischerBurmeisterMerit_def`,
  `Complementarity.smoothedFischerBurmeisterMerit_zero_param`,
  `Complementarity.smoothedFischerBurmeisterMerit_nonneg`,
  `Complementarity.smoothedFischerBurmeisterMerit_eq_zero_iff`,
  `Complementarity.smoothedFischerBurmeisterMerit_eq_zero_iff_of_nonneg`,
  `Complementarity.tendsto_smoothedFischerBurmeisterMerit_nhdsGT_zero`,
  `Complementarity.contDiffAt_smoothedFischerBurmeisterMerit_euclidean`,
  `Complementarity.contDiff_smoothedFischerBurmeisterMerit_euclidean`,
  `Complementarity.contDiffAt_smoothedFischerBurmeisterMerit`,
  `Complementarity.contDiff_smoothedFischerBurmeisterMerit`,
  `Complementarity.hasFDerivAt_smoothedFischerBurmeisterMerit_euclidean`,
  `Complementarity.differentiable_smoothedFischerBurmeisterMerit_euclidean`.
- Separation witnesses: `Complementarity.smoothedFischerBurmeister_root_separation_witness`,
  `Complementarity.smoothedFischerBurmeister_differentiability_separation_zero`,
  `Complementarity.smoothedFischerBurmeisterMerit_fin_two_witness`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Complementarity

/-! ### Scalar smoothed Fischer–Burmeister function and uniform approximation -/

section SmoothedFischerBurmeisterScalar

/-- The scalar **smoothed Fischer–Burmeister function**
`φ_μ(a, b) = √(a ^ 2 + b ^ 2 + 2 * μ) - (a + b)`, reducing to `Complementarity.fischerBurmeister`
at `μ = 0` and characterizing the interior complementarity hyperbola `a * b = μ`, `a > 0`, `b > 0`
for `μ > 0`. -/
noncomputable def smoothedFischerBurmeister (μ a b : ℝ) : ℝ :=
  √(a ^ 2 + b ^ 2 + 2 * μ) - (a + b)

/-- Definitional expansion of `Complementarity.smoothedFischerBurmeister`. -/
theorem smoothedFischerBurmeister_def (μ a b : ℝ) :
    smoothedFischerBurmeister μ a b = √(a ^ 2 + b ^ 2 + 2 * μ) - (a + b) := rfl

/-- At parameter `μ = 0`, `Complementarity.smoothedFischerBurmeister` coincides with
`Complementarity.fischerBurmeister`. -/
@[simp]
theorem smoothedFischerBurmeister_zero_param (a b : ℝ) :
    smoothedFischerBurmeister 0 a b = fischerBurmeister a b := by
  simp [smoothedFischerBurmeister_def, fischerBurmeister_def]

/-- Symmetry of `Complementarity.smoothedFischerBurmeister` in its last two arguments. -/
theorem smoothedFischerBurmeister_comm (μ a b : ℝ) :
    smoothedFischerBurmeister μ a b = smoothedFischerBurmeister μ b a := by
  simp only [smoothedFischerBurmeister_def]
  ring_nf

/-- Left-zero evaluation of `Complementarity.smoothedFischerBurmeister`. -/
theorem smoothedFischerBurmeister_zero_left (μ b : ℝ) :
    smoothedFischerBurmeister μ 0 b = √(b ^ 2 + 2 * μ) - b := by
  simp [smoothedFischerBurmeister_def]

/-- Right-zero evaluation of `Complementarity.smoothedFischerBurmeister`. -/
theorem smoothedFischerBurmeister_zero_right (μ a : ℝ) :
    smoothedFischerBurmeister μ a 0 = √(a ^ 2 + 2 * μ) - a := by
  simp [smoothedFischerBurmeister_def]

/-- Origin evaluation of `Complementarity.smoothedFischerBurmeister`. -/
theorem smoothedFischerBurmeister_zero_zero (μ : ℝ) :
    smoothedFischerBurmeister μ 0 0 = √(2 * μ) := by
  simp [smoothedFischerBurmeister_def]

/-- On the nonnegative quadrant `0 ≤ a`, `0 ≤ b`, if `μ ≤ a * b` then
`Complementarity.smoothedFischerBurmeister μ a b ≤ 0`. -/
theorem smoothedFischerBurmeister_nonpos_of_nonneg_of_le_mul {μ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : μ ≤ a * b) :
    smoothedFischerBurmeister μ a b ≤ 0 := by
  rw [smoothedFischerBurmeister_def, sub_nonpos]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg ha hb, by nlinarith⟩

/-- On the nonnegative quadrant `0 ≤ a`, `0 ≤ b`, for any nonpositive parameter `μ ≤ 0`,
`Complementarity.smoothedFischerBurmeister μ a b ≤ 0`. -/
theorem smoothedFischerBurmeister_nonpos_of_nonneg_of_nonpos {μ a b : ℝ}
    (hμ : μ ≤ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    smoothedFischerBurmeister μ a b ≤ 0 :=
  smoothedFischerBurmeister_nonpos_of_nonneg_of_le_mul ha hb (hμ.trans (mul_nonneg ha hb))

/-- Exact nonpositivity characterization for `0 < μ`: `smoothedFischerBurmeister μ a b ≤ 0` if and
only if `0 < a`, `0 < b`, and `μ ≤ a * b`. -/
theorem smoothedFischerBurmeister_le_zero_iff {μ a b : ℝ} (hμ : 0 < μ) :
    smoothedFischerBurmeister μ a b ≤ 0 ↔ 0 < a ∧ 0 < b ∧ μ ≤ a * b := by
  rw [smoothedFischerBurmeister_def, sub_nonpos]
  constructor
  · intro hle
    have hrad : 0 < a ^ 2 + b ^ 2 + 2 * μ := by positivity
    have hsum : 0 < a + b := (Real.sqrt_pos.mpr hrad).trans_le hle
    have hsq : a ^ 2 + b ^ 2 + 2 * μ ≤ (a + b) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt hrad.le] at this
    have hmul : μ ≤ a * b := by linarith
    have hab_pos : 0 < a * b := hμ.trans_le hmul
    by_cases ha : 0 < a
    · by_cases hb : 0 < b
      · exact ⟨ha, hb, hmul⟩
      · push Not at hb
        have : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hb
        linarith
    · push Not at ha
      by_cases hb : 0 ≤ b
      · have : a * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hb
        linarith
      · push Not at hb
        linarith
  · rintro ⟨ha, hb, hmul⟩
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- Exact strict-negativity characterization for `0 < μ`: `smoothedFischerBurmeister μ a b < 0` if
and only if `0 < a`, `0 < b`, and `μ < a * b`. -/
theorem smoothedFischerBurmeister_lt_zero_iff {μ a b : ℝ} (hμ : 0 < μ) :
    smoothedFischerBurmeister μ a b < 0 ↔ 0 < a ∧ 0 < b ∧ μ < a * b := by
  rw [smoothedFischerBurmeister_def, sub_lt_zero]
  constructor
  · intro hlt
    have hrad : 0 < a ^ 2 + b ^ 2 + 2 * μ := by positivity
    have hsum : 0 < a + b := (Real.sqrt_pos.mpr hrad).trans hlt
    have hsq : a ^ 2 + b ^ 2 + 2 * μ < (a + b) ^ 2 := by
      have := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hrad.le] at this
    have hmul : μ < a * b := by linarith
    have hab_pos : 0 < a * b := hμ.trans hmul
    by_cases ha : 0 < a
    · by_cases hb : 0 < b
      · exact ⟨ha, hb, hmul⟩
      · push Not at hb
        have : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hb
        linarith
    · push Not at ha
      by_cases hb : 0 ≤ b
      · have : a * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hb
        linarith
      · push Not at hb
        linarith
  · rintro ⟨ha, hb, hmul⟩
    exact Real.sqrt_lt' (by linarith) |>.mpr (by nlinarith)

/-- Whenever `a * b ≤ μ`, `Complementarity.smoothedFischerBurmeister μ a b ≥ 0`. -/
theorem smoothedFischerBurmeister_nonneg_of_mul_le {μ a b : ℝ} (hab : a * b ≤ μ) :
    0 ≤ smoothedFischerBurmeister μ a b := by
  rw [smoothedFischerBurmeister_def, sub_nonneg]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- For `0 < μ`, `a ≤ 0` guarantees strict positivity of
`Complementarity.smoothedFischerBurmeister μ a b`. -/
theorem smoothedFischerBurmeister_pos_of_nonpos_left {μ a b : ℝ} (hμ : 0 < μ) (ha : a ≤ 0) :
    0 < smoothedFischerBurmeister μ a b := by
  rw [smoothedFischerBurmeister_def, sub_pos]
  rcases le_or_gt b 0 with hb | hb
  · exact lt_of_le_of_lt (add_nonpos ha hb) (Real.sqrt_pos.mpr (by positivity))
  · exact Real.lt_sqrt_of_sq_lt <| by nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hb.le]

/-- For `0 < μ`, `b ≤ 0` guarantees strict positivity of
`Complementarity.smoothedFischerBurmeister μ a b`. -/
theorem smoothedFischerBurmeister_pos_of_nonpos_right {μ a b : ℝ} (hμ : 0 < μ) (hb : b ≤ 0) :
    0 < smoothedFischerBurmeister μ a b := by
  rw [smoothedFischerBurmeister_comm]
  exact smoothedFischerBurmeister_pos_of_nonpos_left hμ hb

/-- Exact strict-positivity characterization for `0 < μ`:
`0 < smoothedFischerBurmeister μ a b` if and only if `a ≤ 0 ∨ b ≤ 0 ∨ a * b < μ`. -/
theorem smoothedFischerBurmeister_pos_iff {μ a b : ℝ} (hμ : 0 < μ) :
    0 < smoothedFischerBurmeister μ a b ↔ a ≤ 0 ∨ b ≤ 0 ∨ a * b < μ := by
  rw [← not_le, smoothedFischerBurmeister_le_zero_iff hμ]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    exact h ⟨hnot.1, hnot.2.1, hnot.2.2⟩
  · rintro (ha | hb | hab) ⟨ha', hb', hle⟩ <;> linarith

/-- Nonnegative-parameter zero-locus equivalence: for `0 ≤ μ`,
`smoothedFischerBurmeister μ a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = μ`. -/
theorem smoothedFischerBurmeister_eq_zero_iff_of_nonneg {μ a b : ℝ} (hμ : 0 ≤ μ) :
    smoothedFischerBurmeister μ a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = μ := by
  rw [smoothedFischerBurmeister_def, sub_eq_zero]
  constructor
  · intro heq
    have hsum_nn : 0 ≤ a + b := heq ▸ Real.sqrt_nonneg _
    have hsq : a ^ 2 + b ^ 2 + 2 * μ = (a + b) ^ 2 := by
      calc a ^ 2 + b ^ 2 + 2 * μ
          = √(a ^ 2 + b ^ 2 + 2 * μ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ = (a + b) ^ 2 := by rw [heq]
    have hab : a * b = μ := by linarith
    have hab_nn : 0 ≤ a * b := hab.symm ▸ hμ
    by_cases ha : 0 ≤ a
    · rcases ha.eq_or_lt with rfl | ha_pos
      · exact ⟨le_rfl, by simpa using hsum_nn, hab⟩
      · exact ⟨ha, (mul_nonneg_iff_of_pos_left ha_pos).mp hab_nn, hab⟩
    · push Not at ha
      have hb : b ≤ 0 := nonpos_of_mul_nonneg_right hab_nn ha
      linarith
  · rintro ⟨ha, hb, hab⟩
    have hsq : a ^ 2 + b ^ 2 + 2 * μ = (a + b) ^ 2 := by linear_combination -2 * hab
    rw [hsq, Real.sqrt_sq (add_nonneg ha hb)]

/-- **Positive-parameter smoothed Fischer–Burmeister root equivalence**: for `0 < μ`,
`smoothedFischerBurmeister μ a b = 0` if and only if `0 < a`, `0 < b`, and `a * b = μ`. -/
theorem smoothedFischerBurmeister_eq_zero_iff {μ a b : ℝ} (hμ : 0 < μ) :
    smoothedFischerBurmeister μ a b = 0 ↔ 0 < a ∧ 0 < b ∧ a * b = μ := by
  rw [smoothedFischerBurmeister_eq_zero_iff_of_nonneg hμ.le]
  refine ⟨fun ⟨ha, hb, hab⟩ ↦ ?_, fun ⟨ha, hb, hab⟩ ↦ ⟨ha.le, hb.le, hab⟩⟩
  refine ⟨lt_of_le_of_ne ha fun h0 ↦ ?_, lt_of_le_of_ne hb fun h0 ↦ ?_, hab⟩
  · subst h0; simp at hab; linarith
  · subst h0; simp at hab; linarith

/-- Monotonicity of `Complementarity.smoothedFischerBurmeister` in the smoothing parameter `μ`. -/
theorem smoothedFischerBurmeister_mono_param {μ₁ μ₂ a b : ℝ} (hμ : μ₁ ≤ μ₂) :
    smoothedFischerBurmeister μ₁ a b ≤ smoothedFischerBurmeister μ₂ a b := by
  simp only [smoothedFischerBurmeister_def]
  gcongr

/-- Lower bound by the unsmoothed Fischer–Burmeister function for `0 ≤ μ`. -/
theorem fischerBurmeister_le_smoothedFischerBurmeister {μ a b : ℝ} (hμ : 0 ≤ μ) :
    fischerBurmeister a b ≤ smoothedFischerBurmeister μ a b := by
  rw [← smoothedFischerBurmeister_zero_param]
  exact smoothedFischerBurmeister_mono_param hμ

/-- Nonnegativity of `smoothedFischerBurmeister μ a b - fischerBurmeister a b` for `0 ≤ μ`. -/
theorem smoothedFischerBurmeister_sub_fischerBurmeister_nonneg {μ a b : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ smoothedFischerBurmeister μ a b - fischerBurmeister a b :=
  sub_nonneg.mpr (fischerBurmeister_le_smoothedFischerBurmeister hμ)

/-- Uniform upper bound `smoothedFischerBurmeister μ a b - fischerBurmeister a b ≤ √(2 * μ)` for
`0 ≤ μ`. -/
theorem smoothedFischerBurmeister_sub_fischerBurmeister_le {μ a b : ℝ} (hμ : 0 ≤ μ) :
    smoothedFischerBurmeister μ a b - fischerBurmeister a b ≤ √(2 * μ) := by
  rw [smoothedFischerBurmeister_def, fischerBurmeister_def]
  have hdiff :
      (√(a ^ 2 + b ^ 2 + 2 * μ) - (a + b)) - (√(a ^ 2 + b ^ 2) - (a + b)) =
        √(a ^ 2 + b ^ 2 + 2 * μ) - √(a ^ 2 + b ^ 2) := by ring
  rw [hdiff, sub_le_iff_le_add]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hmul : 0 ≤ 2 * √(a ^ 2 + b ^ 2) * √(2 * μ) := by positivity
  linarith

/-- **Uniform approximation error bound**: for `0 ≤ μ` and all `a, b : ℝ`,
`|smoothedFischerBurmeister μ a b - fischerBurmeister a b| ≤ √(2 * μ)`. -/
theorem abs_smoothedFischerBurmeister_sub_fischerBurmeister_le {μ a b : ℝ} (hμ : 0 ≤ μ) :
    |smoothedFischerBurmeister μ a b - fischerBurmeister a b| ≤ √(2 * μ) := by
  rw [abs_of_nonneg (smoothedFischerBurmeister_sub_fischerBurmeister_nonneg hμ)]
  exact smoothedFischerBurmeister_sub_fischerBurmeister_le hμ

/-- Joint continuity of `(μ, a, b) ↦ smoothedFischerBurmeister μ a b` on `ℝ × ℝ × ℝ`. -/
theorem continuous_smoothedFischerBurmeister_triple :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ smoothedFischerBurmeister p.1 p.2.1 p.2.2) :=
  ((((continuous_snd.fst.pow 2).add (continuous_snd.snd.pow 2)).add
    (continuous_const.mul continuous_fst)).sqrt).sub
    (continuous_snd.fst.add continuous_snd.snd)

/-- Joint continuity of `(a, b) ↦ smoothedFischerBurmeister μ a b` on `ℝ × ℝ`. -/
theorem continuous_smoothedFischerBurmeister (μ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ smoothedFischerBurmeister μ p.1 p.2) :=
  continuous_smoothedFischerBurmeister_triple.comp (continuous_const.prodMk continuous_id)

/-- Two-sided convergence of `smoothedFischerBurmeister μ a b` to `fischerBurmeister a b` as
`μ → 0`. -/
theorem tendsto_smoothedFischerBurmeister_nhds_zero (a b : ℝ) :
    Tendsto (fun μ : ℝ ↦ smoothedFischerBurmeister μ a b) (𝓝 0) (𝓝 (fischerBurmeister a b)) := by
  have hcont : Continuous (fun μ : ℝ ↦ smoothedFischerBurmeister μ a b) :=
    continuous_smoothedFischerBurmeister_triple.comp
      (continuous_id.prodMk (continuous_const (y := (a, b))))
  simpa [smoothedFischerBurmeister_zero_param] using hcont.continuousAt.tendsto (x := (0 : ℝ))

/-- Right-hand convergence of `smoothedFischerBurmeister μ a b` to `fischerBurmeister a b` as
`μ → 0⁺`. -/
theorem tendsto_smoothedFischerBurmeister_nhdsGT_zero (a b : ℝ) :
    Tendsto (fun μ : ℝ ↦ smoothedFischerBurmeister μ a b) (𝓝[>] 0)
      (𝓝 (fischerBurmeister a b)) :=
  (tendsto_smoothedFischerBurmeister_nhds_zero a b).mono_left nhdsWithin_le_nhds

end SmoothedFischerBurmeisterScalar

/-! ### Smoothness, exact derivatives, and global gradient Lipschitzness -/

section SmoothedFischerBurmeisterCalculus

private lemma rad_pos_of_param_pos {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    0 < a ^ 2 + b ^ 2 + 2 * μ := by positivity

private lemma rad_ne_zero_of_param_pos {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    a ^ 2 + b ^ 2 + 2 * μ ≠ 0 :=
  (rad_pos_of_param_pos hμ a b).ne'

/-- Arbitrary-order local smoothness (`ContDiffAt ℝ n`) of
`y ↦ smoothedFischerBurmeister μ (u y) (v y)` whenever `0 < μ` and `u, v : E → ℝ` are
`ContDiffAt ℝ n` at `x`. -/
theorem contDiffAt_smoothedFischerBurmeister_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} (hμ : 0 < μ) {n : WithTop ℕ∞} {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y ↦ smoothedFischerBurmeister μ (u y) (v y)) x := by
  have hrad : ContDiffAt ℝ n (fun y ↦ u y ^ 2 + v y ^ 2 + 2 * μ) x :=
    ((hu.pow 2).add (hv.pow 2)).add contDiffAt_const
  exact (hrad.sqrt (rad_ne_zero_of_param_pos hμ (u x) (v x))).sub (hu.add hv)

/-- Arbitrary-order global smoothness (`ContDiff ℝ n`) of
`y ↦ smoothedFischerBurmeister μ (u y) (v y)` whenever `0 < μ` and `u, v : E → ℝ` are
`ContDiff ℝ n`. -/
theorem contDiff_smoothedFischerBurmeister_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} (hμ : 0 < μ) {n : WithTop ℕ∞} {u v : E → ℝ}
    (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun y ↦ smoothedFischerBurmeister μ (u y) (v y)) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_smoothedFischerBurmeister_comp hμ hu.contDiffAt hv.contDiffAt

/-- For `0 < μ`, `(p : ℝ × ℝ) ↦ smoothedFischerBurmeister μ p.1 p.2` is globally `ContDiff ℝ n` for
every `n : WithTop ℕ∞` (in particular `C^ω` and `C^∞`). -/
theorem contDiff_smoothedFischerBurmeister_prod {μ : ℝ} (hμ : 0 < μ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ smoothedFischerBurmeister μ p.1 p.2) :=
  contDiff_smoothedFischerBurmeister_comp hμ contDiff_fst contDiff_snd

/-- Local smoothness (`ContDiffAt ℝ n`) of `(p : ℝ × ℝ) ↦ smoothedFischerBurmeister μ p.1 p.2` for
`0 < μ`. -/
theorem contDiffAt_smoothedFischerBurmeister_prod {μ : ℝ} (hμ : 0 < μ) {n : WithTop ℕ∞}
    (p : ℝ × ℝ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ smoothedFischerBurmeister μ q.1 q.2) p :=
  (contDiff_smoothedFischerBurmeister_prod hμ).contDiffAt

/-- For `0 < μ`, `p ↦ smoothedFischerBurmeister μ (p 0) (p 1)` on `EuclideanSpace ℝ (Fin 2)` is
globally `ContDiff ℝ n` for every `n : WithTop ℕ∞` (in particular `C^ω` and `C^∞`). -/
theorem contDiff_smoothedFischerBurmeister_euclidean {μ : ℝ} (hμ : 0 < μ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ smoothedFischerBurmeister μ (p 0) (p 1)) :=
  contDiff_smoothedFischerBurmeister_comp hμ
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

/-- Local smoothness (`ContDiffAt ℝ n`) of `p ↦ smoothedFischerBurmeister μ (p 0) (p 1)` on
`EuclideanSpace ℝ (Fin 2)` for `0 < μ`. -/
theorem contDiffAt_smoothedFischerBurmeister_euclidean {μ : ℝ} (hμ : 0 < μ) {n : WithTop ℕ∞}
    (p : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ n
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ smoothedFischerBurmeister μ (q 0) (q 1)) p :=
  (contDiff_smoothedFischerBurmeister_euclidean hμ).contDiffAt

/-- Global Fréchet differentiability of `p ↦ smoothedFischerBurmeister μ (p 0) (p 1)` on
`EuclideanSpace ℝ (Fin 2)` for `0 < μ`. -/
theorem differentiable_smoothedFischerBurmeister_euclidean {μ : ℝ} (hμ : 0 < μ) :
    Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ smoothedFischerBurmeister μ (p 0) (p 1)) :=
  (contDiff_smoothedFischerBurmeister_euclidean (n := 1) hμ).differentiable one_ne_zero

/-- Joint local `ContDiffAt ℝ n` smoothness of `(μ, a, b) ↦ smoothedFischerBurmeister μ a b` at any
triple where `a ^ 2 + b ^ 2 + 2 * μ > 0` (in particular whenever `0 < μ`, or `0 ≤ μ` and
`(a, b) ≠ 0`). -/
theorem contDiffAt_smoothedFischerBurmeister_triple {μ a b : ℝ}
    (hpos : 0 < a ^ 2 + b ^ 2 + 2 * μ) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ smoothedFischerBurmeister p.1 p.2.1 p.2.2) (μ, a, b) := by
  have h1 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.1) (μ, a, b) := contDiffAt_fst
  have h2 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (μ, a, b) :=
    contDiffAt_fst.comp _ contDiffAt_snd
  have h3 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (μ, a, b) :=
    contDiffAt_snd.comp _ contDiffAt_snd
  have hrad : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.2.1 ^ 2 + p.2.2 ^ 2 + 2 * p.1) (μ, a, b) :=
    ((h2.pow 2).add (h3.pow 2)).add (contDiffAt_const.mul h1)
  exact (hrad.sqrt hpos.ne').sub (h2.add h3)

/-- Exact Fréchet derivative chain-rule formula for `y ↦ smoothedFischerBurmeister μ (u y) (v y)`
when `0 < μ`:
`((u x) / √((u x)^2 + (v x)^2 + 2μ) - 1) • u' + ((v x) / √((u x)^2 + (v x)^2 + 2μ) - 1) • v'`. -/
theorem hasFDerivAt_smoothedFischerBurmeister_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} (hμ : 0 < μ) {u v : E → ℝ} {u' v' : E →L[ℝ] ℝ} {x : E}
    (hu : HasFDerivAt u u' x) (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun y ↦ smoothedFischerBurmeister μ (u y) (v y))
      ((u x / √((u x) ^ 2 + (v x) ^ 2 + 2 * μ) - 1) • u' +
        (v x / √((u x) ^ 2 + (v x) ^ 2 + 2 * μ) - 1) • v') x := by
  have hu2 : HasFDerivAt (fun y ↦ u y ^ 2) ((2 * u x) • u') x := by
    simpa [pow_one, mul_smul] using hu.pow 2
  have hv2 : HasFDerivAt (fun y ↦ v y ^ 2) ((2 * v x) • v') x := by
    simpa [pow_one, mul_smul] using hv.pow 2
  have hrad : HasFDerivAt (fun y ↦ u y ^ 2 + v y ^ 2 + 2 * μ)
      ((2 * u x) • u' + (2 * v x) • v') x :=
    (hu2.fun_add hv2).add_const (2 * μ)
  have hsqrt : HasFDerivAt (fun y ↦ √(u y ^ 2 + v y ^ 2 + 2 * μ))
      ((1 / (2 * √(u x ^ 2 + v x ^ 2 + 2 * μ))) • ((2 * u x) • u' + (2 * v x) • v')) x :=
    hrad.sqrt (rad_ne_zero_of_param_pos hμ (u x) (v x))
  have hraw : HasFDerivAt (fun y ↦ √(u y ^ 2 + v y ^ 2 + 2 * μ) - (u y + v y))
      ((1 / (2 * √(u x ^ 2 + v x ^ 2 + 2 * μ))) • ((2 * u x) • u' + (2 * v x) • v') -
        (u' + v')) x :=
    hsqrt.fun_sub (hu.fun_add hv)
  have hr_ne : √(u x ^ 2 + v x ^ 2 + 2 * μ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (rad_pos_of_param_pos hμ (u x) (v x))
  have hlin :
      (1 / (2 * √(u x ^ 2 + v x ^ 2 + 2 * μ))) • ((2 * u x) • u' + (2 * v x) • v') - (u' + v') =
        (u x / √(u x ^ 2 + v x ^ 2 + 2 * μ) - 1) • u' +
          (v x / √(u x ^ 2 + v x ^ 2 + 2 * μ) - 1) • v' := by
    ext h
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    field_simp [hr_ne]
    ring
  rw [hlin] at hraw
  exact hraw

/-- Exact Fréchet derivative chain-rule formula for the negated-argument complementarity map
`y ↦ smoothedFischerBurmeister μ (u y) (-g y)` when `0 < μ`:
`((u x) / √((u x)^2 + (g x)^2 + 2μ) - 1) • u' + ((g x) / √((u x)^2 + (g x)^2 + 2μ) + 1) • g'`. -/
theorem hasFDerivAt_smoothedFischerBurmeister_neg_right_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} (hμ : 0 < μ) {u g : E → ℝ} {u' g' : E →L[ℝ] ℝ} {x : E}
    (hu : HasFDerivAt u u' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ smoothedFischerBurmeister μ (u y) (-g y))
      ((u x / √((u x) ^ 2 + (g x) ^ 2 + 2 * μ) - 1) • u' +
        (g x / √((u x) ^ 2 + (g x) ^ 2 + 2 * μ) + 1) • g') x := by
  have hraw := hasFDerivAt_smoothedFischerBurmeister_comp hμ hu hg.fun_neg
  have hlin :
      (u x / √(u x ^ 2 + (-g x) ^ 2 + 2 * μ) - 1) • u' +
          (-g x / √(u x ^ 2 + (-g x) ^ 2 + 2 * μ) - 1) • (-g') =
        (u x / √(u x ^ 2 + g x ^ 2 + 2 * μ) - 1) • u' +
          (g x / √(u x ^ 2 + g x ^ 2 + 2 * μ) + 1) • g' := by
    ext h
    simp only [add_apply, smul_apply, neg_apply, neg_sq, smul_eq_mul]
    ring
  rw [hlin] at hraw
  exact hraw

/-- Exact partial derivative of `a ↦ smoothedFischerBurmeister μ a b` for `0 < μ`. -/
theorem hasDerivAt_smoothedFischerBurmeister_left {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    HasDerivAt (fun t ↦ smoothedFischerBurmeister μ t b)
      (a / √(a ^ 2 + b ^ 2 + 2 * μ) - 1) a := by
  have h := (hasFDerivAt_smoothedFischerBurmeister_comp hμ (hasDerivAt_id a).hasFDerivAt
    (hasDerivAt_const a b).hasFDerivAt).hasDerivAt
  simpa using h

/-- Exact partial derivative of `b ↦ smoothedFischerBurmeister μ a b` for `0 < μ`. -/
theorem hasDerivAt_smoothedFischerBurmeister_right {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    HasDerivAt (fun t ↦ smoothedFischerBurmeister μ a t)
      (b / √(a ^ 2 + b ^ 2 + 2 * μ) - 1) b := by
  have h := (hasFDerivAt_smoothedFischerBurmeister_comp hμ (hasDerivAt_const b a).hasFDerivAt
    (hasDerivAt_id b).hasFDerivAt).hasDerivAt
  simpa using h

/-- `deriv` evaluation for `a ↦ smoothedFischerBurmeister μ a b` when `0 < μ`. -/
theorem deriv_smoothedFischerBurmeister_left {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    deriv (fun t ↦ smoothedFischerBurmeister μ t b) a = a / √(a ^ 2 + b ^ 2 + 2 * μ) - 1 :=
  (hasDerivAt_smoothedFischerBurmeister_left hμ a b).deriv

/-- `deriv` evaluation for `b ↦ smoothedFischerBurmeister μ a b` when `0 < μ`. -/
theorem deriv_smoothedFischerBurmeister_right {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    deriv (fun t ↦ smoothedFischerBurmeister μ a t) b = b / √(a ^ 2 + b ^ 2 + 2 * μ) - 1 :=
  (hasDerivAt_smoothedFischerBurmeister_right hμ a b).deriv

/-- Exact partial derivative of `u ↦ smoothedFischerBurmeister μ u (-g)` for `0 < μ`. -/
theorem hasDerivAt_smoothedFischerBurmeister_neg_right_left {μ : ℝ} (hμ : 0 < μ) (u g : ℝ) :
    HasDerivAt (fun t ↦ smoothedFischerBurmeister μ t (-g))
      (u / √(u ^ 2 + g ^ 2 + 2 * μ) - 1) u := by
  simpa using hasDerivAt_smoothedFischerBurmeister_left hμ u (-g)

/-- Exact partial derivative of `g ↦ smoothedFischerBurmeister μ u (-g)` for `0 < μ`:
`g / √(u ^ 2 + g ^ 2 + 2 * μ) + 1`. -/
theorem hasDerivAt_smoothedFischerBurmeister_neg_right_right {μ : ℝ} (hμ : 0 < μ) (u g : ℝ) :
    HasDerivAt (fun t ↦ smoothedFischerBurmeister μ u (-t))
      (g / √(u ^ 2 + g ^ 2 + 2 * μ) + 1) g := by
  have h := (hasFDerivAt_smoothedFischerBurmeister_neg_right_comp hμ
    (hasDerivAt_const g u).hasFDerivAt (hasDerivAt_id g).hasFDerivAt).hasDerivAt
  simpa using h

/-- Exact Fréchet derivative of `(a, b) ↦ smoothedFischerBurmeister μ a b` on `ℝ × ℝ` for
`0 < μ`. -/
theorem hasFDerivAt_smoothedFischerBurmeister_prod {μ : ℝ} (hμ : 0 < μ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ smoothedFischerBurmeister μ q.1 q.2)
      ((p.1 / √(p.1 ^ 2 + p.2 ^ 2 + 2 * μ) - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.2 / √(p.1 ^ 2 + p.2 ^ 2 + 2 * μ) - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  hasFDerivAt_smoothedFischerBurmeister_comp hμ hasFDerivAt_fst hasFDerivAt_snd

/-- Exact Fréchet derivative of `q ↦ smoothedFischerBurmeister μ (q 0) (q 1)` on
`EuclideanSpace ℝ (Fin 2)` for `0 < μ`. -/
theorem hasFDerivAt_smoothedFischerBurmeister_euclidean {μ : ℝ} (hμ : 0 < μ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ smoothedFischerBurmeister μ (q 0) (q 1))
      ((p 0 / √((p 0) ^ 2 + (p 1) ^ 2 + 2 * μ) - 1) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (p 1 / √((p 0) ^ 2 + (p 1) ^ 2 + 2 * μ) - 1) •
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) p :=
  hasFDerivAt_smoothedFischerBurmeister_comp hμ
    (PiLp.hasFDerivAt_apply 2 p 0) (PiLp.hasFDerivAt_apply 2 p 1)

/-- Closed-form `fderiv` of `q ↦ smoothedFischerBurmeister μ (q 0) (q 1)` on
`EuclideanSpace ℝ (Fin 2)` for `0 < μ`. -/
theorem fderiv_smoothedFischerBurmeister_euclidean {μ : ℝ} (hμ : 0 < μ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ smoothedFischerBurmeister μ (q 0) (q 1)) p =
      (p 0 / √((p 0) ^ 2 + (p 1) ^ 2 + 2 * μ) - 1) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (p 1 / √((p 0) ^ 2 + (p 1) ^ 2 + 2 * μ) - 1) •
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
  (hasFDerivAt_smoothedFischerBurmeister_euclidean hμ p).fderiv

/-- Directional derivative evaluation of `fderiv` for `smoothedFischerBurmeister` on
`EuclideanSpace ℝ (Fin 2)` when `0 < μ`. -/
theorem fderiv_smoothedFischerBurmeister_euclidean_apply {μ : ℝ} (hμ : 0 < μ)
    (p h : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ smoothedFischerBurmeister μ (q 0) (q 1)) p h =
      (p 0 / √((p 0) ^ 2 + (p 1) ^ 2 + 2 * μ) - 1) * h 0 +
        (p 1 / √((p 0) ^ 2 + (p 1) ^ 2 + 2 * μ) - 1) * h 1 := by
  rw [fderiv_smoothedFischerBurmeister_euclidean hμ p]
  simp

/-- Strict unit bound `|a / √(a ^ 2 + b ^ 2 + 2 * μ)| < 1` for `0 < μ`. -/
theorem abs_div_sqrt_add_sq_lt_one {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    |a / √(a ^ 2 + b ^ 2 + 2 * μ)| < 1 := by
  have hr_pos : 0 < √(a ^ 2 + b ^ 2 + 2 * μ) :=
    Real.sqrt_pos.mpr (rad_pos_of_param_pos hμ a b)
  rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith [sq_nonneg b])

/-- Open-interval partial derivative bound `a / √(a ^ 2 + b ^ 2 + 2 * μ) - 1 ∈ Set.Ioo (-2) 0` for
`0 < μ`. -/
theorem partial_smoothedFischerBurmeister_mem_Ioo {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    a / √(a ^ 2 + b ^ 2 + 2 * μ) - 1 ∈ Set.Ioo (-2 : ℝ) 0 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (abs_div_sqrt_add_sq_lt_one hμ a b)
  exact ⟨by linarith, by linarith⟩

/-- Nonpositivity of the partial derivative `a / √(a ^ 2 + b ^ 2 + 2 * μ) - 1 ≤ 0` for `0 < μ`. -/
theorem partial_smoothedFischerBurmeister_nonpos {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    a / √(a ^ 2 + b ^ 2 + 2 * μ) - 1 ≤ 0 :=
  (partial_smoothedFischerBurmeister_mem_Ioo hμ a b).2.le

/-- Lower bound `-2 ≤ a / √(a ^ 2 + b ^ 2 + 2 * μ) - 1` for `0 < μ`. -/
theorem neg_two_le_partial_smoothedFischerBurmeister {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    -2 ≤ a / √(a ^ 2 + b ^ 2 + 2 * μ) - 1 :=
  (partial_smoothedFischerBurmeister_mem_Ioo hμ a b).1.le

/-- Open-interval partial derivative bound for the negated second argument:
`g / √(u ^ 2 + g ^ 2 + 2 * μ) + 1 ∈ Set.Ioo 0 2` for `0 < μ`. -/
theorem partial_smoothedFischerBurmeister_neg_right_mem_Ioo {μ : ℝ} (hμ : 0 < μ) (u g : ℝ) :
    g / √(u ^ 2 + g ^ 2 + 2 * μ) + 1 ∈ Set.Ioo (0 : ℝ) 2 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (abs_div_sqrt_add_sq_lt_one hμ g u)
  have hcomm : g ^ 2 + u ^ 2 + 2 * μ = u ^ 2 + g ^ 2 + 2 * μ := by ring
  rw [hcomm] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma sqrt_add_sq_sub_le_norm (μ : ℝ) (hμ : 0 ≤ μ) (p q : EuclideanSpace ℝ (Fin 2)) :
    |√((p 0) ^ 2 + (p 1) ^ 2 + 2 * μ) - √((q 0) ^ 2 + (q 1) ^ 2 + 2 * μ)| ≤ ‖p - q‖ := by
  set r₁ := √((p 0) ^ 2 + (p 1) ^ 2 + 2 * μ)
  set r₂ := √((q 0) ^ 2 + (q 1) ^ 2 + 2 * μ)
  have hr₁_sq : r₁ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + 2 * μ := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 + 2 * μ := Real.sq_sqrt (by positivity)
  have hnorm_sq : ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [PiLp.sub_apply]
  have hcs : ((p 0) * (q 0) + (p 1) * (q 1) + 2 * μ) ^ 2 ≤ (r₁ * r₂) ^ 2 := by
    rw [mul_pow, hr₁_sq, hr₂_sq]
    have h2μ : 0 ≤ 2 * μ := by linarith
    have hsqd : 0 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by positivity
    nlinarith [sq_nonneg ((p 0) * (q 1) - (p 1) * (q 0)), mul_nonneg h2μ hsqd]
  have hprod : (p 0) * (q 0) + (p 1) * (q 1) + 2 * μ ≤ r₁ * r₂ :=
    le_of_sq_le_sq hcs (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsq_le : (r₁ - r₂) ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [hnorm_sq]
    nlinarith [hr₁_sq, hr₂_sq, hprod]
  exact le_of_sq_le_sq (by simpa [sq_abs] using hsq_le) (norm_nonneg (p - q))

/-- Global `(1 + √2)`-Lipschitz continuity of `p ↦ smoothedFischerBurmeister μ (p 0) (p 1)` on
`EuclideanSpace ℝ (Fin 2)`, uniformly for all `0 ≤ μ`. -/
theorem lipschitzWith_smoothedFischerBurmeister_euclidean {μ : ℝ} (hμ : 0 ≤ μ) :
    LipschitzWith ⟨1 + √2, by positivity⟩
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ smoothedFischerBurmeister μ (p 0) (p 1)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have hsum : |(p 0 + p 1) - (q 0 + q 1)| ≤ √2 * ‖p - q‖ := by
    have hnorm_sq : ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [PiLp.sub_apply]
    have hsq : ((p 0 + p 1) - (q 0 + q 1)) ^ 2 ≤ (√2 * ‖p - q‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm_sq]
      nlinarith [sq_nonneg ((p 0 - q 0) - (p 1 - q 1))]
    exact le_of_sq_le_sq (by simpa [sq_abs] using hsq) (by positivity)
  have hsqrt := sqrt_add_sq_sub_le_norm μ hμ p q
  calc |smoothedFischerBurmeister μ (p 0) (p 1) - smoothedFischerBurmeister μ (q 0) (q 1)|
      = |(√((p 0) ^ 2 + (p 1) ^ 2 + 2 * μ) - √((q 0) ^ 2 + (q 1) ^ 2 + 2 * μ)) -
          ((p 0 + p 1) - (q 0 + q 1))| := by
        simp only [smoothedFischerBurmeister_def]; ring_nf
    _ ≤ |√((p 0) ^ 2 + (p 1) ^ 2 + 2 * μ) - √((q 0) ^ 2 + (q 1) ^ 2 + 2 * μ)| +
          |(p 0 + p 1) - (q 0 + q 1)| := abs_sub _ _
    _ ≤ ‖p - q‖ + √2 * ‖p - q‖ := add_le_add hsqrt hsum
    _ = (1 + √2) * ‖p - q‖ := by ring

private lemma sq_sub_div_sqrt_le {μ : ℝ} (hμ : 0 < μ) (a₁ b₁ a₂ b₂ : ℝ) :
    let r₁ := √(a₁ ^ 2 + b₁ ^ 2 + 2 * μ)
    let r₂ := √(a₂ ^ 2 + b₂ ^ 2 + 2 * μ)
    (a₁ / r₁ - a₂ / r₂) ^ 2 + (b₁ / r₁ - b₂ / r₂) ^ 2 ≤
      ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) / (2 * μ) := by
  intro r₁ r₂
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (rad_pos_of_param_pos hμ a₁ b₁)
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (rad_pos_of_param_pos hμ a₂ b₂)
  have hr₁_sq : r₁ ^ 2 = a₁ ^ 2 + b₁ ^ 2 + 2 * μ := Real.sq_sqrt (rad_pos_of_param_pos hμ a₁ b₁).le
  have hr₂_sq : r₂ ^ 2 = a₂ ^ 2 + b₂ ^ 2 + 2 * μ := Real.sq_sqrt (rad_pos_of_param_pos hμ a₂ b₂).le
  have hμ_le_r₁ : 2 * μ ≤ r₁ ^ 2 := by linarith [sq_nonneg a₁, sq_nonneg b₁]
  have hμ_le_r₂ : 2 * μ ≤ r₂ ^ 2 := by linarith [sq_nonneg a₂, sq_nonneg b₂]
  have hprod_ge : 2 * μ ≤ r₁ * r₂ := by
    nlinarith [sq_nonneg (r₁ - r₂), mul_pos hr₁_pos hr₂_pos, hμ_le_r₁, hμ_le_r₂]
  have hid :
      (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 -
          r₁ * r₂ * ((a₁ / r₁ - a₂ / r₂) ^ 2 + (b₁ / r₁ - b₂ / r₂) ^ 2) =
        (r₁ - r₂) ^ 2 * (1 + 2 * μ / (r₁ * r₂)) := by
    have ha1 : a₁ ^ 2 + b₁ ^ 2 = r₁ ^ 2 - 2 * μ := by linarith
    have ha2 : a₂ ^ 2 + b₂ ^ 2 = r₂ ^ 2 - 2 * μ := by linarith
    field_simp [hr₁_pos.ne', hr₂_pos.ne']
    nlinarith [ha1, ha2, hr₁_sq, hr₂_sq]
  have hrhs_nn : 0 ≤ (r₁ - r₂) ^ 2 * (1 + 2 * μ / (r₁ * r₂)) := by positivity
  have hmul_le :
      r₁ * r₂ * ((a₁ / r₁ - a₂ / r₂) ^ 2 + (b₁ / r₁ - b₂ / r₂) ^ 2) ≤
        (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by linarith
  have hsum_nn : 0 ≤ (a₁ / r₁ - a₂ / r₂) ^ 2 + (b₁ / r₁ - b₂ / r₂) ^ 2 := by positivity
  have hstep :
      (2 * μ) * ((a₁ / r₁ - a₂ / r₂) ^ 2 + (b₁ / r₁ - b₂ / r₂) ^ 2) ≤
        (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 :=
    (mul_le_mul_of_nonneg_right hprod_ge hsum_nn).trans hmul_le
  exact (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * μ)).mpr hstep

/-- Sharp global Lipschitz norm bound for the Fréchet derivative of
`p ↦ smoothedFischerBurmeister μ (p 0) (p 1)` on `EuclideanSpace ℝ (Fin 2)` for `0 < μ`:
`‖fderiv ℝ φ_μ p - fderiv ℝ φ_μ q‖ ≤ (1 / √(2 * μ)) * ‖p - q‖`. -/
theorem norm_fderiv_smoothedFischerBurmeister_euclidean_sub_le {μ : ℝ} (hμ : 0 < μ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ smoothedFischerBurmeister μ (z 0) (z 1)) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ smoothedFischerBurmeister μ (z 0) (z 1)) q‖ ≤
      (1 / √(2 * μ)) * ‖p - q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [sub_apply, fderiv_smoothedFischerBurmeister_euclidean_apply hμ p h,
    fderiv_smoothedFischerBurmeister_euclidean_apply hμ q h, Real.norm_eq_abs]
  set r₁ := √((p 0) ^ 2 + (p 1) ^ 2 + 2 * μ)
  set r₂ := √((q 0) ^ 2 + (q 1) ^ 2 + 2 * μ)
  set c₀ := p 0 / r₁ - q 0 / r₂
  set c₁ := p 1 / r₁ - q 1 / r₂
  have hdiff :
      ((p 0 / r₁ - 1) * h 0 + (p 1 / r₁ - 1) * h 1) -
          ((q 0 / r₂ - 1) * h 0 + (q 1 / r₂ - 1) * h 1) =
        c₀ * h 0 + c₁ * h 1 := by
    dsimp [c₀, c₁]; ring
  rw [hdiff]
  have hcs : (c₀ * h 0 + c₁ * h 1) ^ 2 ≤ (c₀ ^ 2 + c₁ ^ 2) * ((h 0) ^ 2 + (h 1) ^ 2) := by
    nlinarith [sq_nonneg (c₀ * h 1 - c₁ * h 0)]
  have hc_le : c₀ ^ 2 + c₁ ^ 2 ≤ ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) / (2 * μ) :=
    sq_sub_div_sqrt_le hμ (p 0) (p 1) (q 0) (q 1)
  have hpq_sq : ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [PiLp.sub_apply]
  have hh_sq : ‖h‖ ^ 2 = (h 0) ^ 2 + (h 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hsq_bound : (c₀ * h 0 + c₁ * h 1) ^ 2 ≤ ((1 / √(2 * μ)) * ‖p - q‖ * ‖h‖) ^ 2 := by
    calc (c₀ * h 0 + c₁ * h 1) ^ 2
        ≤ (c₀ ^ 2 + c₁ ^ 2) * ‖h‖ ^ 2 := by rw [hh_sq]; exact hcs
      _ ≤ (‖p - q‖ ^ 2 / (2 * μ)) * ‖h‖ ^ 2 := by
        gcongr; rwa [← hpq_sq] at hc_le
      _ = ((1 / √(2 * μ)) * ‖p - q‖ * ‖h‖) ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]; ring
  exact le_of_sq_le_sq (by simpa [sq_abs] using hsq_bound) (by positivity)

/-- Global `(1 / √(2 * μ))`-Lipschitz continuity of the Fréchet derivative of
`p ↦ smoothedFischerBurmeister μ (p 0) (p 1)` on `EuclideanSpace ℝ (Fin 2)` for `0 < μ`. -/
theorem lipschitzWith_fderiv_smoothedFischerBurmeister_euclidean {μ : ℝ} (hμ : 0 < μ) :
    LipschitzWith (⟨1 / √(2 * μ), by positivity⟩ : NNReal)
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ smoothedFischerBurmeister μ (p 0) (p 1))) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_fderiv_smoothedFischerBurmeister_euclidean_sub_le hμ p q

/-- Global `√(2 / μ)`-Lipschitz continuity of the Fréchet derivative of
`p ↦ smoothedFischerBurmeister μ p.1 p.2` on `ℝ × ℝ` for `0 < μ`. -/
theorem lipschitzWith_fderiv_smoothedFischerBurmeister_prod {μ : ℝ} (hμ : 0 < μ) :
    LipschitzWith (⟨√(2 / μ), by positivity⟩ : NNReal)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ smoothedFischerBurmeister μ p.1 p.2)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖fderiv ℝ (fun p : ℝ × ℝ ↦ smoothedFischerBurmeister μ p.1 p.2) p -
      fderiv ℝ (fun p : ℝ × ℝ ↦ smoothedFischerBurmeister μ p.1 p.2) q‖ ≤ √(2 / μ) * ‖p - q‖
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have hp_fd := (hasFDerivAt_smoothedFischerBurmeister_prod hμ p).fderiv
  have hq_fd := (hasFDerivAt_smoothedFischerBurmeister_prod hμ q).fderiv
  rw [sub_apply, hp_fd, hq_fd, Real.norm_eq_abs]
  set r₁ := √(p.1 ^ 2 + p.2 ^ 2 + 2 * μ)
  set r₂ := √(q.1 ^ 2 + q.2 ^ 2 + 2 * μ)
  set c₀ := p.1 / r₁ - q.1 / r₂
  set c₁ := p.2 / r₁ - q.2 / r₂
  have hdiff :
      ((p.1 / r₁ - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.2 / r₁ - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) h -
        ((q.1 / r₂ - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (q.2 / r₂ - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) h =
        c₀ * h.1 + c₁ * h.2 := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, c₀, c₁]
    ring
  rw [hdiff]
  have hh₁ : |h.1| ≤ ‖h‖ := norm_fst_le h
  have hh₂ : |h.2| ≤ ‖h‖ := norm_snd_le h
  have hp₁ : |p.1 - q.1| ≤ ‖p - q‖ := norm_fst_le (p - q)
  have hp₂ : |p.2 - q.2| ≤ ‖p - q‖ := norm_snd_le (p - q)
  have hc_le : c₀ ^ 2 + c₁ ^ 2 ≤ ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / (2 * μ) :=
    sq_sub_div_sqrt_le hμ p.1 p.2 q.1 q.2
  have hpq_le : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 2 * ‖p - q‖ ^ 2 := by
    have hsq₁ : (p.1 - q.1) ^ 2 ≤ ‖p - q‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp₁ 2
    have hsq₂ : (p.2 - q.2) ^ 2 ≤ ‖p - q‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp₂ 2
    linarith
  have hc_abs_sq : (|c₀| + |c₁|) ^ 2 ≤ (√(2 / μ) * ‖p - q‖) ^ 2 := by
    calc (|c₀| + |c₁|) ^ 2
        ≤ 2 * (c₀ ^ 2 + c₁ ^ 2) := by
          nlinarith [sq_nonneg (|c₀| - |c₁|), sq_abs c₀, sq_abs c₁]
      _ ≤ 2 * (((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / (2 * μ)) := by gcongr
      _ ≤ 2 * ((2 * ‖p - q‖ ^ 2) / (2 * μ)) := by gcongr
      _ = (√(2 / μ) * ‖p - q‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hμ.ne']
  have hc_sum : |c₀| + |c₁| ≤ √(2 / μ) * ‖p - q‖ :=
    le_of_sq_le_sq hc_abs_sq (by positivity)
  calc |c₀ * h.1 + c₁ * h.2|
      ≤ |c₀ * h.1| + |c₁ * h.2| := abs_add_le _ _
    _ = |c₀| * |h.1| + |c₁| * |h.2| := by rw [abs_mul, abs_mul]
    _ ≤ |c₀| * ‖h‖ + |c₁| * ‖h‖ := by gcongr
    _ = (|c₀| + |c₁|) * ‖h‖ := by ring
    _ ≤ (√(2 / μ) * ‖p - q‖) * ‖h‖ := by gcongr

end SmoothedFischerBurmeisterCalculus

/-! ### Vector map and smoothed squared merit functional -/

section SmoothedFischerBurmeisterVector

/-- Coordinatewise **smoothed Fischer–Burmeister vector map**
`Φ_μ(u, v) i = smoothedFischerBurmeister (μ i) (u i) (v i)`. -/
noncomputable def smoothedFischerBurmeisterVec {ι : Type*} (μ u v : ι → ℝ) (i : ι) : ℝ :=
  smoothedFischerBurmeister (μ i) (u i) (v i)

/-- Definitional expansion of `Complementarity.smoothedFischerBurmeisterVec`. -/
theorem smoothedFischerBurmeisterVec_def {ι : Type*} (μ u v : ι → ℝ) :
    smoothedFischerBurmeisterVec μ u v = fun i ↦ smoothedFischerBurmeister (μ i) (u i) (v i) := rfl

/-- Coordinate evaluation of `Complementarity.smoothedFischerBurmeisterVec`. -/
@[simp, grind =]
theorem smoothedFischerBurmeisterVec_apply {ι : Type*} (μ u v : ι → ℝ) (i : ι) :
    smoothedFischerBurmeisterVec μ u v i = smoothedFischerBurmeister (μ i) (u i) (v i) := rfl

/-- At `μ = 0`, `Complementarity.smoothedFischerBurmeisterVec` coincides with
`Complementarity.fischerBurmeisterVec`. -/
@[simp]
theorem smoothedFischerBurmeisterVec_zero_param {ι : Type*} (u v : ι → ℝ) :
    smoothedFischerBurmeisterVec 0 u v = fischerBurmeisterVec u v := by
  ext i; simp

/-- Symmetry of `Complementarity.smoothedFischerBurmeisterVec` in `u` and `v`. -/
theorem smoothedFischerBurmeisterVec_comm {ι : Type*} (μ u v : ι → ℝ) :
    smoothedFischerBurmeisterVec μ u v = smoothedFischerBurmeisterVec μ v u := by
  ext i; exact smoothedFischerBurmeister_comm (μ i) (u i) (v i)

/-- Root characterization of `Complementarity.smoothedFischerBurmeisterVec` for positive coordinate
parameters `∀ i, 0 < μ i`. -/
theorem smoothedFischerBurmeisterVec_eq_zero_iff {ι : Type*} {μ u v : ι → ℝ} (hμ : ∀ i, 0 < μ i) :
    smoothedFischerBurmeisterVec μ u v = 0 ↔
      (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ ∀ i, u i * v i = μ i := by
  rw [funext_iff]
  simp only [smoothedFischerBurmeisterVec_apply, Pi.zero_apply]
  constructor
  · intro h
    refine ⟨fun i ↦ ((smoothedFischerBurmeister_eq_zero_iff (hμ i)).mp (h i)).1,
      fun i ↦ ((smoothedFischerBurmeister_eq_zero_iff (hμ i)).mp (h i)).2.1,
      fun i ↦ ((smoothedFischerBurmeister_eq_zero_iff (hμ i)).mp (h i)).2.2⟩
  · rintro ⟨hu, hv, huv⟩ i
    exact (smoothedFischerBurmeister_eq_zero_iff (hμ i)).mpr ⟨hu i, hv i, huv i⟩

/-- Root characterization of `Complementarity.smoothedFischerBurmeisterVec` for nonnegative
coordinate parameters `∀ i, 0 ≤ μ i`. -/
theorem smoothedFischerBurmeisterVec_eq_zero_iff_of_nonneg {ι : Type*} {μ u v : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) :
    smoothedFischerBurmeisterVec μ u v = 0 ↔
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ ∀ i, u i * v i = μ i := by
  rw [funext_iff]
  simp only [smoothedFischerBurmeisterVec_apply, Pi.zero_apply]
  constructor
  · intro h
    refine ⟨fun i ↦ ((smoothedFischerBurmeister_eq_zero_iff_of_nonneg (hμ i)).mp (h i)).1,
      fun i ↦ ((smoothedFischerBurmeister_eq_zero_iff_of_nonneg (hμ i)).mp (h i)).2.1,
      fun i ↦ ((smoothedFischerBurmeister_eq_zero_iff_of_nonneg (hμ i)).mp (h i)).2.2⟩
  · rintro ⟨hu, hv, huv⟩ i
    exact (smoothedFischerBurmeister_eq_zero_iff_of_nonneg (hμ i)).mpr ⟨hu i, hv i, huv i⟩

/-- Euclidean `ℓ²` approximation error bound for `Complementarity.smoothedFischerBurmeisterVec`
with coordinatewise parameters `∀ i, 0 ≤ μ i`. -/
theorem norm_smoothedFischerBurmeisterVec_sub_fischerBurmeisterVec_le {ι : Type*} [Fintype ι]
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (u v : ι → ℝ) :
    ‖WithLp.toLp 2 (smoothedFischerBurmeisterVec μ u v) -
        WithLp.toLp 2 (fischerBurmeisterVec u v)‖ ≤ √(∑ i, 2 * μ i) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hcoord : ‖(WithLp.toLp 2 (smoothedFischerBurmeisterVec μ u v) -
      WithLp.toLp 2 (fischerBurmeisterVec u v)) i‖ ≤ √(2 * μ i) := by
    simpa [Real.norm_eq_abs] using
      abs_smoothedFischerBurmeister_sub_fischerBurmeister_le (hμ i) (a := u i) (b := v i)
  calc ‖(WithLp.toLp 2 (smoothedFischerBurmeisterVec μ u v) -
          WithLp.toLp 2 (fischerBurmeisterVec u v)) i‖ ^ 2
      ≤ (√(2 * μ i)) ^ 2 := by gcongr
    _ = 2 * μ i := Real.sq_sqrt (by linarith [hμ i])

/-- Euclidean `ℓ²` approximation error bound for constant smoothing parameter `0 ≤ μ`:
`‖Φ_μ(u, v) - Φ_FB(u, v)‖₂ ≤ √(|ι| * (2 * μ))`. -/
theorem norm_smoothedFischerBurmeisterVec_const_sub_fischerBurmeisterVec_le {ι : Type*} [Fintype ι]
    {μ : ℝ} (hμ : 0 ≤ μ) (u v : ι → ℝ) :
    ‖WithLp.toLp 2 (smoothedFischerBurmeisterVec (fun _ ↦ μ) u v) -
        WithLp.toLp 2 (fischerBurmeisterVec u v)‖ ≤ √(Fintype.card ι * (2 * μ)) := by
  have hsum : (∑ _i : ι, 2 * μ) = Fintype.card ι * (2 * μ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  simpa only [hsum] using
    norm_smoothedFischerBurmeisterVec_sub_fischerBurmeisterVec_le (fun _ ↦ hμ) u v

/-- Pointwise convergence of `smoothedFischerBurmeisterVec (fun _ ↦ μ) u v` to
`fischerBurmeisterVec u v` in `ι → ℝ` as `μ → 0⁺`. -/
theorem tendsto_smoothedFischerBurmeisterVec_nhdsGT_zero {ι : Type*} (u v : ι → ℝ) :
    Tendsto (fun μ : ℝ ↦ smoothedFischerBurmeisterVec (fun _ ↦ μ) u v) (𝓝[>] 0)
      (𝓝 (fischerBurmeisterVec u v)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_smoothedFischerBurmeister_nhdsGT_zero (u i) (v i)

/-- Euclidean `ℓ²` convergence of `WithLp.toLp 2 (smoothedFischerBurmeisterVec (fun _ ↦ μ) u v)` to
`WithLp.toLp 2 (fischerBurmeisterVec u v)` as `μ → 0⁺`. -/
theorem tendsto_smoothedFischerBurmeisterVec_euclidean_nhdsGT_zero {ι : Type*} (u v : ι → ℝ) :
    Tendsto (fun μ : ℝ ↦ WithLp.toLp 2 (smoothedFischerBurmeisterVec (fun _ ↦ μ) u v)) (𝓝[>] 0)
      (𝓝 (WithLp.toLp 2 (fischerBurmeisterVec u v))) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_smoothedFischerBurmeisterVec_nhdsGT_zero u v)

/-- Local `ContDiffAt ℝ n` smoothness of the vector map into `EuclideanSpace ℝ ι` when
`∀ i, 0 < μ i`. -/
theorem contDiffAt_smoothedFischerBurmeisterVec_euclidean {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i) {n : WithTop ℕ∞}
    {u v : E → EuclideanSpace ℝ ι} {x : E} (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y ↦ WithLp.toLp 2 (smoothedFischerBurmeisterVec μ (u y).ofLp (v y).ofLp))
      x := by
  rw [contDiffAt_euclidean]
  intro i
  exact contDiffAt_smoothedFischerBurmeister_comp (hμ i)
    (contDiffAt_euclidean.mp hu i) (contDiffAt_euclidean.mp hv i)

/-- Global `ContDiff ℝ n` smoothness of the vector map into `EuclideanSpace ℝ ι` when
`∀ i, 0 < μ i`. -/
theorem contDiff_smoothedFischerBurmeisterVec_euclidean {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i) {n : WithTop ℕ∞}
    {u v : E → EuclideanSpace ℝ ι} (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun y ↦ WithLp.toLp 2 (smoothedFischerBurmeisterVec μ (u y).ofLp (v y).ofLp)) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_smoothedFischerBurmeisterVec_euclidean hμ hu.contDiffAt hv.contDiffAt

/-- The **smoothed Fischer–Burmeister merit functional**
`Ψ_μ(f; x) = (1 / 2) * ∑ i, (smoothedFischerBurmeister (μ i) (x i) (f x i)) ^ 2`. -/
noncomputable def smoothedFischerBurmeisterMerit {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (smoothedFischerBurmeister (μ i) (x i) (f x i)) ^ 2

/-- Definitional expansion of `Complementarity.smoothedFischerBurmeisterMerit`. -/
theorem smoothedFischerBurmeisterMerit_def {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    smoothedFischerBurmeisterMerit μ f x =
      (1 / 2 : ℝ) * ∑ i, (smoothedFischerBurmeister (μ i) (x i) (f x i)) ^ 2 := rfl

/-- At `μ = 0`, `Complementarity.smoothedFischerBurmeisterMerit` coincides with
`Complementarity.fischerBurmeisterMerit`. -/
@[simp]
theorem smoothedFischerBurmeisterMerit_zero_param {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    smoothedFischerBurmeisterMerit 0 f x = fischerBurmeisterMerit f x := by
  simp [smoothedFischerBurmeisterMerit_def, fischerBurmeisterMerit_def]

/-- Nonnegativity of `Complementarity.smoothedFischerBurmeisterMerit`. -/
theorem smoothedFischerBurmeisterMerit_nonneg {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : 0 ≤ smoothedFischerBurmeisterMerit μ f x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-merit equivalence for `Complementarity.smoothedFischerBurmeisterMerit` when
`∀ i, 0 < μ i`: `Ψ_μ(f; x) = 0` if and only if `0 < x i`, `0 < f x i`, and `x i * f x i = μ i` for
every coordinate `i`. -/
theorem smoothedFischerBurmeisterMerit_eq_zero_iff {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 < μ i) {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} :
    smoothedFischerBurmeisterMerit μ f x = 0 ↔
      ∀ i, 0 < x i ∧ 0 < f x i ∧ x i * f x i = μ i := by
  rw [smoothedFischerBurmeisterMerit_def, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
    forall_true_left]
  exact forall_congr' fun i ↦ smoothedFischerBurmeister_eq_zero_iff (hμ i)

/-- Zero-merit equivalence for `Complementarity.smoothedFischerBurmeisterMerit` when
`∀ i, 0 ≤ μ i`. -/
theorem smoothedFischerBurmeisterMerit_eq_zero_iff_of_nonneg {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} :
    smoothedFischerBurmeisterMerit μ f x = 0 ↔
      ∀ i, 0 ≤ x i ∧ 0 ≤ f x i ∧ x i * f x i = μ i := by
  rw [smoothedFischerBurmeisterMerit_def, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
    forall_true_left]
  exact forall_congr' fun i ↦ smoothedFischerBurmeister_eq_zero_iff_of_nonneg (hμ i)

/-- Convergence of `smoothedFischerBurmeisterMerit (fun _ ↦ μ) f x` to `fischerBurmeisterMerit f x`
as `μ → 0⁺`. -/
theorem tendsto_smoothedFischerBurmeisterMerit_nhdsGT_zero {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    Tendsto (fun μ : ℝ ↦ smoothedFischerBurmeisterMerit (fun _ ↦ μ) f x) (𝓝[>] 0)
      (𝓝 (fischerBurmeisterMerit f x)) := by
  classical
  simp only [smoothedFischerBurmeisterMerit_def, fischerBurmeisterMerit_def]
  have hsum : ∀ s : Finset ι,
      Tendsto (fun μ : ℝ ↦ ∑ i ∈ s, smoothedFischerBurmeister μ (x i) (f x i) ^ 2)
        (𝓝[>] 0) (𝓝 (∑ i ∈ s, fischerBurmeister (x i) (f x i) ^ 2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simpa [Finset.sum_insert ha] using
        ((tendsto_smoothedFischerBurmeister_nhdsGT_zero (x a) (f x a)).pow 2).add ih
  exact tendsto_const_nhds.mul (hsum Finset.univ)

/-- Local higher smoothness (`ContDiffAt ℝ n`) of `smoothedFischerBurmeisterMerit` on
`EuclideanSpace ℝ ι` when `∀ i, 0 < μ i` and `F` is `ContDiffAt ℝ n` at `x`. -/
theorem contDiffAt_smoothedFischerBurmeisterMerit_euclidean {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 < μ i) {n : WithTop ℕ∞} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ n F x) :
    ContDiffAt ℝ n (fun y : EuclideanSpace ℝ ι ↦
      smoothedFischerBurmeisterMerit μ (fun v ↦ (F (WithLp.toLp 2 v)).ofLp) y.ofLp) x := by
  have hterm (i : ι) : ContDiffAt ℝ n
      (fun y : EuclideanSpace ℝ ι ↦ (smoothedFischerBurmeister (μ i) (y i) (F y i)) ^ 2) x :=
    (contDiffAt_smoothedFischerBurmeister_comp (hμ i)
      (contDiffAt_piLp_apply (p := 2)) (contDiffAt_euclidean.mp hF i)).pow 2
  exact (ContDiffAt.sum fun i _ ↦ hterm i).const_smul (1 / 2 : ℝ)

/-- Global higher smoothness (`ContDiff ℝ n`) of `smoothedFischerBurmeisterMerit` on
`EuclideanSpace ℝ ι` when `∀ i, 0 < μ i` and `F` is `ContDiff ℝ n`. -/
theorem contDiff_smoothedFischerBurmeisterMerit_euclidean {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 < μ i) {n : WithTop ℕ∞} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (fun y : EuclideanSpace ℝ ι ↦
      smoothedFischerBurmeisterMerit μ (fun v ↦ (F (WithLp.toLp 2 v)).ofLp) y.ofLp) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_smoothedFischerBurmeisterMerit_euclidean hμ hF.contDiffAt

/-- Local higher smoothness (`ContDiffAt ℝ n`) of `smoothedFischerBurmeisterMerit μ f` on `ι → ℝ`
when `∀ i, 0 < μ i` and `f` is `ContDiffAt ℝ n` at `x`. -/
theorem contDiffAt_smoothedFischerBurmeisterMerit {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 < μ i) {n : WithTop ℕ∞} {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (smoothedFischerBurmeisterMerit μ f) x := by
  have hterm (i : ι) : ContDiffAt ℝ n
      (fun y : ι → ℝ ↦ (smoothedFischerBurmeister (μ i) (y i) (f y i)) ^ 2) x :=
    (contDiffAt_smoothedFischerBurmeister_comp (hμ i)
      (contDiffAt_apply ℝ (fun _ : ι ↦ ℝ) i x) (contDiffAt_pi.mp hf i)).pow 2
  exact (ContDiffAt.sum fun i _ ↦ hterm i).const_smul (1 / 2 : ℝ)

/-- Global higher smoothness (`ContDiff ℝ n`) of `smoothedFischerBurmeisterMerit μ f` on `ι → ℝ`
when `∀ i, 0 < μ i` and `f` is `ContDiff ℝ n`. -/
theorem contDiff_smoothedFischerBurmeisterMerit {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 < μ i) {n : WithTop ℕ∞} {f : (ι → ℝ) → (ι → ℝ)} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (smoothedFischerBurmeisterMerit μ f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_smoothedFischerBurmeisterMerit hμ hf.contDiffAt

/-- Exact Fréchet derivative of `smoothedFischerBurmeisterMerit` on `EuclideanSpace ℝ ι` when
`∀ i, 0 < μ i` and `HasFDerivAt F F' x`. -/
theorem hasFDerivAt_smoothedFischerBurmeisterMerit_euclidean {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 < μ i) {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {F' : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hF : HasFDerivAt F F' x) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ ι ↦
        smoothedFischerBurmeisterMerit μ (fun v ↦ (F (WithLp.toLp 2 v)).ofLp) y.ofLp)
      (∑ i : ι,
        smoothedFischerBurmeister (μ i) (x i) (F x i) •
          ((x i / √((x i) ^ 2 + (F x i) ^ 2 + 2 * μ i) - 1) •
              (EuclideanSpace.proj (𝕜 := ℝ) i) +
            (F x i / √((x i) ^ 2 + (F x i) ^ 2 + 2 * μ i) - 1) •
              ((EuclideanSpace.proj (𝕜 := ℝ) i).comp F'))) x := by
  have hterm (i : ι) :
      HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦
          (1 / 2 : ℝ) * (smoothedFischerBurmeister (μ i) (y i) (F y i)) ^ 2)
        (smoothedFischerBurmeister (μ i) (x i) (F x i) •
          ((x i / √((x i) ^ 2 + (F x i) ^ 2 + 2 * μ i) - 1) •
              (EuclideanSpace.proj (𝕜 := ℝ) i) +
            (F x i / √((x i) ^ 2 + (F x i) ^ 2 + 2 * μ i) - 1) •
              ((EuclideanSpace.proj (𝕜 := ℝ) i).comp F'))) x := by
    have hxi : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hFi : HasFDerivAt (fun y ↦ F y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp F') x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hF
    have hφ := hasFDerivAt_smoothedFischerBurmeister_comp (hμ i) hxi hFi
    have hsq := (hφ.pow 2).const_mul (1 / 2 : ℝ)
    have hlin :
        (1 / 2 : ℝ) • ((2 : ℕ) • smoothedFischerBurmeister (μ i) (x i) (F x i) ^ (2 - 1)) •
            ((x i / √(x i ^ 2 + F x i ^ 2 + 2 * μ i) - 1) •
                (EuclideanSpace.proj (𝕜 := ℝ) i) +
              (F x i / √(x i ^ 2 + F x i ^ 2 + 2 * μ i) - 1) •
                ((EuclideanSpace.proj (𝕜 := ℝ) i).comp F')) =
          smoothedFischerBurmeister (μ i) (x i) (F x i) •
            ((x i / √(x i ^ 2 + F x i ^ 2 + 2 * μ i) - 1) •
                (EuclideanSpace.proj (𝕜 := ℝ) i) +
              (F x i / √(x i ^ 2 + F x i ^ 2 + 2 * μ i) - 1) •
                ((EuclideanSpace.proj (𝕜 := ℝ) i).comp F')) := by
      ext v
      simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hlin] at hsq
    exact hsq
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i hi ↦ hterm i
  have heq :
      (∑ i : ι, fun y : EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * (smoothedFischerBurmeister (μ i) (y i) (F y i)) ^ 2) =
      (fun y : EuclideanSpace ℝ ι ↦
        smoothedFischerBurmeisterMerit μ (fun v ↦ (F (WithLp.toLp 2 v)).ofLp) y.ofLp) := by
    ext y
    simp [smoothedFischerBurmeisterMerit_def, Finset.mul_sum]
  rw [heq] at hsum
  exact hsum

/-- Global Fréchet differentiability of `smoothedFischerBurmeisterMerit` on `EuclideanSpace ℝ ι`
when `∀ i, 0 < μ i` and `F` is `Differentiable ℝ F`. -/
theorem differentiable_smoothedFischerBurmeisterMerit_euclidean {ι : Type*} [Fintype ι]
    {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i) {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : Differentiable ℝ F) :
    Differentiable ℝ (fun y : EuclideanSpace ℝ ι ↦
      smoothedFischerBurmeisterMerit μ (fun v ↦ (F (WithLp.toLp 2 v)).ofLp) y.ofLp) := fun x ↦
  (hasFDerivAt_smoothedFischerBurmeisterMerit_euclidean hμ (hF x).hasFDerivAt).differentiableAt

end SmoothedFischerBurmeisterVector

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive-parameter root and boundary-exclusion separation witness:
1. At `μ = 1`, `(1, 1)` is a strictly positive root of `smoothedFischerBurmeister 1`
   (`0 < 1`, `0 < 1`, `1 * 1 = 1`);
2. `(1, 0)` is a root of `fischerBurmeister` (`μ = 0`), whereas
   `smoothedFischerBurmeister μ 1 0 > 0` (hence nonzero) for every `μ > 0`. -/
theorem smoothedFischerBurmeister_root_separation_witness :
    (smoothedFischerBurmeister 1 1 1 = 0 ∧ (0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) * 1 = 1)) ∧
    (fischerBurmeister 1 0 = 0 ∧ smoothedFischerBurmeister 0 1 0 = 0) ∧
    (∀ μ : ℝ, 0 < μ →
      0 < smoothedFischerBurmeister μ 1 0 ∧ smoothedFischerBurmeister μ 1 0 ≠ 0) := by
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, ?_⟩, fun μ hμ ↦ ?_⟩
  · exact (smoothedFischerBurmeister_eq_zero_iff zero_lt_one).mpr (by norm_num)
  · exact fischerBurmeister_eq_zero_iff.mpr (by norm_num)
  · rw [smoothedFischerBurmeister_zero_param]
    exact fischerBurmeister_eq_zero_iff.mpr (by norm_num)
  · have hpos := smoothedFischerBurmeister_pos_of_nonpos_right (a := (1 : ℝ)) hμ (le_refl 0)
    exact ⟨hpos, hpos.ne'⟩

/-- Origin smoothness separation witness on `EuclideanSpace ℝ (Fin 2)`:
for every `μ > 0`, `p ↦ smoothedFischerBurmeister μ (p 0) (p 1)` is Fréchet differentiable at `0`
with derivative `-(proj 0 + proj 1)`, whereas the unsmoothed map `fischerBurmeister` is not
differentiable at `0`. -/
theorem smoothedFischerBurmeister_differentiability_separation_zero :
    (∀ μ : ℝ, 0 < μ →
      DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ smoothedFischerBurmeister μ (p 0) (p 1)) 0) ∧
    (∀ μ : ℝ, 0 < μ →
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ smoothedFischerBurmeister μ (p 0) (p 1)) 0 =
        -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) ∧
    ¬ DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ fischerBurmeister (p 0) (p 1)) 0 := by
  refine ⟨fun μ hμ ↦ (differentiable_smoothedFischerBurmeister_euclidean hμ) 0, fun μ hμ ↦ ?_,
    not_differentiableAt_fischerBurmeister_zero⟩
  rw [fderiv_smoothedFischerBurmeister_euclidean hμ 0]
  simp only [PiLp.zero_apply, zero_div, zero_sub, neg_one_smul]
  abel

/-- Concrete `Fin 2` merit separation witness:
1. For `f(v) = v` and `μ = fun _ ↦ 1`, `x = ![1, 1]` satisfies
   `smoothedFischerBurmeisterMerit μ f x = 0` even though `x` is not an NCP solution
   (`fischerBurmeisterMerit f x > 0`).
2. For `g(v) = ![v 0 - 1, v 1 + 1]`, `y = ![1, 0]` solves `NCP(g)`
   (`fischerBurmeisterMerit g y = 0`), whereas `0 < smoothedFischerBurmeisterMerit (fun _ ↦ μ) g y`
   for every `μ > 0`. -/
theorem smoothedFischerBurmeisterMerit_fin_two_witness :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦ v
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦ ![v 0 - 1, v 1 + 1]
    (smoothedFischerBurmeisterMerit (fun _ ↦ 1) f ![1, 1] = 0 ∧
      ¬ IsNCPSolution f ![1, 1] ∧
      0 < fischerBurmeisterMerit f ![1, 1]) ∧
    (IsNCPSolution g ![1, 0] ∧
      fischerBurmeisterMerit g ![1, 0] = 0 ∧
      ∀ μ : ℝ, 0 < μ → 0 < smoothedFischerBurmeisterMerit (fun _ ↦ μ) g ![1, 0]) := by
  intro f g
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, fun μ hμ ↦ ?_⟩⟩
  · exact (smoothedFischerBurmeisterMerit_eq_zero_iff (fun _ ↦ zero_lt_one)).mpr fun i ↦ by
      fin_cases i <;> norm_num [f]
  · intro hsol
    have hmul := hsol.2.2 0
    norm_num [f] at hmul
  · have hpos : fischerBurmeisterMerit f ![1, 1] ≠ 0 := by
      rw [ne_eq, fischerBurmeisterMerit_eq_zero_iff_isNCPSolution]
      intro hsol
      have hmul := hsol.2.2 0
      norm_num [f] at hmul
    exact lt_of_le_of_ne (fischerBurmeisterMerit_nonneg f ![1, 1]) hpos.symm
  · rw [isNCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [g],
      fun i ↦ by fin_cases i <;> norm_num [g]⟩
  · rw [fischerBurmeisterMerit_eq_zero_iff_isNCPSolution, isNCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [g],
      fun i ↦ by fin_cases i <;> norm_num [g]⟩
  · have hne : smoothedFischerBurmeisterMerit (fun _ ↦ μ) g ![1, 0] ≠ 0 := by
      rw [ne_eq, smoothedFischerBurmeisterMerit_eq_zero_iff (fun _ ↦ hμ)]
      intro h
      have h1 := (h 1).1
      norm_num at h1
    exact lt_of_le_of_ne (smoothedFischerBurmeisterMerit_nonneg (fun _ ↦ μ) g ![1, 0]) hne.symm

end Witnesses

end Complementarity
