module

public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Baldi--Kočvara Closed-Form Moment--SOS Relaxation Conjectures

This module defines the order-`ω` truncated moment relaxation infimum `momentRelaxationValue` for
polynomial optimization problems over basic closed semialgebraic sets and formalizes the two
open closed-form moment-relaxation conjectures of Baldi and Kočvara (2026) as `Prop` definitions
under standard Lean axioms:

1. **Bivariate box benchmark (`BaldiKocvaraBoxMomentConjecture`)**: for minimizing
   `f₀(x₁, x₂) = (1 - x₁²)(1 - x₂²)` on `[-1, 1]² = {1 - x₁² ≥ 0, 1 - x₂² ≥ 0}`, the order-`ω`
   moment relaxation value (`ω ≥ 3`) is conjectured to equal
   `-(α⁴ / 4) / ((ω - c_ω)² ((ω - c_ω)² - α²))`, where `α = 2 / (1 + √2)` and `c_ω = α` for
   even `ω` and `c_ω = 1` for odd `ω`.
2. **Bivariate cuspidal benchmark (`BaldiKocvaraCuspMomentConjecture`)**: for minimizing
   `f₀(x₁, x₂) = x₁` on `{x₁³ - x₂² ≥ 0, 1 - x₁² - x₂² ≥ 0}`, the order-`ω` moment relaxation
   value (`ω ≥ 2`) is conjectured to equal `-1 / ((2ω - 3)(2ω - 1))`.

## Main declarations

- `Optimization.SumOfSquares.momentRelaxationValue`,
  `Optimization.SumOfSquares.momentRelaxationValue_def`.
- `Optimization.SumOfSquares.baldiKocvaraBoxObj`,
  `Optimization.SumOfSquares.baldiKocvaraBoxIneq`,
  `Optimization.SumOfSquares.baldiKocvaraBoxAlpha`,
  `Optimization.SumOfSquares.baldiKocvaraBoxConjecturedValue`,
  `Optimization.SumOfSquares.baldiKocvaraBoxConjecturedValue_neg`,
  `Optimization.SumOfSquares.BaldiKocvaraBoxMomentConjecture`,
  `Optimization.SumOfSquares.baldiKocvaraBoxMomentConjecture_def`,
  `Optimization.SumOfSquares.baldiKocvaraBoxMomentConjecture_iff`.
- `Optimization.SumOfSquares.baldiKocvaraCuspObj`,
  `Optimization.SumOfSquares.baldiKocvaraCuspIneq`,
  `Optimization.SumOfSquares.baldiKocvaraCuspConjecturedValue`,
  `Optimization.SumOfSquares.baldiKocvaraCuspConjecturedValue_neg`,
  `Optimization.SumOfSquares.BaldiKocvaraCuspMomentConjecture`,
  `Optimization.SumOfSquares.baldiKocvaraCuspMomentConjecture_def`,
  `Optimization.SumOfSquares.baldiKocvaraCuspMomentConjecture_iff`.
-/

@[expose] public section

open MvPolynomial

namespace Optimization.SumOfSquares

/-! ### 1. Truncated Moment Relaxation Value -/

section MomentRelaxation

variable {σ ι : Type*}

/-- Order-`ω` truncated moment relaxation infimum `f_ω^{mom}` for minimizing `obj` over the basic
closed semialgebraic set `{x | ∀ i, 0 ≤ MvPolynomial.eval x (ineqCon i)}`. -/
noncomputable def momentRelaxationValue (obj : MvPolynomial σ ℝ)
    (ineqCon : ι → MvPolynomial σ ℝ) (ω : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
    L 1 = 1 ∧
    (momentMatrix ω L).PosSemidef ∧
    (∀ i, polyHalfDegree (ineqCon i) ≤ ω →
      (localizingMatrix (ω - polyHalfDegree (ineqCon i)) (ineqCon i) L).PosSemidef) ∧
    L obj = r}

/-- Definitional formula for `Optimization.SumOfSquares.momentRelaxationValue`. -/
theorem momentRelaxationValue_def (obj : MvPolynomial σ ℝ)
    (ineqCon : ι → MvPolynomial σ ℝ) (ω : ℕ) :
    momentRelaxationValue obj ineqCon ω =
      sInf {r : ℝ | ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
        L 1 = 1 ∧
        (momentMatrix ω L).PosSemidef ∧
        (∀ i, polyHalfDegree (ineqCon i) ≤ ω →
          (localizingMatrix (ω - polyHalfDegree (ineqCon i)) (ineqCon i) L).PosSemidef) ∧
        L obj = r} := rfl

end MomentRelaxation

/-! ### 2. Baldi--Kočvara Bivariate Box and Cuspidal Conjectures -/

section BaldiKocvara

/-- Objective polynomial `(1 - x₁²)(1 - x₂²)` of the Baldi--Kočvara bivariate box benchmark. -/
noncomputable def baldiKocvaraBoxObj : MvPolynomial (Fin 2) ℝ :=
  ((1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2) * ((1 : MvPolynomial (Fin 2) ℝ) - X 1 ^ 2)

/-- Definitional formula for `Optimization.SumOfSquares.baldiKocvaraBoxObj`. -/
theorem baldiKocvaraBoxObj_def :
    baldiKocvaraBoxObj =
      ((1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2) * ((1 : MvPolynomial (Fin 2) ℝ) - X 1 ^ 2) := rfl

/-- Inequality constraints `![1 - x₁², 1 - x₂²]` defining `[-1, 1]²`. -/
noncomputable def baldiKocvaraBoxIneq : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![(1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2, (1 : MvPolynomial (Fin 2) ℝ) - X 1 ^ 2]

/-- Definitional formula for `Optimization.SumOfSquares.baldiKocvaraBoxIneq`. -/
theorem baldiKocvaraBoxIneq_def :
    baldiKocvaraBoxIneq =
      ![(1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2, (1 : MvPolynomial (Fin 2) ℝ) - X 1 ^ 2] := rfl

/-- Constant `α = 2 / (1 + √2)` appearing in the Baldi--Kočvara box relaxation formula. -/
noncomputable def baldiKocvaraBoxAlpha : ℝ :=
  2 / (1 + Real.sqrt 2)

/-- Definitional formula for `Optimization.SumOfSquares.baldiKocvaraBoxAlpha`. -/
theorem baldiKocvaraBoxAlpha_def :
    baldiKocvaraBoxAlpha = 2 / (1 + Real.sqrt 2) := rfl

private lemma baldiKocvaraBoxAlpha_pos : 0 < baldiKocvaraBoxAlpha := by
  rw [baldiKocvaraBoxAlpha_def]
  have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
  positivity

private lemma baldiKocvaraBoxAlpha_lt_one : baldiKocvaraBoxAlpha < 1 := by
  rw [baldiKocvaraBoxAlpha_def, div_lt_one (by positivity)]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Conjectured order-`ω` moment-SOS relaxation value
`-(α⁴ / 4) / ((ω - c_ω)² ((ω - c_ω)² - α²))` for the bivariate box benchmark. -/
noncomputable def baldiKocvaraBoxConjecturedValue (ω : ℕ) : ℝ :=
  let c : ℝ := if Even ω then baldiKocvaraBoxAlpha else 1;
  -(baldiKocvaraBoxAlpha ^ 4 / 4) /
    (((ω : ℝ) - c) ^ 2 * (((ω : ℝ) - c) ^ 2 - baldiKocvaraBoxAlpha ^ 2))

/-- Definitional formula for `Optimization.SumOfSquares.baldiKocvaraBoxConjecturedValue`. -/
theorem baldiKocvaraBoxConjecturedValue_def (ω : ℕ) :
    baldiKocvaraBoxConjecturedValue ω =
      (let c : ℝ := if Even ω then baldiKocvaraBoxAlpha else 1;
       -(baldiKocvaraBoxAlpha ^ 4 / 4) /
         (((ω : ℝ) - c) ^ 2 * (((ω : ℝ) - c) ^ 2 - baldiKocvaraBoxAlpha ^ 2))) := rfl

/-- **Baldi--Kočvara bivariate box conjecture** (under standard Lean axioms): for every
relaxation order `ω ≥ 3`, the truncated moment relaxation infimum of `(1 - x₁²)(1 - x₂²)` over
`[-1, 1]²` equals `baldiKocvaraBoxConjecturedValue ω`. -/
def BaldiKocvaraBoxMomentConjecture : Prop :=
  ∀ ω : ℕ, 3 ≤ ω →
    momentRelaxationValue baldiKocvaraBoxObj baldiKocvaraBoxIneq ω =
      baldiKocvaraBoxConjecturedValue ω

/-- Definitional unfolding equality for
`Optimization.SumOfSquares.BaldiKocvaraBoxMomentConjecture`. -/
theorem baldiKocvaraBoxMomentConjecture_def :
    BaldiKocvaraBoxMomentConjecture =
      (∀ ω : ℕ, 3 ≤ ω →
        momentRelaxationValue baldiKocvaraBoxObj baldiKocvaraBoxIneq ω =
          baldiKocvaraBoxConjecturedValue ω) := rfl

/-- Definitional equivalence for `Optimization.SumOfSquares.BaldiKocvaraBoxMomentConjecture`. -/
@[simp, grind =] theorem baldiKocvaraBoxMomentConjecture_iff :
    BaldiKocvaraBoxMomentConjecture ↔
      ∀ ω : ℕ, 3 ≤ ω →
        momentRelaxationValue baldiKocvaraBoxObj baldiKocvaraBoxIneq ω =
          baldiKocvaraBoxConjecturedValue ω := Iff.rfl

/-- Strict negativity of `baldiKocvaraBoxConjecturedValue ω` for all `ω ≥ 3`. -/
theorem baldiKocvaraBoxConjecturedValue_neg {ω : ℕ} (hω : 3 ≤ ω) :
    baldiKocvaraBoxConjecturedValue ω < 0 := by
  rw [baldiKocvaraBoxConjecturedValue_def]
  dsimp only
  set c : ℝ := if Even ω then baldiKocvaraBoxAlpha else 1
  have hω3 : (3 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
  have hα0 := baldiKocvaraBoxAlpha_pos
  have hα1 := baldiKocvaraBoxAlpha_lt_one
  have hc1 : c ≤ 1 := by
    dsimp [c]; split_ifs <;> linarith
  have hdiff : 2 ≤ (ω : ℝ) - c := by linarith
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity))
    (mul_pos (by positivity) (by nlinarith))

/-- Objective polynomial `x₁` of the Baldi--Kočvara bivariate cuspidal benchmark. -/
noncomputable def baldiKocvaraCuspObj : MvPolynomial (Fin 2) ℝ :=
  X 0

/-- Definitional formula for `Optimization.SumOfSquares.baldiKocvaraCuspObj`. -/
theorem baldiKocvaraCuspObj_def :
    baldiKocvaraCuspObj = (X 0 : MvPolynomial (Fin 2) ℝ) := rfl

/-- Inequality constraints `![x₁³ - x₂², 1 - x₁² - x₂²]` of the cuspidal benchmark. -/
noncomputable def baldiKocvaraCuspIneq : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![X 0 ^ 3 - X 1 ^ 2, (1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2]

/-- Definitional formula for `Optimization.SumOfSquares.baldiKocvaraCuspIneq`. -/
theorem baldiKocvaraCuspIneq_def :
    baldiKocvaraCuspIneq =
      ![X 0 ^ 3 - X 1 ^ 2, (1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2] := rfl

/-- Conjectured order-`ω` moment-SOS relaxation value `-1 / ((2ω - 3)(2ω - 1))` for the
bivariate cuspidal benchmark. -/
noncomputable def baldiKocvaraCuspConjecturedValue (ω : ℕ) : ℝ :=
  -(1 : ℝ) / ((2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1))

/-- Definitional formula for `Optimization.SumOfSquares.baldiKocvaraCuspConjecturedValue`. -/
theorem baldiKocvaraCuspConjecturedValue_def (ω : ℕ) :
    baldiKocvaraCuspConjecturedValue ω =
      -(1 : ℝ) / ((2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1)) := rfl

/-- **Baldi--Kočvara bivariate cuspidal conjecture** (under standard Lean axioms): for every
relaxation order `ω ≥ 2`, the truncated moment relaxation infimum of `x₁` subject to
`x₁³ - x₂² ≥ 0` and `1 - x₁² - x₂² ≥ 0` equals `baldiKocvaraCuspConjecturedValue ω`. -/
def BaldiKocvaraCuspMomentConjecture : Prop :=
  ∀ ω : ℕ, 2 ≤ ω →
    momentRelaxationValue baldiKocvaraCuspObj baldiKocvaraCuspIneq ω =
      baldiKocvaraCuspConjecturedValue ω

/-- Definitional unfolding equality for
`Optimization.SumOfSquares.BaldiKocvaraCuspMomentConjecture`. -/
theorem baldiKocvaraCuspMomentConjecture_def :
    BaldiKocvaraCuspMomentConjecture =
      (∀ ω : ℕ, 2 ≤ ω →
        momentRelaxationValue baldiKocvaraCuspObj baldiKocvaraCuspIneq ω =
          baldiKocvaraCuspConjecturedValue ω) := rfl

/-- Definitional equivalence for `Optimization.SumOfSquares.BaldiKocvaraCuspMomentConjecture`. -/
@[simp, grind =] theorem baldiKocvaraCuspMomentConjecture_iff :
    BaldiKocvaraCuspMomentConjecture ↔
      ∀ ω : ℕ, 2 ≤ ω →
        momentRelaxationValue baldiKocvaraCuspObj baldiKocvaraCuspIneq ω =
          baldiKocvaraCuspConjecturedValue ω := Iff.rfl

/-- Strict negativity of `baldiKocvaraCuspConjecturedValue ω` for all `ω ≥ 2`. -/
theorem baldiKocvaraCuspConjecturedValue_neg {ω : ℕ} (hω : 2 ≤ ω) :
    baldiKocvaraCuspConjecturedValue ω < 0 := by
  rw [baldiKocvaraCuspConjecturedValue_def]
  have hω2 : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (by linarith) (by linarith))

end BaldiKocvara

end Optimization.SumOfSquares
