module

/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/

public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two-Colored Quantum Numbers, Twisted Variables, and Quantum Binomials

This module develops the foundational algebra of two-colored quantum numbers in the integral
polynomial ring `ℤ[x, y] = MvPolynomial (Fin 2) ℤ`, together with `d`-twisted variables,
two-colored quantum binomial coefficients, color-exchange symmetry, and ring-homomorphism
specializations. All results are proved under standard Lean axioms.

## Main declarations

* `TwoColorQuantum.varX`, `TwoColorQuantum.varY`: the two indeterminates `x, y ∈ ℤ[x, y]`.
* `TwoColorQuantum.swapColor`: the `ℤ`-algebra involution exchanging `x` and `y`.
* `TwoColorQuantum.quantumXNat`, `TwoColorQuantum.quantumYNat`: two-colored quantum numbers
  `[n]_x, [n]_y ∈ ℤ[x, y]` for `n : ℕ`.
* `TwoColorQuantum.quantumX`, `TwoColorQuantum.quantumY`: two-colored quantum numbers
  `[n]_x, [n]_y ∈ ℤ[x, y]` for `n : ℤ`, extended by `[-n]_x = -[n]_x` and `[-n]_y = -[n]_y`.
* `TwoColorQuantum.twistedVarX`, `TwoColorQuantum.twistedVarY`: the `d`-twisted variables
  `x(d) = [d + 1]_x - [d - 1]_x` and `y(d) = [d + 1]_y - [d - 1]_y` for `d : ℤ`.
* `TwoColorQuantum.twistSubst`: the `ℤ`-algebra endomorphism substituting `x ↦ x(d)`, `y ↦ y(d)`.
* `TwoColorQuantum.twistedQuantumX`, `TwoColorQuantum.twistedQuantumY`: the `d`-twisted
  two-colored quantum numbers `[n]_{x(d)}` and `[n]_{y(d)}`.
* `TwoColorQuantum.recTwistedVarX`, `TwoColorQuantum.recTwistedVarY`: the parity-branched
  recursive sequences `x'(d)` and `y'(d)` for `d : ℕ`.
* `TwoColorQuantum.quantumBinomX`, `TwoColorQuantum.quantumBinomY`: two-colored quantum binomial
  coefficients in `ℤ[x, y]`, with characterizing factorial-product identities
  `TwoColorQuantum.quantumBinomX_mul_prod` and `TwoColorQuantum.quantumBinomY_mul_prod`.
* `TwoColorQuantum.twistedQuantumBinomX`, `TwoColorQuantum.twistedQuantumBinomY`: `d`-twisted
  two-colored quantum binomial coefficients obtained via `twistSubst d`.
* `TwoColorQuantum.evalTwoColor`: evaluation homomorphism `ℤ[x, y] →+* k` sending `x ↦ a`,
  `y ↦ b`, with crystallographic specializations at `(-1, -1)`, `(-1, -2)`, and `(-1, -3)`.
-/

public section

noncomputable section

namespace TwoColorQuantum

/-! ### Indeterminates and color symmetry -/

/-- The first indeterminate `x = X 0` in `ℤ[x, y] = MvPolynomial (Fin 2) ℤ`. -/
@[expose] def varX : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X (0 : Fin 2)

/-- The second indeterminate `y = X 1` in `ℤ[x, y] = MvPolynomial (Fin 2) ℤ`. -/
@[expose] def varY : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X (1 : Fin 2)

/-- Definitional unfolding of `varX`. -/
theorem varX_def : varX = MvPolynomial.X (0 : Fin 2) := rfl

/-- Definitional unfolding of `varY`. -/
theorem varY_def : varY = MvPolynomial.X (1 : Fin 2) := rfl

/-- The `ℤ`-algebra endomorphism of `ℤ[x, y]` exchanging the indeterminates `x` and `y`. -/
@[expose] def swapColor : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then varY else varX)

/-- Definitional unfolding of `swapColor`. -/
theorem swapColor_def :
    swapColor = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then varY else varX) := rfl

/-- `swapColor` maps `varX` to `varY`. -/
@[simp] theorem swapColor_varX : swapColor varX = varY := by
  simp [swapColor, varX]

/-- `swapColor` maps `varY` to `varX`. -/
@[simp] theorem swapColor_varY : swapColor varY = varX := by
  simp [swapColor, varY]

/-- `swapColor` is an involution on `ℤ[x, y]`. -/
theorem swapColor_comp_swapColor :
    swapColor.comp swapColor = AlgHom.id ℤ (MvPolynomial (Fin 2) ℤ) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change swapColor (swapColor varX) = varX
    simp
  · change swapColor (swapColor varY) = varY
    simp

/-- Pointwise involution property of `swapColor`. -/
@[simp] theorem swapColor_swapColor (p : MvPolynomial (Fin 2) ℤ) :
    swapColor (swapColor p) = p :=
  DFunLike.congr_fun swapColor_comp_swapColor p

/-! ### Two-colored quantum numbers -/

/-- Auxiliary simultaneous recursion computing `([n]_x, [n]_y)` for `n : ℕ`. -/
private def quantumPairNat : ℕ → MvPolynomial (Fin 2) ℤ × MvPolynomial (Fin 2) ℤ
  | 0 => (0, 0)
  | 1 => (1, 1)
  | n + 2 =>
    let p₁ := quantumPairNat (n + 1)
    let p₀ := quantumPairNat n
    (varX * p₁.2 - p₀.1, varY * p₁.1 - p₀.2)

/-- The `x`-colored quantum number `[n]_x ∈ ℤ[x, y]` for `n : ℕ`. -/
def quantumXNat (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (quantumPairNat n).1

/-- The `y`-colored quantum number `[n]_y ∈ ℤ[x, y]` for `n : ℕ`. -/
def quantumYNat (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (quantumPairNat n).2

/-- Base value `[0]_x = 0` on `ℕ`. -/
@[simp] theorem quantumXNat_zero : quantumXNat 0 = 0 := by rfl

/-- Base value `[0]_y = 0` on `ℕ`. -/
@[simp] theorem quantumYNat_zero : quantumYNat 0 = 0 := by rfl

/-- Base value `[1]_x = 1` on `ℕ`. -/
@[simp] theorem quantumXNat_one : quantumXNat 1 = 1 := by rfl

/-- Base value `[1]_y = 1` on `ℕ`. -/
@[simp] theorem quantumYNat_one : quantumYNat 1 = 1 := by rfl

/-- Two-step recurrence `[n + 2]_x = x · [n + 1]_y - [n]_x` on `ℕ`. -/
theorem quantumXNat_succ_succ (n : ℕ) :
    quantumXNat (n + 2) = varX * quantumYNat (n + 1) - quantumXNat n := by rfl

/-- Two-step recurrence `[n + 2]_y = y · [n + 1]_x - [n]_y` on `ℕ`. -/
theorem quantumYNat_succ_succ (n : ℕ) :
    quantumYNat (n + 2) = varY * quantumXNat (n + 1) - quantumYNat n := by rfl

/-- Base value `[2]_x = x` on `ℕ`. -/
@[simp] theorem quantumXNat_two : quantumXNat 2 = varX := by
  rw [quantumXNat_succ_succ, quantumYNat_one, quantumXNat_zero]
  ring

/-- Base value `[2]_y = y` on `ℕ`. -/
@[simp] theorem quantumYNat_two : quantumYNat 2 = varY := by
  rw [quantumYNat_succ_succ, quantumXNat_one, quantumYNat_zero]
  ring

/-- Small value `[3]_x = x y - 1` on `ℕ`. -/
theorem quantumXNat_three : quantumXNat 3 = varX * varY - 1 := by
  rw [quantumXNat_succ_succ, quantumYNat_two, quantumXNat_one]

/-- Small value `[3]_y = x y - 1` on `ℕ`. -/
theorem quantumYNat_three : quantumYNat 3 = varX * varY - 1 := by
  rw [quantumYNat_succ_succ, quantumXNat_two, quantumYNat_one]
  ring

private theorem swapColor_quantumPairNat (n : ℕ) :
    swapColor (quantumXNat n) = quantumYNat n ∧ swapColor (quantumYNat n) = quantumXNat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      constructor
      · rw [quantumXNat_succ_succ, quantumYNat_succ_succ, map_sub, map_mul,
          swapColor_varX, h1.2, h0.1]
      · rw [quantumYNat_succ_succ, quantumXNat_succ_succ, map_sub, map_mul,
          swapColor_varY, h1.1, h0.2]

/-- Color symmetry `swapColor ([n]_x) = [n]_y` on `ℕ`. -/
@[simp] theorem swapColor_quantumXNat (n : ℕ) : swapColor (quantumXNat n) = quantumYNat n :=
  (swapColor_quantumPairNat n).1

/-- Color symmetry `swapColor ([n]_y) = [n]_x` on `ℕ`. -/
@[simp] theorem swapColor_quantumYNat (n : ℕ) : swapColor (quantumYNat n) = quantumXNat n :=
  (swapColor_quantumPairNat n).2

/-- The `x`-colored quantum number `[n]_x ∈ ℤ[x, y]` for `n : ℤ`, extended by `[-n]_x = -[n]_x`. -/
def quantumX : ℤ → MvPolynomial (Fin 2) ℤ
  | Int.ofNat n => quantumXNat n
  | Int.negSucc n => -quantumXNat (n + 1)

/-- The `y`-colored quantum number `[n]_y ∈ ℤ[x, y]` for `n : ℤ`, extended by `[-n]_y = -[n]_y`. -/
def quantumY : ℤ → MvPolynomial (Fin 2) ℤ
  | Int.ofNat n => quantumYNat n
  | Int.negSucc n => -quantumYNat (n + 1)

/-- Compatibility of `quantumX` with natural number casts. -/
@[simp] theorem quantumX_natCast (n : ℕ) : quantumX (n : ℤ) = quantumXNat n := by rfl

/-- Compatibility of `quantumY` with natural number casts. -/
@[simp] theorem quantumY_natCast (n : ℕ) : quantumY (n : ℤ) = quantumYNat n := by rfl

/-- Evaluation of `quantumX` on `Int.negSucc`. -/
theorem quantumX_negSucc (n : ℕ) : quantumX (Int.negSucc n) = -quantumXNat (n + 1) := by rfl

/-- Evaluation of `quantumY` on `Int.negSucc`. -/
theorem quantumY_negSucc (n : ℕ) : quantumY (Int.negSucc n) = -quantumYNat (n + 1) := by rfl

/-- Base value `[0]_x = 0`. -/
@[simp] theorem quantumX_zero : quantumX 0 = 0 := by rfl

/-- Base value `[0]_y = 0`. -/
@[simp] theorem quantumY_zero : quantumY 0 = 0 := by rfl

/-- Base value `[1]_x = 1`. -/
@[simp] theorem quantumX_one : quantumX 1 = 1 := by rfl

/-- Base value `[1]_y = 1`. -/
@[simp] theorem quantumY_one : quantumY 1 = 1 := by rfl

/-- Base value `[2]_x = x`. -/
@[simp] theorem quantumX_two : quantumX 2 = varX := by
  change quantumXNat 2 = varX
  exact quantumXNat_two

/-- Base value `[2]_y = y`. -/
@[simp] theorem quantumY_two : quantumY 2 = varY := by
  change quantumYNat 2 = varY
  exact quantumYNat_two

/-- Small value `[3]_x = x y - 1`. -/
theorem quantumX_three : quantumX 3 = varX * varY - 1 := by
  change quantumXNat 3 = varX * varY - 1
  exact quantumXNat_three

/-- Small value `[3]_y = x y - 1`. -/
theorem quantumY_three : quantumY 3 = varX * varY - 1 := by
  change quantumYNat 3 = varX * varY - 1
  exact quantumYNat_three

/-- Negation symmetry `[-n]_x = -[n]_x` for all `n : ℤ`. -/
@[simp] theorem quantumX_neg (n : ℤ) : quantumX (-n) = -quantumX n := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ k => rfl
  | negSucc k =>
    have hneg : -(Int.negSucc k) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [hneg, quantumX_natCast, quantumX_negSucc, neg_neg]

/-- Negation symmetry `[-n]_y = -[n]_y` for all `n : ℤ`. -/
@[simp] theorem quantumY_neg (n : ℤ) : quantumY (-n) = -quantumY n := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ k => rfl
  | negSucc k =>
    have hneg : -(Int.negSucc k) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [hneg, quantumY_natCast, quantumY_negSucc, neg_neg]

/-- Color symmetry `swapColor ([n]_x) = [n]_y` for all `n : ℤ`. -/
@[simp] theorem swapColor_quantumX (n : ℤ) : swapColor (quantumX n) = quantumY n := by
  cases n with
  | ofNat m => exact swapColor_quantumXNat m
  | negSucc m => simp [quantumX_negSucc, quantumY_negSucc]

/-- Color symmetry `swapColor ([n]_y) = [n]_x` for all `n : ℤ`. -/
@[simp] theorem swapColor_quantumY (n : ℤ) : swapColor (quantumY n) = quantumX n := by
  cases n with
  | ofNat m => exact swapColor_quantumYNat m
  | negSucc m => simp [quantumX_negSucc, quantumY_negSucc]

/-- Universal recurrence `[n + 1]_x = x · [n]_y - [n - 1]_x` for all `n : ℤ`. -/
theorem quantumX_add_one (n : ℤ) :
    quantumX (n + 1) = varX * quantumY n - quantumX (n - 1) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ k =>
      change quantumX (((k + 1 : ℕ) : ℤ) + 1) =
        varX * quantumY ((k + 1 : ℕ) : ℤ) - quantumX (((k + 1 : ℕ) : ℤ) - 1)
      have h1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by omega
      have h3 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [h1, h3, quantumX_natCast, quantumY_natCast, quantumX_natCast, quantumXNat_succ_succ]
  | negSucc m =>
    cases m with
    | zero =>
      have h0 : Int.negSucc 0 + 1 = 0 := rfl
      have h2 : Int.negSucc 0 - 1 = -2 := rfl
      have h1 : Int.negSucc 0 = -1 := rfl
      rw [h0, h2, h1]
      simp
    | succ k =>
      have h0 : Int.negSucc (k + 1) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
      have h2 : Int.negSucc (k + 1) - 1 = -((k + 3 : ℕ) : ℤ) := by omega
      have h1 : Int.negSucc (k + 1) = -((k + 2 : ℕ) : ℤ) := by omega
      rw [h0, h2, h1, quantumX_neg, quantumY_neg, quantumX_neg,
        quantumX_natCast, quantumY_natCast, quantumX_natCast, quantumXNat_succ_succ]
      ring

/-- Universal recurrence `[n + 1]_y = y · [n]_x - [n - 1]_y` for all `n : ℤ`. -/
theorem quantumY_add_one (n : ℤ) :
    quantumY (n + 1) = varY * quantumX n - quantumY (n - 1) := by
  have h := congrArg swapColor (quantumX_add_one n)
  simpa using h

/-- Two-step recurrence `[n + 2]_x = x · [n + 1]_y - [n]_x` for all `n : ℤ`. -/
theorem quantumX_succ_succ (n : ℤ) :
    quantumX (n + 2) = varX * quantumY (n + 1) - quantumX n := by
  have h := quantumX_add_one (n + 1)
  have h1 : (n + 1) + 1 = n + 2 := by ring
  have h2 : (n + 1) - 1 = n := by ring
  rwa [h1, h2] at h

/-- Two-step recurrence `[n + 2]_y = y · [n + 1]_x - [n]_y` for all `n : ℤ`. -/
theorem quantumY_succ_succ (n : ℤ) :
    quantumY (n + 2) = varY * quantumX (n + 1) - quantumY n := by
  have h := congrArg swapColor (quantumX_succ_succ n)
  simpa using h

/-! ### `d`-twisted variables and twisted quantum numbers -/

/-- The `d`-twisted `x`-variable `x(d) = [d + 1]_x - [d - 1]_x ∈ ℤ[x, y]`. -/
@[expose] def twistedVarX (d : ℤ) : MvPolynomial (Fin 2) ℤ :=
  quantumX (d + 1) - quantumX (d - 1)

/-- The `d`-twisted `y`-variable `y(d) = [d + 1]_y - [d - 1]_y ∈ ℤ[x, y]`. -/
@[expose] def twistedVarY (d : ℤ) : MvPolynomial (Fin 2) ℤ :=
  quantumY (d + 1) - quantumY (d - 1)

/-- Definitional unfolding of `twistedVarX`. -/
theorem twistedVarX_def (d : ℤ) :
    twistedVarX d = quantumX (d + 1) - quantumX (d - 1) := rfl

/-- Definitional unfolding of `twistedVarY`. -/
theorem twistedVarY_def (d : ℤ) :
    twistedVarY d = quantumY (d + 1) - quantumY (d - 1) := rfl

/-- Base value `x(0) = 2`. -/
@[simp] theorem twistedVarX_zero : twistedVarX 0 = 2 := by
  simp only [twistedVarX_def, zero_add, zero_sub, quantumX_one, quantumX_neg]
  ring

/-- Base value `y(0) = 2`. -/
@[simp] theorem twistedVarY_zero : twistedVarY 0 = 2 := by
  simp only [twistedVarY_def, zero_add, zero_sub, quantumY_one, quantumY_neg]
  ring

/-- Base value `x(1) = x`. -/
@[simp] theorem twistedVarX_one : twistedVarX 1 = varX := by
  rw [twistedVarX_def]
  norm_num

/-- Base value `y(1) = y`. -/
@[simp] theorem twistedVarY_one : twistedVarY 1 = varY := by
  rw [twistedVarY_def]
  norm_num

/-- Evenness `x(-d) = x(d)` of `d`-twisted variables. -/
@[simp] theorem twistedVarX_neg (d : ℤ) : twistedVarX (-d) = twistedVarX d := by
  rw [twistedVarX_def, twistedVarX_def]
  have h1 : -d + 1 = -(d - 1) := by ring
  have h2 : -d - 1 = -(d + 1) := by ring
  rw [h1, h2, quantumX_neg, quantumX_neg]
  ring

/-- Evenness `y(-d) = y(d)` of `d`-twisted variables. -/
@[simp] theorem twistedVarY_neg (d : ℤ) : twistedVarY (-d) = twistedVarY d := by
  rw [twistedVarY_def, twistedVarY_def]
  have h1 : -d + 1 = -(d - 1) := by ring
  have h2 : -d - 1 = -(d + 1) := by ring
  rw [h1, h2, quantumY_neg, quantumY_neg]
  ring

/-- Color symmetry `swapColor (x(d)) = y(d)`. -/
@[simp] theorem swapColor_twistedVarX (d : ℤ) : swapColor (twistedVarX d) = twistedVarY d := by
  simp [twistedVarX_def, twistedVarY_def]

/-- Color symmetry `swapColor (y(d)) = x(d)`. -/
@[simp] theorem swapColor_twistedVarY (d : ℤ) : swapColor (twistedVarY d) = twistedVarX d := by
  simp [twistedVarX_def, twistedVarY_def]

/-- The `ℤ`-algebra endomorphism of `ℤ[x, y]` substituting `x ↦ x(d)` and `y ↦ y(d)`. -/
@[expose] def twistSubst (d : ℤ) : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then twistedVarX d else twistedVarY d)

/-- Definitional unfolding of `twistSubst`. -/
theorem twistSubst_def (d : ℤ) :
    twistSubst d =
      MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then twistedVarX d else twistedVarY d) := rfl

/-- `twistSubst d` maps `varX` to `twistedVarX d`. -/
@[simp] theorem twistSubst_varX (d : ℤ) : twistSubst d varX = twistedVarX d := by
  simp [twistSubst, varX]

/-- `twistSubst d` maps `varY` to `twistedVarY d`. -/
@[simp] theorem twistSubst_varY (d : ℤ) : twistSubst d varY = twistedVarY d := by
  simp [twistSubst, varY]

/-- `twistSubst (-d) = twistSubst d`. -/
@[simp] theorem twistSubst_neg (d : ℤ) : twistSubst (-d) = twistSubst d := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change twistSubst (-d) varX = twistSubst d varX
    simp
  · change twistSubst (-d) varY = twistSubst d varY
    simp

/-- `twistSubst 1` is the identity endomorphism of `ℤ[x, y]`. -/
@[simp] theorem twistSubst_one :
    twistSubst 1 = AlgHom.id ℤ (MvPolynomial (Fin 2) ℤ) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change twistSubst 1 varX = varX
    simp
  · change twistSubst 1 varY = varY
    simp

/-- Commutation of `swapColor` with `twistSubst d`. -/
theorem swapColor_comp_twistSubst (d : ℤ) :
    swapColor.comp (twistSubst d) = (twistSubst d).comp swapColor := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change swapColor (twistSubst d varX) = twistSubst d (swapColor varX)
    simp
  · change swapColor (twistSubst d varY) = twistSubst d (swapColor varY)
    simp

/-- The `d`-twisted `x`-colored quantum number `[n]_{x(d)}`. -/
@[expose] def twistedQuantumX (d n : ℤ) : MvPolynomial (Fin 2) ℤ :=
  twistSubst d (quantumX n)

/-- The `d`-twisted `y`-colored quantum number `[n]_{y(d)}`. -/
@[expose] def twistedQuantumY (d n : ℤ) : MvPolynomial (Fin 2) ℤ :=
  twistSubst d (quantumY n)

/-- Definitional unfolding of `twistedQuantumX`. -/
theorem twistedQuantumX_def (d n : ℤ) : twistedQuantumX d n = twistSubst d (quantumX n) := rfl

/-- Definitional unfolding of `twistedQuantumY`. -/
theorem twistedQuantumY_def (d n : ℤ) : twistedQuantumY d n = twistSubst d (quantumY n) := rfl

/-- Base value `[0]_{x(d)} = 0`. -/
@[simp] theorem twistedQuantumX_zero (d : ℤ) : twistedQuantumX d 0 = 0 := by
  simp [twistedQuantumX_def]

/-- Base value `[0]_{y(d)} = 0`. -/
@[simp] theorem twistedQuantumY_zero (d : ℤ) : twistedQuantumY d 0 = 0 := by
  simp [twistedQuantumY_def]

/-- Base value `[1]_{x(d)} = 1`. -/
@[simp] theorem twistedQuantumX_one (d : ℤ) : twistedQuantumX d 1 = 1 := by
  simp [twistedQuantumX_def]

/-- Base value `[1]_{y(d)} = 1`. -/
@[simp] theorem twistedQuantumY_one (d : ℤ) : twistedQuantumY d 1 = 1 := by
  simp [twistedQuantumY_def]

/-- Base value `[2]_{x(d)} = x(d)`. -/
@[simp] theorem twistedQuantumX_two (d : ℤ) : twistedQuantumX d 2 = twistedVarX d := by
  simp [twistedQuantumX_def]

/-- Base value `[2]_{y(d)} = y(d)`. -/
@[simp] theorem twistedQuantumY_two (d : ℤ) : twistedQuantumY d 2 = twistedVarY d := by
  simp [twistedQuantumY_def]

/-- Negation symmetry `[-n]_{x(d)} = -[n]_{x(d)}`. -/
@[simp] theorem twistedQuantumX_neg (d n : ℤ) :
    twistedQuantumX d (-n) = -twistedQuantumX d n := by
  simp [twistedQuantumX_def]

/-- Negation symmetry `[-n]_{y(d)} = -[n]_{y(d)}`. -/
@[simp] theorem twistedQuantumY_neg (d n : ℤ) :
    twistedQuantumY d (-n) = -twistedQuantumY d n := by
  simp [twistedQuantumY_def]

/-- Specialization `[n]_{x(1)} = [n]_x`. -/
@[simp] theorem twistedQuantumX_one_left (n : ℤ) : twistedQuantumX 1 n = quantumX n := by
  simp [twistedQuantumX_def]

/-- Specialization `[n]_{y(1)} = [n]_y`. -/
@[simp] theorem twistedQuantumY_one_left (n : ℤ) : twistedQuantumY 1 n = quantumY n := by
  simp [twistedQuantumY_def]

/-- Recurrence `[n + 1]_{x(d)} = x(d) · [n]_{y(d)} - [n - 1]_{x(d)}`. -/
theorem twistedQuantumX_add_one (d n : ℤ) :
    twistedQuantumX d (n + 1) =
      twistedVarX d * twistedQuantumY d n - twistedQuantumX d (n - 1) := by
  simp only [twistedQuantumX_def, twistedQuantumY_def]
  rw [quantumX_add_one, map_sub, map_mul, twistSubst_varX]

/-- Recurrence `[n + 1]_{y(d)} = y(d) · [n]_{x(d)} - [n - 1]_{y(d)}`. -/
theorem twistedQuantumY_add_one (d n : ℤ) :
    twistedQuantumY d (n + 1) =
      twistedVarY d * twistedQuantumX d n - twistedQuantumY d (n - 1) := by
  simp only [twistedQuantumX_def, twistedQuantumY_def]
  rw [quantumY_add_one, map_sub, map_mul, twistSubst_varY]

/-- Color symmetry `swapColor ([n]_{x(d)}) = [n]_{y(d)}`. -/
@[simp] theorem swapColor_twistedQuantumX (d n : ℤ) :
    swapColor (twistedQuantumX d n) = twistedQuantumY d n := by
  have h := DFunLike.congr_fun (swapColor_comp_twistSubst d) (quantumX n)
  simpa [twistedQuantumX_def, twistedQuantumY_def] using h

/-- Color symmetry `swapColor ([n]_{y(d)}) = [n]_{x(d)}`. -/
@[simp] theorem swapColor_twistedQuantumY (d n : ℤ) :
    swapColor (twistedQuantumY d n) = twistedQuantumX d n := by
  have h := DFunLike.congr_fun (swapColor_comp_twistSubst d) (quantumY n)
  simpa [twistedQuantumX_def, twistedQuantumY_def] using h

/-! ### Recursive twisted variable sequences -/

/-- Recursive sequence `x'(d)` for `d : ℕ`, with `x'(0) = 2`, `x'(1) = x`, and
`x'(d) = -x'(d - 2) + x · x'(d - 1)` for odd `d ≥ 2`,
`x'(d) = -x'(d - 2) + y · x'(d - 1)` for even `d ≥ 2`. -/
def recTwistedVarX : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 2
  | 1 => varX
  | d + 2 =>
    if Even d then
      -recTwistedVarX d + varY * recTwistedVarX (d + 1)
    else
      -recTwistedVarX d + varX * recTwistedVarX (d + 1)

/-- Recursive sequence `y'(d)` for `d : ℕ`, with `y'(0) = 2`, `y'(1) = y`, and
`y'(d) = -y'(d - 2) + y · y'(d - 1)` for odd `d ≥ 2`,
`y'(d) = -y'(d - 2) + x · y'(d - 1)` for even `d ≥ 2`. -/
def recTwistedVarY : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 2
  | 1 => varY
  | d + 2 =>
    if Even d then
      -recTwistedVarY d + varX * recTwistedVarY (d + 1)
    else
      -recTwistedVarY d + varY * recTwistedVarY (d + 1)

/-- Base value `x'(0) = 2`. -/
@[simp] theorem recTwistedVarX_zero : recTwistedVarX 0 = 2 := by rfl

/-- Base value `y'(0) = 2`. -/
@[simp] theorem recTwistedVarY_zero : recTwistedVarY 0 = 2 := by rfl

/-- Base value `x'(1) = x`. -/
@[simp] theorem recTwistedVarX_one : recTwistedVarX 1 = varX := by rfl

/-- Base value `y'(1) = y`. -/
@[simp] theorem recTwistedVarY_one : recTwistedVarY 1 = varY := by rfl

/-- Two-step recurrence for `recTwistedVarX`. -/
theorem recTwistedVarX_succ_succ (d : ℕ) :
    recTwistedVarX (d + 2) =
      if Even d then
        -recTwistedVarX d + varY * recTwistedVarX (d + 1)
      else
        -recTwistedVarX d + varX * recTwistedVarX (d + 1) := by rfl

/-- Two-step recurrence for `recTwistedVarY`. -/
theorem recTwistedVarY_succ_succ (d : ℕ) :
    recTwistedVarY (d + 2) =
      if Even d then
        -recTwistedVarY d + varX * recTwistedVarY (d + 1)
      else
        -recTwistedVarY d + varY * recTwistedVarY (d + 1) := by rfl

/-- Even-step recurrence `x'(d + 2) = -x'(d) + y · x'(d + 1)` when `d` is even. -/
theorem recTwistedVarX_succ_succ_of_even {d : ℕ} (hd : Even d) :
    recTwistedVarX (d + 2) = -recTwistedVarX d + varY * recTwistedVarX (d + 1) := by
  rw [recTwistedVarX_succ_succ]
  simp [hd]

/-- Odd-step recurrence `x'(d + 2) = -x'(d) + x · x'(d + 1)` when `d` is odd. -/
theorem recTwistedVarX_succ_succ_of_odd {d : ℕ} (hd : Odd d) :
    recTwistedVarX (d + 2) = -recTwistedVarX d + varX * recTwistedVarX (d + 1) := by
  rw [recTwistedVarX_succ_succ]
  simp [Nat.not_even_iff_odd.mpr hd]

/-- Even-step recurrence `y'(d + 2) = -y'(d) + x · y'(d + 1)` when `d` is even. -/
theorem recTwistedVarY_succ_succ_of_even {d : ℕ} (hd : Even d) :
    recTwistedVarY (d + 2) = -recTwistedVarY d + varX * recTwistedVarY (d + 1) := by
  rw [recTwistedVarY_succ_succ]
  simp [hd]

/-- Odd-step recurrence `y'(d + 2) = -y'(d) + y · y'(d + 1)` when `d` is odd. -/
theorem recTwistedVarY_succ_succ_of_odd {d : ℕ} (hd : Odd d) :
    recTwistedVarY (d + 2) = -recTwistedVarY d + varY * recTwistedVarY (d + 1) := by
  rw [recTwistedVarY_succ_succ]
  simp [Nat.not_even_iff_odd.mpr hd]

/-- Color symmetry `swapColor (x'(d)) = y'(d)`. -/
@[simp] theorem swapColor_recTwistedVarX (d : ℕ) :
    swapColor (recTwistedVarX d) = recTwistedVarY d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => simp [map_ofNat]
    | 1 => simp
    | m + 2 =>
      rw [recTwistedVarX_succ_succ, recTwistedVarY_succ_succ]
      split_ifs <;> simp [ih m (by omega), ih (m + 1) (by omega)]

/-- Color symmetry `swapColor (y'(d)) = x'(d)`. -/
@[simp] theorem swapColor_recTwistedVarY (d : ℕ) :
    swapColor (recTwistedVarY d) = recTwistedVarX d := by
  rw [← swapColor_recTwistedVarX d, swapColor_swapColor]

/-! ### Two-colored quantum binomial coefficients -/

/-- Two-colored `x`-quantum binomial coefficient in `ℤ[x, y]`, defined by the two-colored Pascal
recurrence. By `quantumBinomX_mul_prod`, it satisfies
`quantumBinomX n k * ∏ j ∈ Finset.Icc 1 k, [j]_x = ∏ j ∈ Finset.range k, [n - j]_x`. -/
def quantumBinomX : ℕ → ℕ → MvPolynomial (Fin 2) ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    if k > n then 0
    else if Even (n + 1) then
      quantumX (k + 2 : ℤ) * quantumBinomX n (k + 1) -
        quantumX ((n : ℤ) - (k : ℤ) - 1) * quantumBinomX n k
    else
      quantumY (k + 2 : ℤ) * quantumBinomX n (k + 1) -
        quantumY ((n : ℤ) - (k : ℤ) - 1) * quantumBinomX n k

/-- Two-colored `y`-quantum binomial coefficient in `ℤ[x, y]`, defined by the two-colored Pascal
recurrence. By `quantumBinomY_mul_prod`, it satisfies
`quantumBinomY n k * ∏ j ∈ Finset.Icc 1 k, [j]_y = ∏ j ∈ Finset.range k, [n - j]_y`. -/
def quantumBinomY : ℕ → ℕ → MvPolynomial (Fin 2) ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    if k > n then 0
    else if Even (n + 1) then
      quantumY (k + 2 : ℤ) * quantumBinomY n (k + 1) -
        quantumY ((n : ℤ) - (k : ℤ) - 1) * quantumBinomY n k
    else
      quantumX (k + 2 : ℤ) * quantumBinomY n (k + 1) -
        quantumX ((n : ℤ) - (k : ℤ) - 1) * quantumBinomY n k

/-- Base value `binom(n, 0)_x = 1`. -/
@[simp] theorem quantumBinomX_zero_right (n : ℕ) : quantumBinomX n 0 = 1 := by
  cases n <;> rfl

/-- Base value `binom(n, 0)_y = 1`. -/
@[simp] theorem quantumBinomY_zero_right (n : ℕ) : quantumBinomY n 0 = 1 := by
  cases n <;> rfl

/-- Base value `binom(0, k + 1)_x = 0`. -/
@[simp] theorem quantumBinomX_zero_succ (k : ℕ) : quantumBinomX 0 (k + 1) = 0 := by rfl

/-- Base value `binom(0, k + 1)_y = 0`. -/
@[simp] theorem quantumBinomY_zero_succ (k : ℕ) : quantumBinomY 0 (k + 1) = 0 := by rfl

/-- Step equation for `quantumBinomX`. -/
theorem quantumBinomX_succ_succ (n k : ℕ) :
    quantumBinomX (n + 1) (k + 1) =
      if k > n then 0
      else if Even (n + 1) then
        quantumX (k + 2 : ℤ) * quantumBinomX n (k + 1) -
          quantumX ((n : ℤ) - (k : ℤ) - 1) * quantumBinomX n k
      else
        quantumY (k + 2 : ℤ) * quantumBinomX n (k + 1) -
          quantumY ((n : ℤ) - (k : ℤ) - 1) * quantumBinomX n k := by rfl

/-- Step equation for `quantumBinomY`. -/
theorem quantumBinomY_succ_succ (n k : ℕ) :
    quantumBinomY (n + 1) (k + 1) =
      if k > n then 0
      else if Even (n + 1) then
        quantumY (k + 2 : ℤ) * quantumBinomY n (k + 1) -
          quantumY ((n : ℤ) - (k : ℤ) - 1) * quantumBinomY n k
      else
        quantumX (k + 2 : ℤ) * quantumBinomY n (k + 1) -
          quantumX ((n : ℤ) - (k : ℤ) - 1) * quantumBinomY n k := by rfl

/-- Vanishing `binom(n, k)_x = 0` when `n < k`. -/
theorem quantumBinomX_eq_zero_of_lt {n k : ℕ} (h : n < k) : quantumBinomX n k = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    cases n with
    | zero => rfl
    | succ n' =>
      rw [quantumBinomX_succ_succ]
      split_ifs
      · rfl
      all_goals omega

/-- Vanishing `binom(n, k)_y = 0` when `n < k`. -/
theorem quantumBinomY_eq_zero_of_lt {n k : ℕ} (h : n < k) : quantumBinomY n k = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    cases n with
    | zero => rfl
    | succ n' =>
      rw [quantumBinomY_succ_succ]
      split_ifs
      · rfl
      all_goals omega

/-- Color symmetry `swapColor (binom(n, k)_x) = binom(n, k)_y`. -/
@[simp] theorem swapColor_quantumBinomX (n k : ℕ) :
    swapColor (quantumBinomX n k) = quantumBinomY n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [quantumBinomX_succ_succ, quantumBinomY_succ_succ]
      split_ifs <;> simp [ih (k' + 1), ih k']

/-- Color symmetry `swapColor (binom(n, k)_y) = binom(n, k)_x`. -/
@[simp] theorem swapColor_quantumBinomY (n k : ℕ) :
    swapColor (quantumBinomY n k) = quantumBinomX n k := by
  rw [← swapColor_quantumBinomX n k, swapColor_swapColor]

/-- Diagonal value `binom(n, n)_x = 1`. -/
@[simp] theorem quantumBinomX_self (n : ℕ) : quantumBinomX n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [quantumBinomX_succ_succ]
    have hnot : ¬ (n > n) := Nat.lt_irrefl n
    rw [ite_eq_right_iff.mpr fun h => (hnot h).elim,
      quantumBinomX_eq_zero_of_lt (Nat.lt_succ_self n), ih]
    have hsub : (n : ℤ) - (n : ℤ) - 1 = -1 := by ring
    rw [hsub]
    split_ifs <;> simp

/-- Diagonal value `binom(n, n)_y = 1`. -/
@[simp] theorem quantumBinomY_self (n : ℕ) : quantumBinomY n n = 1 := by
  rw [← swapColor_quantumBinomX n n, quantumBinomX_self, map_one]

private theorem parity_quantumPairNat (k : ℕ) :
    quantumXNat (2 * k + 1) = quantumYNat (2 * k + 1) ∧
      varX * quantumYNat (2 * k) = varY * quantumXNat (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heven : varX * quantumYNat (2 * k + 2) = varY * quantumXNat (2 * k + 2) := by
      rw [quantumYNat_succ_succ, quantumXNat_succ_succ, ih.1]
      calc
        varX * (varY * quantumYNat (2 * k + 1) - quantumYNat (2 * k))
            = varY * varX * quantumYNat (2 * k + 1) - varX * quantumYNat (2 * k) := by ring
        _ = varY * varX * quantumYNat (2 * k + 1) - varY * quantumXNat (2 * k) := by rw [ih.2]
        _ = varY * (varX * quantumYNat (2 * k + 1) - quantumXNat (2 * k)) := by ring
    have hodd : quantumXNat (2 * k + 3) = quantumYNat (2 * k + 3) := by
      rw [quantumXNat_succ_succ (2 * k + 1), quantumYNat_succ_succ (2 * k + 1), heven, ih.1]
    exact ⟨hodd, heven⟩

private theorem quantumX_eq_quantumY_of_odd {n : ℤ} (hn : Odd n) :
    quantumX n = quantumY n := by
  cases n with
  | ofNat m =>
    have hm : Odd m := by
      rcases hn with ⟨k, hk⟩
      change (m : ℤ) = 2 * k + 1 at hk
      exact ⟨Int.toNat k, by omega⟩
    rcases hm with ⟨k, rfl⟩
    exact (parity_quantumPairNat k).1
  | negSucc m =>
    have hm : Odd (m + 1) := by
      rcases hn with ⟨k, hk⟩
      exact ⟨Int.toNat (-k - 1), by omega⟩
    rcases hm with ⟨k, hk⟩
    rw [quantumX_negSucc, quantumY_negSucc, hk, (parity_quantumPairNat k).1]

private theorem varX_mul_quantumY_of_even {n : ℤ} (hn : Even n) :
    varX * quantumY n = varY * quantumX n := by
  cases n with
  | ofNat m =>
    have hm : Even m := by
      rcases hn with ⟨k, hk⟩
      change (m : ℤ) = k + k at hk
      exact ⟨Int.toNat k, by omega⟩
    rcases hm with ⟨k, rfl⟩
    have h2 : k + k = 2 * k := by omega
    change varX * quantumYNat (k + k) = varY * quantumXNat (k + k)
    rw [h2]
    exact (parity_quantumPairNat k).2
  | negSucc m =>
    have hm : Even (m + 1) := by
      rcases hn with ⟨k, hk⟩
      exact ⟨Int.toNat (-k), by omega⟩
    rcases hm with ⟨k, hk⟩
    have h2 : k + k = 2 * k := by omega
    rw [quantumX_negSucc, quantumY_negSucc, hk, h2]
    calc
      varX * -quantumYNat (2 * k) = -(varX * quantumYNat (2 * k)) := by ring
      _ = -(varY * quantumXNat (2 * k)) := by rw [(parity_quantumPairNat k).2]
      _ = varY * -quantumXNat (2 * k) := by ring

private theorem odd_int_of_not_even_nat {m : ℕ} (hm : ¬ Even m) : Odd (m : ℤ) := by
  rcases Nat.not_even_iff_odd.mp hm with ⟨k, hk⟩
  exact ⟨k, by omega⟩

private theorem quantumX_add_split (a b : ℕ) :
    quantumX ((a + b : ℕ) : ℤ) =
      if Even (a + b) then
        quantumX ((b : ℤ) + 1) * quantumX (a : ℤ) - quantumX ((a : ℤ) - 1) * quantumX (b : ℤ)
      else
        quantumY ((b : ℤ) + 1) * quantumX (a : ℤ) - quantumY ((a : ℤ) - 1) * quantumX (b : ℤ) := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    match b with
    | 0 => split_ifs <;> simp
    | 1 =>
      have h1 : ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 := by omega
      by_cases he : Even (a + 1)
      · rw [ite_eq_left_iff.mpr fun h => (h he).elim, h1, quantumX_add_one,
          ← quantumX_eq_quantumY_of_odd (odd_int_of_not_even_nat (Nat.even_add_one.mp he))]
        norm_num
      · rw [ite_eq_right_iff.mpr fun h => (he h).elim,
          quantumX_eq_quantumY_of_odd (odd_int_of_not_even_nat he), h1, quantumY_add_one]
        norm_num
    | b + 2 =>
      have ih1 := ih (b + 1) (by omega)
      have ih0 := ih b (by omega)
      have hpar : Even (a + (b + 2)) ↔ Even (a + b) :=
        ⟨fun ⟨k, hk⟩ => ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ => ⟨k + 1, by omega⟩⟩
      have hpar1 : Even (a + (b + 1)) ↔ ¬ Even (a + b) := by
        rw [show a + (b + 1) = (a + b) + 1 by omega]; exact Nat.even_add_one
      have h1 : ((a + (b + 2) : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) + 2 := by omega
      have h2 : ((a + b : ℕ) : ℤ) + 1 = ((a + (b + 1) : ℕ) : ℤ) := by omega
      have hb1 : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by omega
      have hbx : quantumX ((b + 2 : ℕ) : ℤ) =
          varX * quantumY ((b : ℤ) + 1) - quantumX (b : ℤ) := by
        rw [show ((b + 2 : ℕ) : ℤ) = (b : ℤ) + 2 by omega, quantumX_succ_succ]
      by_cases he : Even (a + b)
      · have he2 : Even (a + (b + 2)) := hpar.mpr he
        have ho1 : ¬ Even (a + (b + 1)) := by rw [hpar1]; exact not_not.mpr he
        rw [ite_eq_left_iff.mpr fun h => (h he2).elim]
        rw [ite_eq_right_iff.mpr fun h => (ho1 h).elim] at ih1
        rw [ite_eq_left_iff.mpr fun h => (h he).elim] at ih0
        rw [h1, quantumX_succ_succ, h2,
          ← quantumX_eq_quantumY_of_odd (odd_int_of_not_even_nat ho1), ih1, ih0, hbx, hb1]
        have hbx3 : quantumX (((b + 2 : ℕ) : ℤ) + 1) =
            varX * quantumY ((b : ℤ) + 1 + 1) - quantumX ((b : ℤ) + 1) := by
          rw [show ((b + 2 : ℕ) : ℤ) + 1 = ((b : ℤ) + 1) + 2 by omega, quantumX_succ_succ]
        have hcross : varX * quantumY ((a : ℤ) - 1) * quantumX ((b : ℤ) + 1) =
            quantumX ((a : ℤ) - 1) * (varX * quantumY ((b : ℤ) + 1)) := by
          rcases Int.even_or_odd ((a : ℤ) - 1) with hea | hoa
          · have heb : Even ((b : ℤ) + 1) := by
              rcases he with ⟨k, hk⟩; rcases hea with ⟨r, hr⟩; exact ⟨k - r, by omega⟩
            rw [varX_mul_quantumY_of_even hea]
            linear_combination quantumX ((a : ℤ) - 1) * (varX_mul_quantumY_of_even heb).symm
          · have hob : Odd ((b : ℤ) + 1) := by
              rcases he with ⟨k, hk⟩; rcases hoa with ⟨r, hr⟩; exact ⟨k - r - 1, by omega⟩
            rw [← quantumX_eq_quantumY_of_odd hoa, ← quantumX_eq_quantumY_of_odd hob]; ring
        rw [hbx3]; linear_combination -hcross
      · have ho2 : ¬ Even (a + (b + 2)) := by rwa [hpar]
        have he1 : Even (a + (b + 1)) := hpar1.mpr he
        rw [ite_eq_right_iff.mpr fun h => (ho2 h).elim]
        rw [ite_eq_left_iff.mpr fun h => (h he1).elim] at ih1
        rw [ite_eq_right_iff.mpr fun h => (he h).elim] at ih0
        rw [quantumX_eq_quantumY_of_odd (odd_int_of_not_even_nat ho2), h1, quantumY_succ_succ, h2,
          ← quantumX_eq_quantumY_of_odd (odd_int_of_not_even_nat he), ih1, ih0, hbx, hb1]
        have hby3 : quantumY (((b + 2 : ℕ) : ℤ) + 1) =
            varY * quantumX ((b : ℤ) + 1 + 1) - quantumY ((b : ℤ) + 1) := by
          rw [show ((b + 2 : ℕ) : ℤ) + 1 = ((b : ℤ) + 1) + 2 by omega, quantumY_succ_succ]
        have hcross : varY * quantumX ((a : ℤ) - 1) * quantumX ((b : ℤ) + 1) =
            quantumY ((a : ℤ) - 1) * (varX * quantumY ((b : ℤ) + 1)) := by
          have hoab : Odd (a + b) := Nat.not_even_iff_odd.mp he
          rcases Int.even_or_odd ((a : ℤ) - 1) with hea | hoa
          · have hob : Odd ((b : ℤ) + 1) := by
              rcases hoab with ⟨k, hk⟩; rcases hea with ⟨r, hr⟩; exact ⟨k - r, by omega⟩
            rw [← varX_mul_quantumY_of_even hea, quantumX_eq_quantumY_of_odd hob]; ring
          · have heb : Even ((b : ℤ) + 1) := by
              rcases hoab with ⟨k, hk⟩; rcases hoa with ⟨r, hr⟩; exact ⟨k - r, by omega⟩
            rw [quantumX_eq_quantumY_of_odd hoa]
            linear_combination quantumY ((a : ℤ) - 1) * (varX_mul_quantumY_of_even heb).symm
        rw [hby3]; linear_combination -hcross

/-- Characterizing factorial-product identity for `quantumBinomX`:
`binom(n, k)_x · ∏_{j=1}^k [j]_x = ∏_{j=0}^{k-1} [n - j]_x`. -/
theorem quantumBinomX_mul_prod (n k : ℕ) :
    quantumBinomX n k * ∏ j ∈ Finset.Icc 1 k, quantumX (j : ℤ) =
      ∏ j ∈ Finset.range k, quantumX ((n : ℤ) - (j : ℤ)) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [quantumBinomX_zero_succ, zero_mul]
      exact (Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k')) (by simp)).symm
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k' =>
      by_cases hgt : k' > n
      · rw [quantumBinomX_eq_zero_of_lt (by omega), zero_mul]
        exact (Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n + 1 < k' + 1))
          (by simp)).symm
      · rw [quantumBinomX_succ_succ, ite_eq_right_iff.mpr fun h => (hgt h).elim]
        have hIcc : ∏ j ∈ Finset.Icc 1 (k' + 1), quantumX (j : ℤ) =
            (∏ j ∈ Finset.Icc 1 k', quantumX (j : ℤ)) * quantumX ((k' + 1 : ℕ) : ℤ) := by
          rw [show Finset.Icc 1 (k' + 1) = insert (k' + 1) (Finset.Icc 1 k') by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.prod_insert (by simp), mul_comm]
        have hRange : ∏ j ∈ Finset.range (k' + 1), quantumX (((n + 1 : ℕ) : ℤ) - (j : ℤ)) =
            quantumX ((n + 1 : ℕ) : ℤ) * ∏ j ∈ Finset.range k', quantumX ((n : ℤ) - (j : ℤ)) := by
          rw [Finset.prod_range_succ']
          simp only [Nat.cast_zero, sub_zero, mul_comm]
          congr 1
          exact Finset.prod_congr rfl fun j _ => congrArg quantumX (by omega)
        have hRangeN : ∏ j ∈ Finset.range (k' + 1), quantumX ((n : ℤ) - (j : ℤ)) =
            (∏ j ∈ Finset.range k', quantumX ((n : ℤ) - (j : ℤ))) *
              quantumX ((n : ℤ) - (k' : ℤ)) :=
          Finset.prod_range_succ _ _
        have hih1 := ih (k' + 1)
        have hih0 := ih k'
        have hsplit := quantumX_add_split (n - k') (k' + 1)
        rw [show (n - k') + (k' + 1) = n + 1 by omega,
          show ((n - k' : ℕ) : ℤ) = (n : ℤ) - (k' : ℤ) by omega,
          show ((k' + 1 : ℕ) : ℤ) + 1 = (k' : ℤ) + 2 by omega] at hsplit
        rw [hRange]
        split_ifs with he
        · rw [ite_eq_left_iff.mpr fun h => (h he).elim] at hsplit
          linear_combination quantumX ((k' : ℤ) + 2) * hih1 +
            quantumX ((k' : ℤ) + 2) * hRangeN -
            quantumX ((n : ℤ) - (k' : ℤ) - 1) * quantumX ((k' + 1 : ℕ) : ℤ) * hih0 -
            quantumX ((n : ℤ) - (k' : ℤ) - 1) * quantumBinomX n k' * hIcc -
            (∏ j ∈ Finset.range k', quantumX ((n : ℤ) - (j : ℤ))) * hsplit
        · rw [ite_eq_right_iff.mpr fun h => (he h).elim] at hsplit
          linear_combination quantumY ((k' : ℤ) + 2) * hih1 +
            quantumY ((k' : ℤ) + 2) * hRangeN -
            quantumY ((n : ℤ) - (k' : ℤ) - 1) * quantumX ((k' + 1 : ℕ) : ℤ) * hih0 -
            quantumY ((n : ℤ) - (k' : ℤ) - 1) * quantumBinomX n k' * hIcc -
            (∏ j ∈ Finset.range k', quantumX ((n : ℤ) - (j : ℤ))) * hsplit

/-- Characterizing factorial-product identity for `quantumBinomY`:
`binom(n, k)_y · ∏_{j=1}^k [j]_y = ∏_{j=0}^{k-1} [n - j]_y`. -/
theorem quantumBinomY_mul_prod (n k : ℕ) :
    quantumBinomY n k * ∏ j ∈ Finset.Icc 1 k, quantumY (j : ℤ) =
      ∏ j ∈ Finset.range k, quantumY ((n : ℤ) - (j : ℤ)) := by
  have h := congrArg swapColor (quantumBinomX_mul_prod n k)
  simpa [map_mul, map_prod] using h

/-- Value `binom(n, 1)_x = [n]_x`. -/
@[simp] theorem quantumBinomX_one_right (n : ℕ) : quantumBinomX n 1 = quantumX (n : ℤ) := by
  simpa using quantumBinomX_mul_prod n 1

/-- Value `binom(n, 1)_y = [n]_y`. -/
@[simp] theorem quantumBinomY_one_right (n : ℕ) : quantumBinomY n 1 = quantumY (n : ℤ) := by
  simpa using quantumBinomY_mul_prod n 1

/-- The `d`-twisted `x`-colored quantum binomial coefficient `binom(n, k)_{x(d)}`. -/
@[expose] def twistedQuantumBinomX (d : ℤ) (n k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  twistSubst d (quantumBinomX n k)

/-- The `d`-twisted `y`-colored quantum binomial coefficient `binom(n, k)_{y(d)}`. -/
@[expose] def twistedQuantumBinomY (d : ℤ) (n k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  twistSubst d (quantumBinomY n k)

/-- Definitional unfolding of `twistedQuantumBinomX`. -/
theorem twistedQuantumBinomX_def (d : ℤ) (n k : ℕ) :
    twistedQuantumBinomX d n k = twistSubst d (quantumBinomX n k) := rfl

/-- Definitional unfolding of `twistedQuantumBinomY`. -/
theorem twistedQuantumBinomY_def (d : ℤ) (n k : ℕ) :
    twistedQuantumBinomY d n k = twistSubst d (quantumBinomY n k) := rfl

/-- Base value `binom(n, 0)_{x(d)} = 1`. -/
@[simp] theorem twistedQuantumBinomX_zero_right (d : ℤ) (n : ℕ) :
    twistedQuantumBinomX d n 0 = 1 := by
  simp [twistedQuantumBinomX_def]

/-- Base value `binom(n, 0)_{y(d)} = 1`. -/
@[simp] theorem twistedQuantumBinomY_zero_right (d : ℤ) (n : ℕ) :
    twistedQuantumBinomY d n 0 = 1 := by
  simp [twistedQuantumBinomY_def]

/-- Diagonal value `binom(n, n)_{x(d)} = 1`. -/
@[simp] theorem twistedQuantumBinomX_self (d : ℤ) (n : ℕ) :
    twistedQuantumBinomX d n n = 1 := by
  simp [twistedQuantumBinomX_def]

/-- Diagonal value `binom(n, n)_{y(d)} = 1`. -/
@[simp] theorem twistedQuantumBinomY_self (d : ℤ) (n : ℕ) :
    twistedQuantumBinomY d n n = 1 := by
  simp [twistedQuantumBinomY_def]

/-- Value `binom(n, 1)_{x(d)} = [n]_{x(d)}`. -/
@[simp] theorem twistedQuantumBinomX_one_right (d : ℤ) (n : ℕ) :
    twistedQuantumBinomX d n 1 = twistedQuantumX d (n : ℤ) := by
  simp [twistedQuantumBinomX_def, twistedQuantumX_def]

/-- Value `binom(n, 1)_{y(d)} = [n]_{y(d)}`. -/
@[simp] theorem twistedQuantumBinomY_one_right (d : ℤ) (n : ℕ) :
    twistedQuantumBinomY d n 1 = twistedQuantumY d (n : ℤ) := by
  simp [twistedQuantumBinomY_def, twistedQuantumY_def]

/-- Characterizing factorial-product identity for `twistedQuantumBinomX`:
`binom(n, k)_{x(d)} · ∏_{j=1}^k [j]_{x(d)} = ∏_{j=0}^{k-1} [n - j]_{x(d)}`. -/
theorem twistedQuantumBinomX_mul_prod (d : ℤ) (n k : ℕ) :
    twistedQuantumBinomX d n k * ∏ j ∈ Finset.Icc 1 k, twistedQuantumX d (j : ℤ) =
      ∏ j ∈ Finset.range k, twistedQuantumX d ((n : ℤ) - (j : ℤ)) := by
  have h := congrArg (twistSubst d) (quantumBinomX_mul_prod n k)
  simpa [twistedQuantumBinomX_def, twistedQuantumX_def, map_mul, map_prod] using h

/-- Characterizing factorial-product identity for `twistedQuantumBinomY`:
`binom(n, k)_{y(d)} · ∏_{j=1}^k [j]_{y(d)} = ∏_{j=0}^{k-1} [n - j]_{y(d)}`. -/
theorem twistedQuantumBinomY_mul_prod (d : ℤ) (n k : ℕ) :
    twistedQuantumBinomY d n k * ∏ j ∈ Finset.Icc 1 k, twistedQuantumY d (j : ℤ) =
      ∏ j ∈ Finset.range k, twistedQuantumY d ((n : ℤ) - (j : ℤ)) := by
  have h := congrArg (twistSubst d) (quantumBinomY_mul_prod n k)
  simpa [twistedQuantumBinomY_def, twistedQuantumY_def, map_mul, map_prod] using h

/-! ### Evaluation homomorphism and crystallographic specializations -/

/-- The evaluation ring homomorphism `ℤ[x, y] →+* k` sending `x ↦ a` and `y ↦ b`. -/
@[expose] def evalTwoColor {k : Type*} [CommRing k] (a b : k) :
    MvPolynomial (Fin 2) ℤ →+* k :=
  MvPolynomial.eval₂Hom (Int.castRingHom k) (fun i : Fin 2 => if i = 0 then a else b)

/-- Definitional unfolding of `evalTwoColor`. -/
theorem evalTwoColor_def {k : Type*} [CommRing k] (a b : k) :
    evalTwoColor a b =
      MvPolynomial.eval₂Hom (Int.castRingHom k) (fun i : Fin 2 => if i = 0 then a else b) := rfl

/-- Evaluation of `varX` under `evalTwoColor a b` is `a`. -/
@[simp] theorem evalTwoColor_varX {k : Type*} [CommRing k] (a b : k) :
    evalTwoColor a b varX = a := by
  simp [evalTwoColor, varX]

/-- Evaluation of `varY` under `evalTwoColor a b` is `b`. -/
@[simp] theorem evalTwoColor_varY {k : Type*} [CommRing k] (a b : k) :
    evalTwoColor a b varY = b := by
  simp [evalTwoColor, varY]

/-- Swapping colors before evaluating at `(a, b)` equals evaluating at `(b, a)`. -/
theorem evalTwoColor_swapColor {k : Type*} [CommRing k] (a b : k)
    (p : MvPolynomial (Fin 2) ℤ) :
    evalTwoColor a b (swapColor p) = evalTwoColor b a p := by
  have hcomp :
      (evalTwoColor a b).comp swapColor.toRingHom = evalTwoColor b a := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [evalTwoColor, swapColor]
    · intro i
      fin_cases i
      · change evalTwoColor a b (swapColor varX) = evalTwoColor b a varX
        simp
      · change evalTwoColor a b (swapColor varY) = evalTwoColor b a varY
        simp
  exact DFunLike.congr_fun hcomp p

/-- Type `A₂` crystallographic specialization: `[3]_x = 0` at `(a, b) = (-1, -1)`. -/
theorem evalTwoColor_typeA2_quantumX_three {k : Type*} [CommRing k] :
    evalTwoColor (-1 : k) (-1) (quantumX 3) = 0 := by
  rw [quantumX_three]
  simp

/-- Type `A₂` crystallographic specialization: `[3]_y = 0` at `(a, b) = (-1, -1)`. -/
theorem evalTwoColor_typeA2_quantumY_three {k : Type*} [CommRing k] :
    evalTwoColor (-1 : k) (-1) (quantumY 3) = 0 := by
  rw [quantumY_three]
  simp

/-- Type `B₂` crystallographic specialization: `[4]_x = 0` at `(a, b) = (-1, -2)`. -/
theorem evalTwoColor_typeB2_quantumX_four {k : Type*} [CommRing k] :
    evalTwoColor (-1 : k) (-2) (quantumX 4) = 0 := by
  have h4 : quantumX 4 = varX * (varX * varY - 1) - varX := by
    have := quantumX_succ_succ 2
    rw [show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num] at this
    rw [this, quantumY_three, quantumX_two]
  rw [h4]
  simp only [map_sub, map_mul, map_one, evalTwoColor_varX, evalTwoColor_varY]
  ring

/-- Type `G₂` crystallographic specialization: `[6]_x = 0` at `(a, b) = (-1, -3)`. -/
theorem evalTwoColor_typeG2_quantumX_six {k : Type*} [CommRing k] :
    evalTwoColor (-1 : k) (-3) (quantumX 6) = 0 := by
  have h4x : quantumX 4 = varX * (varX * varY - 1) - varX := by
    have := quantumX_succ_succ 2
    rw [show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num] at this
    rw [this, quantumY_three, quantumX_two]
  have h5y : quantumY 5 = varY * quantumX 4 - quantumY 3 := by
    have := quantumY_succ_succ 3
    rw [show (3 : ℤ) + 2 = 5 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num] at this
    exact this
  have h6x : quantumX 6 = varX * quantumY 5 - quantumX 4 := by
    have := quantumX_succ_succ 4
    rw [show (4 : ℤ) + 2 = 6 by norm_num, show (4 : ℤ) + 1 = 5 by norm_num] at this
    exact this
  rw [h6x, h5y, h4x, quantumY_three]
  simp only [map_sub, map_mul, map_one, evalTwoColor_varX, evalTwoColor_varY]
  ring

/-- Type `G₂` crystallographic specialization: `[6]_y = 0` at `(a, b) = (-1, -3)`. -/
theorem evalTwoColor_typeG2_quantumY_six {k : Type*} [CommRing k] :
    evalTwoColor (-1 : k) (-3) (quantumY 6) = 0 := by
  have h4y : quantumY 4 = varY * (varX * varY - 1) - varY := by
    have := quantumY_succ_succ 2
    rw [show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num] at this
    rw [this, quantumX_three, quantumY_two]
  have h5x : quantumX 5 = varX * quantumY 4 - quantumX 3 := by
    have := quantumX_succ_succ 3
    rw [show (3 : ℤ) + 2 = 5 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num] at this
    exact this
  have h6y : quantumY 6 = varY * quantumX 5 - quantumY 4 := by
    have := quantumY_succ_succ 4
    rw [show (4 : ℤ) + 2 = 6 by norm_num, show (4 : ℤ) + 1 = 5 by norm_num] at this
    exact this
  rw [h6y, h5x, h4y, quantumX_three]
  simp only [map_sub, map_mul, map_one, evalTwoColor_varX, evalTwoColor_varY]
  ring

end TwoColorQuantum

end
