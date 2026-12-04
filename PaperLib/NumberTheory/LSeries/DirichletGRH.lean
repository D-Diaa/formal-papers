/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The Generalized Riemann Hypothesis for Dirichlet `L`-Functions

This module defines the open conjecture `DirichletGeneralizedRiemannHypothesis` as a `Prop`
predicate asserting that for every modulus `q ≥ 1` and every complex Dirichlet character
`χ : DirichletCharacter ℂ q`, the analytic continuation `χ.LFunction` has no zeros in the
open half-plane `Re(s) > 1 / 2`. All results in this module are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.LSeries.DirichletGeneralizedRiemannHypothesis`: the Generalized
  Riemann Hypothesis for complex Dirichlet character `L`-functions, formulated as a zero-free
  half-plane predicate on `Re(s) > 1 / 2`.

## Main results

* `PaperLib.NumberTheory.LSeries.DirichletGeneralizedRiemannHypothesis.ne_zero`: direct
  application yielding `χ.LFunction s ≠ 0` whenever `1 / 2 < s.re`.
* `PaperLib.NumberTheory.LSeries.DirichletGeneralizedRiemannHypothesis.riemannZeta_ne_zero`:
  specialization to modulus `1`, yielding `riemannZeta s ≠ 0` whenever `1 / 2 < s.re`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Graduate Texts in Mathematics 74,
  Springer, 2000, ISBN 978-0-387-95097-6.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, 2007,
  ISBN 978-0-521-84903-6.
-/

public section

namespace PaperLib.NumberTheory.LSeries

/-- The Generalized Riemann Hypothesis for Dirichlet `L`-functions: for every modulus `q ≥ 1`
and every complex Dirichlet character `χ : DirichletCharacter ℂ q`, `χ.LFunction` has no zeros
in the half-plane `Re(s) > 1 / 2`. -/
@[expose]
def DirichletGeneralizedRiemannHypothesis : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    (1 / 2 : ℝ) < s.re → χ.LFunction s ≠ 0

namespace DirichletGeneralizedRiemannHypothesis

/-- Under `DirichletGeneralizedRiemannHypothesis`, every Dirichlet `L`-function is nonzero on
`Re(s) > 1 / 2`. -/
theorem ne_zero (hGRH : DirichletGeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    χ.LFunction s ≠ 0 :=
  hGRH q χ s hs

/-- Specializing `DirichletGeneralizedRiemannHypothesis` to the trivial character modulo `1`
gives nonvanishing of the Riemann zeta function on `Re(s) > 1 / 2`. -/
theorem riemannZeta_ne_zero (hGRH : DirichletGeneralizedRiemannHypothesis)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    riemannZeta s ≠ 0 := by
  have h1 := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs
  rwa [DirichletCharacter.LFunction_modOne_eq] at h1

end DirichletGeneralizedRiemannHypothesis

end PaperLib.NumberTheory.LSeries
