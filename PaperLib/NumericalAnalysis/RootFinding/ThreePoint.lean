module

public import PaperLib.NumericalAnalysis.RootFinding.TwoPoint

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Two-Weight Three-Point Simple-Zero Multipoint Root-Finding Methods

This module develops the general two-weight three-point root-finding iteration without memory
`threePointWeightStep p q f` for simple analytic zeros over nontrivially normed fields of
characteristic zero, establishing its complete lower-order error cascade through orders `4, 5, 6`
and `7`, the sharp eighth-order weight-jet characterization, local ball contraction, and the exact
eighth-order asymptotic error constant `simpleThreePointErrorConst`:

1. **Three-point iteration map and eighth-order error constant**: `threePointWeightStep`,
   fixed-point and two-point corrector API, and `simpleThreePointErrorConst`.
2. **Division-free surrogate jet calculus and lower-order error cascade**: exact asymptotic error
   constants at orders `4, 5, 6, 7` under sequential vanishing of the bivariate weight jet
   conditions at `(0, 0)`, handling punctured-neighborhood vanishing of `f (newtonStep f x)` via
   isolated zeros of analytic functions without auxiliary nondegeneracy assumptions.
3. **Sharp eighth-order convergence theorem and necessity**: eighth-order asymptotic error constant
   `simpleThreePointErrorConst`, local ball invariance and octic iterate convergence, necessity and
   sufficiency of all six bivariate weight-jet conditions via cubic test polynomials, and an
   explicit polynomial weight realization achieving eighth-order convergence.

## Main declarations

All public declarations live in `namespace PaperLib.NumericalAnalysis`.

- **Iteration map and error constant**: `threePointWeightStep`, `threePointWeightStep_def`,
  `threePointWeightStep_eq_twoPointWeightStep_sub`, `threePointWeightStep_of_map_eq_zero`,
  `IsSimpleZero.threePointWeightStep_self`, `simpleThreePointErrorConst`,
  `simpleThreePointErrorConst_def`.
- **Lower-order error cascade**: `IsSimpleZero.hasAsymptoticErrorConst_threePointWeightStep_four`,
  `IsSimpleZero.hasAsymptoticErrorConst_threePointWeightStep_five`,
  `IsSimpleZero.hasAsymptoticErrorConst_threePointWeightStep_six`,
  `IsSimpleZero.hasAsymptoticErrorConst_threePointWeightStep_seven`,
  `IsSimpleZero.hasConvergenceOrderAt_threePointWeightStep_seven`,
  `IsSimpleZero.hasAsymptoticErrorConst_threePointWeightStep_seven_of_eq`.
- **Sharp eighth-order convergence and characterization**:
  `IsSimpleZero.hasAsymptoticErrorConst_threePointWeightStep`,
  `IsSimpleZero.hasConvergenceOrderAt_threePointWeightStep`,
  `IsSimpleZero.exists_ball_iterate_tendsto_threePointWeightStep`,
  `forall_hasConvergenceOrderAt_threePointWeightStep_iff`,
  `IsSimpleZero.hasConvergenceOrderAt_threePointWeightStep_poly`.
-/

public section

open Asymptotics Filter Function Metric Polynomial Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Iteration Map and Eighth-Order Error Constant -/

section ThreePointDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Simple-zero two-weight three-point iteration step `z - q (u, v) * (f z / deriv f x)` where
`y = newtonStep f x`, `u = f y / f x`, `z = y - p u * (f y / deriv f x)`, and `v = f z / f y`
(evaluating `v` to `0` when `f y = 0` via field division by zero). -/
noncomputable def threePointWeightStep (p : 𝕜 → 𝕜) (q : 𝕜 × 𝕜 → 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  let y := newtonStep f x; let u := f y / f x
  let z := y - p u * (f y / deriv f x); let v := f z / f y
  z - q (u, v) * (f z / deriv f x)

/-- Unfolding equation for `threePointWeightStep`. -/
theorem threePointWeightStep_def (p : 𝕜 → 𝕜) (q : 𝕜 × 𝕜 → 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    threePointWeightStep p q f x =
      let y := newtonStep f x; let u := f y / f x
      let z := y - p u * (f y / deriv f x); let v := f z / f y
      z - q (u, v) * (f z / deriv f x) := by rfl

/-- Corrector-step representation of `threePointWeightStep` from the intermediate two-point iterate
`z = twoPointWeightStep p f x`. -/
theorem threePointWeightStep_eq_twoPointWeightStep_sub (p : 𝕜 → 𝕜) (q : 𝕜 × 𝕜 → 𝕜)
    (f : 𝕜 → 𝕜) (x : 𝕜) :
    threePointWeightStep p q f x =
      let y := newtonStep f x; let z := twoPointWeightStep p f x
      z - q (f y / f x, f z / f y) * (f z / deriv f x) := by
  rw [threePointWeightStep_def, twoPointWeightStep_def]

@[simp, grind =]
theorem threePointWeightStep_of_map_eq_zero (p : 𝕜 → 𝕜) (q : 𝕜 × 𝕜 → 𝕜) {f : 𝕜 → 𝕜} {x : 𝕜}
    (hx : f x = 0) : threePointWeightStep p q f x = x := by simp [threePointWeightStep_def, hx]

/-- A simple zero `α` of `f` is a fixed point of `threePointWeightStep p q f`. -/
theorem IsSimpleZero.threePointWeightStep_self (p : 𝕜 → 𝕜) (q : 𝕜 × 𝕜 → 𝕜) {f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) : threePointWeightStep p q f α = α :=
  threePointWeightStep_of_map_eq_zero p q h.map_eq_zero

/-- Exact eighth-order asymptotic error constant of `threePointWeightStep p q f` at a simple
analytic zero `α` under the sharp eighth-order weight conditions, expressed in terms of the
normalized Taylor ratios `(d₁, d₂, d₃)` of `f` at `α`, univariate weight derivatives `(p₂, p₃, p₄)`
of `p` at `0`, and bivariate partial derivatives `(q₀₂, q₂₁, q₄₀)` of `q` at `(0, 0)`. -/
noncomputable def simpleThreePointErrorConst (p : 𝕜 → 𝕜) (q : 𝕜 × 𝕜 → 𝕜) (f : 𝕜 → 𝕜)
    (α : 𝕜) : 𝕜 :=
  let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
  let d₃ := simpleTaylorRatio f α 3
  let p₂ := iteratedDeriv 2 p 0; let p₃ := iteratedDeriv 3 p 0; let p₄ := iteratedDeriv 4 p 0
  let q₀₂ := bivarPartialDeriv 0 2 q (0, 0); let q₂₁ := bivarPartialDeriv 2 1 q (0, 0)
  let q₄₀ := bivarPartialDeriv 4 0 q (0, 0);
  -(1 / 48 : 𝕜) * d₁ * ((10 - p₂) * d₁ ^ 2 - 2 * d₂) *
    ((3 * q₀₂ * (10 - p₂) ^ 2 + 6 * q₂₁ * (10 - p₂) + q₄₀ -
        p₄ - 8 * p₃ + 108 * p₂ - 1080) * d₁ ^ 4 -
      12 * (q₀₂ * (10 - p₂) + q₂₁ + p₂ - 38) * d₁ ^ 2 * d₂ -
      24 * d₁ * d₃ + 12 * (q₀₂ - 2) * d₂ ^ 2)

/-- Unfolding equation for `simpleThreePointErrorConst`. -/
theorem simpleThreePointErrorConst_def (p : 𝕜 → 𝕜) (q : 𝕜 × 𝕜 → 𝕜) (f : 𝕜 → 𝕜) (α : 𝕜) :
    simpleThreePointErrorConst p q f α =
      let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
      let d₃ := simpleTaylorRatio f α 3
      let p₂ := iteratedDeriv 2 p 0; let p₃ := iteratedDeriv 3 p 0; let p₄ := iteratedDeriv 4 p 0
      let q₀₂ := bivarPartialDeriv 0 2 q (0, 0); let q₂₁ := bivarPartialDeriv 2 1 q (0, 0)
      let q₄₀ := bivarPartialDeriv 4 0 q (0, 0);
      -(1 / 48 : 𝕜) * d₁ * ((10 - p₂) * d₁ ^ 2 - 2 * d₂) *
        ((3 * q₀₂ * (10 - p₂) ^ 2 + 6 * q₂₁ * (10 - p₂) + q₄₀ -
            p₄ - 8 * p₃ + 108 * p₂ - 1080) * d₁ ^ 4 -
          12 * (q₀₂ * (10 - p₂) + q₂₁ + p₂ - 38) * d₁ ^ 2 * d₂ -
          24 * d₁ * d₃ + 12 * (q₀₂ - 2) * d₂ ^ 2) := by rfl

end ThreePointDefs

/-! ### Degree-4 jet polynomial algebra and asymptotic product helpers -/

section JetPolyHelpers

private noncomputable def jet4 {R : Type*} [Semiring R] (a₀ a₁ a₂ a₃ a₄ : R) : Polynomial R :=
  Polynomial.C a₀ + Polynomial.monomial 1 a₁ + Polynomial.monomial 2 a₂ +
    Polynomial.monomial 3 a₃ + Polynomial.monomial 4 a₄

private lemma coeff_jet4 {R : Type*} [Semiring R] (a₀ a₁ a₂ a₃ a₄ : R) :
    (jet4 a₀ a₁ a₂ a₃ a₄).coeff 0 = a₀ ∧ (jet4 a₀ a₁ a₂ a₃ a₄).coeff 1 = a₁ ∧
    (jet4 a₀ a₁ a₂ a₃ a₄).coeff 2 = a₂ ∧ (jet4 a₀ a₁ a₂ a₃ a₄).coeff 3 = a₃ ∧
    (jet4 a₀ a₁ a₂ a₃ a₄).coeff 4 = a₄ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [jet4, coeff_monomial]

private lemma jet4_zero {R : Type*} [Semiring R] (a₁ a₂ a₃ a₄ : R) :
    jet4 0 a₁ a₂ a₃ a₄ = Polynomial.monomial 1 a₁ + Polynomial.monomial 2 a₂ +
      Polynomial.monomial 3 a₃ + Polynomial.monomial 4 a₄ := by simp [jet4]

private lemma jet4_zero_zero {R : Type*} [Semiring R] (a₂ a₃ a₄ : R) :
    jet4 0 0 a₂ a₃ a₄ =
      Polynomial.monomial 2 a₂ + Polynomial.monomial 3 a₃ + Polynomial.monomial 4 a₄ := by
  simp [jet4]

private lemma jet4_ext {R : Type*} [Semiring R] {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : R}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    jet4 a₀ a₁ a₂ a₃ a₄ = jet4 b₀ b₁ b₂ b₃ b₄ := by subst h₀ h₁ h₂ h₃ h₄; rfl

private lemma jet4_add {R : Type*} [Semiring R] (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : R) :
    jet4 a₀ a₁ a₂ a₃ a₄ + jet4 b₀ b₁ b₂ b₃ b₄ =
      jet4 (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄) := by
  simp only [jet4, map_add]; abel

private lemma jet4_sub {R : Type*} [Ring R] (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : R) :
    jet4 a₀ a₁ a₂ a₃ a₄ - jet4 b₀ b₁ b₂ b₃ b₄ =
      jet4 (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) (a₄ - b₄) := by
  simp only [jet4, map_sub]; abel

private lemma truncPoly_zero_jet4 {R : Type*} [Semiring R] (a₀ a₁ a₂ a₃ a₄ : R) :
    truncPoly 0 (jet4 a₀ a₁ a₂ a₃ a₄) = Polynomial.C a₀ := by
  simp [truncPoly_def, (coeff_jet4 _ _ _ _ _).1]

private lemma truncPoly_one_jet4 {R : Type*} [Semiring R] (a₀ a₁ a₂ a₃ a₄ : R) :
    truncPoly 1 (jet4 a₀ a₁ a₂ a₃ a₄) = Polynomial.C a₀ + Polynomial.monomial 1 a₁ := by
  rw [truncPoly_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    (coeff_jet4 _ _ _ _ _).1, (coeff_jet4 _ _ _ _ _).2.1, monomial_zero_left]

private lemma truncPoly_two_jet4 {R : Type*} [Semiring R] (a₀ a₁ a₂ a₃ a₄ : R) :
    truncPoly 2 (jet4 a₀ a₁ a₂ a₃ a₄) =
      Polynomial.C a₀ + Polynomial.monomial 1 a₁ + Polynomial.monomial 2 a₂ := by
  rw [truncPoly_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    (coeff_jet4 _ _ _ _ _).1, (coeff_jet4 _ _ _ _ _).2.1, (coeff_jet4 _ _ _ _ _).2.2.1,
    monomial_zero_left]

private lemma truncPoly_four_jet4 {R : Type*} [Semiring R] (a₀ a₁ a₂ a₃ a₄ : R) :
    truncPoly 4 (jet4 a₀ a₁ a₂ a₃ a₄) = jet4 a₀ a₁ a₂ a₃ a₄ := by
  rw [truncPoly_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    (coeff_jet4 _ _ _ _ _).1, (coeff_jet4 _ _ _ _ _).2.1, (coeff_jet4 _ _ _ _ _).2.2.1,
    (coeff_jet4 _ _ _ _ _).2.2.2.1, (coeff_jet4 _ _ _ _ _).2.2.2.2, monomial_zero_left]
  rfl

private lemma jet4_smul {R : Type*} [CommSemiring R] (c a₀ a₁ a₂ a₃ a₄ : R) :
    truncPoly 4 (Polynomial.C c * jet4 a₀ a₁ a₂ a₃ a₄) =
      jet4 (c * a₀) (c * a₁) (c * a₂) (c * a₃) (c * a₄) := by
  have heq : Polynomial.C c * jet4 a₀ a₁ a₂ a₃ a₄ =
      jet4 (c * a₀) (c * a₁) (c * a₂) (c * a₃) (c * a₄) := by
    simp only [jet4, mul_add, ← Polynomial.C_mul, Polynomial.C_mul_monomial]
  rw [heq, truncPoly_four_jet4]

private lemma truncPoly_four_mul_jet4 {R : Type*} [CommRing R]
    (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : R) :
    truncPoly 4 (jet4 a₀ a₁ a₂ a₃ a₄ * jet4 b₀ b₁ b₂ b₃ b₄) =
      jet4 (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀)
        (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀)
        (a₀ * b₄ + a₁ * b₃ + a₂ * b₂ + a₃ * b₁ + a₄ * b₀) := by
  have hexpand : jet4 a₀ a₁ a₂ a₃ a₄ * jet4 b₀ b₁ b₂ b₃ b₄ =
      (monomial 0 a₀ + monomial 1 a₁ + monomial 2 a₂ + monomial 3 a₃ + monomial 4 a₄) *
        (monomial 0 b₀ + monomial 1 b₁ + monomial 2 b₂ + monomial 3 b₃ + monomial 4 b₄) := by
    simp only [jet4, monomial_zero_left]
  rw [hexpand, truncPoly_def]
  simp only [add_mul, mul_add, monomial_mul_monomial]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_add,
    coeff_monomial, Finsupp.single_apply, Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, add_zero]
  rw [monomial_zero_left]
  exact jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma truncPoly_mul_invJetPoly_eq {𝕜 : Type*} [Field 𝕜] (N : ℕ)
    {P Q B : Polynomial 𝕜} (hQ0 : Q.coeff 0 ≠ 0) (hQB : truncPoly N (Q * B) = 1) :
    truncPoly N (P * invJetPoly N Q) = truncPoly N (P * B) := by
  calc
    truncPoly N (P * invJetPoly N Q)
      = truncPoly N (P * invJetPoly N Q * truncPoly N (Q * B)) := by rw [hQB, mul_one]
    _ = truncPoly N (P * invJetPoly N Q * (Q * B)) := truncPoly_mul_right N _ _
    _ = truncPoly N (Q * invJetPoly N Q * (P * B)) := by congr 1; ring
    _ = truncPoly N (truncPoly N (Q * invJetPoly N Q) * (P * B)) :=
        (truncPoly_mul_left N _ _).symm
    _ = truncPoly N (P * B) := by rw [truncPoly_mul_invJetPoly N hQ0, one_mul]

private lemma inv_jet4_unit {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ : R) :
    truncPoly 4 (jet4 1 b₁ b₂ b₃ b₄ *
      jet4 1 (-b₁) (b₁ ^ 2 - b₂) (-b₁ ^ 3 + 2 * b₁ * b₂ - b₃)
        (b₁ ^ 4 - 3 * b₁ ^ 2 * b₂ + 2 * b₁ * b₃ + b₂ ^ 2 - b₄)) = 1 := by
  rw [truncPoly_four_mul_jet4, show (1 : Polynomial R) = jet4 1 0 0 0 0 by simp [jet4]]
  exact jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma HasJetAt.of_jet4_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : 𝕜}
    (hf : HasJetAt f α N (jet4 a₀ a₁ a₂ a₃ a₄))
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    HasJetAt f α N (jet4 b₀ b₁ b₂ b₃ b₄) := by rwa [← h₀, ← h₁, ← h₂, ← h₃, ← h₄]

private lemma taylorJetPoly_four_eq_jet4 {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (g : 𝕜 → 𝕜) (α : 𝕜) {c : ℕ → 𝕜}
    (hc : ∀ r ≤ 4, iteratedDeriv r g α / (r.factorial : 𝕜) = c r) :
    taylorJetPoly g α 4 = jet4 (c 0) (c 1) (c 2) (c 3) (c 4) := by
  rw [taylorJetPoly_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, monomial_zero_left]
  rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), hc 4 (by decide)]
  rfl

private lemma truncPoly_pow_val1 {R : Type*} [CommRing R] (u₁ u₂ u₃ u₄ : R) :
    truncPoly 4 ((jet4 0 u₁ u₂ u₃ u₄) ^ 0) = jet4 1 0 0 0 0 ∧
    truncPoly 4 ((jet4 0 u₁ u₂ u₃ u₄) ^ 1) = jet4 0 u₁ u₂ u₃ u₄ ∧
    truncPoly 4 ((jet4 0 u₁ u₂ u₃ u₄) ^ 2) =
      jet4 0 0 (u₁ ^ 2) (2 * u₁ * u₂) (2 * u₁ * u₃ + u₂ ^ 2) ∧
    truncPoly 4 ((jet4 0 u₁ u₂ u₃ u₄) ^ 3) = jet4 0 0 0 (u₁ ^ 3) (3 * u₁ ^ 2 * u₂) ∧
    truncPoly 4 ((jet4 0 u₁ u₂ u₃ u₄) ^ 4) = jet4 0 0 0 0 (u₁ ^ 4) := by
  set U := jet4 0 u₁ u₂ u₃ u₄
  have h0 : truncPoly 4 (U ^ 0) = jet4 1 0 0 0 0 := by simp [jet4]
  have h1 : truncPoly 4 (U ^ 1) = jet4 0 u₁ u₂ u₃ u₄ := by rw [pow_one, truncPoly_four_jet4]
  have h2 : truncPoly 4 (U ^ 2) = jet4 0 0 (u₁ ^ 2) (2 * u₁ * u₂) (2 * u₁ * u₃ + u₂ ^ 2) := by
    rw [sq, truncPoly_four_mul_jet4]
    exact jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring)
  have h3 : truncPoly 4 (U ^ 3) = jet4 0 0 0 (u₁ ^ 3) (3 * u₁ ^ 2 * u₂) := by
    rw [pow_succ U 2, ← truncPoly_mul_left, h2, truncPoly_four_mul_jet4]
    exact jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring)
  have h4 : truncPoly 4 (U ^ 4) = jet4 0 0 0 0 (u₁ ^ 4) := by
    rw [pow_succ U 3, ← truncPoly_mul_left, h3, truncPoly_four_mul_jet4]
    exact jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring)
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma truncPoly_pow_val2 {R : Type*} [CommRing R] (v₂ v₃ v₄ : R) :
    truncPoly 4 ((jet4 0 0 v₂ v₃ v₄) ^ 0) = jet4 1 0 0 0 0 ∧
    truncPoly 4 ((jet4 0 0 v₂ v₃ v₄) ^ 1) = jet4 0 0 v₂ v₃ v₄ ∧
    truncPoly 4 ((jet4 0 0 v₂ v₃ v₄) ^ 2) = jet4 0 0 0 0 (v₂ ^ 2) ∧
    truncPoly 4 ((jet4 0 0 v₂ v₃ v₄) ^ 3) = jet4 0 0 0 0 0 ∧
    truncPoly 4 ((jet4 0 0 v₂ v₃ v₄) ^ 4) = jet4 0 0 0 0 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := truncPoly_pow_val1 (0 : R) v₂ v₃ v₄
  exact ⟨h0, h1, h2.trans (jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring)),
    h3.trans (jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring)),
    h4.trans (jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring))⟩

private lemma comp_jet4_val1 {R : Type*} [CommRing R]
    (w₀ w₁ w₂ w₃ w₄ u₁ u₂ u₃ u₄ : R) :
    truncPoly 4 ((jet4 w₀ w₁ w₂ w₃ w₄).comp (jet4 0 u₁ u₂ u₃ u₄)) =
      jet4 w₀ (w₁ * u₁) (w₁ * u₂ + w₂ * u₁ ^ 2)
        (w₁ * u₃ + w₂ * (2 * u₁ * u₂) + w₃ * u₁ ^ 3)
        (w₁ * u₄ + w₂ * (2 * u₁ * u₃ + u₂ ^ 2) + w₃ * (3 * u₁ ^ 2 * u₂) + w₄ * u₁ ^ 4) := by
  obtain ⟨_, _, hU2, hU3, hU4⟩ := truncPoly_pow_val1 u₁ u₂ u₃ u₄
  set U := jet4 0 u₁ u₂ u₃ u₄
  have hcomp : (jet4 w₀ w₁ w₂ w₃ w₄).comp U =
      Polynomial.C w₀ + Polynomial.C w₁ * U + Polynomial.C w₂ * U ^ 2 +
        Polynomial.C w₃ * U ^ 3 + Polynomial.C w₄ * U ^ 4 := by
    simp [jet4, add_comp, C_comp, monomial_comp]
  rw [hcomp, truncPoly_add, truncPoly_add, truncPoly_add, truncPoly_add, truncPoly_C,
    ← truncPoly_mul_right 4 (Polynomial.C w₂), ← truncPoly_mul_right 4 (Polynomial.C w₃),
    ← truncPoly_mul_right 4 (Polynomial.C w₄), hU2, hU3, hU4,
    jet4_smul, jet4_smul, jet4_smul, jet4_smul,
    show (Polynomial.C w₀ : Polynomial R) = jet4 w₀ 0 0 0 0 by simp [jet4],
    jet4_add, jet4_add, jet4_add, jet4_add]
  exact jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma bivar_jet4_eval {R : Type*} [CommRing R] (c : ℕ → ℕ → R)
    (u₁ u₂ u₃ u₄ v₂ v₃ v₄ : R) :
    truncPoly 4 (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
      Polynomial.C (c i j) * (jet4 0 u₁ u₂ u₃ u₄) ^ i * (jet4 0 0 v₂ v₃ v₄) ^ j) =
      jet4 (c 0 0) (c 1 0 * u₁) (c 1 0 * u₂ + c 2 0 * u₁ ^ 2 + c 0 1 * v₂)
        (c 1 0 * u₃ + c 2 0 * (2 * u₁ * u₂) + c 3 0 * u₁ ^ 3 + c 0 1 * v₃ + c 1 1 * (u₁ * v₂))
        (c 1 0 * u₄ + c 2 0 * (2 * u₁ * u₃ + u₂ ^ 2) + c 3 0 * (3 * u₁ ^ 2 * u₂) +
          c 4 0 * u₁ ^ 4 + c 0 1 * v₄ + c 1 1 * (u₁ * v₃ + u₂ * v₂) +
          c 2 1 * (u₁ ^ 2 * v₂) + c 0 2 * v₂ ^ 2) := by
  obtain ⟨hU0, hU1, hU2, hU3, hU4⟩ := truncPoly_pow_val1 u₁ u₂ u₃ u₄
  obtain ⟨hV0, hV1, hV2, hV3, hV4⟩ := truncPoly_pow_val2 v₂ v₃ v₄
  have hterm (i j : ℕ) : truncPoly 4
      (Polynomial.C (c i j) * (jet4 0 u₁ u₂ u₃ u₄) ^ i * (jet4 0 0 v₂ v₃ v₄) ^ j) =
      truncPoly 4 (Polynomial.C (c i j) * truncPoly 4
        (truncPoly 4 ((jet4 0 u₁ u₂ u₃ u₄) ^ i) * truncPoly 4 ((jet4 0 0 v₂ v₃ v₄) ^ j))) := by
    symm; rw [truncPoly_mul_left, truncPoly_mul_right, ← mul_assoc, truncPoly_mul_right]
  simp_rw [truncPoly_sum, hterm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hU0, hU1, hU2, hU3, hU4, hV0, hV1, hV2, hV3, hV4, truncPoly_four_mul_jet4, jet4_smul, jet4_add]
  exact jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma isBigO_pow_le_local {𝕜 : Type*} [NormedField 𝕜] (α : 𝕜) {m n : ℕ} (hmn : m ≤ n) :
    (fun x ↦ (x - α) ^ n) =O[𝓝 α] (fun x ↦ (x - α) ^ m) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds α zero_lt_one] with x hx
  simp only [norm_pow, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_iff_norm.mp hx).le hmn

private lemma hasConvergenceOrderAt_of_le {𝕜 : Type*} [NormedField 𝕜]
    {Φ : 𝕜 → 𝕜} {α : 𝕜} {m n : ℕ} (hmn : m ≤ n) (hΦ : HasConvergenceOrderAt Φ α n) :
    HasConvergenceOrderAt Φ α m := by
  rw [hasConvergenceOrderAt_iff] at hΦ ⊢
  exact hΦ.trans (isBigO_pow_le_local α hmn)

private lemma eq_zero_of_hasAsymptoticErrorConst_of_order_eight
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {Φ : 𝕜 → 𝕜} {α T : 𝕜} {r : ℕ}
    (hT : HasAsymptoticErrorConst Φ α r T) (h8 : HasConvergenceOrderAt Φ α 8)
    (hr : r + 1 ≤ 8) : T = 0 := by
  by_contra hne
  exact hT.not_hasConvergenceOrderAt_succ hne (hasConvergenceOrderAt_of_le hr h8)

private lemma hasAsymptoticErrorConst_of_mul_jet {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Φ A B : 𝕜 → 𝕜} {α a₄ : 𝕜} {P : Polynomial 𝕜} {k : ℕ}
    (hev : ∀ᶠ x in 𝓝 α, Φ x - α = A x * B x)
    (hA : HasJetAt A α 4 (Polynomial.monomial 4 a₄))
    (hB : HasJetAt B α 4 P) (hk : k ≤ 4) (hP0 : ∀ j < k, P.coeff j = 0) :
    HasAsymptoticErrorConst Φ α (4 + k) (a₄ * P.coeff k) := by
  have hA_err : (fun x ↦ A x - a₄ * (x - α) ^ 4) =O[𝓝 α] (fun x ↦ (x - α) ^ 5) := by
    simpa [hasJetAt_def, eval_monomial] using hA
  have hBk : HasJetAt B α k (truncPoly k P) := hasJetAt_truncPoly_iff.mpr (hB.of_le hk)
  have htrunc : truncPoly k P = Polynomial.monomial k (P.coeff k) := by
    ext j; rw [coeff_truncPoly, coeff_monomial]
    by_cases hjk : j < k
    · simp [hjk.le, hjk.ne', hP0 j hjk]
    · rcases eq_or_lt_of_le (Nat.not_lt.mp hjk) with rfl | hgt
      · simp
      · simp [Nat.not_le.mpr hgt, hgt.ne]
  have hB_err : (fun x ↦ B x - P.coeff k * (x - α) ^ k) =O[𝓝 α]
      (fun x ↦ (x - α) ^ (k + 1)) := by
    rw [htrunc, hasJetAt_def] at hBk; simpa [eval_monomial] using hBk
  have hB_pow : B =O[𝓝 α] (fun x ↦ (x - α) ^ k) := hB.isBigO_pow (by lia) hP0
  have h1 : (fun x ↦ (A x - a₄ * (x - α) ^ 4) * B x) =O[𝓝 α]
      (fun x ↦ (x - α) ^ (4 + k + 1)) :=
    (hA_err.mul hB_pow).congr' EventuallyEq.rfl
      (Eventually.of_forall fun x ↦ by dsimp only; rw [← pow_add, show 5 + k = 4 + k + 1 by lia])
  have h2 : (fun x ↦ a₄ * (x - α) ^ 4 * (B x - P.coeff k * (x - α) ^ k)) =O[𝓝 α]
      (fun x ↦ (x - α) ^ (4 + k + 1)) :=
    (((isBigO_refl (fun x ↦ (x - α) ^ 4) (𝓝 α)).const_mul_left a₄).mul hB_err).congr'
      EventuallyEq.rfl (Eventually.of_forall fun x ↦ by dsimp only; rw [← pow_add, Nat.add_assoc])
  rw [hasAsymptoticErrorConst_iff]
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev] with x hx; rw [hx, pow_add]; ring

end JetPolyHelpers

/-! ### 2. Division-Free Surrogate Jet Calculus and Lower-Order Error Cascade -/

section SurrogateAndCascade

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

private lemma hasJetAt_normalized_cofactor_four {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    HasJetAt (fun x ↦ multipleZeroCofactor f α 1 x / deriv f α) α 4
      (jet4 1 (simpleTaylorRatio f α 1) (simpleTaylorRatio f α 2)
        (simpleTaylorRatio f α 3) (simpleTaylorRatio f α 4)) := by
  have h1 : IsMultipleZero f α 1 := h.isMultipleZero_one
  have han : AnalyticAt 𝕜 (fun x ↦ multipleZeroCofactor f α 1 x / deriv f α) α :=
    h1.analyticAt_cofactor.div analyticAt_const h.deriv_ne_zero
  have hgα : multipleZeroCofactor f α 1 α = deriv f α := by simpa using h1.cofactor_apply_self
  have heq := taylorJetPoly_four_eq_jet4 (c := simpleTaylorRatio f α)
    (fun x ↦ multipleZeroCofactor f α 1 x / deriv f α) α fun r _ ↦ by
      rw [iteratedDeriv_div_const, div_div, mul_comm (deriv f α), ← hgα,
        h1.iteratedDeriv_cofactor_div r, multipleTaylorRatio_one_eq_simpleTaylorRatio]
  rw [simpleTaylorRatio_zero h.deriv_ne_zero] at heq
  exact heq ▸ HasJetAt.of_analyticAt han 4

private lemma hasJetAt_normalized_deriv_four {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    HasJetAt (fun x ↦ deriv f x / deriv f α) α 4
      (jet4 1 (2 * simpleTaylorRatio f α 1) (3 * simpleTaylorRatio f α 2)
        (4 * simpleTaylorRatio f α 3) (5 * simpleTaylorRatio f α 4)) := by
  have han : AnalyticAt 𝕜 (fun x ↦ deriv f x / deriv f α) α :=
    h.analyticAt.deriv.div analyticAt_const h.deriv_ne_zero
  have heq := taylorJetPoly_four_eq_jet4
    (c := fun r ↦ ((r + 1 : ℕ) : 𝕜) * simpleTaylorRatio f α r)
    (fun x ↦ deriv f x / deriv f α) α fun r _ ↦ by
      have hr_ne : (r.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hr1_ne : ((r + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      rw [iteratedDeriv_div_const, ← iteratedDeriv_succ', simpleTaylorRatio_def,
        Nat.factorial_succ, Nat.cast_mul]
      field_simp [hr_ne, hr1_ne, h.deriv_ne_zero]
  exact (heq ▸ HasJetAt.of_analyticAt han 4).of_jet4_eq
    (by simp [simpleTaylorRatio_zero h.deriv_ne_zero])
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

end SurrogateAndCascade

section DeltaPolyDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private noncomputable abbrev threePointDeltaCoeffs (p : 𝕜 → 𝕜) (q : 𝕜 × 𝕜 → 𝕜) (f : 𝕜 → 𝕜)
    (α : 𝕜) : 𝕜 × 𝕜 × 𝕜 × 𝕜 × 𝕜 :=
  let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
  let d₃ := simpleTaylorRatio f α 3; let d₄ := simpleTaylorRatio f α 4
  let p₂ := iteratedDeriv 2 p 0; let p₃ := iteratedDeriv 3 p 0; let p₄ := iteratedDeriv 4 p 0
  let K := (10 - p₂) * d₁ ^ 2 - 2 * d₂
  let u₁ := d₁; let u₂ := 2 * d₂ - 3 * d₁ ^ 2
  let u₃ := 3 * d₃ - 10 * d₁ * d₂ + 8 * d₁ ^ 3
  let u₄ := 4 * d₄ - 14 * d₁ * d₃ - 8 * d₂ ^ 2 + 37 * d₁ ^ 2 * d₂ - 20 * d₁ ^ 4
  let v₂ := (10 - p₂) / 2 * d₁ ^ 2 - d₂
  let v₃ := (20 - 2 * p₂) * d₁ * d₂ - (26 - 4 * p₂ + p₃ / 6) * d₁ ^ 3 - 2 * d₃
  let v₄ := (29 - 3 * p₂) * d₁ * d₃ + (19 - 2 * p₂) * d₂ ^ 2 - 3 * d₄ -
    (130 - 43 / 2 * p₂ + p₃) * d₁ ^ 2 * d₂ +
    (93 - 41 / 2 * p₂ + 11 / 6 * p₃ - p₄ / 24) * d₁ ^ 4
  let c₀₀ := q (0, 0); let c₁₀ := bivarPartialDeriv 1 0 q (0, 0)
  let c₀₁ := bivarPartialDeriv 0 1 q (0, 0); let c₂₀ := bivarPartialDeriv 2 0 q (0, 0) / 2
  let c₁₁ := bivarPartialDeriv 1 1 q (0, 0); let c₀₂ := bivarPartialDeriv 0 2 q (0, 0) / 2
  let c₃₀ := bivarPartialDeriv 3 0 q (0, 0) / 6; let c₂₁ := bivarPartialDeriv 2 1 q (0, 0) / 2
  let c₄₀ := bivarPartialDeriv 4 0 q (0, 0) / 24
  (1 - c₀₀, 2 * d₁ - c₁₀ * u₁, 3 * d₂ - (c₁₀ * u₂ + c₂₀ * u₁ ^ 2 + c₀₁ * v₂),
   4 * d₃ - (c₁₀ * u₃ + c₂₀ * (2 * u₁ * u₂) + c₃₀ * u₁ ^ 3 + c₀₁ * v₃ + c₁₁ * (u₁ * v₂)),
   5 * d₄ - (c₁₀ * u₄ + c₂₀ * (2 * u₁ * u₃ + u₂ ^ 2) + c₃₀ * (3 * u₁ ^ 2 * u₂) +
     c₄₀ * u₁ ^ 4 + c₀₁ * v₄ + c₁₁ * (u₁ * v₃ + u₂ * v₂) +
     c₂₁ * (u₁ ^ 2 * v₂) + c₀₂ * v₂ ^ 2 + c₀₀ * (1 / 2 * d₁ ^ 2 * K)))

private noncomputable def threePointDeltaPoly (p : 𝕜 → 𝕜) (q : 𝕜 × 𝕜 → 𝕜) (f : 𝕜 → 𝕜)
    (α : 𝕜) : Polynomial 𝕜 :=
  let c := threePointDeltaCoeffs p q f α
  jet4 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2

private lemma coeff_threePointDeltaPoly (p : 𝕜 → 𝕜) (q : 𝕜 × 𝕜 → 𝕜) (f : 𝕜 → 𝕜) (α : 𝕜) :
    let c := threePointDeltaCoeffs p q f α
    (threePointDeltaPoly p q f α).coeff 0 = c.1 ∧ (threePointDeltaPoly p q f α).coeff 1 = c.2.1 ∧
    (threePointDeltaPoly p q f α).coeff 2 = c.2.2.1 ∧
    (threePointDeltaPoly p q f α).coeff 3 = c.2.2.2.1 ∧
    (threePointDeltaPoly p q f α).coeff 4 = c.2.2.2.2 :=
  coeff_jet4 _ _ _ _ _

end DeltaPolyDefs

section SurrogateAndCascadeProofs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

private lemma hasJetAt_surrogate_ratio {p f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) (hp : AnalyticAt 𝕜 p 0) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2) :
    let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
    let d₃ := simpleTaylorRatio f α 3; let d₄ := simpleTaylorRatio f α 4
    let p₂ := iteratedDeriv 2 p 0; let p₃ := iteratedDeriv 3 p 0; let p₄ := iteratedDeriv 4 p 0
    let F₁ := fun w ↦ multipleZeroCofactor f α 1 w / deriv f α
    let D := fun x ↦ deriv f x / deriv f α
    let y := newtonStep f; let u := fun x ↦ f (y x) / f x; let z := twoPointWeightStep p f
    HasJetAt (fun x ↦ ((F₁ (y x))⁻¹ - p (u x) / D x) * F₁ (z x)) α 4
      (jet4 0 0 ((10 - p₂) / 2 * d₁ ^ 2 - d₂)
        ((20 - 2 * p₂) * d₁ * d₂ - (26 - 4 * p₂ + p₃ / 6) * d₁ ^ 3 - 2 * d₃)
        ((29 - 3 * p₂) * d₁ * d₃ + (19 - 2 * p₂) * d₂ ^ 2 - 3 * d₄ -
          (130 - 43 / 2 * p₂ + p₃) * d₁ ^ 2 * d₂ +
          (93 - 41 / 2 * p₂ + 11 / 6 * p₃ - p₄ / 24) * d₁ ^ 4)) := by
  intro d₁ d₂ d₃ d₄ p₂ p₃ p₄ F₁ D y u z
  have hF₁ : HasJetAt F₁ α 4 (jet4 1 d₁ d₂ d₃ d₄) := hasJetAt_normalized_cofactor_four h
  have hD : HasJetAt D α 4 (jet4 1 (2 * d₁) (3 * d₂) (4 * d₃) (5 * d₄)) :=
    hasJetAt_normalized_deriv_four h
  have hG₂ : HasJetAt (fun w ↦ F₁ (α + w)) 0 2
      (Polynomial.C 1 + Polynomial.monomial 1 d₁ + Polynomial.monomial 2 d₂) := by
    have hshift : HasJetAt (fun w ↦ F₁ (α + w)) 0 2 (jet4 1 d₁ d₂ d₃ d₄) := by
      rw [hasJetAt_def]
      exact (((hasJetAt_def _ _ _ _).mp (hF₁.of_le (by decide : 2 ≤ 4))).comp_tendsto
        (by simpa using (continuous_const.add continuous_id).tendsto (0 : 𝕜))).congr'
        (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ by simp)
    simpa only [truncPoly_two_jet4] using hasJetAt_truncPoly_iff.mpr hshift
  have hey : HasJetAt (fun x ↦ y x - α) α 4
      (jet4 0 0 d₁ (2 * (d₂ - d₁ ^ 2)) (3 * d₃ - 7 * d₁ * d₂ + 4 * d₁ ^ 3)) := by
    rw [jet4_zero_zero]; exact h.hasJetAt_newtonStep_sub
  have hF₁y : HasJetAt (fun x ↦ F₁ (y x)) α 4
      (jet4 1 0 (d₁ ^ 2) (2 * d₁ * (d₂ - d₁ ^ 2))
        (3 * d₁ * d₃ - 6 * d₁ ^ 2 * d₂ + 4 * d₁ ^ 4)) := by
    have hcomp := hey.comp_of_vanish (v := 2) (by decide) (by decide)
      (fun j hj ↦ by
        rcases j with _ | _ | j
        · exact (coeff_jet4 _ _ _ _ _).1
        · exact (coeff_jet4 _ _ _ _ _).2.1
        · lia) hG₂ (by decide)
    have htr : truncPoly 4
        ((Polynomial.C 1 + Polynomial.monomial 1 d₁ + Polynomial.monomial 2 d₂).comp
          (jet4 0 0 d₁ (2 * (d₂ - d₁ ^ 2)) (3 * d₃ - 7 * d₁ * d₂ + 4 * d₁ ^ 3))) =
        jet4 1 0 (d₁ ^ 2) (2 * d₁ * (d₂ - d₁ ^ 2))
          (3 * d₁ * d₃ - 6 * d₁ ^ 2 * d₂ + 4 * d₁ ^ 4) := by
      rw [show Polynomial.C 1 + Polynomial.monomial 1 d₁ + Polynomial.monomial 2 d₂ =
        jet4 1 d₁ d₂ 0 0 by simp [jet4], comp_jet4_val1]
      exact jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring)
    rw [htr] at hcomp; simpa only [add_sub_cancel] using hcomp
  have hF₁y_inv : HasJetAt (fun x ↦ (F₁ (y x))⁻¹) α 4
      (jet4 1 0 (-d₁ ^ 2) (-2 * d₁ * (d₂ - d₁ ^ 2))
        (-3 * d₁ * d₃ + 6 * d₁ ^ 2 * d₂ - 3 * d₁ ^ 4)) := by
    have h0 : (jet4 (1 : 𝕜) 0 (d₁ ^ 2) (2 * d₁ * (d₂ - d₁ ^ 2))
        (3 * d₁ * d₃ - 6 * d₁ ^ 2 * d₂ + 4 * d₁ ^ 4)).coeff 0 ≠ 0 := by
      rw [(coeff_jet4 _ _ _ _ _).1]; exact one_ne_zero
    have hinv := (HasJetAt.const (1 : 𝕜) α 4).div hF₁y h0
    rw [truncPoly_mul_invJetPoly_eq 4 h0
      (inv_jet4_unit 0 (d₁ ^ 2) (2 * d₁ * (d₂ - d₁ ^ 2))
        (3 * d₁ * d₃ - 6 * d₁ ^ 2 * d₂ + 4 * d₁ ^ 4)),
      show (Polynomial.C (1 : 𝕜) : Polynomial 𝕜) = jet4 1 0 0 0 0 by simp [jet4],
      truncPoly_four_mul_jet4] at hinv
    exact HasJetAt.congr (Eventually.of_forall fun x ↦ one_div (F₁ (y x)))
      (hinv.of_jet4_eq (by ring) (by ring) (by ring) (by ring) (by ring))
  have hu : HasJetAt u α 4
      (jet4 0 d₁ (2 * d₂ - 3 * d₁ ^ 2) (3 * d₃ - 10 * d₁ * d₂ + 8 * d₁ ^ 3)
        (4 * d₄ - 14 * d₁ * d₃ - 8 * d₂ ^ 2 + 37 * d₁ ^ 2 * d₂ - 20 * d₁ ^ 4)) := by
    rw [jet4_zero]; exact h.hasJetAt_newtonRatio
  have hp_jet : HasJetAt p 0 4 (jet4 1 2 (p₂ / 2) (p₃ / 6) (p₄ / 24)) := by
    have htay := HasJetAt.of_analyticAt hp 4
    rw [taylorJetPoly_def] at htay
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial, Nat.mul_one,
      Nat.cast_one, iteratedDeriv_zero, iteratedDeriv_one, hp₀, hp₁, div_one,
      monomial_zero_left] at htay
    exact htay
  have hpu := hu.comp_of_vanish (v := 1) (by decide) (by decide)
    (fun j hj ↦ by rw [Nat.lt_one_iff.mp hj]; exact (coeff_jet4 _ _ _ _ _).1) hp_jet (by decide)
  rw [comp_jet4_val1] at hpu
  have hD0 : (jet4 (1 : 𝕜) (2 * d₁) (3 * d₂) (4 * d₃) (5 * d₄)).coeff 0 ≠ 0 := by
    rw [(coeff_jet4 _ _ _ _ _).1]; exact one_ne_zero
  have hpu_div_D := hpu.div hD hD0
  rw [truncPoly_mul_invJetPoly_eq 4 hD0 (inv_jet4_unit (2 * d₁) (3 * d₂) (4 * d₃) (5 * d₄)),
    truncPoly_four_mul_jet4] at hpu_div_D
  have hw := hF₁y_inv.sub hpu_div_D
  rw [jet4_sub] at hw
  have hw' : HasJetAt (fun x ↦ (F₁ (y x))⁻¹ - p (u x) / D x) α 4
      (jet4 0 0 ((10 - p₂) / 2 * d₁ ^ 2 - d₂)
        ((20 - 2 * p₂) * d₁ * d₂ - (26 - 4 * p₂ + p₃ / 6) * d₁ ^ 3 - 2 * d₃)
        ((29 - 3 * p₂) * d₁ * d₃ + (19 - 2 * p₂) * d₂ ^ 2 - 3 * d₄ -
          (130 - 43 / 2 * p₂ + p₃) * d₁ ^ 2 * d₂ +
          (93 - 41 / 2 * p₂ + 11 / 6 * p₃ - p₄ / 24) * d₁ ^ 4)) :=
    hw.of_jet4_eq (by ring) (by ring) (by ring) (by ring) (by ring)
  have hez2 : HasJetAt (fun x ↦ z x - α) α 2 (jet4 0 0 0 0 0) := by
    have hez := (h.hasJetAt_twoPointWeightStep_sub hp).of_le (by decide : 2 ≤ 4)
    rw [hp₀, hp₁, sub_self, mul_zero, monomial_zero_right, zero_add] at hez
    have htr := hasJetAt_truncPoly_iff.mpr hez
    have h0 : truncPoly 2 (Polynomial.monomial 3
          (-2 * d₂ * (-1 + (1 : 𝕜)) + d₁ ^ 2 * (-2 + 4 * 1 - 2)) +
        Polynomial.monomial 4 (1 / 2 * (-6 * d₃ * (-1 + 1) +
          2 * d₁ * d₂ * (-7 + 14 * 1 - 4 * 2) + d₁ ^ 3 * (8 - 26 * 1 + 14 * 2 - p₂)))) =
        jet4 0 0 0 0 0 := by simp [truncPoly_def, Finset.sum_range_succ, coeff_monomial, jet4]
    rwa [h0] at htr
  have hF₁z2 : HasJetAt (fun x ↦ F₁ (z x)) α 2 (Polynomial.C 1) := by
    have hcomp := hez2.comp_of_vanish (v := 3) (by decide) (by decide)
      (fun j hj ↦ by
        rcases j with _ | _ | _ | j
        · exact (coeff_jet4 _ _ _ _ _).1
        · exact (coeff_jet4 _ _ _ _ _).2.1
        · exact (coeff_jet4 _ _ _ _ _).2.2.1
        · lia) hG₂ (by decide)
    have htr : truncPoly 2
        ((Polynomial.C 1 + Polynomial.monomial 1 d₁ + Polynomial.monomial 2 d₂).comp
          (jet4 0 0 0 0 0)) = Polynomial.C 1 := by
      simp [jet4, truncPoly_def, Finset.sum_range_succ, coeff_one]
    rw [htr] at hcomp; simpa only [add_sub_cancel] using hcomp
  have hprod := hw'.mul_of_vanish (v := 2) (by decide)
    (fun j hj ↦ by
      rcases j with _ | _ | j
      · exact (coeff_jet4 _ _ _ _ _).1
      · exact (coeff_jet4 _ _ _ _ _).2.1
      · lia) hF₁z2 (by decide)
  rwa [Polynomial.C_1, mul_one, truncPoly_four_jet4] at hprod

private lemma hasJetAt_threePoint_factors {p : 𝕜 → 𝕜} {q : 𝕜 × 𝕜 → 𝕜} {f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) (hp : AnalyticAt 𝕜 p 0) (hq : AnalyticAt 𝕜 q (0, 0))
    (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2)
    (hfy_ne : ∀ᶠ x in 𝓝[≠] α, f (newtonStep f x) ≠ 0) :
    let F₁ := fun w ↦ multipleZeroCofactor f α 1 w / deriv f α
    let D := fun x ↦ deriv f x / deriv f α
    let y := newtonStep f; let u := fun x ↦ f (y x) / f x
    let z := twoPointWeightStep p f; let v := fun x ↦ f (z x) / f (y x)
    let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
    let K := (10 - iteratedDeriv 2 p 0) * d₁ ^ 2 - 2 * d₂
    (∀ᶠ x in 𝓝 α, threePointWeightStep p q f x - α =
      ((z x - α) / D x) * (D x - q (u x, v x) * F₁ (z x))) ∧
    HasJetAt (fun x ↦ (z x - α) / D x) α 4 (Polynomial.monomial 4 (1 / 2 * d₁ * K)) ∧
    HasJetAt (fun x ↦ D x - q (u x, v x) * F₁ (z x)) α 4 (threePointDeltaPoly p q f α) := by
  intro F₁ D y u z v d₁ d₂ K
  set d₃ := simpleTaylorRatio f α 3; set d₄ := simpleTaylorRatio f α 4
  set p₂ := iteratedDeriv 2 p 0
  have h1 : IsMultipleZero f α 1 := h.isMultipleZero_one
  have hfx_fac : ∀ w, f w / deriv f α = (w - α) * F₁ w := fun w ↦ by
    rw [show f w = (w - α) * multipleZeroCofactor f α 1 w by
      simpa using h1.eq_pow_mul_cofactor w, mul_div_assoc]
  have hD_jet : HasJetAt D α 4 (jet4 1 (2 * d₁) (3 * d₂) (4 * d₃) (5 * d₄)) :=
    hasJetAt_normalized_deriv_four h
  have hD_ne : ∀ᶠ x in 𝓝 α, D x ≠ 0 :=
    hD_jet.continuousAt.eventually_ne
      (by rw [hD_jet.self_eq_coeff_zero, (coeff_jet4 _ _ _ _ _).1]; exact one_ne_zero)
  have hv_eq : (fun x ↦ ((F₁ (y x))⁻¹ - p (u x) / D x) * F₁ (z x)) =ᶠ[𝓝 α] v := by
    filter_upwards [eventually_nhdsWithin_iff.mp hfy_ne, hD_ne] with x hx_fy hxD
    rcases eq_or_ne x α with hxα | hxα
    · rw [hxα]
      have hF₁α : F₁ α = 1 := by
        dsimp only [F₁]
        rw [show multipleZeroCofactor f α 1 α = deriv f α by simpa using h1.cofactor_apply_self,
          div_self h.deriv_ne_zero]
      have huα : u α = 0 := by dsimp only [u, y]; rw [h.newtonStep_self, h.map_eq_zero, zero_div]
      have hDα : D α = 1 := div_self h.deriv_ne_zero
      change ((F₁ (y α))⁻¹ - p (u α) / D α) * F₁ (z α) = f (z α) / f (y α)
      rw [show y α = α from h.newtonStep_self, show z α = α from h.twoPointWeightStep_self p,
        h.map_eq_zero, hF₁α, huα, hp₀, hDα]; simp
    · have hfy_div_ne : f (y x) / deriv f α ≠ 0 := div_ne_zero (hx_fy hxα) h.deriv_ne_zero
      have hfac_y := hfx_fac (y x)
      have hey_ne : y x - α ≠ 0 := fun h0 ↦ hfy_div_ne (by rw [hfac_y, h0, zero_mul])
      have hF₁y_ne : F₁ (y x) ≠ 0 := fun h0 ↦ hfy_div_ne (by rw [hfac_y, h0, mul_zero])
      have hw_eq : (F₁ (y x))⁻¹ - p (u x) / D x = (z x - α) / (f (y x) / deriv f α) := by
        have hz_def : z x - α = (y x - α) - p (u x) * (f (y x) / deriv f x) := by
          rw [show z x = twoPointWeightStep p f x from rfl, twoPointWeightStep_def]
          dsimp only; ring
        have hdf_eq : f (y x) / deriv f x = (f (y x) / deriv f α) / D x :=
          (div_div_div_cancel_right₀ h.deriv_ne_zero (f (y x)) (deriv f x)).symm
        rw [hz_def, hdf_eq, sub_div, hfac_y]
        congr 1
        · rw [div_mul_eq_div_div, div_self hey_ne, one_div]
        · field_simp [hxD, hey_ne, hF₁y_ne]
      change ((F₁ (y x))⁻¹ - p (u x) / D x) * F₁ (z x) = f (z x) / f (y x)
      rw [hw_eq, div_mul_eq_mul_div, ← hfx_fac (z x), div_div_div_cancel_right₀ h.deriv_ne_zero]
  have hv_jet := HasJetAt.congr hv_eq (hasJetAt_surrogate_ratio h hp hp₀ hp₁)
  have hu_jet : HasJetAt u α 4
      (jet4 0 d₁ (2 * d₂ - 3 * d₁ ^ 2) (3 * d₃ - 10 * d₁ * d₂ + 8 * d₁ ^ 3)
        (4 * d₄ - 14 * d₁ * d₃ - 8 * d₂ ^ 2 + 37 * d₁ ^ 2 * d₂ - 20 * d₁ ^ 4)) := by
    rw [jet4_zero]; exact h.hasJetAt_newtonRatio
  have hq_comp := HasJetAt.bivar_comp_of_analyticAt hq hu_jet (coeff_jet4 _ _ _ _ _).1
    hv_jet (coeff_jet4 _ _ _ _ _).1
  rw [bivar_jet4_eval] at hq_comp
  have hez_jet : HasJetAt (fun x ↦ z x - α) α 4 (Polynomial.monomial 4 (1 / 2 * d₁ * K)) := by
    have hez := h.hasJetAt_twoPointWeightStep_sub hp; dsimp only at hez; rw [hp₀, hp₁] at hez
    convert hez using 1
    rw [show d₁ * (1 - (1 : 𝕜)) = 0 by ring,
      show -2 * d₂ * (-1 + (1 : 𝕜)) + d₁ ^ 2 * (-2 + 4 * 1 - 2) = 0 by ring,
      monomial_zero_right, monomial_zero_right, zero_add, zero_add]
    congr 1; dsimp only [K, p₂, d₁, d₂]; ring
  have hF₁_jet : HasJetAt F₁ α 4 (jet4 1 d₁ d₂ d₃ d₄) := hasJetAt_normalized_cofactor_four h
  have hG₁ : HasJetAt (fun w ↦ F₁ (α + w)) 0 1 (Polynomial.C 1 + Polynomial.monomial 1 d₁) := by
    have hshift : HasJetAt (fun w ↦ F₁ (α + w)) 0 1 (jet4 1 d₁ d₂ d₃ d₄) := by
      rw [hasJetAt_def]
      exact (((hasJetAt_def _ _ _ _).mp (hF₁_jet.of_le (by decide : 1 ≤ 4))).comp_tendsto
        (by simpa using (continuous_const.add continuous_id).tendsto (0 : 𝕜))).congr'
        (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ by simp)
    simpa only [truncPoly_one_jet4] using hasJetAt_truncPoly_iff.mpr hshift
  have hF₁z_jet : HasJetAt (fun x ↦ F₁ (z x)) α 4 (jet4 1 0 0 0 (1 / 2 * d₁ ^ 2 * K)) := by
    have hcomp := hez_jet.comp_of_vanish (v := 4) (by decide) (by decide)
      (fun j hj ↦ by simp [coeff_monomial, hj.ne']) hG₁ (by decide)
    have htr : truncPoly 4 ((Polynomial.C 1 + Polynomial.monomial 1 d₁).comp
        (Polynomial.monomial 4 (1 / 2 * d₁ * K))) = jet4 1 0 0 0 (1 / 2 * d₁ ^ 2 * K) := by
      have hc : (Polynomial.C 1 + Polynomial.monomial 1 d₁).comp
          (Polynomial.monomial 4 (1 / 2 * d₁ * K)) = jet4 1 0 0 0 (1 / 2 * d₁ ^ 2 * K) := by
        simp only [add_comp, C_comp, monomial_comp, pow_one, C_mul_monomial, jet4,
          monomial_zero_right, add_zero]
        congr 2; ring
      rw [hc, truncPoly_four_jet4]
    rw [htr] at hcomp; simpa only [add_sub_cancel] using hcomp
  have hqF₁ := hq_comp.mul hF₁z_jet; rw [truncPoly_four_mul_jet4] at hqF₁
  have hB_raw := hD_jet.sub hqF₁; rw [jet4_sub] at hB_raw
  have hB_jet : HasJetAt (fun x ↦ D x - q (u x, v x) * F₁ (z x)) α 4
      (threePointDeltaPoly p q f α) := by
    refine hB_raw.of_jet4_eq ?_ ?_ ?_ ?_ ?_
    · simp [Nat.factorial]
    · simp [Nat.factorial, d₁]
    · simp only [show (2 : ℕ).factorial = 2 from rfl, show (1 : ℕ).factorial = 1 from rfl,
        show (0 : ℕ).factorial = 1 from rfl, Nat.cast_ofNat, Nat.cast_one, d₁, d₂]; ring
    · simp only [show (3 : ℕ).factorial = 6 from rfl, show (2 : ℕ).factorial = 2 from rfl,
        show (1 : ℕ).factorial = 1 from rfl, show (0 : ℕ).factorial = 1 from rfl,
        Nat.cast_ofNat, Nat.cast_one, d₁, d₂, d₃]; ring
    · simp only [show (4 : ℕ).factorial = 24 from rfl, show (3 : ℕ).factorial = 6 from rfl,
        show (2 : ℕ).factorial = 2 from rfl, show (1 : ℕ).factorial = 1 from rfl,
        show (0 : ℕ).factorial = 1 from rfl, Nat.cast_ofNat, Nat.cast_one,
        bivarPartialDeriv_zero_zero, d₁, d₂, d₃, d₄, K]; ring
  have hD_inv0 : HasJetAt (fun x ↦ (D x)⁻¹) α 0 (Polynomial.C 1) := by
    have hD0 : (jet4 (1 : 𝕜) (2 * d₁) (3 * d₂) (4 * d₃) (5 * d₄)).coeff 0 ≠ 0 := by
      rw [(coeff_jet4 _ _ _ _ _).1]; exact one_ne_zero
    have hdiv := (HasJetAt.const (1 : 𝕜) α 4).div hD_jet hD0
    rw [truncPoly_mul_invJetPoly_eq 4 hD0 (inv_jet4_unit (2 * d₁) (3 * d₂) (4 * d₃) (5 * d₄)),
      show (Polynomial.C (1 : 𝕜) : Polynomial 𝕜) = jet4 1 0 0 0 0 by simp [jet4],
      truncPoly_four_mul_jet4] at hdiv
    have h0 := hasJetAt_truncPoly_iff.mpr (hdiv.of_le (Nat.zero_le 4))
    rw [truncPoly_zero_jet4, mul_one] at h0
    exact HasJetAt.congr (Eventually.of_forall fun x ↦ one_div (D x)) h0
  have hA_jet : HasJetAt (fun x ↦ (z x - α) / D x) α 4
      (Polynomial.monomial 4 (1 / 2 * d₁ * K)) := by
    have hmul := hez_jet.mul_of_vanish (v := 4) (by decide)
      (fun j hj ↦ by simp [coeff_monomial, hj.ne']) hD_inv0 (by decide)
    have htr : truncPoly 4 (Polynomial.monomial 4 (1 / 2 * d₁ * K) * Polynomial.C 1) =
        Polynomial.monomial 4 (1 / 2 * d₁ * K) := by
      simp [truncPoly_def, Finset.sum_range_succ, coeff_monomial]
    rw [htr] at hmul
    exact HasJetAt.congr (Eventually.of_forall fun x ↦ (div_eq_mul_inv (z x - α) (D x)).symm) hmul
  refine ⟨?_, hA_jet, hB_jet⟩
  filter_upwards [hD_ne] with x hxD
  rw [threePointWeightStep_eq_twoPointWeightStep_sub]
  change z x - q (u x, v x) * (f (z x) / deriv f x) - α =
    ((z x - α) / D x) * (D x - q (u x, v x) * F₁ (z x))
  have hdfz : f (z x) / deriv f x = ((z x - α) * F₁ (z x)) / D x := by
    rw [← hfx_fac (z x)]
    exact (div_div_div_cancel_right₀ h.deriv_ne_zero (f (z x)) (deriv f x)).symm
  rw [hdfz]; field_simp [hxD]; ring

private lemma hasAsymptoticErrorConst_threePoint_master
    {p : 𝕜 → 𝕜} {q : 𝕜 × 𝕜 → 𝕜} {f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) (hp : AnalyticAt 𝕜 p 0) (hq : AnalyticAt 𝕜 q (0, 0))
    (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2) {k : ℕ} (hk : k ≤ 4)
    (hvan : ∀ j < k, (threePointDeltaPoly p q f α).coeff j = 0) :
    HasAsymptoticErrorConst (threePointWeightStep p q f) α (4 + k)
      ((1 / 2 * simpleTaylorRatio f α 1 *
          ((10 - iteratedDeriv 2 p 0) * simpleTaylorRatio f α 1 ^ 2 -
            2 * simpleTaylorRatio f α 2)) *
        (threePointDeltaPoly p q f α).coeff k) := by
  set y := newtonStep f
  have han_y : AnalyticAt 𝕜 y α := by
    have heq : y = fun x ↦ x - f x / deriv f x := funext (newtonStep_def f)
    exact heq ▸ analyticAt_id.sub (h.analyticAt.div h.analyticAt.deriv h.deriv_ne_zero)
  have han_fy : AnalyticAt 𝕜 (fun x ↦ f (y x)) α :=
    (h.newtonStep_self.symm ▸ h.analyticAt).comp han_y
  rcases han_fy.eventually_eq_zero_or_eventually_ne_zero with hfy0 | hfy_ne
  · have hy_tendsto : Tendsto y (𝓝 α) (𝓝 α) := by
      simpa only [y, h.newtonStep_self] using han_y.continuousAt.tendsto
    have hpunct := hy_tendsto.eventually (eventually_nhdsWithin_iff.mp h.eventually_ne_zero_nhdsNE)
    have hy_eq : ∀ᶠ x in 𝓝 α, y x = α := by
      filter_upwards [hfy0, hpunct] with x h0 hne; by_contra hx; exact hne hx h0
    have hd₁0 : simpleTaylorRatio f α 1 = 0 := by
      have h0_jet : HasJetAt (fun x ↦ y x - α) α 4 0 :=
        HasJetAt.congr (hy_eq.mono fun x hx ↦ (sub_eq_zero.mpr hx).symm)
          (by simpa using HasJetAt.const (0 : 𝕜) α 4)
      simpa [coeff_monomial] using h.hasJetAt_newtonStep_sub.coeff_eq h0_jet (by decide : 2 ≤ 4)
    have hstep0 : ∀ᶠ x in 𝓝 α, threePointWeightStep p q f x - α = 0 := by
      filter_upwards [hy_eq] with x hyx
      rw [threePointWeightStep_def]
      change (let u := f (y x) / f x; let z := y x - p u * (f (y x) / deriv f x)
        let v := f z / f (y x); z - q (u, v) * (f z / deriv f x)) - α = 0
      rw [hyx, h.map_eq_zero]; simp [h.map_eq_zero]
    rw [hd₁0, mul_zero, zero_mul, zero_mul, hasAsymptoticErrorConst_iff]
    refine (isBigO_zero (fun x ↦ (x - α) ^ (4 + k + 1)) (𝓝 α)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hstep0] with x hx; simp [hx]
  · obtain ⟨hev, hA_jet, hB_jet⟩ := hasJetAt_threePoint_factors h hp hq hp₀ hp₁ hfy_ne
    exact hasAsymptoticErrorConst_of_mul_jet hev hA_jet hB_jet hk hvan

/-- Lower-order cascade (order `4`): for `p` analytic at `0` with `p 0 = 1` and `deriv p 0 = 2` and
`q` analytic at `(0, 0)`, `threePointWeightStep p q f` at a simple analytic zero `α` has
fourth-order asymptotic error constant `1 / 2 * (1 - q (0, 0)) * d₁ * K` where
`K = (10 - iteratedDeriv 2 p 0) * d₁ ^ 2 - 2 * d₂`. -/
theorem IsSimpleZero.hasAsymptoticErrorConst_threePointWeightStep_four
    {p : 𝕜 → 𝕜} {q : 𝕜 × 𝕜 → 𝕜} {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α)
    (hp : AnalyticAt 𝕜 p 0) (hq : AnalyticAt 𝕜 q (0, 0)) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2) :
    let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
    let K := (10 - iteratedDeriv 2 p 0) * d₁ ^ 2 - 2 * d₂
    HasAsymptoticErrorConst (threePointWeightStep p q f) α 4
      (1 / 2 * (1 - q (0, 0)) * d₁ * K) := by
  intro d₁ d₂ K; have hc := coeff_threePointDeltaPoly p q f α
  have hm := hasAsymptoticErrorConst_threePoint_master h hp hq hp₀ hp₁ (k := 0) (by decide)
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
  convert hm using 1; rw [hc.1]; dsimp only [threePointDeltaCoeffs, d₁, d₂, K]; ring

/-- Lower-order cascade (order `5`): when additionally `q (0, 0) = 1`,
`threePointWeightStep p q f` at a simple analytic zero `α` has fifth-order asymptotic error
constant `1 / 2 * (2 - bivarPartialDeriv 1 0 q (0, 0)) * d₁ ^ 2 * K`. -/
theorem IsSimpleZero.hasAsymptoticErrorConst_threePointWeightStep_five
    {p : 𝕜 → 𝕜} {q : 𝕜 × 𝕜 → 𝕜} {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α)
    (hp : AnalyticAt 𝕜 p 0) (hq : AnalyticAt 𝕜 q (0, 0))
    (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2) (hq₀₀ : q (0, 0) = 1) :
    let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
    let K := (10 - iteratedDeriv 2 p 0) * d₁ ^ 2 - 2 * d₂
    HasAsymptoticErrorConst (threePointWeightStep p q f) α 5
      (1 / 2 * (2 - bivarPartialDeriv 1 0 q (0, 0)) * d₁ ^ 2 * K) := by
  intro d₁ d₂ K; have hc := coeff_threePointDeltaPoly p q f α
  have hm := hasAsymptoticErrorConst_threePoint_master h hp hq hp₀ hp₁ (k := 1) (by decide)
    fun j hj ↦ by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      rw [hc.1]; dsimp only [threePointDeltaCoeffs]; rw [hq₀₀, sub_self]
  convert hm using 1; rw [hc.2.1]; dsimp only [threePointDeltaCoeffs, d₁, d₂, K]; ring

/-- Lower-order cascade (order `6`): when additionally `q (0, 0) = 1` and
`bivarPartialDeriv 1 0 q (0, 0) = 2`, `threePointWeightStep p q f` at a simple analytic zero `α`
has sixth-order asymptotic error constant
`1 / 4 * d₁ * K * ((1 - bivarPartialDeriv 0 1 q (0, 0)) * K -`
`(bivarPartialDeriv 2 0 q (0, 0) - p₂ - 2) * d₁ ^ 2)`. -/
theorem IsSimpleZero.hasAsymptoticErrorConst_threePointWeightStep_six
    {p : 𝕜 → 𝕜} {q : 𝕜 × 𝕜 → 𝕜} {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α)
    (hp : AnalyticAt 𝕜 p 0) (hq : AnalyticAt 𝕜 q (0, 0)) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2)
    (hq₀₀ : q (0, 0) = 1) (hq₁₀ : bivarPartialDeriv 1 0 q (0, 0) = 2) :
    let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
    let p₂ := iteratedDeriv 2 p 0; let K := (10 - p₂) * d₁ ^ 2 - 2 * d₂
    HasAsymptoticErrorConst (threePointWeightStep p q f) α 6
      (1 / 4 * d₁ * K * ((1 - bivarPartialDeriv 0 1 q (0, 0)) * K -
        (bivarPartialDeriv 2 0 q (0, 0) - p₂ - 2) * d₁ ^ 2)) := by
  intro d₁ d₂ p₂ K; have hc := coeff_threePointDeltaPoly p q f α
  have hm := hasAsymptoticErrorConst_threePoint_master h hp hq hp₀ hp₁ (k := 2) (by decide)
    fun j hj ↦ by
      rcases j with _ | _ | j
      · rw [hc.1]; dsimp only [threePointDeltaCoeffs]; rw [hq₀₀, sub_self]
      · rw [hc.2.1]; dsimp only [threePointDeltaCoeffs]; rw [hq₁₀]; ring
      · lia
  convert hm using 1; rw [hc.2.2.1]; dsimp only [threePointDeltaCoeffs, d₁, d₂, p₂, K]; rw [hq₁₀]
  ring

/-- Lower-order cascade (order `7`): when `q (0, 0) = 1`, `bivarPartialDeriv 1 0 q (0, 0) = 2`,
`bivarPartialDeriv 0 1 q (0, 0) = 1`, and
`bivarPartialDeriv 2 0 q (0, 0) = iteratedDeriv 2 p 0 + 2`, `threePointWeightStep p q f` at a
simple analytic zero `α` has seventh-order asymptotic error constant
`1 / 12 * d₁ ^ 2 * K * (3 * (4 - bivarPartialDeriv 1 1 q (0, 0)) * K -`
`(bivarPartialDeriv 3 0 q (0, 0) - 6 * p₂ - p₃ + 24) * d₁ ^ 2)`. -/
theorem IsSimpleZero.hasAsymptoticErrorConst_threePointWeightStep_seven
    {p : 𝕜 → 𝕜} {q : 𝕜 × 𝕜 → 𝕜} {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α)
    (hp : AnalyticAt 𝕜 p 0) (hq : AnalyticAt 𝕜 q (0, 0)) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2)
    (hq₀₀ : q (0, 0) = 1) (hq₁₀ : bivarPartialDeriv 1 0 q (0, 0) = 2)
    (hq₀₁ : bivarPartialDeriv 0 1 q (0, 0) = 1)
    (hq₂₀ : bivarPartialDeriv 2 0 q (0, 0) = iteratedDeriv 2 p 0 + 2) :
    let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
    let p₂ := iteratedDeriv 2 p 0; let p₃ := iteratedDeriv 3 p 0
    let K := (10 - p₂) * d₁ ^ 2 - 2 * d₂
    HasAsymptoticErrorConst (threePointWeightStep p q f) α 7
      (1 / 12 * d₁ ^ 2 * K * (3 * (4 - bivarPartialDeriv 1 1 q (0, 0)) * K -
        (bivarPartialDeriv 3 0 q (0, 0) - 6 * p₂ - p₃ + 24) * d₁ ^ 2)) := by
  intro d₁ d₂ p₂ p₃ K; have hc := coeff_threePointDeltaPoly p q f α
  have hm := hasAsymptoticErrorConst_threePoint_master h hp hq hp₀ hp₁ (k := 3) (by decide)
    fun j hj ↦ by
      rcases j with _ | _ | _ | j
      · rw [hc.1]; dsimp only [threePointDeltaCoeffs]; rw [hq₀₀, sub_self]
      · rw [hc.2.1]; dsimp only [threePointDeltaCoeffs]; rw [hq₁₀]; ring
      · rw [hc.2.2.1]; dsimp only [threePointDeltaCoeffs]; rw [hq₁₀, hq₀₁, hq₂₀]; ring
      · lia
  convert hm using 1; rw [hc.2.2.2.1]; dsimp only [threePointDeltaCoeffs, d₁, d₂, p₂, p₃, K]
  rw [hq₁₀, hq₀₁, hq₂₀]; ring

/-- Under the four lower-order bivariate jet conditions `q (0, 0) = 1`, `q_{1,0} = 2`,
`q_{0,1} = 1`, and `q_{2,0} = p₂ + 2` (with `p 0 = 1` and `deriv p 0 = 2`),
`threePointWeightStep p q f` achieves local convergence order at least `7` at `α`. -/
theorem IsSimpleZero.hasConvergenceOrderAt_threePointWeightStep_seven
    {p : 𝕜 → 𝕜} {q : 𝕜 × 𝕜 → 𝕜} {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α)
    (hp : AnalyticAt 𝕜 p 0) (hq : AnalyticAt 𝕜 q (0, 0)) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2)
    (hq₀₀ : q (0, 0) = 1) (hq₁₀ : bivarPartialDeriv 1 0 q (0, 0) = 2)
    (hq₀₁ : bivarPartialDeriv 0 1 q (0, 0) = 1)
    (hq₂₀ : bivarPartialDeriv 2 0 q (0, 0) = iteratedDeriv 2 p 0 + 2) :
    HasConvergenceOrderAt (threePointWeightStep p q f) α 7 :=
  (h.hasAsymptoticErrorConst_threePointWeightStep_seven
    hp hq hp₀ hp₁ hq₀₀ hq₁₀ hq₀₁ hq₂₀).hasConvergenceOrderAt

/-- Seventh-order error constant specialized to `bivarPartialDeriv 1 1 q (0, 0) = 4`, simplifying to
`-(1 / 12) * d₁ ^ 4 * K * (bivarPartialDeriv 3 0 q (0, 0) - 6 * p₂ - p₃ + 24)`. -/
theorem IsSimpleZero.hasAsymptoticErrorConst_threePointWeightStep_seven_of_eq
    {p : 𝕜 → 𝕜} {q : 𝕜 × 𝕜 → 𝕜} {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α)
    (hp : AnalyticAt 𝕜 p 0) (hq : AnalyticAt 𝕜 q (0, 0)) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2)
    (hq₀₀ : q (0, 0) = 1) (hq₁₀ : bivarPartialDeriv 1 0 q (0, 0) = 2)
    (hq₀₁ : bivarPartialDeriv 0 1 q (0, 0) = 1)
    (hq₂₀ : bivarPartialDeriv 2 0 q (0, 0) = iteratedDeriv 2 p 0 + 2)
    (hq₁₁ : bivarPartialDeriv 1 1 q (0, 0) = 4) :
    let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
    let p₂ := iteratedDeriv 2 p 0; let p₃ := iteratedDeriv 3 p 0
    let K := (10 - p₂) * d₁ ^ 2 - 2 * d₂
    HasAsymptoticErrorConst (threePointWeightStep p q f) α 7
      (-(1 / 12 : 𝕜) * d₁ ^ 4 * K * (bivarPartialDeriv 3 0 q (0, 0) - 6 * p₂ - p₃ + 24)) := by
  intro d₁ d₂ p₂ p₃ K
  have h7 := h.hasAsymptoticErrorConst_threePointWeightStep_seven
    hp hq hp₀ hp₁ hq₀₀ hq₁₀ hq₀₁ hq₂₀
  dsimp only at h7; rw [hq₁₁] at h7; convert h7 using 1; dsimp only [d₁, d₂, p₂, p₃, K]; ring

/-! ### 3. Sharp Eighth-Order Convergence Theorem and Characterization -/

/-- Exact eighth-order asymptotic error constant `simpleThreePointErrorConst p q f α` of
`threePointWeightStep p q f` at any simple analytic zero `α` under the sharp eighth-order weight
conditions `p 0 = 1`, `deriv p 0 = 2`, `q (0, 0) = 1`, `q_{1,0} = 2`, `q_{0,1} = 1`,
`q_{2,0} = p₂ + 2`, `q_{1,1} = 4`, and `q_{3,0} = 6 * p₂ + p₃ - 24`. -/
theorem IsSimpleZero.hasAsymptoticErrorConst_threePointWeightStep
    {p : 𝕜 → 𝕜} {q : 𝕜 × 𝕜 → 𝕜} {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α)
    (hp : AnalyticAt 𝕜 p 0) (hq : AnalyticAt 𝕜 q (0, 0)) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2)
    (hq₀₀ : q (0, 0) = 1) (hq₁₀ : bivarPartialDeriv 1 0 q (0, 0) = 2)
    (hq₀₁ : bivarPartialDeriv 0 1 q (0, 0) = 1)
    (hq₂₀ : bivarPartialDeriv 2 0 q (0, 0) = iteratedDeriv 2 p 0 + 2)
    (hq₁₁ : bivarPartialDeriv 1 1 q (0, 0) = 4)
    (hq₃₀ : bivarPartialDeriv 3 0 q (0, 0) =
      6 * iteratedDeriv 2 p 0 + iteratedDeriv 3 p 0 - 24) :
    HasAsymptoticErrorConst (threePointWeightStep p q f) α 8
      (simpleThreePointErrorConst p q f α) := by
  have hc := coeff_threePointDeltaPoly p q f α
  have hm := hasAsymptoticErrorConst_threePoint_master h hp hq hp₀ hp₁ (k := 4) le_rfl
    fun j hj ↦ by
      rcases j with _ | _ | _ | _ | j
      · rw [hc.1]; dsimp only [threePointDeltaCoeffs]; rw [hq₀₀, sub_self]
      · rw [hc.2.1]; dsimp only [threePointDeltaCoeffs]; rw [hq₁₀]; ring
      · rw [hc.2.2.1]; dsimp only [threePointDeltaCoeffs]; rw [hq₁₀, hq₀₁, hq₂₀]; ring
      · rw [hc.2.2.2.1]; dsimp only [threePointDeltaCoeffs]; rw [hq₁₀, hq₀₁, hq₂₀, hq₁₁, hq₃₀]; ring
      · lia
  convert hm using 1; rw [simpleThreePointErrorConst_def, hc.2.2.2.2]
  dsimp only [threePointDeltaCoeffs]; rw [hq₀₀, hq₁₀, hq₀₁, hq₂₀, hq₁₁, hq₃₀]; ring

/-- Under the sharp eighth-order weight conditions, `threePointWeightStep p q f` achieves local
convergence order at least `8` at any simple analytic zero `α` of `f`. -/
theorem IsSimpleZero.hasConvergenceOrderAt_threePointWeightStep
    {p : 𝕜 → 𝕜} {q : 𝕜 × 𝕜 → 𝕜} {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α)
    (hp : AnalyticAt 𝕜 p 0) (hq : AnalyticAt 𝕜 q (0, 0)) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2)
    (hq₀₀ : q (0, 0) = 1) (hq₁₀ : bivarPartialDeriv 1 0 q (0, 0) = 2)
    (hq₀₁ : bivarPartialDeriv 0 1 q (0, 0) = 1)
    (hq₂₀ : bivarPartialDeriv 2 0 q (0, 0) = iteratedDeriv 2 p 0 + 2)
    (hq₁₁ : bivarPartialDeriv 1 1 q (0, 0) = 4)
    (hq₃₀ : bivarPartialDeriv 3 0 q (0, 0) =
      6 * iteratedDeriv 2 p 0 + iteratedDeriv 3 p 0 - 24) :
    HasConvergenceOrderAt (threePointWeightStep p q f) α 8 :=
  (h.hasAsymptoticErrorConst_threePointWeightStep
    hp hq hp₀ hp₁ hq₀₀ hq₁₀ hq₀₁ hq₂₀ hq₁₁ hq₃₀).hasConvergenceOrderAt

/-- Local ball invariance and eighth-order convergence of `threePointWeightStep p q f` iterates
around a simple analytic zero `α` under the sharp eighth-order weight conditions. -/
theorem IsSimpleZero.exists_ball_iterate_tendsto_threePointWeightStep
    {p : 𝕜 → 𝕜} {q : 𝕜 × 𝕜 → 𝕜} {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α)
    (hp : AnalyticAt 𝕜 p 0) (hq : AnalyticAt 𝕜 q (0, 0)) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2)
    (hq₀₀ : q (0, 0) = 1) (hq₁₀ : bivarPartialDeriv 1 0 q (0, 0) = 2)
    (hq₀₁ : bivarPartialDeriv 0 1 q (0, 0) = 1)
    (hq₂₀ : bivarPartialDeriv 2 0 q (0, 0) = iteratedDeriv 2 p 0 + 2)
    (hq₁₁ : bivarPartialDeriv 1 1 q (0, 0) = 4)
    (hq₃₀ : bivarPartialDeriv 3 0 q (0, 0) =
      6 * iteratedDeriv 2 p 0 + iteratedDeriv 3 p 0 - 24) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀, ‖x₀ - α‖ < δ →
      (∀ k, ‖(threePointWeightStep p q f)^[k] x₀ - α‖ < δ) ∧
      (∀ k, ‖(threePointWeightStep p q f)^[k + 1] x₀ - α‖ ≤
        C * ‖(threePointWeightStep p q f)^[k] x₀ - α‖ ^ 8) ∧
      Filter.Tendsto (fun k ↦ (threePointWeightStep p q f)^[k] x₀) Filter.atTop (𝓝 α) :=
  (h.hasConvergenceOrderAt_threePointWeightStep
    hp hq hp₀ hp₁ hq₀₀ hq₁₀ hq₀₁ hq₂₀ hq₁₁ hq₃₀).exists_ball_iterate_tendsto (by decide)

private lemma cubic_jet_derivs (α a₀ a₁ a₂ a₃ : 𝕜) :
    let g : 𝕜 → 𝕜 := fun x ↦ a₀ + a₁ * (x - α) + a₂ * (x - α) ^ 2 + a₃ * (x - α) ^ 3
    AnalyticAt 𝕜 g α ∧ deriv g α = a₁ ∧
      iteratedDeriv 2 g α = 2 * a₂ ∧ iteratedDeriv 3 g α = 6 * a₃ := by
  intro g
  have hg : AnalyticAt 𝕜 g α :=
    (((analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))).add
      (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow 2))).add
      (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow 3)))
  set P := Polynomial.C a₀ + Polynomial.monomial 1 a₁ +
    Polynomial.monomial 2 a₂ + Polynomial.monomial 3 a₃
  have hpoly : HasJetAt g α 3 P :=
    HasJetAt.congr (Eventually.of_forall fun x ↦ by simp [g, P]) (HasJetAt.poly P α 3)
  have htay := HasJetAt.of_analyticAt hg 3
  have hc1 := htay.coeff_eq hpoly (by decide : 1 ≤ 3)
  have hc2 := htay.coeff_eq hpoly (by decide : 2 ≤ 3)
  have hc3 := htay.coeff_eq hpoly (by decide : 3 ≤ 3)
  simp only [P, coeff_taylorJetPoly, Nat.reduceLeDiff, le_refl, ↓reduceIte, coeff_add, coeff_C,
    coeff_monomial, Finsupp.single_apply, Nat.reduceEqDiff, add_zero, zero_add, Nat.factorial_one,
    show (2 : ℕ).factorial = 2 from rfl, show (3 : ℕ).factorial = 6 from rfl,
    Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_one, div_one] at hc1 hc2 hc3
  exact ⟨hg, hc1, by linear_combination 2 * hc2, by linear_combination 6 * hc3⟩

private lemma cubicTest_props (α c₁ c₂ : 𝕜) :
    let f : 𝕜 → 𝕜 := fun x ↦ (x - α) + c₁ * (x - α) ^ 2 + c₂ * (x - α) ^ 3
    IsSimpleZero f α ∧ simpleTaylorRatio f α 1 = c₁ ∧ simpleTaylorRatio f α 2 = c₂ := by
  intro f
  obtain ⟨hg, hd1, hd2, hd3⟩ := cubic_jet_derivs α 0 1 c₁ c₂
  have heq : (fun x : 𝕜 ↦ 0 + 1 * (x - α) + c₁ * (x - α) ^ 2 + c₂ * (x - α) ^ 3) = f := by
    ext x; simp [f]
  rw [heq] at hg hd1 hd2 hd3
  refine ⟨isSimpleZero_iff.mpr ⟨hg, by simp [f], hd1 ▸ one_ne_zero⟩, ?_, ?_⟩
  · rw [simpleTaylorRatio_def, hd1, hd2, show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat]; ring
  · rw [simpleTaylorRatio_def, hd1, hd3, show (3 : ℕ).factorial = 6 from rfl, Nat.cast_ofNat]; ring

/-- Sharpness characterization of eighth-order two-weight three-point methods: for an inner weight
`p` analytic at `0` with `p 0 = 1` and `deriv p 0 = 2` and an outer weight `q` analytic at `(0, 0)`,
`threePointWeightStep p q f` achieves local convergence order at least `8` at `α` for every analytic
`f` having a simple zero at `α` if and only if `q (0, 0) = 1`, `q_{1,0} = 2`, `q_{0,1} = 1`,
`q_{2,0} = p₂ + 2`, `q_{1,1} = 4`, and `q_{3,0} = 6 * p₂ + p₃ - 24`. -/
theorem forall_hasConvergenceOrderAt_threePointWeightStep_iff
    {p : 𝕜 → 𝕜} {q : 𝕜 × 𝕜 → 𝕜} (α : 𝕜)
    (hp : AnalyticAt 𝕜 p 0) (hq : AnalyticAt 𝕜 q (0, 0)) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2) :
    (∀ f : 𝕜 → 𝕜, IsSimpleZero f α → HasConvergenceOrderAt (threePointWeightStep p q f) α 8) ↔
      q (0, 0) = 1 ∧ bivarPartialDeriv 1 0 q (0, 0) = 2 ∧
      bivarPartialDeriv 0 1 q (0, 0) = 1 ∧
      bivarPartialDeriv 2 0 q (0, 0) = iteratedDeriv 2 p 0 + 2 ∧
      bivarPartialDeriv 1 1 q (0, 0) = 4 ∧
      bivarPartialDeriv 3 0 q (0, 0) = 6 * iteratedDeriv 2 p 0 + iteratedDeriv 3 p 0 - 24 := by
  refine ⟨fun hall ↦ ?_, fun ⟨hq₀₀, hq₁₀, hq₀₁, hq₂₀, hq₁₁, hq₃₀⟩ f hf ↦
    hf.hasConvergenceOrderAt_threePointWeightStep hp hq hp₀ hp₁ hq₀₀ hq₁₀ hq₀₁ hq₂₀ hq₁₁ hq₃₀⟩
  set p₂ := iteratedDeriv 2 p 0; set p₃ := iteratedDeriv 3 p 0
  set f₁ : 𝕜 → 𝕜 := fun x ↦ (x - α) + (1 : 𝕜) * (x - α) ^ 2 + ((9 - p₂) / 2) * (x - α) ^ 3
  set f₂ : 𝕜 → 𝕜 := fun x ↦ (x - α) + (1 : 𝕜) * (x - α) ^ 2 + ((8 - p₂) / 2) * (x - α) ^ 3
  obtain ⟨hf₁, hd₁₁, hd₁₂⟩ := cubicTest_props α 1 ((9 - p₂) / 2)
  obtain ⟨hf₂, hd₂₁, hd₂₂⟩ := cubicTest_props α 1 ((8 - p₂) / 2)
  have h8₁ := hall f₁ hf₁; have h8₂ := hall f₂ hf₂
  have hK₁ : (10 - p₂) * simpleTaylorRatio f₁ α 1 ^ 2 - 2 * simpleTaylorRatio f₁ α 2 = 1 := by
    rw [hd₁₁, hd₁₂]; ring
  have hK₂ : (10 - p₂) * simpleTaylorRatio f₂ α 1 ^ 2 - 2 * simpleTaylorRatio f₂ α 2 = 2 := by
    rw [hd₂₁, hd₂₂]; ring
  have hq₀₀ : q (0, 0) = 1 := by
    have h4 := eq_zero_of_hasAsymptoticErrorConst_of_order_eight
      (hf₁.hasAsymptoticErrorConst_threePointWeightStep_four hp hq hp₀ hp₁) h8₁ (by decide)
    rw [hK₁, hd₁₁] at h4; linear_combination -2 * h4
  have hq₁₀ : bivarPartialDeriv 1 0 q (0, 0) = 2 := by
    have h5 := eq_zero_of_hasAsymptoticErrorConst_of_order_eight
      (hf₁.hasAsymptoticErrorConst_threePointWeightStep_five hp hq hp₀ hp₁ hq₀₀) h8₁ (by decide)
    rw [hK₁, hd₁₁] at h5; linear_combination -2 * h5
  have h6₁ := eq_zero_of_hasAsymptoticErrorConst_of_order_eight
    (hf₁.hasAsymptoticErrorConst_threePointWeightStep_six hp hq hp₀ hp₁ hq₀₀ hq₁₀) h8₁ (by decide)
  have h6₂ := eq_zero_of_hasAsymptoticErrorConst_of_order_eight
    (hf₂.hasAsymptoticErrorConst_threePointWeightStep_six hp hq hp₀ hp₁ hq₀₀ hq₁₀) h8₂ (by decide)
  rw [hK₁, hd₁₁] at h6₁; rw [hK₂, hd₂₁] at h6₂
  have hq₀₁ : bivarPartialDeriv 0 1 q (0, 0) = 1 := by linear_combination 4 * h6₁ - 2 * h6₂
  have hq₂₀ : bivarPartialDeriv 2 0 q (0, 0) = p₂ + 2 := by linear_combination 2 * h6₂ - 8 * h6₁
  have h7₁ := eq_zero_of_hasAsymptoticErrorConst_of_order_eight
    (hf₁.hasAsymptoticErrorConst_threePointWeightStep_seven
      hp hq hp₀ hp₁ hq₀₀ hq₁₀ hq₀₁ hq₂₀) h8₁ (by decide)
  have h7₂ := eq_zero_of_hasAsymptoticErrorConst_of_order_eight
    (hf₂.hasAsymptoticErrorConst_threePointWeightStep_seven
      hp hq hp₀ hp₁ hq₀₀ hq₁₀ hq₀₁ hq₂₀) h8₂ (by decide)
  rw [hK₁, hd₁₁] at h7₁; rw [hK₂, hd₂₁] at h7₂
  have hq₁₁ : bivarPartialDeriv 1 1 q (0, 0) = 4 := by linear_combination 4 * h7₁ - 2 * h7₂
  have hq₃₀ : bivarPartialDeriv 3 0 q (0, 0) = 6 * p₂ + p₃ - 24 := by
    linear_combination 6 * h7₂ - 24 * h7₁
  exact ⟨hq₀₀, hq₁₀, hq₀₁, hq₂₀, hq₁₁, hq₃₀⟩

/-- Concrete polynomial weight benchmark: the affine inner weight `p(u) = 1 + 2 u` paired with the
cubic bivariate weight `q(u, v) = 1 + 2 u + v + u ^ 2 + 4 u v - 4 u ^ 3` satisfies all eight sharp
jet conditions and achieves eighth-order local convergence at every simple analytic zero `α`. -/
theorem IsSimpleZero.hasConvergenceOrderAt_threePointWeightStep_poly
    {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    HasConvergenceOrderAt
      (threePointWeightStep (fun u ↦ 1 + 2 * u)
        (fun uv ↦ 1 + 2 * uv.1 + uv.2 + uv.1 ^ 2 + 4 * uv.1 * uv.2 - 4 * uv.1 ^ 3) f) α 8 := by
  set p : 𝕜 → 𝕜 := fun u ↦ 1 + 2 * u
  set q : 𝕜 × 𝕜 → 𝕜 := fun uv ↦ 1 + 2 * uv.1 + uv.2 + uv.1 ^ 2 + 4 * uv.1 * uv.2 - 4 * uv.1 ^ 3
  obtain ⟨hp_aux, hp₁, hp₂, hp₃⟩ := cubic_jet_derivs (0 : 𝕜) 1 2 0 0
  have hp_eq : (fun u : 𝕜 ↦ 1 + 2 * (u - 0) + 0 * (u - 0) ^ 2 + 0 * (u - 0) ^ 3) = p := by
    ext u; simp [p]
  rw [hp_eq] at hp_aux hp₁ hp₂ hp₃
  obtain ⟨_, hq₁₀', hq₂₀', hq₃₀'⟩ := cubic_jet_derivs (0 : 𝕜) 1 2 1 (-4)
  have hq0_eq :
      (fun u : 𝕜 ↦ 1 + 2 * (u - 0) + 1 * (u - 0) ^ 2 + (-4) * (u - 0) ^ 3) = fun u ↦ q (u, 0) := by
    ext u; simp [q]; ring
  rw [hq0_eq] at hq₁₀' hq₂₀' hq₃₀'
  have hq : AnalyticAt 𝕜 q (0, 0) :=
    (((((analyticAt_const.add (analyticAt_const.mul analyticAt_fst)).add analyticAt_snd).add
      (analyticAt_fst.pow 2)).add ((analyticAt_const.mul analyticAt_fst).mul analyticAt_snd)).sub
      (analyticAt_const.mul (analyticAt_fst.pow 3)))
  have hdv : ∀ u : 𝕜, deriv (fun v ↦ q (u, v)) 0 = 1 + 4 * u := fun u ↦ by
    have hd : HasDerivAt (fun v : 𝕜 ↦ (1 + 2 * u + u ^ 2 - 4 * u ^ 3) + (1 + 4 * u) * v)
        (1 + 4 * u) 0 := by
      simpa using ((hasDerivAt_id (0 : 𝕜)).const_mul (1 + 4 * u)).const_add
        (1 + 2 * u + u ^ 2 - 4 * u ^ 3)
    have heq : (fun v ↦ q (u, v)) =
        fun v ↦ (1 + 2 * u + u ^ 2 - 4 * u ^ 3) + (1 + 4 * u) * v := by ext v; simp [q]; ring
    rw [heq, hd.deriv]
  have hq₁₁ : bivarPartialDeriv 1 1 q (0, 0) = 4 := by
    rw [bivarPartialDeriv_def]; simp only [iteratedDeriv_one, funext hdv]
    exact (((hasDerivAt_id (0 : 𝕜)).const_mul 4).const_add 1 |>.deriv).trans (by ring)
  refine h.hasConvergenceOrderAt_threePointWeightStep hp_aux hq (by simp [p]) hp₁ (by simp [q])
    (by rwa [bivarPartialDeriv_one_zero]) (by rw [bivarPartialDeriv_zero_one]; simp [hdv 0])
    (by rw [bivarPartialDeriv_def, hp₂]; simpa using hq₂₀') hq₁₁ ?_
  rw [bivarPartialDeriv_def]; simp only [iteratedDeriv_zero]
  linear_combination hq₃₀' - 6 * hp₂ - hp₃

end SurrogateAndCascadeProofs

end PaperLib.NumericalAnalysis
