module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Jacobi Three-Term Recurrence, Quadratic Transformation, and Gegenbauer Bridges

Develops divided three-term recurrences for `Polynomial.jacobiPoly`, Szegő's quadratic
transformation relating `jacobiPoly K α α (2 * m)` to `(jacobiPoly K α (-(1 / 2)) m).comp
(2 * X ^ 2 - 1)` via the Jacobi ODE, the Pochhammer bridge between symmetric Jacobi polynomials
`jacobiPoly ℝ α α m` and Gegenbauer polynomials `gegenbauerPoly ℝ (α + 1 / 2) m`, and the
Legendre duplication Gamma–factorial eigenvalue identity.

## Main declarations

* `Polynomial.jacobiPoly_add_two`, `Polynomial.eval_jacobiPoly_add_two`,
  `Polynomial.jacobiPoly_recurrence_real`, `Polynomial.eval_jacobiPoly_recurrence_real`:
  divided three-term recurrence for `jacobiPoly` over `[Field K] [CharZero K]` and its
  denominator-free real specialization for `-1 < α`, `-1 < β`.
* `Polynomial.jacobiPoly_comp_two_mul_X_sq_sub_one_ode`,
  `Polynomial.jacobiPoly_two_mul_eq_comp_two_mul_X_sq_sub_one`,
  `Polynomial.eval_jacobiPoly_two_mul_div_eval_one`,
  `Polynomial.jacobiPoly_odd_not_comp_two_mul_X_sq_sub_one`: NIST quadratic transformation
  (Szegő Theorem 4.1 / DLMF 18.7.13) in algebraic ODE, polynomial, and real normalized evaluation
  forms, together with its odd-degree parity obstruction.
* `Polynomial.jacobiPoly_eq_C_mul_gegenbauerPoly`,
  `Polynomial.eval_jacobiPoly_eq_mul_gegenbauerPoly`: Gegenbauer–Jacobi Pochhammer bridge for
  `-(1 / 2 : ℝ) < α`.
* `Real.gamma_two_mul_add_div_factorial`: Legendre duplication eigenvalue identity linking
  `Γ(2m + s + 1) / (2m)!` to `2 ^ s * Γ(s / 2 + m + 1) * Γ((s + 1) / 2 + m) / (m! * Γ(1 / 2 + m))`
  for `-1 < s`.
-/

public section

noncomputable section

open scoped Nat

namespace Polynomial

section Helpers

private lemma factorial_mul_choose_eq_ascPochhammer {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

end Helpers

section ThreeTermRecurrence

/-- Divided three-term recurrence for `Polynomial.jacobiPoly` over any characteristic-zero field
`K` (indexing `n := (m : K) + 2`) whenever the three denominators `(m : K) + 2`,
`(m : K) + 2 + α + β`, and `2 * (m : K) + α + β + 2` are nonzero. -/
theorem jacobiPoly_add_two (K : Type*) [Field K] [CharZero K] (α β : K) (m : ℕ)
    (hm : (m : K) + 2 ≠ 0) (hab : (m : K) + 2 + α + β ≠ 0)
    (h2ab : 2 * (m : K) + α + β + 2 ≠ 0) :
    let n : K := (m : K) + 2
    let A : K := (2 * n + α + β - 1) * (2 * n + α + β) / (2 * n * (n + α + β))
    let B : K := (α ^ 2 - β ^ 2) * (2 * n + α + β - 1) /
      (2 * n * (n + α + β) * (2 * n + α + β - 2))
    let C0 : K := (n + α - 1) * (n + β - 1) * (2 * n + α + β) /
      (n * (n + α + β) * (2 * n + α + β - 2))
    jacobiPoly K α β (m + 2) =
      (C A * X + C B) * jacobiPoly K α β (m + 1) - C C0 * jacobiPoly K α β m := by
  intro n A B C0
  have hcleared := jacobiPoly_three_term_cleared K α β m
  have hn_eq : (m : K) + α + β + 2 = n + α + β := by dsimp only [n]; ring
  have h20 : 2 * (m : K) + α + β + 2 = 2 * n + α + β - 2 := by dsimp only [n]; ring
  have h21 : 2 * (m : K) + α + β + 3 = 2 * n + α + β - 1 := by dsimp only [n]; ring
  have h22 : 2 * (m : K) + α + β + 4 = 2 * n + α + β := by dsimp only [n]; ring
  have ha1 : (m : K) + 1 + α = n + α - 1 := by dsimp only [n]; ring
  have hb1 : (m : K) + 1 + β = n + β - 1 := by dsimp only [n]; ring
  have hm_eq : 2 * ((m : K) + 2) * ((m : K) + α + β + 2) * (2 * (m : K) + α + β + 2) =
      2 * n * (n + α + β) * (2 * n + α + β - 2) := by
    rw [hn_eq, h20]
  have hden0 : 2 * n * (n + α + β) * (2 * n + α + β - 2) ≠ 0 := by
    rw [← h20]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm) hab) h2ab
  have hden1 : 2 * n * (n + α + β) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm) hab
  have hden2 : n * (n + α + β) * (2 * n + α + β - 2) ≠ 0 := by
    rw [← h20]
    exact mul_ne_zero (mul_ne_zero hm hab) h2ab
  have hden_c : C (2 * n * (n + α + β) * (2 * n + α + β - 2)) ≠ 0 := by
    rwa [Ne, C_eq_zero]
  apply mul_left_cancel₀ hden_c
  have hA : (2 * n * (n + α + β) * (2 * n + α + β - 2)) * A =
      (2 * n + α + β - 1) * ((2 * n + α + β - 2) * (2 * n + α + β)) := by
    dsimp only [A]
    calc (2 * n * (n + α + β) * (2 * n + α + β - 2)) *
          ((2 * n + α + β - 1) * (2 * n + α + β) / (2 * n * (n + α + β)))
        = (2 * n + α + β - 2) * ((2 * n * (n + α + β)) *
            ((2 * n + α + β - 1) * (2 * n + α + β) / (2 * n * (n + α + β)))) := by ring
      _ = (2 * n + α + β - 2) * ((2 * n + α + β - 1) * (2 * n + α + β)) := by
            rw [mul_div_cancel₀ _ hden1]
      _ = (2 * n + α + β - 1) * ((2 * n + α + β - 2) * (2 * n + α + β)) := by ring
  have hB : (2 * n * (n + α + β) * (2 * n + α + β - 2)) * B =
      (2 * n + α + β - 1) * (α ^ 2 - β ^ 2) := by
    dsimp only [B]
    rw [mul_div_cancel₀ _ hden0]
    ring
  have hC0 : (2 * n * (n + α + β) * (2 * n + α + β - 2)) * C0 =
      2 * (n + α - 1) * (n + β - 1) * (2 * n + α + β) := by
    dsimp only [C0]
    calc (2 * n * (n + α + β) * (2 * n + α + β - 2)) *
          ((n + α - 1) * (n + β - 1) * (2 * n + α + β) /
            (n * (n + α + β) * (2 * n + α + β - 2)))
        = 2 * ((n * (n + α + β) * (2 * n + α + β - 2)) *
            ((n + α - 1) * (n + β - 1) * (2 * n + α + β) /
              (n * (n + α + β) * (2 * n + α + β - 2)))) := by ring
      _ = 2 * ((n + α - 1) * (n + β - 1) * (2 * n + α + β)) := by
            rw [mul_div_cancel₀ _ hden2]
      _ = 2 * (n + α - 1) * (n + β - 1) * (2 * n + α + β) := by ring
  have hcl : C (2 * n * (n + α + β) * (2 * n + α + β - 2)) * jacobiPoly K α β (m + 2) =
      C (2 * n + α + β - 1) *
        (C ((2 * n + α + β - 2) * (2 * n + α + β)) * X + C (α ^ 2 - β ^ 2)) *
          jacobiPoly K α β (m + 1) -
        C (2 * (n + α - 1) * (n + β - 1) * (2 * n + α + β)) * jacobiPoly K α β m := by
    rw [← hm_eq, ← h20, ← h21, ← h22, ← ha1, ← hb1]
    exact hcleared
  rw [hcl, mul_sub (C (2 * n * (n + α + β) * (2 * n + α + β - 2)))
    ((C A * X + C B) * jacobiPoly K α β (m + 1)) (C C0 * jacobiPoly K α β m)]
  congr 1
  · calc C (2 * n + α + β - 1) *
          (C ((2 * n + α + β - 2) * (2 * n + α + β)) * X + C (α ^ 2 - β ^ 2)) *
            jacobiPoly K α β (m + 1)
        = (C ((2 * n + α + β - 1) * ((2 * n + α + β - 2) * (2 * n + α + β))) * X +
            C ((2 * n + α + β - 1) * (α ^ 2 - β ^ 2))) * jacobiPoly K α β (m + 1) := by
          simp only [map_mul]; ring
      _ = (C (2 * n * (n + α + β) * (2 * n + α + β - 2) * A) * X +
            C (2 * n * (n + α + β) * (2 * n + α + β - 2) * B)) * jacobiPoly K α β (m + 1) := by
          rw [hA, hB]
      _ = C (2 * n * (n + α + β) * (2 * n + α + β - 2)) *
            ((C A * X + C B) * jacobiPoly K α β (m + 1)) := by
          simp only [map_mul]; ring
  · calc C (2 * (n + α - 1) * (n + β - 1) * (2 * n + α + β)) * jacobiPoly K α β m
        = C (2 * n * (n + α + β) * (2 * n + α + β - 2) * C0) * jacobiPoly K α β m := by
          rw [hC0]
      _ = C (2 * n * (n + α + β) * (2 * n + α + β - 2)) * (C C0 * jacobiPoly K α β m) := by
          simp only [map_mul]; ring

/-- Pointwise evaluation form of `Polynomial.jacobiPoly_add_two`. -/
theorem eval_jacobiPoly_add_two (K : Type*) [Field K] [CharZero K] (α β : K) (m : ℕ)
    (hm : (m : K) + 2 ≠ 0) (hab : (m : K) + 2 + α + β ≠ 0)
    (h2ab : 2 * (m : K) + α + β + 2 ≠ 0) (x : K) :
    let n : K := (m : K) + 2
    let A : K := (2 * n + α + β - 1) * (2 * n + α + β) / (2 * n * (n + α + β))
    let B : K := (α ^ 2 - β ^ 2) * (2 * n + α + β - 1) /
      (2 * n * (n + α + β) * (2 * n + α + β - 2))
    let C0 : K := (n + α - 1) * (n + β - 1) * (2 * n + α + β) /
      (n * (n + α + β) * (2 * n + α + β - 2))
    (jacobiPoly K α β (m + 2)).eval x =
      (A * x + B) * (jacobiPoly K α β (m + 1)).eval x - C0 * (jacobiPoly K α β m).eval x := by
  have h := congrArg (eval x) (jacobiPoly_add_two K α β m hm hab h2ab)
  simpa only [eval_sub, eval_mul, eval_add, eval_C, eval_X] using h

/-- Real three-term recurrence for `jacobiPoly ℝ α β n` for `-1 < α`, `-1 < β`, and `2 ≤ n`
(where every denominator is strictly positive). -/
theorem jacobiPoly_recurrence_real {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 2 ≤ n) :
    let nr : ℝ := n
    let A : ℝ := (2 * nr + α + β - 1) * (2 * nr + α + β) / (2 * nr * (nr + α + β))
    let B : ℝ := (α ^ 2 - β ^ 2) * (2 * nr + α + β - 1) /
      (2 * nr * (nr + α + β) * (2 * nr + α + β - 2))
    let C0 : ℝ := (nr + α - 1) * (nr + β - 1) * (2 * nr + α + β) /
      (nr * (nr + α + β) * (2 * nr + α + β - 2))
    jacobiPoly ℝ α β n =
      (C A * X + C B) * jacobiPoly ℝ α β (n - 1) - C C0 * jacobiPoly ℝ α β (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : (m : ℝ) + 2 ≠ 0 := by positivity
  have hab : (m : ℝ) + 2 + α + β ≠ 0 := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h2ab : 2 * (m : ℝ) + α + β + 2 ≠ 0 := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h := jacobiPoly_add_two ℝ α β m hm hab h2ab
  simpa only [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_ofNat] using h

/-- Pointwise evaluation form of `Polynomial.jacobiPoly_recurrence_real`. -/
theorem eval_jacobiPoly_recurrence_real {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 2 ≤ n) (x : ℝ) :
    let nr : ℝ := n
    let A : ℝ := (2 * nr + α + β - 1) * (2 * nr + α + β) / (2 * nr * (nr + α + β))
    let B : ℝ := (α ^ 2 - β ^ 2) * (2 * nr + α + β - 1) /
      (2 * nr * (nr + α + β) * (2 * nr + α + β - 2))
    let C0 : ℝ := (nr + α - 1) * (nr + β - 1) * (2 * nr + α + β) /
      (nr * (nr + α + β) * (2 * nr + α + β - 2))
    (jacobiPoly ℝ α β n).eval x =
      (A * x + B) * (jacobiPoly ℝ α β (n - 1)).eval x -
        C0 * (jacobiPoly ℝ α β (n - 2)).eval x := by
  have h := congrArg (eval x) (jacobiPoly_recurrence_real hα hβ hn)
  simpa only [eval_sub, eval_mul, eval_add, eval_C, eval_X] using h

end ThreeTermRecurrence

section QuadraticTransformation

/-- **Quadratic transformation ODE** (Szegő Thm. 4.1 / DLMF 18.7.13): over any characteristic-zero
field `K`, `Q(X) = P_m^{(α, -1/2)}(2 X^2 - 1)` solves the `(α, α)` Jacobi ODE of degree `2 * m`. -/
theorem jacobiPoly_comp_two_mul_X_sq_sub_one_ode (K : Type*) [Field K] [CharZero K] (α : K)
    (m : ℕ) :
    let Q : K[X] := (jacobiPoly K α (-(1 / 2 : K)) m).comp (2 * X ^ 2 - 1)
    (1 - X ^ 2) * Q.derivative.derivative +
      (C (α - α) - C (α + α + 2) * X) * Q.derivative +
      C ((2 * m : K) * ((2 * m : K) + α + α + 1)) * Q = 0 := by
  intro Q
  set Y : K[X] := 2 * X ^ 2 - 1
  set P : K[X] := jacobiPoly K α (-(1 / 2 : K)) m
  have hY' : Y.derivative = C 4 * X := by
    dsimp only [Y]
    rw [derivative_sub, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X_pow,
      derivative_one, sub_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    simp only [Nat.cast_ofNat, C_ofNat]
    ring
  have hQ' : Q.derivative = P.derivative.comp Y * (C 4 * X) := by
    rw [show Q = P.comp Y from rfl, derivative_comp, hY', mul_comm]
  have hQ'' : Q.derivative.derivative =
      P.derivative.derivative.comp Y * (C 16 * X ^ 2) + P.derivative.comp Y * C 4 := by
    rw [hQ', derivative_mul, derivative_comp, hY', derivative_C_mul, derivative_X, mul_one]
    have h16 : (C 4 : K[X]) * C 4 = C 16 := by rw [← map_mul]; norm_num
    linear_combination P.derivative.derivative.comp Y * X ^ 2 * h16
  have hode := congrArg (fun q : K[X] ↦ q.comp Y) (jacobiPoly_ode K α (-(1 / 2 : K)) m)
  simp only [add_comp, sub_comp, mul_comp, C_comp, X_comp, one_comp, pow_comp, zero_comp] at hode
  have h1Y2 : (1 - Y ^ 2 : K[X]) = C 4 * X ^ 2 * (1 - X ^ 2) := by
    dsimp only [Y]
    simp only [C_ofNat]
    ring
  have hlin_c : C (-(1 / 2 : K) - α) - C (α + -(1 / 2 : K) + 2) * Y =
      1 - C (2 * α + 3) * X ^ 2 := by
    dsimp only [Y]
    have ha : -(1 / 2 : K) - α + (α + -(1 / 2 : K) + 2) = 1 := by ring
    have hb : (α + -(1 / 2 : K) + 2) * 2 = 2 * α + 3 := by ring
    have hc1 : C (-(1 / 2 : K) - α) + C (α + -(1 / 2 : K) + 2) = (1 : K[X]) := by
      rw [← map_add, ha, map_one]
    have hc2 : C (α + -(1 / 2 : K) + 2) * (2 : K[X]) = C (2 * α + 3) := by
      rw [← C_ofNat, ← map_mul, hb]
    calc C (-(1 / 2 : K) - α) - C (α + -(1 / 2 : K) + 2) * (2 * X ^ 2 - 1)
        = (C (-(1 / 2 : K) - α) + C (α + -(1 / 2 : K) + 2)) -
            (C (α + -(1 / 2 : K) + 2) * 2) * X ^ 2 := by ring
      _ = 1 - C (2 * α + 3) * X ^ 2 := by rw [hc1, hc2]
  have h1 : (1 - X ^ 2) * Q.derivative.derivative +
      (C (α - α) - C (α + α + 2) * X) * Q.derivative +
      C ((2 * m : K) * ((2 * m : K) + α + α + 1)) * Q =
      C 4 * ((1 - Y ^ 2) * P.derivative.derivative.comp Y +
        (C (-(1 / 2 : K) - α) - C (α + -(1 / 2 : K) + 2) * Y) * P.derivative.comp Y +
        C ((m : K) * ((m : K) + α + -(1 / 2 : K) + 1)) * P.comp Y) := by
    rw [hQ'', hQ', h1Y2, hlin_c]
    have hc1 : C (4 : K) * C ((m : K) * ((m : K) + α + -(1 / 2 : K) + 1)) =
        C ((2 * m : K) * ((2 * m : K) + α + α + 1)) := by
      rw [← map_mul]; congr 1; ring
    have hc2 : C (4 : K) * C (2 * α + 3) = C (4 * (α + α + 2) + 4) := by
      rw [← map_mul]; congr 1; ring
    have hc3 : C (4 * (α + α + 2) + 4) = C 4 * C (α + α + 2) + C 4 := by
      rw [map_add, map_mul]
    have h416 : C (4 : K) * C (4 : K) = C 16 := by rw [← map_mul]; norm_num
    simp only [sub_self, map_zero, zero_sub, show Q = P.comp Y from rfl]
    linear_combination
      -(1 - X ^ 2) * P.derivative.derivative.comp Y * X ^ 2 * h416 +
      X ^ 2 * P.derivative.comp Y * (hc2.trans hc3) - P.comp Y * hc1
  rw [h1, hode, mul_zero]

/-- **NIST Quadratic Transformation** (Szegő Thm. 4.1 / DLMF 18.7.13), cleared polynomial form
over any characteristic-zero field `K` avoiding the leading-coefficient degeneracy locus
`∀ k < 2 * m, (k : K) + 2 * m + 2 * α + 1 ≠ 0`:
`P_m^{(α, -1/2)}(1) * P_{2m}^{(α, α)}(X) = P_{2m}^{(α, α)}(1) * P_m^{(α, -1/2)}(2 X^2 - 1)`. -/
theorem jacobiPoly_two_mul_eq_comp_two_mul_X_sq_sub_one (K : Type*) [Field K] [CharZero K]
    (α : K) (m : ℕ) (hreg : ∀ k < 2 * m, (k : K) + 2 * m + 2 * α + 1 ≠ 0) :
    C ((jacobiPoly K α (-(1 / 2 : K)) m).eval 1) * jacobiPoly K α α (2 * m) =
      C ((jacobiPoly K α α (2 * m)).eval 1) *
        (jacobiPoly K α (-(1 / 2 : K)) m).comp (2 * X ^ 2 - 1) := by
  let Q : K[X] := (jacobiPoly K α (-(1 / 2 : K)) m).comp (2 * X ^ 2 - 1)
  have hQdeg : Q.natDegree ≤ 2 * m := by
    refine (natDegree_comp_le).trans ?_
    have h1 : (jacobiPoly K α (-(1 / 2 : K)) m).natDegree ≤ m :=
      natDegree_jacobiPoly_le K α (-(1 / 2 : K)) m
    have h2 : (2 * X ^ 2 - 1 : K[X]).natDegree ≤ 2 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp only [natDegree_one]
      have hmul : (2 * X ^ 2 : K[X]).natDegree ≤ 2 := by
        refine (natDegree_mul_le).trans ?_
        simp
      exact max_le hmul (Nat.zero_le 2)
    calc (jacobiPoly K α (-(1 / 2 : K)) m).natDegree * (2 * X ^ 2 - 1 : K[X]).natDegree
        ≤ m * 2 := Nat.mul_le_mul h1 h2
      _ = 2 * m := Nat.mul_comm m 2
  have hode := jacobiPoly_comp_two_mul_X_sq_sub_one_ode K α m
  have hreg' : ∀ k < 2 * m, (k : K) + ((2 * m : ℕ) : K) + α + α + 1 ≠ 0 := fun k hk ↦ by
    push_cast
    intro hz
    exact hreg k hk (by linear_combination hz)
  have hode' : (1 - X ^ 2) * Q.derivative.derivative +
      (C (α - α) - C (α + α + 2) * X) * Q.derivative +
      C (((2 * m : ℕ) : K) * (((2 * m : ℕ) : K) + α + α + 1)) * Q = 0 := by
    push_cast
    exact hode
  have huniq := eq_C_mul_jacobiPoly_of_ode (K := K) α α (2 * m) hreg' hQdeg hode'
  set c : K := Q.coeff (2 * m) / (jacobiPoly K α α (2 * m)).coeff (2 * m)
  have hev := congrArg (eval (1 : K)) huniq
  have hQ1 : Q.eval 1 = (jacobiPoly K α (-(1 / 2 : K)) m).eval 1 := by
    dsimp only [Q]
    rw [eval_comp]
    congr 1
    norm_num
  rw [eval_mul, eval_C, hQ1] at hev
  calc C ((jacobiPoly K α (-(1 / 2 : K)) m).eval 1) * jacobiPoly K α α (2 * m)
      = C (c * (jacobiPoly K α α (2 * m)).eval 1) * jacobiPoly K α α (2 * m) := by
          rw [hev, mul_comm c]
    _ = C ((jacobiPoly K α α (2 * m)).eval 1) * (C c * jacobiPoly K α α (2 * m)) := by
          rw [map_mul]; ring
    _ = C ((jacobiPoly K α α (2 * m)).eval 1) * Q := by rw [← huniq]

/-- Real normalized evaluation form of the NIST quadratic transformation (Szegő Thm. 4.1 /
DLMF 18.7.13) for `-1 < α`, `m : ℕ`, and `t : ℝ`:
`P_{2m}^{(α, α)}(t) / P_{2m}^{(α, α)}(1) = P_m^{(α, -1/2)}(2 t^2 - 1) / P_m^{(α, -1/2)}(1)`. -/
theorem eval_jacobiPoly_two_mul_div_eval_one {α : ℝ} (hα : -1 < α) (m : ℕ) (t : ℝ) :
    (jacobiPoly ℝ α α (2 * m)).eval t / (jacobiPoly ℝ α α (2 * m)).eval 1 =
      (jacobiPoly ℝ α (-(1 / 2)) m).eval (2 * t ^ 2 - 1) /
        (jacobiPoly ℝ α (-(1 / 2)) m).eval 1 := by
  have hreg : ∀ k < 2 * m, (k : ℝ) + 2 * m + 2 * α + 1 ≠ 0 := by
    intro k hk
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpoly := jacobiPoly_two_mul_eq_comp_two_mul_X_sq_sub_one ℝ α m hreg
  have hev := congrArg (eval t) hpoly
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_ofNat, eval_pow, eval_X, eval_one] at hev
  have h1 : (jacobiPoly ℝ α α (2 * m)).eval 1 ≠ 0 :=
    (eval_one_jacobiPoly_pos hα α (2 * m)).ne'
  have h2 : (jacobiPoly ℝ α (-(1 / 2)) m).eval 1 ≠ 0 :=
    (eval_one_jacobiPoly_pos hα (-(1 / 2 : ℝ)) m).ne'
  rw [div_eq_div_iff h1 h2]
  linear_combination -hev.symm

/-- Parity sharpness for the quadratic transformation: the odd-degree Legendre polynomial
`P_1^{(0, 0)}(X) = X` is not of the form `Q.comp (2 * X^2 - 1)` for any `Q : ℝ[X]`. -/
theorem jacobiPoly_odd_not_comp_two_mul_X_sq_sub_one :
    ∀ Q : ℝ[X], jacobiPoly ℝ 0 0 1 ≠ Q.comp (2 * X ^ 2 - 1) := by
  intro Q hQ
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval 1 - p.eval (-1)) hQ
  rw [jacobiPoly_one] at hev
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_sub, eval_ofNat, eval_pow,
    eval_one] at hev
  norm_num at hev

end QuadraticTransformation

section GegenbauerAndDuplication

/-- Pochhammer bridge from symmetric Jacobi polynomials `jacobiPoly ℝ α α m` to classical
Gegenbauer polynomials `gegenbauerPoly ℝ (α + 1 / 2) m` for `-(1 / 2 : ℝ) < α`:
`P_m^{(α, α)}(X) = ((α + 1)_m / (2α + 1)_m) * C_m^{α + 1/2}(X)`. -/
theorem jacobiPoly_eq_C_mul_gegenbauerPoly {α : ℝ} (hα : -(1 / 2 : ℝ) < α) (m : ℕ) :
    jacobiPoly ℝ α α m =
      C ((ascPochhammer ℝ m).eval (α + 1) / (ascPochhammer ℝ m).eval (2 * α + 1)) *
        gegenbauerPoly ℝ (α + 1 / 2) m := by
  have hlam : 0 < α + 1 / 2 := by linarith
  have hgeg := gegenbauerPoly_eq_C_mul_jacobiPoly hlam m
  rw [show α + 1 / 2 - 1 / 2 = α by ring] at hgeg
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hp1 : (ascPochhammer ℝ m).eval (α + 1) =
      (m ! : ℝ) * Ring.choose ((m : ℝ) + (α + 1 / 2) - 1 / 2) m := by
    rw [← factorial_mul_choose_eq_ascPochhammer (α + 1) m]
    congr 2; ring
  have hp2 : (ascPochhammer ℝ m).eval (2 * α + 1) =
      (m ! : ℝ) * Ring.choose ((m : ℝ) + 2 * (α + 1 / 2) - 1) m := by
    rw [← factorial_mul_choose_eq_ascPochhammer (2 * α + 1) m]
    congr 2; ring
  have hpos1 : 0 < (ascPochhammer ℝ m).eval (α + 1) :=
    ascPochhammer_eval_pos_of_pos (by linarith) m
  have hpos2 : 0 < (ascPochhammer ℝ m).eval (2 * α + 1) :=
    ascPochhammer_eval_pos_of_pos (by linarith) m
  have hc1_ne : Ring.choose ((m : ℝ) + (α + 1 / 2) - 1 / 2) m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hp1
    exact hpos1.ne' hp1
  have hc2_ne : Ring.choose ((m : ℝ) + 2 * (α + 1 / 2) - 1) m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hp2
    exact hpos2.ne' hp2
  have hprod : ((ascPochhammer ℝ m).eval (α + 1) / (ascPochhammer ℝ m).eval (2 * α + 1)) *
      (Ring.choose ((m : ℝ) + 2 * (α + 1 / 2) - 1) m /
        Ring.choose ((m : ℝ) + (α + 1 / 2) - 1 / 2) m) = 1 := by
    rw [hp1, hp2]
    have hnum : (m ! : ℝ) * Ring.choose ((m : ℝ) + (α + 1 / 2) - 1 / 2) m /
          ((m ! : ℝ) * Ring.choose ((m : ℝ) + 2 * (α + 1 / 2) - 1) m) =
        Ring.choose ((m : ℝ) + (α + 1 / 2) - 1 / 2) m /
          Ring.choose ((m : ℝ) + 2 * (α + 1 / 2) - 1) m :=
      mul_div_mul_left _ _ hm_ne
    rw [hnum, div_mul_div_comm, mul_comm (Ring.choose ((m : ℝ) + (α + 1 / 2) - 1 / 2) m)]
    exact div_self (mul_ne_zero hc2_ne hc1_ne)
  rw [hgeg, ← mul_assoc, ← map_mul, hprod, map_one, one_mul]

/-- Pointwise evaluation form of `Polynomial.jacobiPoly_eq_C_mul_gegenbauerPoly`. -/
theorem eval_jacobiPoly_eq_mul_gegenbauerPoly {α : ℝ} (hα : -(1 / 2 : ℝ) < α) (m : ℕ) (t : ℝ) :
    (jacobiPoly ℝ α α m).eval t =
      ((ascPochhammer ℝ m).eval (α + 1) / (ascPochhammer ℝ m).eval (2 * α + 1)) *
        (gegenbauerPoly ℝ (α + 1 / 2) m).eval t := by
  have h := congrArg (eval t) (jacobiPoly_eq_C_mul_gegenbauerPoly hα m)
  simpa only [eval_mul, eval_C] using h

end GegenbauerAndDuplication

end Polynomial

namespace Real

/-- **Legendre duplication eigenvalue identity**: for `-1 < s` and `m : ℕ`,
`Γ(2m + s + 1) / (2m)! = 2^s * Γ(s/2 + m + 1) * Γ((s + 1)/2 + m) / (m! * Γ(1/2 + m))`. -/
theorem gamma_two_mul_add_div_factorial {s : ℝ} (hs : -1 < s) (m : ℕ) :
    Real.Gamma (2 * (m : ℝ) + s + 1) / (((2 * m)! : ℕ) : ℝ) =
      (2 : ℝ) ^ s * Real.Gamma (s / 2 + (m : ℝ) + 1) * Real.Gamma ((s + 1) / 2 + (m : ℝ)) /
        ((m ! : ℝ) * Real.Gamma (1 / 2 + (m : ℝ))) := by
  have _ : 0 < 2 * (m : ℝ) + s + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdup1 := Real.Gamma_mul_Gamma_add_half (s / 2 + (m : ℝ) + 1 / 2)
  rw [show s / 2 + (m : ℝ) + 1 / 2 + 1 / 2 = s / 2 + (m : ℝ) + 1 by ring,
    show 2 * (s / 2 + (m : ℝ) + 1 / 2) = 2 * (m : ℝ) + s + 1 by ring,
    show 1 - (2 * (m : ℝ) + s + 1) = -(2 * (m : ℝ) + s) by ring] at hdup1
  have hdup2 := Real.Gamma_mul_Gamma_add_half ((m : ℝ) + 1 / 2)
  rw [show (m : ℝ) + 1 / 2 + 1 / 2 = ((m : ℝ) + 1) by ring,
    show 2 * ((m : ℝ) + 1 / 2) = (((2 * m : ℕ) : ℝ) + 1) by push_cast; ring,
    show 1 - (((2 * m : ℕ) : ℝ) + 1) = -(2 * (m : ℝ)) by push_cast; ring] at hdup2
  rw [Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial] at hdup2
  have harg : s / 2 + (m : ℝ) + 1 / 2 = (s + 1) / 2 + (m : ℝ) := by ring
  rw [harg] at hdup1
  have hpow1 : (2 : ℝ) ^ (-(2 * (m : ℝ) + s)) =
      ((2 : ℝ) ^ (2 * (m : ℝ)))⁻¹ * ((2 : ℝ) ^ s)⁻¹ := by
    rw [Real.rpow_neg two_pos.le, Real.rpow_add two_pos, mul_inv]
  have hpow2 : (2 : ℝ) ^ (-(2 * (m : ℝ))) = ((2 : ℝ) ^ (2 * (m : ℝ)))⁻¹ :=
    Real.rpow_neg two_pos.le (2 * (m : ℝ))
  have h2m_ne : (2 : ℝ) ^ (2 * (m : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h2s_ne : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2mf_ne : (((2 * m)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero
  have hmf_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hGhalf_ne : Real.Gamma (1 / 2 + (m : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  rw [hpow1] at hdup1
  rw [hpow2] at hdup2
  have hprod1 : Real.Gamma (2 * (m : ℝ) + s + 1) * Real.sqrt Real.pi =
      (2 : ℝ) ^ (2 * (m : ℝ)) * (2 : ℝ) ^ s *
        (Real.Gamma ((s + 1) / 2 + (m : ℝ)) * Real.Gamma (s / 2 + (m : ℝ) + 1)) := by
    calc Real.Gamma (2 * (m : ℝ) + s + 1) * Real.sqrt Real.pi
        = (2 : ℝ) ^ (2 * (m : ℝ)) * (2 : ℝ) ^ s *
            (Real.Gamma (2 * (m : ℝ) + s + 1) *
              (((2 : ℝ) ^ (2 * (m : ℝ)))⁻¹ * ((2 : ℝ) ^ s)⁻¹) * Real.sqrt Real.pi) := by
            field_simp [h2m_ne, h2s_ne]
      _ = _ := by rw [← hdup1]
  have hprod2 : (((2 * m)! : ℕ) : ℝ) * Real.sqrt Real.pi =
      (2 : ℝ) ^ (2 * (m : ℝ)) * (Real.Gamma ((m : ℝ) + 1 / 2) * (m ! : ℝ)) := by
    calc (((2 * m)! : ℕ) : ℝ) * Real.sqrt Real.pi
        = (2 : ℝ) ^ (2 * (m : ℝ)) *
            ((((2 * m)! : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * (m : ℝ)))⁻¹ * Real.sqrt Real.pi) := by
            field_simp [h2m_ne]
      _ = _ := by rw [← hdup2]
  rw [div_eq_div_iff h2mf_ne (mul_ne_zero hmf_ne hGhalf_ne),
    add_comm (1 / 2 : ℝ) (m : ℝ)]
  apply mul_right_cancel₀ hpi_ne
  calc Real.Gamma (2 * (m : ℝ) + s + 1) * ((m ! : ℝ) * Real.Gamma ((m : ℝ) + 1 / 2)) *
        Real.sqrt Real.pi
      = (Real.Gamma (2 * (m : ℝ) + s + 1) * Real.sqrt Real.pi) *
          ((m ! : ℝ) * Real.Gamma ((m : ℝ) + 1 / 2)) := by ring
    _ = ((2 : ℝ) ^ (2 * (m : ℝ)) * (2 : ℝ) ^ s *
          (Real.Gamma ((s + 1) / 2 + (m : ℝ)) * Real.Gamma (s / 2 + (m : ℝ) + 1))) *
          ((m ! : ℝ) * Real.Gamma ((m : ℝ) + 1 / 2)) := by rw [hprod1]
    _ = (2 : ℝ) ^ s * Real.Gamma (s / 2 + (m : ℝ) + 1) * Real.Gamma ((s + 1) / 2 + (m : ℝ)) *
          ((2 : ℝ) ^ (2 * (m : ℝ)) * (Real.Gamma ((m : ℝ) + 1 / 2) * (m ! : ℝ))) := by ring
    _ = (2 : ℝ) ^ s * Real.Gamma (s / 2 + (m : ℝ) + 1) * Real.Gamma ((s + 1) / 2 + (m : ℝ)) *
          (((2 * m)! : ℕ) : ℝ) * Real.sqrt Real.pi := by rw [← hprod2]; ring

end Real

end
