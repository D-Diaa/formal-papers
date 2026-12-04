module

public import PaperLib.Analysis.Complex.UnivalentDistortion.LoewnerMilin.GegenbauerShift

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Askey-Gasper Jacobi Sum Positivity via Clausen's Square Identity

Proves the Askey-Gasper inequality (1976) asserting nonnegativity of the Jacobi partial sums
$\sum_{j=0}^n P_j^{(2k, 0)}(y) \ge 0$ for all integers $k \ge 1$, $n \ge 0$, and $y \in [-1, 1]$.
Using the positive Gegenbauer half-integer connection formula from `GegenbauerShift`, this module
relates a diagonal Pochhammer multiplier on $C_d^{k+1/2}(1 - 2X)$ to Clausen's Jacobi squares via a
third-order differential operator identity, and evaluates the same multiplier on
$C_n^{k+1}(1 - 2X)$ in closed binomial form to match $\sum_{j=0}^n P_j^{(2k, 0)}(1 - 2X)$.

## Main declarations

* `Polynomial.sum_jacobiPoly_two_mul_zero_comp_one_sub_two_X`: explicit monomial expansion of
  `∑ j ∈ Finset.range (n + 1), (jacobiPoly ℝ (2 * k) 0 j).comp (1 - C 2 * X)` in `ℝ[X]`.
* `Polynomial.sum_jacobiPoly_two_mul_zero_eval_nonneg`: the Askey-Gasper inequality
  `0 ≤ ∑ j ∈ Finset.range (n + 1), (jacobiPoly ℝ (2 * k) 0 j).eval y` for `1 ≤ k` and
  `y ∈ Set.Icc (-1) 1`.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace Polynomial

section AlgebraicHelpers

private lemma ascPochhammer_pos_of_pos {a : ℝ} (ha : 0 < a) (m : ℕ) :
    0 < (ascPochhammer ℝ m).eval a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma factorial_mul_ringChoose (r : ℝ) (n : ℕ) :
    (n.factorial : ℝ) * Ring.choose (r + (n : ℝ) - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n.factorial : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma nat_choose_succ_mul (A q : ℕ) :
    ((q + 1 : ℕ) : ℝ) * (A.choose (q + 1) : ℝ) =
      (((A - q : ℕ) : ℝ)) * (A.choose q : ℝ) := by
  rcases lt_or_ge A (q + 1) with hlt | hge
  · have h1 : A.choose (q + 1) = 0 := Nat.choose_eq_zero_of_lt hlt
    have h2 : A - q = 0 := by omega
    simp [h1, h2]
  · have hf1 := Nat.choose_mul_factorial_mul_factorial hge
    have hf2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_succ_le hge)
    have hsub : A - q = (A - (q + 1)) + 1 := by omega
    have hfac1 : (q + 1).factorial = (q + 1) * q.factorial := Nat.factorial_succ q
    have hfac2 : (A - q).factorial = (A - q) * (A - (q + 1)).factorial := by
      rw [hsub, Nat.factorial_succ, ← hsub]
    have hmul : (q + 1) * A.choose (q + 1) * (q.factorial * (A - (q + 1)).factorial) =
        (A - q) * A.choose q * (q.factorial * (A - (q + 1)).factorial) := by
      calc
        (q + 1) * A.choose (q + 1) * (q.factorial * (A - (q + 1)).factorial)
            = A.choose (q + 1) * (q + 1).factorial * (A - (q + 1)).factorial := by
              rw [hfac1]
              ring
        _ = A.factorial := hf1
        _ = A.choose q * q.factorial * (A - q).factorial := hf2.symm
        _ = (A - q) * A.choose q * (q.factorial * (A - (q + 1)).factorial) := by
              rw [hfac2]
              ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos q) (Nat.factorial_pos _)) hmul

private lemma nat_choose_top_succ (A r : ℕ) (hr : r ≤ A + 1) :
    (((A + 1 - r : ℕ) : ℝ)) * ((A + 1).choose r : ℝ) =
      (((A + 1 : ℕ) : ℝ)) * (A.choose r : ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  · have hrA : r ≤ A := Nat.lt_succ_iff.mp hlt
    have hf1 := Nat.choose_mul_factorial_mul_factorial hr
    have hf2 := Nat.choose_mul_factorial_mul_factorial hrA
    have hsub : A + 1 - r = (A - r) + 1 := by omega
    have hfac1 : (A + 1).factorial = (A + 1) * A.factorial := Nat.factorial_succ A
    have hfac2 : (A + 1 - r).factorial = (A + 1 - r) * (A - r).factorial := by
      rw [hsub, Nat.factorial_succ, ← hsub]
    have hmul : (A + 1 - r) * (A + 1).choose r * (r.factorial * (A - r).factorial) =
        (A + 1) * A.choose r * (r.factorial * (A - r).factorial) := by
      calc
        (A + 1 - r) * (A + 1).choose r * (r.factorial * (A - r).factorial)
            = (A + 1).choose r * r.factorial * (A + 1 - r).factorial := by
              rw [hfac2]
              ring
        _ = (A + 1).factorial := hf1
        _ = (A + 1) * (A.choose r * r.factorial * (A - r).factorial) := by
              rw [hfac1, hf2]
        _ = (A + 1) * A.choose r * (r.factorial * (A - r).factorial) := by ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos _)) hmul

private def pochScalePoly (k : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ m ∈ Finset.range (P.natDegree + 1),
    C (((ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) /
      (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1)) * P.coeff m) * X ^ m

private lemma coeff_pochScalePoly (k : ℕ) (P : ℝ[X]) (m : ℕ) :
    (pochScalePoly k P).coeff m =
      ((ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) /
        (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1)) * P.coeff m := by
  rw [pochScalePoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hm : m ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm
      simp [hjm.symm]
    · intro hnot
      exact absurd hm hnot
  · have hgt : P.natDegree < m := by
      rw [Finset.mem_range, not_lt] at hm
      omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : m ≠ j := by
      have hjn : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    simp [hjm]

private lemma pochScalePoly_C_mul (k : ℕ) (c : ℝ) (P : ℝ[X]) :
    pochScalePoly k (C c * P) = C c * pochScalePoly k P := by
  ext m
  simp only [coeff_pochScalePoly, coeff_C_mul]
  ring

private lemma pochScalePoly_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    pochScalePoly k (∑ i ∈ s, f i) = ∑ i ∈ s, pochScalePoly k (f i) := by
  ext m
  simp only [coeff_pochScalePoly, finsetSum_coeff, Finset.mul_sum]

private lemma jacobiPoly_comp_one_sub_two_X (α β : ℝ) (n : ℕ) :
    (jacobiPoly ℝ α β n).comp (1 - C 2 * X) =
      ∑ m ∈ Finset.range (n + 1),
        C ((-1 : ℝ) ^ m * Ring.choose (α + (n : ℝ)) (n - m) *
          Ring.choose ((n : ℝ) + α + β + (m : ℝ)) m) * X ^ m := by
  rw [jacobiPoly_eq_sum_sub_one, sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hlin : (C (2 : ℝ)⁻¹ * (X - 1)).comp (1 - C 2 * X) = -X := by
    simp only [mul_comp, C_comp, sub_comp, X_comp, one_comp]
    have h2 : (C (2 : ℝ)⁻¹ * C 2 : ℝ[X]) = 1 := by
      rw [← map_mul]
      norm_num
    calc
      C (2 : ℝ)⁻¹ * (1 - C 2 * X - 1) = -(C (2 : ℝ)⁻¹ * C 2) * X := by ring
      _ = -X := by rw [h2, neg_one_mul]
  rw [mul_comp, C_comp, pow_comp, hlin, neg_pow]
  have hneg : (-1 : ℝ[X]) ^ m = C ((-1 : ℝ) ^ m) := by
    rw [show (-1 : ℝ[X]) = C (-1) by simp, ← map_pow]
  rw [hneg, ← mul_assoc, ← map_mul]
  congr 2
  ring

private lemma coeff_jacobiPoly_comp_one_sub_two_X (α β : ℝ) (n m : ℕ) :
    ((jacobiPoly ℝ α β n).comp (1 - C 2 * X)).coeff m =
      if m ≤ n then
        (-1 : ℝ) ^ m * Ring.choose (α + (n : ℝ)) (n - m) *
          Ring.choose ((n : ℝ) + α + β + (m : ℝ)) m
      else 0 := by
  rw [jacobiPoly_comp_one_sub_two_X, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with hmn
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm
      simp [hjm.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hnot
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : m ≠ j := by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    simp [hjm]

end AlgebraicHelpers

section ClausenAndAskeyGasper

private def clausenSquare (k d : ℕ) : ℝ[X] :=
  if d % 2 = 0 then
    ((jacobiPoly ℝ (k : ℝ) (-1 / 2) (d / 2)).comp (1 - C 2 * X)) ^ 2
  else
    (1 - X) * ((jacobiPoly ℝ (k : ℝ) (1 / 2) (d / 2)).comp (1 - C 2 * X)) ^ 2

private lemma clausenSquare_eval_nonneg (k d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (clausenSquare k d).eval x := by
  dsimp only [clausenSquare]
  split_ifs
  · rw [eval_pow]
    exact sq_nonneg _
  · rw [eval_mul, eval_sub, eval_one, eval_X, eval_pow]
    exact mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg _)

private lemma clausenSquare_coeff_zero (k d : ℕ) :
    (clausenSquare k d).coeff 0 = (((k + d / 2).choose (d / 2) : ℕ) : ℝ) ^ 2 := by
  rw [coeff_zero_eq_eval_zero]
  dsimp only [clausenSquare]
  have h1 : (1 - C (2 : ℝ) * X).eval (0 : ℝ) = 1 := by simp
  have hcast : (k : ℝ) + ((d / 2 : ℕ) : ℝ) = ((k + d / 2 : ℕ) : ℝ) := by
    push_cast
    rfl
  have hcho : Ring.choose ((k : ℝ) + ((d / 2 : ℕ) : ℝ)) (d / 2) =
      (((k + d / 2).choose (d / 2) : ℕ) : ℝ) := by
    rw [hcast, Ring.choose_natCast]
  split_ifs
  · rw [eval_pow, eval_comp, h1, eval_one_jacobiPoly, hcho]
  · rw [eval_mul, eval_sub, eval_one, eval_X, sub_zero, one_mul, eval_pow, eval_comp, h1,
      eval_one_jacobiPoly, hcho]

private lemma shifted_jacobi_ode (α β : ℝ) (j : ℕ) :
    let u := (jacobiPoly ℝ α β j).comp (1 - C 2 * X)
    X * (1 - X) * u.derivative.derivative +
      (C (α + 1) - C (α + β + 2) * X) * u.derivative +
      C ((j : ℝ) * ((j : ℝ) + α + β + 1)) * u = 0 := by
  intro u
  set P := jacobiPoly ℝ α β j
  set L : ℝ[X] := 1 - C 2 * X
  have hLd : L.derivative = -C 2 := by
    dsimp only [L]
    rw [derivative_sub, derivative_one, derivative_C_mul, derivative_X, mul_one, zero_sub]
  have hu1 : (P.comp L).derivative = -C 2 * P.derivative.comp L := by
    rw [derivative_comp, hLd]
  have hu2 : (P.comp L).derivative.derivative = C 4 * P.derivative.derivative.comp L := by
    rw [hu1, show -C (2 : ℝ) * P.derivative.comp L = C (-2 : ℝ) * P.derivative.comp L by simp,
      derivative_C_mul, derivative_comp, hLd, show -C (2 : ℝ) = C (-2 : ℝ) by simp,
      ← mul_assoc, ← C_mul, show (-2 : ℝ) * -2 = 4 by norm_num]
  have hode := congrArg (fun Q : ℝ[X] ↦ Q.comp L) (jacobiPoly_ode ℝ α β j)
  simp only [zero_comp, add_comp, sub_comp, mul_comp, pow_comp, one_comp, X_comp, C_comp] at hode
  have h1L2 : (1 : ℝ[X]) - L ^ 2 = C 4 * X * (1 - X) := by
    dsimp only [L]
    simp only [map_ofNat]
    ring
  have hlinL : C (β - α) - C (α + β + 2) * L =
      -C 2 * (C (α + 1) - C (α + β + 2) * X) := by
    dsimp only [L]
    simp only [map_sub, map_add, map_ofNat, map_one]
    ring
  change X * (1 - X) * (P.comp L).derivative.derivative +
      (C (α + 1) - C (α + β + 2) * X) * (P.comp L).derivative +
      C ((j : ℝ) * ((j : ℝ) + α + β + 1)) * P.comp L = 0
  rw [h1L2, hlinL] at hode
  rw [hu2, hu1]
  linear_combination hode

private lemma coeff_X_mul_deriv (B : ℝ[X]) (m : ℕ) :
    (X * B.derivative).coeff m = (m : ℝ) * B.coeff m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

private lemma coeff_X_sq_mul_deriv2 (B : ℝ[X]) (m : ℕ) :
    (X ^ 2 * B.derivative.derivative).coeff m = (m : ℝ) * ((m : ℝ) - 1) * B.coeff m := by
  rcases m with _ | _ | m
  · simp
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative]
    push_cast
    ring

private lemma coeff_X_cube_mul_deriv3 (B : ℝ[X]) (m : ℕ) :
    (X ^ 3 * B.derivative.derivative.derivative).coeff m =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * B.coeff m := by
  rcases m with _ | _ | _ | m
  · simp
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative, coeff_derivative]
    push_cast
    ring

private lemma coeff_X_mul_deriv2 (B : ℝ[X]) (m : ℕ) :
    (X * B.derivative.derivative).coeff m = ((m : ℝ) + 1) * (m : ℝ) * B.coeff (m + 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, coeff_derivative, coeff_derivative]
    push_cast
    ring

private lemma coeff_X_sq_mul_deriv3 (B : ℝ[X]) (m : ℕ) :
    (X ^ 2 * B.derivative.derivative.derivative).coeff m =
      ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1) * B.coeff (m + 1) := by
  rcases m with _ | _ | m
  · simp
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative, coeff_derivative]
    push_cast
    ring

private lemma clausen_operator_eq_zero (k d : ℕ) :
    let S : ℝ := 3 * (k : ℝ) + 3 / 2
    let P2 : ℝ :=
      -(d : ℝ) * ((d : ℝ) + 2 * (k : ℝ) + 1) + (2 * (k : ℝ) + 1) * ((k : ℝ) + 1 / 2)
    let P3 : ℝ := -(d : ℝ) * ((d : ℝ) + 2 * (k : ℝ) + 1) * ((k : ℝ) + 1 / 2)
    let B := clausenSquare k d
    X ^ 2 * (1 - X) * B.derivative.derivative.derivative +
      X * (C (3 + 3 * (k : ℝ)) - C (3 + S) * X) * B.derivative.derivative +
      (C (1 + 3 * (k : ℝ) + 2 * (k : ℝ) ^ 2) - C (1 + S + P2) * X) * B.derivative -
      C P3 * B = 0 := by
  intro S P2 P3 B
  dsimp only [B, clausenSquare]
  split_ifs with heven
  · set j := d / 2
    have hd_eq : (d : ℝ) = 2 * (j : ℝ) := by
      have h : d = 2 * j := by omega
      exact_mod_cast h
    set u := (jacobiPoly ℝ (k : ℝ) (-1 / 2) j).comp (1 - C 2 * X)
    have hE0 := shifted_jacobi_ode (k : ℝ) (-1 / 2) j
    dsimp only at hE0
    change X * (1 - X) * u.derivative.derivative +
        (C ((k : ℝ) + 1) - C ((k : ℝ) + (-1 / 2 : ℝ) + 2) * X) * u.derivative +
        C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (-1 / 2 : ℝ) + 1)) * u = 0 at hE0
    have hE1 := congrArg Polynomial.derivative hE0
    simp only [derivative_zero, derivative_add, derivative_sub, derivative_mul, derivative_C,
      derivative_X, derivative_one] at hE1
    have hB1 : (u ^ 2).derivative = C 2 * (u * u.derivative) := by
      rw [sq, derivative_mul]
      simp only [map_ofNat]
      ring
    have hB2 : (u ^ 2).derivative.derivative =
        C 2 * (u.derivative * u.derivative + u * u.derivative.derivative) := by
      rw [hB1, derivative_C_mul, derivative_mul]
    have hB3 : (u ^ 2).derivative.derivative.derivative =
        C 2 * (3 * u.derivative * u.derivative.derivative +
          u * u.derivative.derivative.derivative) := by
      rw [hB2, derivative_C_mul, derivative_add, derivative_mul, derivative_mul]
      ring
    rw [hB3, hB2, hB1]
    have h2E0 := congrArg (C (2 : ℝ) * ·) hE0
    have h2E1 := congrArg (C (2 : ℝ) * ·) hE1
    simp only [mul_zero] at h2E0 h2E1
    have hc_2E0 :
        C (2 : ℝ) * (X * (1 - X) * u.derivative.derivative +
          (C ((k : ℝ) + 1) - C ((k : ℝ) + (-1 / 2 : ℝ) + 2) * X) * u.derivative +
          C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (-1 / 2 : ℝ) + 1)) * u) =
        C 2 * X * (1 - X) * u.derivative.derivative +
          (C (2 * (k : ℝ) + 2) - C (2 * (k : ℝ) + 3) * X) * u.derivative +
          C ((j : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 1)) * u := by
      have h1 : C (2 : ℝ) * C ((k : ℝ) + 1) = C (2 * (k : ℝ) + 2) := by
        rw [← C_mul]
        congr 1
        ring
      have h2 : C (2 : ℝ) * C ((k : ℝ) + (-1 / 2 : ℝ) + 2) = C (2 * (k : ℝ) + 3) := by
        rw [← C_mul]
        congr 1
        ring
      have h3 : C (2 : ℝ) * C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (-1 / 2 : ℝ) + 1)) =
          C ((j : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 1)) := by
        rw [← C_mul]
        congr 1
        ring
      calc
        C (2 : ℝ) * (X * (1 - X) * u.derivative.derivative +
            (C ((k : ℝ) + 1) - C ((k : ℝ) + (-1 / 2 : ℝ) + 2) * X) * u.derivative +
            C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (-1 / 2 : ℝ) + 1)) * u)
            = C 2 * X * (1 - X) * u.derivative.derivative +
                (C 2 * C ((k : ℝ) + 1) -
                  (C 2 * C ((k : ℝ) + (-1 / 2 : ℝ) + 2)) * X) * u.derivative +
                (C 2 * C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (-1 / 2 : ℝ) + 1))) * u := by ring
        _ = _ := by rw [h1, h2, h3]
    have hc_2E1 :
        C (2 : ℝ) * ((1 * (1 - X) + X * (0 - 1)) * u.derivative.derivative +
          X * (1 - X) * u.derivative.derivative.derivative +
          ((0 - (0 * X + C ((k : ℝ) + (-1 / 2 : ℝ) + 2) * 1)) * u.derivative +
            (C ((k : ℝ) + 1) - C ((k : ℝ) + (-1 / 2 : ℝ) + 2) * X) * u.derivative.derivative) +
          (0 * u + C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (-1 / 2 : ℝ) + 1)) * u.derivative)) =
        C 2 * X * (1 - X) * u.derivative.derivative.derivative +
          (C (2 * (k : ℝ) + 4) - C (2 * (k : ℝ) + 7) * X) * u.derivative.derivative +
          C ((j : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 1) - (2 * (k : ℝ) + 3)) * u.derivative := by
      have h1 : C (2 : ℝ) + C (2 : ℝ) * C ((k : ℝ) + 1) = C (2 * (k : ℝ) + 4) := by
        rw [← C_mul, ← C_add]
        congr 1
        ring
      have h2 : C (2 : ℝ) * 2 + C (2 : ℝ) * C ((k : ℝ) + (-1 / 2 : ℝ) + 2) =
          C (2 * (k : ℝ) + 7) := by
        rw [← map_ofNat C 2, ← C_mul, ← C_mul, ← C_add]
        congr 1
        ring
      have h3 : C (2 : ℝ) * C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (-1 / 2 : ℝ) + 1)) -
          C (2 : ℝ) * C ((k : ℝ) + (-1 / 2 : ℝ) + 2) =
          C ((j : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 1) - (2 * (k : ℝ) + 3)) := by
        rw [← C_mul, ← C_mul, ← C_sub]
        congr 1
        ring
      calc
        _ = C 2 * X * (1 - X) * u.derivative.derivative.derivative +
              ((C 2 + C 2 * C ((k : ℝ) + 1)) -
                (C 2 * 2 + C 2 * C ((k : ℝ) + (-1 / 2 : ℝ) + 2)) * X) * u.derivative.derivative +
              (C 2 * C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (-1 / 2 : ℝ) + 1)) -
                C 2 * C ((k : ℝ) + (-1 / 2 : ℝ) + 2)) * u.derivative := by ring
        _ = _ := by rw [h1, h2, h3]
    rw [hc_2E0] at h2E0
    rw [hc_2E1] at h2E1
    apply mul_left_cancel₀ (C_ne_zero.mpr (two_ne_zero (α := ℝ)))
    rw [mul_zero]
    have hc_2L :
        C (2 : ℝ) * (X ^ 2 * (1 - X) *
            (C 2 * (3 * u.derivative * u.derivative.derivative +
              u * u.derivative.derivative.derivative)) +
          X * (C (3 + 3 * (k : ℝ)) - C (3 + S) * X) *
            (C 2 * (u.derivative * u.derivative + u * u.derivative.derivative)) +
          (C (1 + 3 * (k : ℝ) + 2 * (k : ℝ) ^ 2) - C (1 + S + P2) * X) *
            (C 2 * (u * u.derivative)) -
          C P3 * u ^ 2) =
        C 2 * X ^ 2 * (1 - X) *
            (C 2 * (3 * u.derivative * u.derivative.derivative +
              u * u.derivative.derivative.derivative)) +
          X * (C (6 + 6 * (k : ℝ)) - C (6 * (k : ℝ) + 9) * X) *
            (C 2 * (u.derivative * u.derivative + u * u.derivative.derivative)) +
          (C (2 + 6 * (k : ℝ) + 4 * (k : ℝ) ^ 2) -
            C (2 + 6 * (k : ℝ) + 3 - 4 * (j : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 1) +
              (2 * (k : ℝ) + 1) ^ 2) * X) *
            (C 2 * (u * u.derivative)) +
          C (2 * (j : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1)) * u ^ 2 := by
      have hs1 : C (2 : ℝ) * C (3 + 3 * (k : ℝ)) = C (6 + 6 * (k : ℝ)) := by
        rw [← C_mul]
        congr 1
        ring
      have hs2 : C (2 : ℝ) * C (3 + S) = C (6 * (k : ℝ) + 9) := by
        rw [← C_mul]
        congr 1
        dsimp only [S]
        ring
      have hs3 : C (2 : ℝ) * C (1 + 3 * (k : ℝ) + 2 * (k : ℝ) ^ 2) =
          C (2 + 6 * (k : ℝ) + 4 * (k : ℝ) ^ 2) := by
        rw [← C_mul]
        congr 1
        ring
      have hs4 : C (2 : ℝ) * C (1 + S + P2) =
          C (2 + 6 * (k : ℝ) + 3 - 4 * (j : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 1) +
            (2 * (k : ℝ) + 1) ^ 2) := by
        rw [← C_mul]
        congr 1
        dsimp only [S, P2]
        rw [hd_eq]
        ring
      have hs5 : -(C (2 : ℝ) * C P3) =
          C (2 * (j : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
        rw [← C_mul, ← C_neg]
        congr 1
        dsimp only [P3]
        rw [hd_eq]
        ring
      calc
        _ = C 2 * X ^ 2 * (1 - X) *
              (C 2 * (3 * u.derivative * u.derivative.derivative +
                u * u.derivative.derivative.derivative)) +
            X * (C 2 * C (3 + 3 * (k : ℝ)) - (C 2 * C (3 + S)) * X) *
              (C 2 * (u.derivative * u.derivative + u * u.derivative.derivative)) +
            (C 2 * C (1 + 3 * (k : ℝ) + 2 * (k : ℝ) ^ 2) - (C 2 * C (1 + S + P2)) * X) *
              (C 2 * (u * u.derivative)) +
            (-(C 2 * C P3)) * u ^ 2 := by ring
        _ = _ := by rw [hs1, hs2, hs3, hs4, hs5]
    rw [hc_2L]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h2E0 h2E1 ⊢
    linear_combination
      2 * X * u * h2E1 + 6 * X * u.derivative * h2E0 + (4 * C (k : ℝ) + 2) * u * h2E0
  · set j := d / 2
    have hd_eq : (d : ℝ) = 2 * (j : ℝ) + 1 := by
      have h : d = 2 * j + 1 := by omega
      exact_mod_cast h
    set u := (jacobiPoly ℝ (k : ℝ) (1 / 2) j).comp (1 - C 2 * X)
    have hE0 := shifted_jacobi_ode (k : ℝ) (1 / 2) j
    dsimp only at hE0
    change X * (1 - X) * u.derivative.derivative +
        (C ((k : ℝ) + 1) - C ((k : ℝ) + (1 / 2 : ℝ) + 2) * X) * u.derivative +
        C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (1 / 2 : ℝ) + 1)) * u = 0 at hE0
    have hE1 := congrArg Polynomial.derivative hE0
    simp only [derivative_zero, derivative_add, derivative_sub, derivative_mul, derivative_C,
      derivative_X, derivative_one] at hE1
    have hu2_1 : (u ^ 2).derivative = C 2 * (u * u.derivative) := by
      rw [sq, derivative_mul]
      simp only [map_ofNat]
      ring
    have hu2_2 : (u ^ 2).derivative.derivative =
        C 2 * (u.derivative * u.derivative + u * u.derivative.derivative) := by
      rw [hu2_1, derivative_C_mul, derivative_mul]
    have hu2_3 : (u ^ 2).derivative.derivative.derivative =
        C 2 * (3 * u.derivative * u.derivative.derivative +
          u * u.derivative.derivative.derivative) := by
      rw [hu2_2, derivative_C_mul, derivative_add, derivative_mul, derivative_mul]
      ring
    have hB1 : ((1 - X) * u ^ 2).derivative = (1 - X) * (C 2 * (u * u.derivative)) - u ^ 2 := by
      rw [derivative_mul, derivative_sub, derivative_one, derivative_X, hu2_1]
      ring
    have hB2 : ((1 - X) * u ^ 2).derivative.derivative =
        (1 - X) * (C 2 * (u.derivative * u.derivative + u * u.derivative.derivative)) -
          C 4 * (u * u.derivative) := by
      rw [hB1, derivative_sub, derivative_mul, derivative_sub, derivative_one, derivative_X,
        ← hu2_1, hu2_2, hu2_1]
      simp only [map_ofNat]
      ring
    have hB3 : ((1 - X) * u ^ 2).derivative.derivative.derivative =
        (1 - X) * (C 2 * (3 * u.derivative * u.derivative.derivative +
          u * u.derivative.derivative.derivative)) -
          C 6 * (u.derivative * u.derivative + u * u.derivative.derivative) := by
      have hd_part :
          ((1 - X) * (C 2 * (u.derivative * u.derivative +
              u * u.derivative.derivative))).derivative =
            -C 2 * (u.derivative * u.derivative + u * u.derivative.derivative) +
              (1 - X) * (C 2 * (3 * u.derivative * u.derivative.derivative +
                u * u.derivative.derivative.derivative)) := by
        rw [← hu2_2, derivative_mul, derivative_sub, derivative_one, derivative_X, hu2_3, hu2_2]
        ring
      have hd_part2 : (C (4 : ℝ) * (u * u.derivative)).derivative =
          C 4 * (u.derivative * u.derivative + u * u.derivative.derivative) := by
        rw [derivative_C_mul, derivative_mul]
      rw [hB2, derivative_sub, hd_part, hd_part2]
      simp only [map_ofNat]
      ring
    rw [hB3, hB2, hB1]
    have h2E0 := congrArg (C (2 : ℝ) * ·) hE0
    have h2E1 := congrArg (C (2 : ℝ) * ·) hE1
    simp only [mul_zero] at h2E0 h2E1
    have hc_2E0 :
        C (2 : ℝ) * (X * (1 - X) * u.derivative.derivative +
          (C ((k : ℝ) + 1) - C ((k : ℝ) + (1 / 2 : ℝ) + 2) * X) * u.derivative +
          C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (1 / 2 : ℝ) + 1)) * u) =
        C 2 * X * (1 - X) * u.derivative.derivative +
          (C (2 * (k : ℝ) + 2) - C (2 * (k : ℝ) + 5) * X) * u.derivative +
          C ((j : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 3)) * u := by
      have h1 : C (2 : ℝ) * C ((k : ℝ) + 1) = C (2 * (k : ℝ) + 2) := by
        rw [← C_mul]
        congr 1
        ring
      have h2 : C (2 : ℝ) * C ((k : ℝ) + (1 / 2 : ℝ) + 2) = C (2 * (k : ℝ) + 5) := by
        rw [← C_mul]
        congr 1
        ring
      have h3 : C (2 : ℝ) * C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (1 / 2 : ℝ) + 1)) =
          C ((j : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 3)) := by
        rw [← C_mul]
        congr 1
        ring
      calc
        _ = C 2 * X * (1 - X) * u.derivative.derivative +
              (C 2 * C ((k : ℝ) + 1) - (C 2 * C ((k : ℝ) + (1 / 2 : ℝ) + 2)) * X) * u.derivative +
              (C 2 * C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (1 / 2 : ℝ) + 1))) * u := by ring
        _ = _ := by rw [h1, h2, h3]
    have hc_2E1 :
        C (2 : ℝ) * ((1 * (1 - X) + X * (0 - 1)) * u.derivative.derivative +
          X * (1 - X) * u.derivative.derivative.derivative +
          ((0 - (0 * X + C ((k : ℝ) + (1 / 2 : ℝ) + 2) * 1)) * u.derivative +
            (C ((k : ℝ) + 1) - C ((k : ℝ) + (1 / 2 : ℝ) + 2) * X) * u.derivative.derivative) +
          (0 * u + C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (1 / 2 : ℝ) + 1)) * u.derivative)) =
        C 2 * X * (1 - X) * u.derivative.derivative.derivative +
          (C (2 * (k : ℝ) + 4) - C (2 * (k : ℝ) + 9) * X) * u.derivative.derivative +
          C ((j : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 3) - (2 * (k : ℝ) + 5)) * u.derivative := by
      have h1 : C (2 : ℝ) + C (2 : ℝ) * C ((k : ℝ) + 1) = C (2 * (k : ℝ) + 4) := by
        rw [← C_mul, ← C_add]
        congr 1
        ring
      have h2 : C (2 : ℝ) * 2 + C (2 : ℝ) * C ((k : ℝ) + (1 / 2 : ℝ) + 2) =
          C (2 * (k : ℝ) + 9) := by
        rw [← map_ofNat C 2, ← C_mul, ← C_mul, ← C_add]
        congr 1
        ring
      have h3 : C (2 : ℝ) * C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (1 / 2 : ℝ) + 1)) -
          C (2 : ℝ) * C ((k : ℝ) + (1 / 2 : ℝ) + 2) =
          C ((j : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 3) - (2 * (k : ℝ) + 5)) := by
        rw [← C_mul, ← C_mul, ← C_sub]
        congr 1
        ring
      calc
        _ = C 2 * X * (1 - X) * u.derivative.derivative.derivative +
              ((C 2 + C 2 * C ((k : ℝ) + 1)) -
                (C 2 * 2 + C 2 * C ((k : ℝ) + (1 / 2 : ℝ) + 2)) * X) * u.derivative.derivative +
              (C 2 * C ((j : ℝ) * ((j : ℝ) + (k : ℝ) + (1 / 2 : ℝ) + 1)) -
                C 2 * C ((k : ℝ) + (1 / 2 : ℝ) + 2)) * u.derivative := by ring
        _ = _ := by rw [h1, h2, h3]
    rw [hc_2E0] at h2E0
    rw [hc_2E1] at h2E1
    apply mul_left_cancel₀ (C_ne_zero.mpr (two_ne_zero (α := ℝ)))
    rw [mul_zero]
    have hc_2L :
        C (2 : ℝ) * (X ^ 2 * (1 - X) *
            ((1 - X) * (C 2 * (3 * u.derivative * u.derivative.derivative +
              u * u.derivative.derivative.derivative)) -
              C 6 * (u.derivative * u.derivative + u * u.derivative.derivative)) +
          X * (C (3 + 3 * (k : ℝ)) - C (3 + S) * X) *
            ((1 - X) * (C 2 * (u.derivative * u.derivative + u * u.derivative.derivative)) -
              C 4 * (u * u.derivative)) +
          (C (1 + 3 * (k : ℝ) + 2 * (k : ℝ) ^ 2) - C (1 + S + P2) * X) *
            ((1 - X) * (C 2 * (u * u.derivative)) - u ^ 2) -
          C P3 * ((1 - X) * u ^ 2)) =
        C 2 * X ^ 2 * (1 - X) *
            ((1 - X) * (C 2 * (3 * u.derivative * u.derivative.derivative +
              u * u.derivative.derivative.derivative)) -
              C 6 * (u.derivative * u.derivative + u * u.derivative.derivative)) +
          X * (C (6 + 6 * (k : ℝ)) - C (6 * (k : ℝ) + 9) * X) *
            ((1 - X) * (C 2 * (u.derivative * u.derivative + u * u.derivative.derivative)) -
              C 4 * (u * u.derivative)) +
          (C (2 + 6 * (k : ℝ) + 4 * (k : ℝ) ^ 2) -
            C (2 + 6 * (k : ℝ) + 3 - 2 * (2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2 * (k : ℝ) + 2) +
              (2 * (k : ℝ) + 1) ^ 2) * X) *
            ((1 - X) * (C 2 * (u * u.derivative)) - u ^ 2) +
          C ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) *
            ((1 - X) * u ^ 2) := by
      have hs1 : C (2 : ℝ) * C (3 + 3 * (k : ℝ)) = C (6 + 6 * (k : ℝ)) := by
        rw [← C_mul]
        congr 1
        ring
      have hs2 : C (2 : ℝ) * C (3 + S) = C (6 * (k : ℝ) + 9) := by
        rw [← C_mul]
        congr 1
        dsimp only [S]
        ring
      have hs3 : C (2 : ℝ) * C (1 + 3 * (k : ℝ) + 2 * (k : ℝ) ^ 2) =
          C (2 + 6 * (k : ℝ) + 4 * (k : ℝ) ^ 2) := by
        rw [← C_mul]
        congr 1
        ring
      have hs4 : C (2 : ℝ) * C (1 + S + P2) =
          C (2 + 6 * (k : ℝ) + 3 - 2 * (2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2 * (k : ℝ) + 2) +
            (2 * (k : ℝ) + 1) ^ 2) := by
        rw [← C_mul]
        congr 1
        dsimp only [S, P2]
        rw [hd_eq]
        ring
      have hs5 : -(C (2 : ℝ) * C P3) =
          C ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) := by
        rw [← C_mul, ← C_neg]
        congr 1
        dsimp only [P3]
        rw [hd_eq]
        ring
      calc
        _ = C 2 * X ^ 2 * (1 - X) *
              ((1 - X) * (C 2 * (3 * u.derivative * u.derivative.derivative +
                u * u.derivative.derivative.derivative)) -
                C 6 * (u.derivative * u.derivative + u * u.derivative.derivative)) +
            X * (C 2 * C (3 + 3 * (k : ℝ)) - (C 2 * C (3 + S)) * X) *
              ((1 - X) * (C 2 * (u.derivative * u.derivative + u * u.derivative.derivative)) -
                C 4 * (u * u.derivative)) +
            (C 2 * C (1 + 3 * (k : ℝ) + 2 * (k : ℝ) ^ 2) - (C 2 * C (1 + S + P2)) * X) *
              ((1 - X) * (C 2 * (u * u.derivative)) - u ^ 2) +
            (-(C 2 * C P3)) * ((1 - X) * u ^ 2) := by ring
        _ = _ := by rw [hs1, hs2, hs3, hs4, hs5]
    rw [hc_2L]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h2E0 h2E1 ⊢
    linear_combination
      2 * X * (1 - X) * u * h2E1 + 6 * X * (1 - X) * u.derivative * h2E0 +
        ((4 * C (k : ℝ) + 2) - (4 * C (k : ℝ) + 6) * X) * u * h2E0

private lemma clausenSquare_coeff_recurrence (k d m : ℕ) :
    (((m : ℝ) + 1) * ((m : ℝ) + 1 + (k : ℝ)) * ((m : ℝ) + 1 + 2 * (k : ℝ))) *
      (clausenSquare k d).coeff (m + 1) =
    (((m : ℝ) - (d : ℝ)) * ((m : ℝ) + (d : ℝ) + 2 * (k : ℝ) + 1) *
      ((m : ℝ) + (k : ℝ) + 1 / 2)) * (clausenSquare k d).coeff m := by
  have hop := congrArg (fun Q : ℝ[X] ↦ Q.coeff m) (clausen_operator_eq_zero k d)
  set S : ℝ := 3 * (k : ℝ) + 3 / 2
  set P2 : ℝ :=
    -(d : ℝ) * ((d : ℝ) + 2 * (k : ℝ) + 1) + (2 * (k : ℝ) + 1) * ((k : ℝ) + 1 / 2)
  set P3 : ℝ := -(d : ℝ) * ((d : ℝ) + 2 * (k : ℝ) + 1) * ((k : ℝ) + 1 / 2)
  set B := clausenSquare k d
  have hexp :
      X ^ 2 * (1 - X) * B.derivative.derivative.derivative +
        X * (C (3 + 3 * (k : ℝ)) - C (3 + S) * X) * B.derivative.derivative +
        (C (1 + 3 * (k : ℝ) + 2 * (k : ℝ) ^ 2) - C (1 + S + P2) * X) * B.derivative -
        C P3 * B =
      (X ^ 2 * B.derivative.derivative.derivative -
        X ^ 3 * B.derivative.derivative.derivative) +
        (C (3 + 3 * (k : ℝ)) * (X * B.derivative.derivative) -
          C (3 + S) * (X ^ 2 * B.derivative.derivative)) +
        (C (1 + 3 * (k : ℝ) + 2 * (k : ℝ) ^ 2) * B.derivative -
          C (1 + S + P2) * (X * B.derivative)) -
        C P3 * B := by
    ring
  rw [hexp, coeff_zero] at hop
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_cube_mul_deriv3,
    coeff_X_sq_mul_deriv2, coeff_derivative, coeff_X_mul_deriv] at hop
  dsimp only [S, P2, P3] at hop
  linear_combination hop

private lemma pochScale_gegenbauer_half_coeff_recurrence {k : ℕ} (_ : 1 ≤ k) (d m : ℕ) :
    let R := pochScalePoly k ((gegenbauerPoly ℝ ((k : ℝ) + 1 / 2) d).comp (1 - C 2 * X))
    (((m : ℝ) + 1) * ((m : ℝ) + 1 + (k : ℝ)) * ((m : ℝ) + 1 + 2 * (k : ℝ))) *
      R.coeff (m + 1) =
    (((m : ℝ) - (d : ℝ)) * ((m : ℝ) + (d : ℝ) + 2 * (k : ℝ) + 1) *
      ((m : ℝ) + (k : ℝ) + 1 / 2)) * R.coeff m := by
  intro R
  have hlam : 0 < (k : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hg := gegenbauerPoly_eq_C_mul_jacobiPoly hlam d
  have hc_d2k : (d : ℝ) + 2 * ((k : ℝ) + 1 / 2) - 1 = ((d + 2 * k : ℕ) : ℝ) := by
    push_cast
    ring
  have hc_kd : (d : ℝ) + ((k : ℝ) + 1 / 2) - 1 / 2 = ((k + d : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hc_d2k, hc_kd, show (k : ℝ) + 1 / 2 - 1 / 2 = (k : ℝ) by ring,
    Ring.choose_natCast, Ring.choose_natCast] at hg
  have hR_coeff : ∀ p : ℕ, R.coeff p =
      if p ≤ d then
        ((ascPochhammer ℝ p).eval ((k : ℝ) + 1 / 2) /
          (ascPochhammer ℝ p).eval (2 * (k : ℝ) + 1)) *
          ((((d + 2 * k).choose d : ℕ) : ℝ) / (((k + d).choose d : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ p * (((k + d).choose (d - p) : ℕ) : ℝ) *
            (((d + 2 * k + p).choose p : ℕ) : ℝ))
      else 0 := fun p ↦ by
    dsimp only [R]
    rw [hg, mul_comp, C_comp, pochScalePoly_C_mul, coeff_C_mul, coeff_pochScalePoly,
      coeff_jacobiPoly_comp_one_sub_two_X]
    split_ifs with hpd
    · have hc1 : (k : ℝ) + (d : ℝ) = ((k + d : ℕ) : ℝ) := by
        push_cast
        rfl
      have hc2 : (d : ℝ) + (k : ℝ) + (k : ℝ) + (p : ℝ) = ((d + 2 * k + p : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hc1, hc2, Ring.choose_natCast, Ring.choose_natCast]
      ring
    · ring
  rw [hR_coeff (m + 1), hR_coeff m]
  rcases lt_trichotomy m d with hlt | rfl | hgt
  · have hm1 : m + 1 ≤ d := hlt
    have hm0 : m ≤ d := hlt.le
    simp only [hm1, hm0, ↓reduceIte]
    have hp1 : (ascPochhammer ℝ (m + 1)).eval ((k : ℝ) + 1 / 2) =
        (ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 2 + (m : ℝ)) := by
      rw [ascPochhammer_succ_eval]
    have hp2 : (ascPochhammer ℝ (m + 1)).eval (2 * (k : ℝ) + 1) =
        (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1 + (m : ℝ)) := by
      rw [ascPochhammer_succ_eval]
    have hch1 := nat_choose_succ_mul (k + d) (d - (m + 1))
    rw [show d - (m + 1) + 1 = d - m by omega,
      show k + d - (d - (m + 1)) = k + m + 1 by omega] at hch1
    have hch2 := nat_choose_succ_mul (d + 2 * k + m + 1) m
    rw [show d + 2 * k + m + 1 - m = d + 2 * k + 1 by omega] at hch2
    have hch3 := nat_choose_top_succ (d + 2 * k + m) m (by omega)
    rw [show d + 2 * k + m + 1 - m = d + 2 * k + 1 by omega] at hch3
    have hch23 : (((m + 1 : ℕ) : ℝ)) * (((d + 2 * k + (m + 1)).choose (m + 1) : ℕ) : ℝ) =
        (((d + 2 * k + m + 1 : ℕ) : ℝ)) * (((d + 2 * k + m).choose m : ℕ) : ℝ) := by
      rw [show d + 2 * k + (m + 1) = d + 2 * k + m + 1 by omega, hch2, hch3]
    have hden1 : (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1) ≠ 0 :=
      (ascPochhammer_pos_of_pos (by positivity) m).ne'
    have hden2 : 2 * (k : ℝ) + 1 + (m : ℝ) ≠ 0 := by positivity
    have hcast_dm : ((d - m : ℕ) : ℝ) = (d : ℝ) - (m : ℝ) := Nat.cast_sub hm0
    rw [hp1, hp2, pow_succ]
    set S_scale := (((d + 2 * k).choose d : ℕ) : ℝ) / (((k + d).choose d : ℕ) : ℝ)
    have hprod :
        (((m : ℝ) + 1) * ((m : ℝ) + 1 + (k : ℝ))) *
          ((((k + d).choose (d - (m + 1)) : ℕ) : ℝ) *
            (((d + 2 * k + (m + 1)).choose (m + 1) : ℕ) : ℝ)) =
        (((d : ℝ) - (m : ℝ)) * ((m : ℝ) + (d : ℝ) + 2 * (k : ℝ) + 1)) *
          ((((k + d).choose (d - m) : ℕ) : ℝ) *
            (((d + 2 * k + m).choose m : ℕ) : ℝ)) := by
      have hkm : ((m : ℝ) + 1 + (k : ℝ)) = (((k + m + 1 : ℕ) : ℝ)) := by
        push_cast
        ring
      have hm1_cast : ((m : ℝ) + 1) = (((m + 1 : ℕ) : ℝ)) := by
        push_cast
        ring
      have hd2k : ((m : ℝ) + (d : ℝ) + 2 * (k : ℝ) + 1) = (((d + 2 * k + m + 1 : ℕ) : ℝ)) := by
        push_cast
        ring
      rw [hkm, hm1_cast, ← hcast_dm, hd2k]
      calc
        (((m + 1 : ℕ) : ℝ) * ((k + m + 1 : ℕ) : ℝ)) *
            ((((k + d).choose (d - (m + 1)) : ℕ) : ℝ) *
              (((d + 2 * k + (m + 1)).choose (m + 1) : ℕ) : ℝ))
            = (((k + m + 1 : ℕ) : ℝ) * (((k + d).choose (d - (m + 1)) : ℕ) : ℝ)) *
                (((m + 1 : ℕ) : ℝ) * (((d + 2 * k + (m + 1)).choose (m + 1) : ℕ) : ℝ)) := by
              ring
        _ = (((d - m : ℕ) : ℝ) * (((k + d).choose (d - m) : ℕ) : ℝ)) *
              (((d + 2 * k + m + 1 : ℕ) : ℝ) * (((d + 2 * k + m).choose m : ℕ) : ℝ)) := by
              rw [← hch1, hch23]
        _ = _ := by ring
    apply mul_left_cancel₀ (mul_ne_zero hden1 hden2)
    have hclear1 :
        ((ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1 + (m : ℝ))) *
          ((ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 2 + (m : ℝ)) /
            ((ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1 + (m : ℝ)))) =
          (ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 2 + (m : ℝ)) :=
      mul_div_cancel₀ _ (mul_ne_zero hden1 hden2)
    have hclear2 :
        (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1) *
          ((ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) /
            (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1)) =
          (ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) :=
      mul_div_cancel₀ _ hden1
    linear_combination
      (((m : ℝ) + 1) * ((m : ℝ) + 1 + (k : ℝ)) * ((m : ℝ) + 1 + 2 * (k : ℝ)) * S_scale *
        (-1 : ℝ) ^ m * (-1) *
        (((k + d).choose (d - (m + 1)) : ℕ) : ℝ) *
        (((d + 2 * k + (m + 1)).choose (m + 1) : ℕ) : ℝ)) * hclear1 -
      ((2 * (k : ℝ) + 1 + (m : ℝ)) * (((m : ℝ) - (d : ℝ)) * ((m : ℝ) + (d : ℝ) + 2 * (k : ℝ) + 1) *
        ((m : ℝ) + (k : ℝ) + 1 / 2)) * S_scale * (-1 : ℝ) ^ m *
        (((k + d).choose (d - m) : ℕ) : ℝ) *
        (((d + 2 * k + m).choose m : ℕ) : ℝ)) * hclear2 +
      (ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 2 + (m : ℝ)) *
        (2 * (k : ℝ) + 1 + (m : ℝ)) * S_scale * (-1 : ℝ) ^ m * (-1) * hprod
  · simp
  · have h1 : ¬ (m + 1 ≤ d) := by omega
    have h2 : ¬ (m ≤ d) := by omega
    simp [h1, h2]

private lemma pochScale_gegenbauer_half_eq_clausenSquare {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    pochScalePoly k ((gegenbauerPoly ℝ ((k : ℝ) + 1 / 2) d).comp (1 - C 2 * X)) =
      C ((((d + 2 * k).choose d : ℕ) : ℝ) / (((k + d / 2).choose (d / 2) : ℕ) : ℝ) ^ 2) *
        clausenSquare k d := by
  set R := pochScalePoly k ((gegenbauerPoly ℝ ((k : ℝ) + 1 / 2) d).comp (1 - C 2 * X))
  set c0 : ℝ := (((k + d / 2).choose (d / 2) : ℕ) : ℝ) ^ 2
  set d0 : ℝ := (((d + 2 * k).choose d : ℕ) : ℝ)
  have hc0_ne : c0 ≠ 0 := by
    dsimp only [c0]
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  have hR0 : R.coeff 0 = d0 := by
    dsimp only [R]
    rw [coeff_pochScalePoly]
    simp only [ascPochhammer_zero, eval_one, div_one, one_mul, coeff_zero_eq_eval_zero, eval_comp]
    have h1 : (1 - C (2 : ℝ) * X).eval (0 : ℝ) = 1 := by simp
    have hc_d2k : (d : ℝ) + 2 * ((k : ℝ) + 1 / 2) - 1 = ((d + 2 * k : ℕ) : ℝ) := by
      push_cast
      ring
    rw [h1, eval_one_gegenbauerPoly, hc_d2k, Ring.choose_natCast]
  ext m
  rw [coeff_C_mul]
  suffices h : c0 * R.coeff m = d0 * (clausenSquare k d).coeff m by
    field_simp [hc0_ne]
    linear_combination h
  induction m with
  | zero =>
    rw [hR0, clausenSquare_coeff_zero]
    dsimp only [c0, d0]
    ring
  | succ m ih =>
    have hrec1 := clausenSquare_coeff_recurrence k d m
    have hrec2 := pochScale_gegenbauer_half_coeff_recurrence hk d m
    dsimp only at hrec2
    have hfac_ne :
        ((m : ℝ) + 1) * ((m : ℝ) + 1 + (k : ℝ)) * ((m : ℝ) + 1 + 2 * (k : ℝ)) ≠ 0 := by
      positivity
    apply mul_left_cancel₀ hfac_ne
    calc
      ((m : ℝ) + 1) * ((m : ℝ) + 1 + (k : ℝ)) * ((m : ℝ) + 1 + 2 * (k : ℝ)) *
          (c0 * R.coeff (m + 1))
          = c0 * (((m : ℝ) + 1) * ((m : ℝ) + 1 + (k : ℝ)) * ((m : ℝ) + 1 + 2 * (k : ℝ)) *
              R.coeff (m + 1)) := by ring
      _ = c0 * ((((m : ℝ) - (d : ℝ)) * ((m : ℝ) + (d : ℝ) + 2 * (k : ℝ) + 1) *
            ((m : ℝ) + (k : ℝ) + 1 / 2)) * R.coeff m) := by rw [hrec2]
      _ = (((m : ℝ) - (d : ℝ)) * ((m : ℝ) + (d : ℝ) + 2 * (k : ℝ) + 1) *
            ((m : ℝ) + (k : ℝ) + 1 / 2)) * (c0 * R.coeff m) := by ring
      _ = (((m : ℝ) - (d : ℝ)) * ((m : ℝ) + (d : ℝ) + 2 * (k : ℝ) + 1) *
            ((m : ℝ) + (k : ℝ) + 1 / 2)) * (d0 * (clausenSquare k d).coeff m) := by rw [ih]
      _ = d0 * (((m : ℝ) - (d : ℝ)) * ((m : ℝ) + (d : ℝ) + 2 * (k : ℝ) + 1) *
            ((m : ℝ) + (k : ℝ) + 1 / 2) * (clausenSquare k d).coeff m) := by ring
      _ = d0 * (((m : ℝ) + 1) * ((m : ℝ) + 1 + (k : ℝ)) * ((m : ℝ) + 1 + 2 * (k : ℝ)) *
            (clausenSquare k d).coeff (m + 1)) := by rw [← hrec1]
      _ = _ := by ring

private def jacobiSumCoeff (k n m : ℕ) : ℝ :=
  if m ≤ n then
    (-1 : ℝ) ^ m * ((2 * (k : ℝ) + 1 + (m : ℝ)) / (2 * (k : ℝ) + 1 + 2 * (m : ℝ))) *
      (((2 * k + 1 + n).choose (n - m) : ℕ) : ℝ) *
      (((2 * k + 1 + n + m).choose m : ℕ) : ℝ)
  else 0

private lemma pochScale_gegenbauer_succ_coeff (k n m : ℕ) :
    (pochScalePoly k ((gegenbauerPoly ℝ ((k : ℝ) + 1) n).comp (1 - C 2 * X))).coeff m =
      jacobiSumCoeff k n m := by
  have hlam : 0 < (k : ℝ) + 1 := by positivity
  have hg := gegenbauerPoly_eq_C_mul_jacobiPoly hlam n
  have hc_top : (n : ℝ) + 2 * ((k : ℝ) + 1) - 1 = ((2 * k + 1 + n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hc_top,
    show (n : ℝ) + ((k : ℝ) + 1) - 1 / 2 = (n : ℝ) + (k : ℝ) + 1 / 2 by ring,
    show (k : ℝ) + 1 - 1 / 2 = (k : ℝ) + 1 / 2 by ring,
    Ring.choose_natCast] at hg
  rw [hg, mul_comp, C_comp, pochScalePoly_C_mul, coeff_C_mul, coeff_pochScalePoly,
    coeff_jacobiPoly_comp_one_sub_two_X]
  dsimp only [jacobiSumCoeff]
  split_ifs with hmn
  · have hc_sum : (n : ℝ) + ((k : ℝ) + 1 / 2) + ((k : ℝ) + 1 / 2) + (m : ℝ) =
        ((2 * k + 1 + n + m : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hc_sum, Ring.choose_natCast]
    have hf1 := factorial_mul_ringChoose ((k : ℝ) + 3 / 2) n
    rw [show (k : ℝ) + 3 / 2 + (n : ℝ) - 1 = (n : ℝ) + (k : ℝ) + 1 / 2 by ring] at hf1
    have hf2 := factorial_mul_ringChoose ((k : ℝ) + 3 / 2 + (m : ℝ)) (n - m)
    have hc_nm1 : (k : ℝ) + 3 / 2 + (m : ℝ) + ((n - m : ℕ) : ℝ) - 1 =
        ((k : ℝ) + 1 / 2) + (n : ℝ) := by
      rw [Nat.cast_sub hmn]
      ring
    rw [hc_nm1] at hf2
    have hmul_p := congrArg (eval ((k : ℝ) + 3 / 2)) (ascPochhammer_mul ℝ m (n - m))
    rw [eval_mul, show (X + (m : ℝ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℝ) by simp,
      ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast,
      Nat.add_sub_of_le hmn] at hmul_p
    have hshift_half :
        (ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 2 + (m : ℝ)) =
          ((k : ℝ) + 1 / 2) * (ascPochhammer ℝ m).eval ((k : ℝ) + 3 / 2) := by
      have h1 : (ascPochhammer ℝ (m + 1)).eval ((k : ℝ) + 1 / 2) =
          (ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 2 + (m : ℝ)) := by
        rw [ascPochhammer_succ_eval]
      have h2e := congrArg (eval ((k : ℝ) + 1 / 2)) (ascPochhammer_succ_left ℝ m)
      simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one] at h2e
      rw [show (k : ℝ) + 1 / 2 + 1 = (k : ℝ) + 3 / 2 by ring] at h2e
      linear_combination h2e - h1
    have hf3 := factorial_mul_ringChoose (2 * (k : ℝ) + 2) n
    have hc_2k1 : 2 * (k : ℝ) + 2 + (n : ℝ) - 1 = ((2 * k + 1 + n : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hc_2k1, Ring.choose_natCast] at hf3
    have hf4 := factorial_mul_ringChoose (2 * (k : ℝ) + 2 + (m : ℝ)) (n - m)
    have hc_2k2 : 2 * (k : ℝ) + 2 + (m : ℝ) + ((n - m : ℕ) : ℝ) - 1 =
        ((2 * k + 1 + n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hmn]
      push_cast
      ring
    rw [hc_2k2, Ring.choose_natCast] at hf4
    have hmul_q := congrArg (eval (2 * (k : ℝ) + 2)) (ascPochhammer_mul ℝ m (n - m))
    rw [eval_mul, show (X + (m : ℝ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℝ) by simp,
      ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast,
      Nat.add_sub_of_le hmn] at hmul_q
    have hshift_2k :
        (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1 + (m : ℝ)) =
          (2 * (k : ℝ) + 1) * (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 2) := by
      have h1 : (ascPochhammer ℝ (m + 1)).eval (2 * (k : ℝ) + 1) =
          (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1 + (m : ℝ)) := by
        rw [ascPochhammer_succ_eval]
      have h2e := congrArg (eval (2 * (k : ℝ) + 1)) (ascPochhammer_succ_left ℝ m)
      simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one] at h2e
      rw [show 2 * (k : ℝ) + 1 + 1 = 2 * (k : ℝ) + 2 by ring] at h2e
      linear_combination h2e - h1
    have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hnmf_ne : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
    have hcho_ne : Ring.choose ((n : ℝ) + (k : ℝ) + 1 / 2) n ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hf1
      exact (ascPochhammer_pos_of_pos (by positivity) n).ne' hf1.symm
    have hp_2k_ne : (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1) ≠ 0 :=
      (ascPochhammer_pos_of_pos (by positivity) m).ne'
    have hden_2m : 2 * (k : ℝ) + 1 + 2 * (m : ℝ) ≠ 0 := by positivity
    have hcore :
        ((((2 * k + 1 + n).choose n : ℕ) : ℝ) * (ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) *
          Ring.choose ((k : ℝ) + 1 / 2 + (n : ℝ)) (n - m)) *
          (2 * (k : ℝ) + 1 + 2 * (m : ℝ)) =
        (Ring.choose ((n : ℝ) + (k : ℝ) + 1 / 2) n *
          (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1)) *
          ((2 * (k : ℝ) + 1 + (m : ℝ)) * (((2 * k + 1 + n).choose (n - m) : ℕ) : ℝ)) := by
      apply mul_left_cancel₀ (mul_ne_zero hnf_ne hnmf_ne)
      have hL1 :
          (n.factorial : ℝ) * (((2 * k + 1 + n).choose n : ℕ) : ℝ) =
            (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 2) *
              (((n - m).factorial : ℝ) * (((2 * k + 1 + n).choose (n - m) : ℕ) : ℝ)) := by
        rw [hf3, ← hmul_q, ← hf4]
      have hR1 :
          (n.factorial : ℝ) * Ring.choose ((n : ℝ) + (k : ℝ) + 1 / 2) n =
            (ascPochhammer ℝ m).eval ((k : ℝ) + 3 / 2) *
              (((n - m).factorial : ℝ) * Ring.choose ((k : ℝ) + 1 / 2 + (n : ℝ)) (n - m)) := by
        rw [hf1, ← hmul_p, ← hf2]
      have h2m_eq : 2 * (k : ℝ) + 1 + 2 * (m : ℝ) = 2 * ((k : ℝ) + 1 / 2 + (m : ℝ)) := by ring
      calc
        ((n.factorial : ℝ) * ((n - m).factorial : ℝ)) *
            (((((2 * k + 1 + n).choose n : ℕ) : ℝ) *
              (ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) *
              Ring.choose ((k : ℝ) + 1 / 2 + (n : ℝ)) (n - m)) *
              (2 * (k : ℝ) + 1 + 2 * (m : ℝ)))
            = ((n.factorial : ℝ) * (((2 * k + 1 + n).choose n : ℕ) : ℝ)) *
                (((n - m).factorial : ℝ) * Ring.choose ((k : ℝ) + 1 / 2 + (n : ℝ)) (n - m)) *
                (2 * ((ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) *
                  ((k : ℝ) + 1 / 2 + (m : ℝ)))) := by
              rw [h2m_eq]
              ring
        _ = (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 2) *
              (((n - m).factorial : ℝ) * (((2 * k + 1 + n).choose (n - m) : ℕ) : ℝ)) *
              (((n - m).factorial : ℝ) * Ring.choose ((k : ℝ) + 1 / 2 + (n : ℝ)) (n - m)) *
              ((2 * (k : ℝ) + 1) * (ascPochhammer ℝ m).eval ((k : ℝ) + 3 / 2)) := by
              rw [hL1, hshift_half]
              ring
        _ = (((n.factorial : ℝ) * Ring.choose ((n : ℝ) + (k : ℝ) + 1 / 2) n)) *
              (((n - m).factorial : ℝ) * (((2 * k + 1 + n).choose (n - m) : ℕ) : ℝ)) *
              ((2 * (k : ℝ) + 1) * (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 2)) := by
              rw [hR1]
              ring
        _ = ((n.factorial : ℝ) * ((n - m).factorial : ℝ)) *
              ((Ring.choose ((n : ℝ) + (k : ℝ) + 1 / 2) n *
                (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1)) *
                ((2 * (k : ℝ) + 1 + (m : ℝ)) *
                  (((2 * k + 1 + n).choose (n - m) : ℕ) : ℝ))) := by
              rw [← hshift_2k]
              ring
    have hdiv_eq :
        (((2 * k + 1 + n).choose n : ℕ) : ℝ) / Ring.choose ((n : ℝ) + (k : ℝ) + 1 / 2) n *
          ((ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) /
            (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1) *
            ((-1 : ℝ) ^ m * Ring.choose ((k : ℝ) + 1 / 2 + (n : ℝ)) (n - m) *
              (((2 * k + 1 + n + m).choose m : ℕ) : ℝ))) =
        (-1 : ℝ) ^ m * (((2 * k + 1 + n + m).choose m : ℕ) : ℝ) *
          (((((2 * k + 1 + n).choose n : ℕ) : ℝ) * (ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) *
            Ring.choose ((k : ℝ) + 1 / 2 + (n : ℝ)) (n - m)) /
            (Ring.choose ((n : ℝ) + (k : ℝ) + 1 / 2) n *
              (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1))) := by
      ring
    have hcore_div :
        ((((2 * k + 1 + n).choose n : ℕ) : ℝ) * (ascPochhammer ℝ m).eval ((k : ℝ) + 1 / 2) *
          Ring.choose ((k : ℝ) + 1 / 2 + (n : ℝ)) (n - m)) /
          (Ring.choose ((n : ℝ) + (k : ℝ) + 1 / 2) n *
            (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1)) =
        ((2 * (k : ℝ) + 1 + (m : ℝ)) / (2 * (k : ℝ) + 1 + 2 * (m : ℝ))) *
          (((2 * k + 1 + n).choose (n - m) : ℕ) : ℝ) := by
      rw [div_eq_iff (mul_ne_zero hcho_ne hp_2k_ne),
        show ((2 * (k : ℝ) + 1 + (m : ℝ)) / (2 * (k : ℝ) + 1 + 2 * (m : ℝ))) *
            (((2 * k + 1 + n).choose (n - m) : ℕ) : ℝ) *
            (Ring.choose ((n : ℝ) + (k : ℝ) + 1 / 2) n *
              (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1)) =
          ((2 * (k : ℝ) + 1 + (m : ℝ)) * (((2 * k + 1 + n).choose (n - m) : ℕ) : ℝ) *
            (Ring.choose ((n : ℝ) + (k : ℝ) + 1 / 2) n *
              (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1))) /
            (2 * (k : ℝ) + 1 + 2 * (m : ℝ)) by ring,
        eq_div_iff hden_2m]
      linear_combination hcore
    rw [hdiv_eq, hcore_div]
    ring
  · ring

private lemma jacobiSumCoeff_diff (k n m : ℕ) :
    jacobiSumCoeff k (n + 1) m - jacobiSumCoeff k n m =
      ((jacobiPoly ℝ (2 * (k : ℝ)) 0 (n + 1)).comp (1 - C 2 * X)).coeff m := by
  rw [coeff_jacobiPoly_comp_one_sub_two_X]
  dsimp only [jacobiSumCoeff]
  rcases lt_trichotomy m (n + 1) with hlt | rfl | hgt
  · have hm1 : m ≤ n + 1 := hlt.le
    have hm0 : m ≤ n := Nat.lt_succ_iff.mp hlt
    simp only [hm1, hm0, ↓reduceIte]
    have hc1 : 2 * (k : ℝ) + ((n + 1 : ℕ) : ℝ) = ((2 * k + 1 + n : ℕ) : ℝ) := by
      push_cast
      ring
    have hc2 : ((n + 1 : ℕ) : ℝ) + 2 * (k : ℝ) + 0 + (m : ℝ) =
        ((2 * k + 1 + n + m : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hc1, hc2, Ring.choose_natCast, Ring.choose_natCast]
    set A := 2 * k + 1 + n
    rw [show 2 * k + 1 + (n + 1) = A + 1 by omega,
      show A + 1 + m = A + m + 1 by omega]
    have h1 := nat_choose_top_succ A (n + 1 - m) (by omega)
    rw [show A + 1 - (n + 1 - m) = 2 * k + 1 + m by omega] at h1
    have h2 := nat_choose_top_succ (A + m) m (by omega)
    rw [show A + m + 1 - m = A + 1 by omega] at h2
    have h3 := nat_choose_succ_mul A (n - m)
    rw [show n - m + 1 = n + 1 - m by omega,
      show A - (n - m) = 2 * k + 1 + m by omega] at h3
    have hprod12 :
        (((2 * k + 1 + m : ℕ) : ℝ)) *
          ((((A + 1).choose (n + 1 - m) : ℕ) : ℝ) * (((A + m + 1).choose m : ℕ) : ℝ)) =
        (((A + m + 1 : ℕ) : ℝ)) *
          (((A.choose (n + 1 - m) : ℕ) : ℝ) * (((A + m).choose m : ℕ) : ℝ)) := by
      have ha1 : (((A + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      apply mul_left_cancel₀ ha1
      calc
        (((A + 1 : ℕ) : ℝ)) *
            ((((2 * k + 1 + m : ℕ) : ℝ)) *
              ((((A + 1).choose (n + 1 - m) : ℕ) : ℝ) * (((A + m + 1).choose m : ℕ) : ℝ)))
            = ((((2 * k + 1 + m : ℕ) : ℝ)) * (((A + 1).choose (n + 1 - m) : ℕ) : ℝ)) *
                ((((A + 1 : ℕ) : ℝ)) * (((A + m + 1).choose m : ℕ) : ℝ)) := by ring
        _ = ((((A + 1 : ℕ) : ℝ)) * ((A.choose (n + 1 - m) : ℕ) : ℝ)) *
              ((((A + m + 1 : ℕ) : ℝ)) * (((A + m).choose m : ℕ) : ℝ)) := by rw [h1, h2]
        _ = _ := by ring
    have hden : 2 * (k : ℝ) + 1 + 2 * (m : ℝ) ≠ 0 := by positivity
    have hnum_cast : (2 * (k : ℝ) + 1 + (m : ℝ)) = (((2 * k + 1 + m : ℕ) : ℝ)) := by
      push_cast
      ring
    have hdiff_cast :
        (((A + m + 1 : ℕ) : ℝ)) - (((n + 1 - m : ℕ) : ℝ)) =
          2 * (k : ℝ) + 1 + 2 * (m : ℝ) := by
      rw [Nat.cast_sub hm1]
      dsimp only [A]
      push_cast
      ring
    have hcomb_diff :
        ((2 * (k : ℝ) + 1 + (m : ℝ)) / (2 * (k : ℝ) + 1 + 2 * (m : ℝ))) *
          ((((A + 1).choose (n + 1 - m) : ℕ) : ℝ) * (((A + m + 1).choose m : ℕ) : ℝ) -
            ((A.choose (n - m) : ℕ) : ℝ) * (((A + m).choose m : ℕ) : ℝ)) =
        ((A.choose (n + 1 - m) : ℕ) : ℝ) * (((A + m).choose m : ℕ) : ℝ) := by
      rw [hnum_cast, div_mul_eq_mul_div, div_eq_iff hden]
      linear_combination
        hprod12 + (((A + m).choose m : ℕ) : ℝ) * h3 +
          ((A.choose (n + 1 - m) : ℕ) : ℝ) * (((A + m).choose m : ℕ) : ℝ) * hdiff_cast
    linear_combination (-1 : ℝ) ^ m * hcomb_diff
  · have hnot : ¬ (n + 1 ≤ n) := by omega
    simp only [le_refl, hnot, ↓reduceIte, sub_zero, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one, Ring.choose_zero_right]
    set B := 2 * k + 2 * n + 2
    have hc_top : ((n + 1 : ℕ) : ℝ) + 2 * (k : ℝ) + 0 + ((n + 1 : ℕ) : ℝ) = (B : ℝ) := by
      dsimp only [B]
      push_cast
      ring
    rw [hc_top, Ring.choose_natCast,
      show 2 * k + 1 + (n + 1) + (n + 1) = B + 1 by omega]
    have htop := nat_choose_top_succ B (n + 1) (by omega)
    have hB_sub : B + 1 - (n + 1) = 2 * k + 1 + (n + 1) := by omega
    rw [hB_sub] at htop
    have hden : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnum_cast : 2 * (k : ℝ) + 1 + ((n + 1 : ℕ) : ℝ) =
        (((2 * k + 1 + (n + 1) : ℕ) : ℝ)) := by
      push_cast
      ring
    have hden_cast : 2 * (k : ℝ) + 1 + 2 * ((n + 1 : ℕ) : ℝ) = ((B + 1 : ℕ) : ℝ) := by
      dsimp only [B]
      push_cast
      ring
    rw [hnum_cast, hden_cast, mul_assoc, div_mul_eq_mul_div, htop, mul_div_cancel_left₀ _ hden]
  · have h1 : ¬ (m ≤ n + 1) := by omega
    have h2 : ¬ (m ≤ n) := by omega
    simp [h1, h2]

private lemma pochScale_gegenbauer_succ_eq_sum_jacobiPoly (k n : ℕ) :
    pochScalePoly k ((gegenbauerPoly ℝ ((k : ℝ) + 1) n).comp (1 - C 2 * X)) =
      ∑ j ∈ Finset.range (n + 1),
        (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).comp (1 - C 2 * X) := by
  ext m
  rw [pochScale_gegenbauer_succ_coeff, finsetSum_coeff]
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, jacobiPoly_zero, one_comp]
    dsimp only [jacobiSumCoeff]
    cases m with
    | zero =>
      change jacobiSumCoeff k 0 0 = (1 : ℝ[X]).coeff 0
      rw [AddMonoidAlgebra.coeff_one_zero]
      dsimp only [jacobiSumCoeff]
      simp only [le_refl, ↓reduceIte, pow_zero, Nat.cast_zero, add_zero, mul_zero,
        Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
      have hk_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      exact div_self hk_ne
    | succ m =>
      change 0 = (1 : ℝ[X]).coeff (m + 1)
      rw [coeff_one]
      simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← jacobiSumCoeff_diff]
    ring

/-- **Shifted monomial expansion of Jacobi partial sums:** for all `k n : ℕ`,
`∑ j ∈ Finset.range (n + 1), (jacobiPoly ℝ (2 * k) 0 j).comp (1 - C 2 * X)` equals the explicit
binomial polynomial in `X` with `m`-th coefficient
`(-1)^m * ((2k + 1 + m) / (2k + 1 + 2m)) * C(2k + 1 + n, n - m) * C(2k + 1 + n + m, m)`. -/
theorem sum_jacobiPoly_two_mul_zero_comp_one_sub_two_X (k n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).comp (1 - C 2 * X) =
      ∑ m ∈ Finset.range (n + 1),
        C ((-1 : ℝ) ^ m * ((2 * (k : ℝ) + 1 + (m : ℝ)) / (2 * (k : ℝ) + 1 + 2 * (m : ℝ))) *
          (((2 * k + 1 + n).choose (n - m) : ℕ) : ℝ) *
          (((2 * k + 1 + n + m).choose m : ℕ) : ℝ)) * X ^ m := by
  rw [← pochScale_gegenbauer_succ_eq_sum_jacobiPoly]
  ext m
  rw [pochScale_gegenbauer_succ_coeff, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  dsimp only [jacobiSumCoeff]
  split_ifs with hmn
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm
      simp [hjm.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hnot
  · symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : m ≠ j := by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    simp [hjm]

/-- **Askey-Gasper Jacobi sum positivity inequality (1976):** for every integer `k` with `1 ≤ k`,
every degree `n : ℕ`, and every `y ∈ Set.Icc (-1 : ℝ) 1`,
`0 ≤ ∑ j ∈ Finset.range (n + 1), (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval y`. -/
theorem sum_jacobiPoly_two_mul_zero_eval_nonneg {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ ∑ j ∈ Finset.range (n + 1), (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval y := by
  let x : ℝ := (1 - y) / 2
  have hx0 : 0 ≤ x := by
    dsimp only [x]
    linarith [hy.2]
  have hx1 : x ≤ 1 := by
    dsimp only [x]
    linarith [hy.1]
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have h12x : (1 - C (2 : ℝ) * X).eval x = y := by
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, x]
    ring
  have hlhs :
      (∑ j ∈ Finset.range (n + 1), (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval y) =
      (pochScalePoly k ((gegenbauerPoly ℝ ((k : ℝ) + 1) n).comp (1 - C 2 * X))).eval x := by
    rw [pochScale_gegenbauer_succ_eq_sum_jacobiPoly, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_comp, h12x]
  rw [hlhs, gegenbauerPoly_succ_eq_sum_half_shift hk n, sum_comp, pochScalePoly_sum,
    eval_finsetSum]
  refine Finset.sum_nonneg fun r hr ↦ ?_
  have hrle : 2 * r ≤ n := by
    have hr' : r ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    omega
  rw [mul_comp, C_comp, pochScalePoly_C_mul, pochScale_gegenbauer_half_eq_clausenSquare hk,
    eval_mul, eval_C, eval_mul, eval_C]
  have hc1 :
      0 ≤ ((ascPochhammer ℝ r).eval (1 / 2) / (r.factorial : ℝ)) *
        (((n - 2 * r : ℕ) : ℝ) + (k : ℝ) + 1 / 2) *
        (ascPochhammer ℝ (n - r)).eval ((k : ℝ) + 1) /
        (ascPochhammer ℝ (n - r + 1)).eval ((k : ℝ) + 1 / 2) := by
    have hp1 : 0 < (ascPochhammer ℝ r).eval (1 / 2) := ascPochhammer_pos_of_pos (by norm_num) r
    have hp2 : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr r.factorial_pos
    have hp3 : 0 < ((n - 2 * r : ℕ) : ℝ) + (k : ℝ) + 1 / 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (n - 2 * r), Nat.cast_nonneg (α := ℝ) k]
    have hp4 : 0 < (ascPochhammer ℝ (n - r)).eval ((k : ℝ) + 1) :=
      ascPochhammer_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (n - r)
    have hp5 : 0 < (ascPochhammer ℝ (n - r + 1)).eval ((k : ℝ) + 1 / 2) :=
      ascPochhammer_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (n - r + 1)
    positivity
  have hc2 : 0 ≤ (((n - 2 * r + 2 * k).choose (n - 2 * r) : ℕ) : ℝ) /
      (((k + (n - 2 * r) / 2).choose ((n - 2 * r) / 2) : ℕ) : ℝ) ^ 2 := by
    positivity
  exact mul_nonneg hc1 (mul_nonneg hc2 (clausenSquare_eval_nonneg k (n - 2 * r) hx))

end ClausenAndAskeyGasper

end Polynomial
