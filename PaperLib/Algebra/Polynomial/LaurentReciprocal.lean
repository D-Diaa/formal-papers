module

public import PaperLib.Algebra.Polynomial.SymmetricLaurent
public import PaperLib.RepresentationTheory.RepresentationRing.PreLambdaRing
public import Mathlib.Algebra.Field.Rat
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Algebra.Polynomial.Laurent.Injective
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# Reciprocal Laurent Polynomials, Chebyshev $q$-Polynomials, and Pre-$\lambda$-Ring Structure

This module develops the Conway-shifted reciprocal embedding
$\iota : R[X] \hookrightarrow R[T; T^{-1}]$ ($s \mapsto 2 - T - T^{-1}$), the integer
Chebyshev-type polynomials $q_n(s) \in \mathbb{Z}[X]$ with $\iota(s\, q_n(s)) = T^n + T^{-n} - 2$,
the exponent-dilation endomorphisms on $R[T; T^{-1}]$ and $R[X]$, the canonical pre-$\lambda$-ring
and Adams $\lambda$-ring structure on $\mathbb{Z}[T; T^{-1}]$, and the formal-power-series Betti
factor identity.

## Main declarations

* `Polynomial.chebyshevQPoly`, `Polynomial.chebyshevQPoly_def`, `Polynomial.chebyshevQPoly_zero`,
  `Polynomial.chebyshevQPoly_one`, `Polynomial.chebyshevQPoly_two`,
  `Polynomial.chebyshevQPoly_three`, `Polynomial.eval_zero_chebyshevQPoly`,
  `Polynomial.chebyshevQPoly_ne_zero`, `Polynomial.chebyshevQPoly_eq_sum`,
  `Polynomial.chebyshevQPoly_map_rat_eq_sum`: Chebyshev-type polynomials $q_n(s)$ and binomial
  sum expansions over $\mathbb{Z}[X]$ and $\mathbb{Q}[X]$.
* `LaurentPolynomial.conwayLiftHom`, `LaurentPolynomial.conwayLiftHom_injective`,
  `LaurentPolynomial.existsUnique_conwayLiftHom_eq_of_isSymmetric`,
  `LaurentPolynomial.conwayLiftHom_X_mul_chebyshevQPoly`, `LaurentPolynomial.conwayPullback`,
  `LaurentPolynomial.conwayLiftHom_conwayPullback`, `LaurentPolynomial.conwayPullback_add`,
  `LaurentPolynomial.conwayPullback_mul`, `LaurentPolynomial.eval_zero_conwayPullback`:
  injective Conway-shifted embedding and explicit additive retraction onto symmetric Laurent
  polynomials.
* `LaurentPolynomial.dilationHom`, `Polynomial.conwayDilationHom`,
  `Polynomial.conwayLiftHom_conwayDilationHom`: exponent-dilation endomorphisms $T^k \mapsto T^{nk}$
  and their descent $s \mapsto -s\, q_n(s)$.
* `LaurentPolynomial.monomialLambdaUnit`, `LaurentPolynomial.laurentLambdaUnit`,
  `LaurentPolynomial.instPreLambdaRingLaurentInt`, `LaurentPolynomial.signedLambdaSeries_T`,
  `LaurentPolynomial.signedLambdaUnits_eq_prod`, `LaurentPolynomial.signedLambdaUnits_neg_eq_prod`,
  `LaurentPolynomial.adamsOp_laurentInt_T`, `LaurentPolynomial.adamsOp_laurentInt_eq_dilationHom`,
  `LaurentPolynomial.instIsAdamsLambdaRingLaurentInt`: canonical Adams $\lambda$-ring structure on
  $\mathbb{Z}[T; T^{-1}]$.
* `LaurentPolynomial.oneSubXUnit`, `LaurentPolynomial.bettiFactorSeries`,
  `LaurentPolynomial.bettiFactorUnit`, `LaurentPolynomial.bettiNormFactorUnit`,
  `LaurentPolynomial.map_conwayLiftHom_bettiFactorSeries`,
  `LaurentPolynomial.map_conwayLiftHom_bettiFactorUnit_inv`,
  `LaurentPolynomial.signedLambdaUnits_neg_of_isSymmetric`: Betti factor identity and product
  formula for symmetric integer Laurent polynomials.
-/

@[expose] public section

open scoped Polynomial

/-! ### Chebyshev-type $q$-Polynomials -/

namespace Polynomial

/-- The integer Chebyshev-type polynomial $q_n(s) \in \mathbb{Z}[X]$ characterized by
$\iota(s\, q_n(s)) = T^n + T^{-n} - 2$ under $s \mapsto 2 - T - T^{-1}$, defined recursively by
$q_0 = 0$, $q_1 = -1$, and $q_{n + 2} = (2 - X)\, q_{n + 1} - q_n - 2$. -/
noncomputable def chebyshevQPoly : ℕ → ℤ[X]
  | 0 => 0
  | 1 => -1
  | n + 2 => (2 - X) * chebyshevQPoly (n + 1) - chebyshevQPoly n - 2

/-- Definitional recurrence equation for `Polynomial.chebyshevQPoly`. -/
theorem chebyshevQPoly_def (n : ℕ) :
    chebyshevQPoly (n + 2) = (2 - X) * chebyshevQPoly (n + 1) - chebyshevQPoly n - 2 := rfl

@[simp, grind =] theorem chebyshevQPoly_zero : chebyshevQPoly 0 = 0 := rfl

@[simp, grind =] theorem chebyshevQPoly_one : chebyshevQPoly 1 = -1 := rfl

/-- Explicit low-degree value $q_2(s) = s - 4$. -/
theorem chebyshevQPoly_two : chebyshevQPoly 2 = X - 4 := by
  rw [chebyshevQPoly_def, chebyshevQPoly_one, chebyshevQPoly_zero]; ring

/-- Explicit low-degree value $q_3(s) = -s^2 + 6 s - 9$. -/
theorem chebyshevQPoly_three : chebyshevQPoly 3 = -X ^ 2 + 6 * X - 9 := by
  rw [chebyshevQPoly_def, chebyshevQPoly_two, chebyshevQPoly_one]; ring

/-- Evaluating $q_n(s)$ at $s = 0$ gives $-n^2$. -/
@[simp, grind =]
theorem eval_zero_chebyshevQPoly (n : ℕ) : (chebyshevQPoly n).eval 0 = -(n : ℤ) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih => match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [chebyshevQPoly_def]
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat, sub_zero,
        ih (m + 1) (by omega), ih m (by omega)]
      push_cast; ring

/-- Every $q_n(s)$ with $n \ge 1$ is nonzero, since $q_n(0) = -n^2 \neq 0$. -/
theorem chebyshevQPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : chebyshevQPoly n ≠ 0 := by
  intro h; have hv := congrArg (fun p : ℤ[X] ↦ p.eval 0) h
  rw [eval_zero_chebyshevQPoly, eval_zero] at hv; nlinarith

private lemma choose_second_diff (m k : ℕ) :
    (m + 2).choose (k + 2) + m.choose (k + 2) = 2 * (m + 1).choose (k + 2) + m.choose k := by
  have h1 : (m + 2).choose (k + 2) = (m + 1).choose (k + 1) + (m + 1).choose (k + 2) :=
    Nat.choose_succ_succ (m + 1) (k + 1)
  have h2 : (m + 1).choose (k + 2) = m.choose (k + 1) + m.choose (k + 2) :=
    Nat.choose_succ_succ m (k + 1)
  have h3 : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) := Nat.choose_succ_succ m k
  omega

private def chebyshevQCoeff (n e : ℕ) : ℕ :=
  (n + e).choose (2 * e) + (n + e - 1).choose (2 * e)

private lemma chebyshevQCoeff_of_lt {n e : ℕ} (h : n < e) : chebyshevQCoeff n e = 0 := by
  simp [chebyshevQCoeff, Nat.choose_eq_zero_of_lt (by omega : n + e < 2 * e),
    Nat.choose_eq_zero_of_lt (by omega : n + e - 1 < 2 * e)]

private lemma chebyshevQCoeff_eq_ite {n e : ℕ} (he1 : 1 ≤ e) (hen : e ≤ n) :
    chebyshevQCoeff n e =
      (n + e).choose (n - e) + if e < n then (n + e - 1).choose (n - 1 - e) else 0 := by
  unfold chebyshevQCoeff
  rw [← Nat.choose_symm (by omega : 2 * e ≤ n + e), show n + e - 2 * e = n - e by omega]
  congr 1; split_ifs with hlt
  · rw [← Nat.choose_symm (by omega : 2 * e ≤ n + e - 1),
      show n + e - 1 - 2 * e = n - 1 - e by omega]
  · exact Nat.choose_eq_zero_of_lt (by omega : n + e - 1 < 2 * e)

private lemma chebyshevQCoeff_rec_one (n : ℕ) :
    chebyshevQCoeff (n + 2) 1 + chebyshevQCoeff n 1 = 2 * chebyshevQCoeff (n + 1) 1 + 2 := by
  have ha : (n + 3).choose 2 + (n + 1).choose 2 = 2 * (n + 2).choose 2 + 1 := by
    simpa [Nat.choose_zero_right] using choose_second_diff (n + 1) 0
  have hb : (n + 2).choose 2 + n.choose 2 = 2 * (n + 1).choose 2 + 1 := by
    simpa [Nat.choose_zero_right] using choose_second_diff n 0
  change ((n + 3).choose 2 + (n + 2).choose 2) + ((n + 1).choose 2 + n.choose 2) =
    2 * ((n + 2).choose 2 + (n + 1).choose 2) + 2
  omega

private lemma chebyshevQCoeff_rec_succ (n e : ℕ) (he : 2 ≤ e) :
    chebyshevQCoeff (n + 2) e + chebyshevQCoeff n e =
      2 * chebyshevQCoeff (n + 1) e + chebyshevQCoeff (n + 1) (e - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  have ha : (n + k + 4).choose (2 * k + 4) + (n + k + 2).choose (2 * k + 4) =
      2 * (n + k + 3).choose (2 * k + 4) + (n + k + 2).choose (2 * k + 2) :=
    choose_second_diff (n + k + 2) (2 * k + 2)
  have hb : (n + k + 3).choose (2 * k + 4) + (n + k + 1).choose (2 * k + 4) =
      2 * (n + k + 2).choose (2 * k + 4) + (n + k + 1).choose (2 * k + 2) :=
    choose_second_diff (n + k + 1) (2 * k + 2)
  dsimp only [chebyshevQCoeff]
  rw [show n + 2 + (k + 2) = n + k + 4 by omega, show n + k + 4 - 1 = n + k + 3 by omega,
    show n + (k + 2) = n + k + 2 by omega, show n + k + 2 - 1 = n + k + 1 by omega,
    show n + 1 + (k + 2) = n + k + 3 by omega, show n + k + 3 - 1 = n + k + 2 by omega,
    show k + 2 - 1 = k + 1 by omega, show n + 1 + (k + 1) = n + k + 2 by omega,
    show n + k + 2 - 1 = n + k + 1 by omega,
    show 2 * (k + 2) = 2 * k + 4 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
  omega

private noncomputable def chebyshevPSum (n : ℕ) : ℤ[X] :=
  ∑ e ∈ Finset.Icc 1 n, C (chebyshevQCoeff n e : ℤ) * (-X) ^ (e - 1)

private lemma chebyshevPSum_eq_of_le {n N : ℕ} (hN : n ≤ N) :
    chebyshevPSum n = ∑ e ∈ Finset.Icc 1 N, C (chebyshevQCoeff n e : ℤ) * (-X) ^ (e - 1) := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun e he hne ↦ ?_
  simp only [Finset.mem_Icc] at he hne; simp [chebyshevQCoeff_of_lt (by omega : n < e)]

private lemma chebyshevPSum_add_two (n : ℕ) :
    chebyshevPSum (n + 2) = (2 - X) * chebyshevPSum (n + 1) - chebyshevPSum n + 2 := by
  have hshift : (-X) * chebyshevPSum (n + 1) =
      ∑ e ∈ Finset.Icc 2 (n + 2), C (chebyshevQCoeff (n + 1) (e - 1) : ℤ) * (-X) ^ (e - 1) := by
    unfold chebyshevPSum; rw [Finset.mul_sum]
    refine Finset.sum_bij (fun e _ ↦ e + 1)
      (fun e he ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp he).1; omega,
        by have := (Finset.mem_Icc.mp he).2; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun e he ↦ ⟨e - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp he).1; omega,
        by have := (Finset.mem_Icc.mp he).2; omega⟩, by have := (Finset.mem_Icc.mp he).1; omega⟩)
      (fun e he ↦ by
        have := (Finset.mem_Icc.mp he).1
        rw [show e + 1 - 1 = e by omega, mul_left_comm, ← pow_succ', show e - 1 + 1 = e by omega])
  have hsplit : ∀ f : ℕ → ℤ[X],
      ∑ e ∈ Finset.Icc 1 (n + 2), f e = f 1 + ∑ e ∈ Finset.Icc 2 (n + 2), f e := fun f ↦ by
    rw [show Finset.Icc 1 (n + 2) = insert 1 (Finset.Icc 2 (n + 2)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  have h1eq : C (chebyshevQCoeff (n + 2) 1 : ℤ) * (-X) ^ (1 - 1) +
      C (chebyshevQCoeff n 1 : ℤ) * (-X) ^ (1 - 1) =
      2 * (C (chebyshevQCoeff (n + 1) 1 : ℤ) * (-X) ^ (1 - 1)) + 2 := by
    have hr : (chebyshevQCoeff (n + 2) 1 : ℤ) + (chebyshevQCoeff n 1 : ℤ) =
        2 * (chebyshevQCoeff (n + 1) 1 : ℤ) + 2 := by exact_mod_cast chebyshevQCoeff_rec_one n
    rw [Nat.sub_self, pow_zero, mul_one, mul_one, mul_one, ← map_add, hr, map_add, map_mul,
      map_ofNat]
  have hrest :
      (∑ e ∈ Finset.Icc 2 (n + 2), C (chebyshevQCoeff (n + 2) e : ℤ) * (-X) ^ (e - 1)) +
        (∑ e ∈ Finset.Icc 2 (n + 2), C (chebyshevQCoeff n e : ℤ) * (-X) ^ (e - 1)) =
      2 * (∑ e ∈ Finset.Icc 2 (n + 2), C (chebyshevQCoeff (n + 1) e : ℤ) * (-X) ^ (e - 1)) +
        (∑ e ∈ Finset.Icc 2 (n + 2),
          C (chebyshevQCoeff (n + 1) (e - 1) : ℤ) * (-X) ^ (e - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hr : (chebyshevQCoeff (n + 2) e : ℤ) + (chebyshevQCoeff n e : ℤ) =
        2 * (chebyshevQCoeff (n + 1) e : ℤ) + (chebyshevQCoeff (n + 1) (e - 1) : ℤ) := by
      exact_mod_cast chebyshevQCoeff_rec_succ n e (Finset.mem_Icc.mp he).1
    have hC : C (chebyshevQCoeff (n + 2) e : ℤ) + C (chebyshevQCoeff n e : ℤ) =
        2 * C (chebyshevQCoeff (n + 1) e : ℤ) + C (chebyshevQCoeff (n + 1) (e - 1) : ℤ) := by
      rw [← map_add, hr, map_add, map_mul, map_ofNat]
    linear_combination hC * (-X) ^ (e - 1)
  have hsum : chebyshevPSum (n + 2) + chebyshevPSum n =
      2 * chebyshevPSum (n + 1) + (-X) * chebyshevPSum (n + 1) + 2 := by
    rw [hshift, chebyshevPSum_eq_of_le (n := n) (N := n + 2) (by omega),
      chebyshevPSum_eq_of_le (n := n + 1) (N := n + 2) (by omega),
      show chebyshevPSum (n + 2) =
        ∑ e ∈ Finset.Icc 1 (n + 2), C (chebyshevQCoeff (n + 2) e : ℤ) * (-X) ^ (e - 1) from rfl,
      hsplit, hsplit, hsplit]
    linear_combination h1eq + hrest
  linear_combination hsum

/-- Compact binomial expansion of `chebyshevQPoly n` using `choose (2 * e)`. -/
theorem chebyshevQPoly_eq_sum_choose_two_mul (n : ℕ) :
    chebyshevQPoly n = -∑ e ∈ Finset.Icc 1 n,
      C (((n + e).choose (2 * e) + (n + e - 1).choose (2 * e) : ℕ) : ℤ) * (-X) ^ (e - 1) := by
  change chebyshevQPoly n = -chebyshevPSum n
  induction n using Nat.strong_induction_on with
  | _ n ih => match n with
    | 0 => simp [chebyshevPSum]
    | 1 => simp [chebyshevPSum, chebyshevQCoeff]
    | m + 2 =>
      rw [chebyshevQPoly_def, chebyshevPSum_add_two, ih (m + 1) (by omega), ih m (by omega)]; ring

/-- Explicit integer binomial expansion of `chebyshevQPoly n` in `ℤ[X]`. -/
theorem chebyshevQPoly_eq_sum (n : ℕ) :
    chebyshevQPoly n = -∑ e ∈ Finset.Icc 1 n, C (((n + e).choose (n - e) +
      if e < n then (n + e - 1).choose (n - 1 - e) else 0 : ℕ) : ℤ) * (-X) ^ (e - 1) := by
  rw [chebyshevQPoly_eq_sum_choose_two_mul]; congr 1
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hc := chebyshevQCoeff_eq_ite (Finset.mem_Icc.mp he).1 (Finset.mem_Icc.mp he).2
  unfold chebyshevQCoeff at hc; rw [hc]

private lemma nat_mul_chebyshevQCoeff_eq {n e : ℕ} (he1 : 1 ≤ e) (hen : e ≤ n) :
    (n + e) * ((n + e).choose (n - e) +
      if e < n then (n + e - 1).choose (n - 1 - e) else 0) =
      (n + e).choose (n - e) * (2 * n) := by
  split_ifs with hlt
  · have h := Nat.add_one_mul_choose_eq (n + e - 1) (n - 1 - e)
    rw [show n + e - 1 + 1 = n + e by omega, show n - 1 - e + 1 = n - e by omega] at h
    rw [mul_add, show (n + e) * (n + e - 1).choose (n - 1 - e) =
      (n + e).choose (n - e) * (n - e) by linarith]
    calc (n + e) * (n + e).choose (n - e) + (n + e).choose (n - e) * (n - e)
        = (n + e).choose (n - e) * (n + e + (n - e)) := by ring
      _ = (n + e).choose (n - e) * (2 * n) := by rw [show n + e + (n - e) = 2 * n by omega]
  · obtain rfl : e = n := by omega
    simp [two_mul]

/-- Explicit rational binomial expansion of `chebyshevQPoly n` in `ℚ[X]`:
$q_n(s) = -\sum_{e = 1}^n \binom{n + e}{n - e} \frac{2n}{n + e} (-s)^{e - 1}$. -/
theorem chebyshevQPoly_map_rat_eq_sum (n : ℕ) :
    (chebyshevQPoly n).map (Int.castRingHom ℚ) = -∑ e ∈ Finset.Icc 1 n,
      C (((n + e).choose (n - e) : ℚ) * (2 * (n : ℚ)) / (n + e : ℚ)) * (-X : ℚ[X]) ^ (e - 1) := by
  rw [chebyshevQPoly_eq_sum, Polynomial.map_neg, Polynomial.map_sum]; congr 1
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
  have hen : e ≤ n := (Finset.mem_Icc.mp he).2
  have hne : ((n + e : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n + e ≠ 0)
  have hmul : ((n + e : ℕ) : ℚ) * (((n + e).choose (n - e) +
      if e < n then (n + e - 1).choose (n - 1 - e) else 0 : ℕ) : ℚ) =
      ((n + e).choose (n - e) : ℚ) * (2 * (n : ℚ)) := by
    exact_mod_cast nat_mul_chebyshevQCoeff_eq he1 hen
  have hcoeff : (((n + e).choose (n - e) +
      if e < n then (n + e - 1).choose (n - 1 - e) else 0 : ℕ) : ℚ) =
      ((n + e).choose (n - e) : ℚ) * (2 * (n : ℚ)) / (n + e : ℚ) := by
    rw [show (n : ℚ) + (e : ℚ) = ((n + e : ℕ) : ℚ) by push_cast; rfl, eq_div_iff hne, mul_comm,
      hmul]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_neg,
    Polynomial.map_X, Int.coe_castRingHom, Int.cast_natCast, hcoeff]

end Polynomial

/-! ### Conway-Shifted Laurent Embedding and Pullback -/

namespace LaurentPolynomial

section ConwayLift

variable {R : Type*} [CommRing R]

variable (R) in
/-- The Conway-shifted polynomial embedding $\iota : R[X] \to R[T; T^{-1}]$ sending
$s \mapsto 2 - T - T^{-1}$. -/
noncomputable def conwayLiftHom : R[X] →+* R[T;T⁻¹] :=
  Polynomial.eval₂RingHom C (2 - T 1 - T (-1))

/-- Unapplied unfolding equation for `LaurentPolynomial.conwayLiftHom`. -/
theorem conwayLiftHom_def : conwayLiftHom R = Polynomial.eval₂RingHom C (2 - T 1 - T (-1)) := rfl

/-- Applied unfolding equation for `LaurentPolynomial.conwayLiftHom`. -/
theorem conwayLiftHom_apply (p : R[X]) :
    conwayLiftHom R p = Polynomial.eval₂ C (2 - T 1 - T (-1)) p := rfl

@[simp, grind =] theorem conwayLiftHom_C (r : R) : conwayLiftHom R (Polynomial.C r) = C r :=
  Polynomial.eval₂_C C (2 - T 1 - T (-1))

@[simp, grind =] theorem conwayLiftHom_X : conwayLiftHom R Polynomial.X = 2 - T 1 - T (-1) :=
  Polynomial.eval₂_X C (2 - T 1 - T (-1))

/-- Rewriting `conwayLiftHom R p` as evaluation at `T 1 + T (-1) - 2` composed with `X ↦ -X`. -/
theorem conwayLiftHom_eq_eval₂_comp_neg_X (p : R[X]) :
    conwayLiftHom R p = Polynomial.eval₂ C (T 1 + T (-1) - 2) (p.comp (-Polynomial.X)) := by
  have hhom : conwayLiftHom R = (Polynomial.eval₂RingHom C (T 1 + T (-1) - 2 : R[T;T⁻¹])).comp
      (Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)) := by
    refine Polynomial.ringHom_ext (fun r ↦ by simp) ?_
    simp only [RingHom.comp_apply, conwayLiftHom_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_neg]; ring
  exact RingHom.congr_fun hhom p

/-- Functoriality of `conwayLiftHom` under coefficient ring homomorphisms `f : R →+* S`. -/
theorem conwayLiftHom_map {S : Type*} [CommRing S] (f : R →+* S) (p : R[X]) :
    conwayLiftHom S (p.map f) = AddMonoidAlgebra.mapRingHom ℤ f (conwayLiftHom R p) := by
  have hhom : (conwayLiftHom S).comp (Polynomial.mapRingHom f) =
      (AddMonoidAlgebra.mapRingHom ℤ f).comp (conwayLiftHom R) := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, conwayLiftHom_C]
      rw [← single_eq_C r, AddMonoidAlgebra.mapRingHom_single, single_eq_C]
    · have hT : ∀ k : ℤ, AddMonoidAlgebra.mapRingHom ℤ f (T k : R[T;T⁻¹]) = T k := fun k ↦ by
        rw [T, AddMonoidAlgebra.mapRingHom_single, map_one, T]
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, conwayLiftHom_X,
        map_sub, map_ofNat, hT]
  exact RingHom.congr_fun hhom p

/-- Every polynomial in the image of `conwayLiftHom R` is a symmetric Laurent polynomial. -/
theorem isSymmetric_conwayLiftHom (p : R[X]) : (conwayLiftHom R p).IsSymmetric :=
  (isSymmetric_iff_exists_eval₂_sub_two _).mpr
    ⟨p.comp (-Polynomial.X), (conwayLiftHom_eq_eval₂_comp_neg_X p).symm⟩

@[simp, grind =] theorem evalOne_conwayLiftHom (p : R[X]) :
    (conwayLiftHom R p).evalOne = p.coeff 0 := by
  rw [conwayLiftHom_eq_eval₂_comp_neg_X, evalOne_eval₂_sub_two]
  simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]

/-- Evaluating `conwayLiftHom R p` at `T = 1` equals `p.eval 0`. -/
theorem evalOne_conwayLiftHom_eq_eval_zero (p : R[X]) : (conwayLiftHom R p).evalOne = p.eval 0 := by
  rw [evalOne_conwayLiftHom, Polynomial.coeff_zero_eq_eval_zero]

/-- `conwayLiftHom R : R[X] →+* R[T;T⁻¹]` is injective over any commutative ring `R`. -/
theorem conwayLiftHom_injective : Function.Injective (conwayLiftHom R) := by
  intro p q hpq
  have hx : (T 1 + C (1 : R) * T (-1) + C (-2 : R) : R[T;T⁻¹]) = T 1 + T (-1) - 2 := by
    simp only [map_one, one_mul, map_neg, map_ofNat, sub_eq_add_neg]
  have heq : Polynomial.eval₂ C (T 1 + C (1 : R) * T (-1) + C (-2 : R)) (p.comp (-Polynomial.X)) =
      Polynomial.eval₂ C (T 1 + C (1 : R) * T (-1) + C (-2 : R)) (q.comp (-Polynomial.X)) := by
    rw [hx, ← conwayLiftHom_eq_eval₂_comp_neg_X, ← conwayLiftHom_eq_eval₂_comp_neg_X, hpq]
  have hcomp := eval₂_C_T_add_C_mul_T_neg_add_C_injective (R := R) 1 (-2) heq
  have hp : (p.comp (-Polynomial.X)).comp (-Polynomial.X) = p := by rw [Polynomial.comp_assoc]; simp
  have hq : (q.comp (-Polynomial.X)).comp (-Polynomial.X) = q := by rw [Polynomial.comp_assoc]; simp
  rw [← hp, ← hq, hcomp]

/-- A Laurent polynomial `p : R[T;T⁻¹]` is symmetric iff it lies in the image of
`conwayLiftHom R`. -/
theorem isSymmetric_iff_exists_conwayLiftHom (p : R[T;T⁻¹]) :
    p.IsSymmetric ↔ ∃ q : R[X], conwayLiftHom R q = p := by
  rw [isSymmetric_iff_exists_eval₂_sub_two]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.comp (-Polynomial.X), by rw [conwayLiftHom_eq_eval₂_comp_neg_X, Polynomial.comp_assoc]
                                      simp⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q.comp (-Polynomial.X), (conwayLiftHom_eq_eval₂_comp_neg_X q).symm⟩

/-- Every symmetric Laurent polynomial `p : R[T;T⁻¹]` over a commutative ring `R` has a unique
preimage under `conwayLiftHom R`. -/
theorem existsUnique_conwayLiftHom_eq_of_isSymmetric {p : R[T;T⁻¹]} (hp : p.IsSymmetric) :
    ∃! q : R[X], conwayLiftHom R q = p := by
  obtain ⟨q, hq⟩ := (isSymmetric_iff_exists_conwayLiftHom p).mp hp
  exact ⟨q, hq, fun q' hq' ↦ conwayLiftHom_injective (hq'.trans hq.symm)⟩

/-- Key defining identity of `Polynomial.chebyshevQPoly`: in `ℤ[T;T⁻¹]`,
$\iota(X \cdot q_n(X)) = T^n + T^{-n} - 2$ for every $n \in \mathbb{N}$. -/
theorem conwayLiftHom_X_mul_chebyshevQPoly (n : ℕ) :
    conwayLiftHom ℤ (Polynomial.X * Polynomial.chebyshevQPoly n) =
      T (n : ℤ) + T (-(n : ℤ)) - 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih => match n with
    | 0 => simp [one_add_one_eq_two]
    | 1 => simp only [Polynomial.chebyshevQPoly_one, mul_neg, mul_one, map_neg, conwayLiftHom_X,
        Nat.cast_one]; ring
    | m + 2 =>
      have hrec : Polynomial.X * Polynomial.chebyshevQPoly (m + 2) =
          (2 - Polynomial.X) * (Polynomial.X * Polynomial.chebyshevQPoly (m + 1)) -
            (Polynomial.X * Polynomial.chebyshevQPoly m) - 2 * Polynomial.X := by
        rw [Polynomial.chebyshevQPoly_def]; ring
      rw [hrec]
      simp only [map_sub, map_mul, map_ofNat, conwayLiftHom_X,
        ih (m + 1) (by omega), ih m (by omega)]
      have hTmul : ∀ a b : ℤ, (T a : ℤ[T;T⁻¹]) * T b = T (a + b) := fun a b ↦ (T_add a b).symm
      have ha : (T 1 : ℤ[T;T⁻¹]) * T ((m + 1 : ℕ) : ℤ) = T ((m + 2 : ℕ) : ℤ) := by
        rw [hTmul]; congr 1; push_cast; omega
      have hb : (T 1 : ℤ[T;T⁻¹]) * T (-((m + 1 : ℕ) : ℤ)) = T (-(m : ℤ)) := by
        rw [hTmul]; congr 1; push_cast; omega
      have hc : (T (-1) : ℤ[T;T⁻¹]) * T ((m + 1 : ℕ) : ℤ) = T (m : ℤ) := by
        rw [hTmul]; congr 1; push_cast; omega
      have hd : (T (-1) : ℤ[T;T⁻¹]) * T (-((m + 1 : ℕ) : ℤ)) = T (-((m + 2 : ℕ) : ℤ)) := by
        rw [hTmul]; congr 1; push_cast; omega
      linear_combination ha + hb + hc + hd

/-- Base-changed identity $\iota_R(X \cdot q_n(X)) = T^n + T^{-n} - 2$ over any commutative ring
`R`. -/
theorem conwayLiftHom_X_mul_chebyshevQPoly_map (n : ℕ) :
    conwayLiftHom R (Polynomial.X * (Polynomial.chebyshevQPoly n).map (Int.castRingHom R)) =
      T (n : ℤ) + T (-(n : ℤ)) - 2 := by
  have hm : Polynomial.X * (Polynomial.chebyshevQPoly n).map (Int.castRingHom R) =
      (Polynomial.X * Polynomial.chebyshevQPoly n).map (Int.castRingHom R) := by simp
  rw [hm, conwayLiftHom_map, conwayLiftHom_X_mul_chebyshevQPoly]
  have hT : ∀ k : ℤ, AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R) (T k : ℤ[T;T⁻¹]) = T k :=
    fun k ↦ by rw [T, AddMonoidAlgebra.mapRingHom_single, map_one, T]
  simp only [map_sub, map_add, map_ofNat, hT]

private lemma toLaurent_trunc_eq_sum (p : R[T;T⁻¹]) :
    (trunc p).toLaurent = ∑ n ∈ (trunc p).support, C (p.coeff (n : ℤ)) * T (n : ℤ) := by
  conv_lhs => rw [Polynomial.as_sum_support (trunc p)]
  simp [map_sum, Polynomial.toLaurent_C_mul_T, coeff_trunc]

private lemma invert_toLaurent_trunc_eq_sum (p : R[T;T⁻¹]) :
    invert (trunc p).toLaurent = ∑ n ∈ (trunc p).support, C (p.coeff (n : ℤ)) * T (-(n : ℤ)) := by
  rw [toLaurent_trunc_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_mul, invert_T]

/-- Explicit retraction `conwayPullback : R[T;T⁻¹] → R[X]` of `conwayLiftHom R`, defined without
choice from the nonnegative truncation `trunc p` via `Polynomial.chebyshevQPoly`. -/
noncomputable def conwayPullback (p : R[T;T⁻¹]) : R[X] :=
  (trunc p).sum fun n r ↦
    if n = 0 then Polynomial.C r
    else Polynomial.C r * (2 + Polynomial.X * (Polynomial.chebyshevQPoly n).map (Int.castRingHom R))

/-- Unfolding equation for `LaurentPolynomial.conwayPullback`. -/
theorem conwayPullback_def (p : R[T;T⁻¹]) :
    conwayPullback p = (trunc p).sum fun n r ↦
      if n = 0 then Polynomial.C r
      else Polynomial.C r *
        (2 + Polynomial.X * (Polynomial.chebyshevQPoly n).map (Int.castRingHom R)) := rfl

/-- Applying `conwayLiftHom R` to `conwayPullback p` yields the symmetrization of `trunc p`. -/
theorem conwayLiftHom_conwayPullback_eq_symm (p : R[T;T⁻¹]) :
    conwayLiftHom R (conwayPullback p) =
      (trunc p).toLaurent + invert (trunc p).toLaurent - C (p.coeff 0) := by
  rw [conwayPullback_def, Polynomial.sum_def, map_sum]
  have h0 : C (p.coeff 0) =
      ∑ n ∈ (trunc p).support, if n = 0 then C (p.coeff (n : ℤ)) else 0 := by
    by_cases hmem : (0 : ℕ) ∈ (trunc p).support
    · rw [Finset.sum_ite_eq' _ (0 : ℕ), ite_eq_left hmem, Nat.cast_zero]
    · have hz : p.coeff 0 = 0 := by
        have := Polynomial.notMem_support_iff.mp hmem; rwa [coeff_trunc, Nat.cast_zero] at this
      rw [Finset.sum_ite_eq' _ (0 : ℕ), ite_eq_right hmem, hz, map_zero]
  rw [invert_toLaurent_trunc_eq_sum, toLaurent_trunc_eq_sum, h0,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_trunc]
  split_ifs with hn
  · subst hn; simp
  · rw [map_mul, conwayLiftHom_C, map_add, map_ofNat, conwayLiftHom_X_mul_chebyshevQPoly_map]; ring

/-- On every symmetric Laurent polynomial `p : R[T;T⁻¹]`, `conwayLiftHom R (conwayPullback p) = p`.
-/
theorem conwayLiftHom_conwayPullback {p : R[T;T⁻¹]} (hp : p.IsSymmetric) :
    conwayLiftHom R (conwayPullback p) = p := by
  rw [conwayLiftHom_conwayPullback_eq_symm]
  simpa only [hp.invert_eq] using toLaurent_trunc_add_invert p

@[simp, grind =] theorem conwayPullback_conwayLiftHom (q : R[X]) :
    conwayPullback (conwayLiftHom R q) = q :=
  conwayLiftHom_injective (conwayLiftHom_conwayPullback (isSymmetric_conwayLiftHom q))

@[simp, grind =] theorem conwayPullback_zero : conwayPullback (0 : R[T;T⁻¹]) = 0 := by
  simpa using conwayPullback_conwayLiftHom (0 : R[X])

@[simp, grind =] theorem conwayPullback_one : conwayPullback (1 : R[T;T⁻¹]) = 1 := by
  simpa using conwayPullback_conwayLiftHom (1 : R[X])

@[simp, grind =] theorem conwayPullback_C (r : R) :
    conwayPullback (C r : R[T;T⁻¹]) = Polynomial.C r := by
  simpa using conwayPullback_conwayLiftHom (Polynomial.C r)

@[simp, grind =] theorem conwayPullback_add (p q : R[T;T⁻¹]) :
    conwayPullback (p + q) = conwayPullback p + conwayPullback q := by
  rw [conwayPullback_def, conwayPullback_def, conwayPullback_def, map_add]
  exact Polynomial.sum_add_index _ _ _ (fun _ ↦ by split_ifs <;> simp)
    (fun _ _ _ ↦ by split_ifs <;> simp [add_mul])

@[simp, grind =] theorem conwayPullback_neg (p : R[T;T⁻¹]) :
    conwayPullback (-p) = -conwayPullback p :=
  eq_neg_of_add_eq_zero_left (by rw [← conwayPullback_add, neg_add_cancel, conwayPullback_zero])

@[simp, grind =] theorem conwayPullback_sub (p q : R[T;T⁻¹]) :
    conwayPullback (p - q) = conwayPullback p - conwayPullback q := by
  rw [sub_eq_add_neg, conwayPullback_add, conwayPullback_neg, sub_eq_add_neg]

/-- On symmetric Laurent polynomials, `conwayPullback` preserves multiplication. -/
theorem conwayPullback_mul {p q : R[T;T⁻¹]} (hp : p.IsSymmetric) (hq : q.IsSymmetric) :
    conwayPullback (p * q) = conwayPullback p * conwayPullback q :=
  conwayLiftHom_injective (R := R) <| by
    rw [conwayLiftHom_conwayPullback (hp.mul hq), map_mul,
      conwayLiftHom_conwayPullback hp, conwayLiftHom_conwayPullback hq]

/-- Evaluating `conwayPullback p` at `0` recovers `p.evalOne` for every symmetric `p : R[T;T⁻¹]`. -/
theorem eval_zero_conwayPullback {p : R[T;T⁻¹]} (hp : p.IsSymmetric) :
    (conwayPullback p).eval 0 = p.evalOne := by
  rw [← evalOne_conwayLiftHom_eq_eval_zero, conwayLiftHom_conwayPullback hp]

/-- Pullback of the palindromic binomial $T^n + T^{-n}$ is $2 + X\, q_n(X)$. -/
theorem conwayPullback_T_add_T_neg (n : ℕ) :
    conwayPullback (T (n : ℤ) + T (-(n : ℤ)) : R[T;T⁻¹]) =
      2 + Polynomial.X * (Polynomial.chebyshevQPoly n).map (Int.castRingHom R) :=
  conwayLiftHom_injective (R := R) <| by
    rw [conwayLiftHom_conwayPullback (isSymmetric_T_add_T_neg (n : ℤ)), map_add, map_ofNat,
      conwayLiftHom_X_mul_chebyshevQPoly_map]; ring

end ConwayLift

/-! ### Exponent-Dilation Endomorphisms -/

section DilationSemiring

variable {R : Type*} [Semiring R]

/-- The exponent-dilation ring endomorphism $R[T; T^{-1}] \to+* R[T; T^{-1}]$ sending
$T^k \mapsto T^{nk}$ and fixing constants. -/
noncomputable def dilationHom (n : ℕ) : R[T;T⁻¹] →+* R[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.mulLeft (n : ℤ))

/-- Unapplied unfolding equation for `LaurentPolynomial.dilationHom`. -/
theorem dilationHom_def (n : ℕ) :
    (dilationHom n : R[T;T⁻¹] →+* R[T;T⁻¹]) =
      AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.mulLeft (n : ℤ)) := rfl

@[simp, grind =] theorem dilationHom_C (n : ℕ) (r : R) : dilationHom n (C r : R[T;T⁻¹]) = C r := by
  rw [dilationHom_def, ← single_eq_C, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, map_zero]

@[simp, grind =] theorem dilationHom_T (n : ℕ) (k : ℤ) :
    dilationHom n (T k : R[T;T⁻¹]) = T ((n : ℤ) * k) := by
  rw [dilationHom_def, T, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single]; rfl

@[simp, grind =] theorem dilationHom_one (p : R[T;T⁻¹]) : dilationHom 1 p = p := by
  induction p using LaurentPolynomial.induction_on' with
  | add _ _ hp hq => simp [map_add, hp, hq]
  | C_mul_T _ _ => simp [map_mul]

/-- Composition of `dilationHom m` and `dilationHom n` is `dilationHom (m * n)`. -/
theorem dilationHom_comp (m n : ℕ) :
    (dilationHom (R := R) m).comp (dilationHom n) = dilationHom (m * n) := by
  refine RingHom.ext fun p ↦ ?_
  induction p using LaurentPolynomial.induction_on' with
  | add _ _ hp hq => simp [map_add, hp, hq]
  | C_mul_T _ _ =>
    simp only [RingHom.comp_apply, map_mul, dilationHom_C, dilationHom_T, Nat.cast_mul, mul_assoc]

@[simp, grind =] theorem dilationHom_dilationHom (m n : ℕ) (p : R[T;T⁻¹]) :
    dilationHom m (dilationHom n p) = dilationHom (m * n) p :=
  RingHom.congr_fun (dilationHom_comp m n) p

end DilationSemiring

section DilationCommSemiring

variable {R : Type*} [CommSemiring R]

@[simp, grind =] theorem dilationHom_zero (p : R[T;T⁻¹]) : dilationHom 0 p = C p.evalOne := by
  induction p using LaurentPolynomial.induction_on' with
  | add _ _ hp hq => simp [map_add, hp, hq]
  | C_mul_T _ _ => simp [map_mul]

/-- `dilationHom n` commutes with `invert`. -/
theorem dilationHom_invert (n : ℕ) (p : R[T;T⁻¹]) :
    invert (dilationHom n p) = dilationHom n (invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add _ _ hp hq => simp [map_add, hp, hq]
  | C_mul_T _ _ => simp [map_mul, invert_T]

/-- `dilationHom n` preserves symmetry of Laurent polynomials. -/
theorem IsSymmetric.dilationHom (n : ℕ) {p : R[T;T⁻¹]} (hp : p.IsSymmetric) :
    (dilationHom n p).IsSymmetric := by rw [isSymmetric_iff, dilationHom_invert, hp.invert_eq]

@[simp, grind =] theorem evalOne_dilationHom (n : ℕ) (p : R[T;T⁻¹]) :
    (dilationHom n p).evalOne = p.evalOne := by
  induction p using LaurentPolynomial.induction_on' with
  | add _ _ hp hq => simp [map_add, hp, hq]
  | C_mul_T _ _ => simp [map_mul]

end DilationCommSemiring

end LaurentPolynomial

namespace Polynomial

section ConwayDilation

variable (R : Type*) [CommRing R]

/-- The Conway-variable dilation endomorphism $[n]_s^* : R[X] \to+* R[X]$ sending
$s \mapsto -s\, q_n(s)$, compatible with `LaurentPolynomial.dilationHom n` under
`LaurentPolynomial.conwayLiftHom R`. -/
noncomputable def conwayDilationHom (n : ℕ) : R[X] →+* R[X] :=
  Polynomial.eval₂RingHom Polynomial.C
    (-Polynomial.X * (chebyshevQPoly n).map (Int.castRingHom R))

/-- Unapplied unfolding equation for `Polynomial.conwayDilationHom`. -/
theorem conwayDilationHom_def (n : ℕ) :
    conwayDilationHom R n = Polynomial.eval₂RingHom Polynomial.C
      (-Polynomial.X * (chebyshevQPoly n).map (Int.castRingHom R)) := rfl

@[simp, grind =] theorem conwayDilationHom_C (n : ℕ) (r : R) :
    conwayDilationHom R n (C r) = C r := Polynomial.eval₂_C Polynomial.C _

@[simp, grind =] theorem conwayDilationHom_X (n : ℕ) :
    conwayDilationHom R n X = -X * (chebyshevQPoly n).map (Int.castRingHom R) :=
  Polynomial.eval₂_X Polynomial.C _

/-- Compatibility of `conwayDilationHom R n` with `LaurentPolynomial.dilationHom n` under
`LaurentPolynomial.conwayLiftHom R`. -/
theorem conwayLiftHom_conwayDilationHom (n : ℕ) (p : R[X]) :
    LaurentPolynomial.conwayLiftHom R (conwayDilationHom R n p) =
      LaurentPolynomial.dilationHom n (LaurentPolynomial.conwayLiftHom R p) := by
  have hhom : (LaurentPolynomial.conwayLiftHom R).comp (conwayDilationHom R n) =
      (LaurentPolynomial.dilationHom n).comp (LaurentPolynomial.conwayLiftHom R) := by
    refine Polynomial.ringHom_ext (fun r ↦ by simp) ?_
    simp only [RingHom.comp_apply, conwayDilationHom_X, neg_mul, map_neg,
      LaurentPolynomial.conwayLiftHom_X_mul_chebyshevQPoly_map, LaurentPolynomial.conwayLiftHom_X,
      map_sub, map_ofNat, LaurentPolynomial.dilationHom_T, mul_one, mul_neg]; ring
  exact RingHom.congr_fun hhom p

@[simp, grind =] theorem conwayDilationHom_one (p : R[X]) : conwayDilationHom R 1 p = p :=
  LaurentPolynomial.conwayLiftHom_injective (R := R) <| by
    rw [conwayLiftHom_conwayDilationHom, LaurentPolynomial.dilationHom_one]

@[simp, grind =] theorem conwayDilationHom_zero (p : R[X]) :
    conwayDilationHom R 0 p = C (p.eval 0) :=
  LaurentPolynomial.conwayLiftHom_injective (R := R) <| by
    rw [conwayLiftHom_conwayDilationHom, LaurentPolynomial.dilationHom_zero,
      LaurentPolynomial.evalOne_conwayLiftHom_eq_eval_zero, LaurentPolynomial.conwayLiftHom_C]

/-- Composition of `conwayDilationHom R m` and `conwayDilationHom R n` is
`conwayDilationHom R (m * n)`. -/
theorem conwayDilationHom_comp (m n : ℕ) :
    (conwayDilationHom R m).comp (conwayDilationHom R n) = conwayDilationHom R (m * n) := by
  refine RingHom.ext fun p ↦ LaurentPolynomial.conwayLiftHom_injective (R := R) ?_
  simp [conwayLiftHom_conwayDilationHom]

@[simp, grind =] theorem conwayDilationHom_conwayDilationHom (m n : ℕ) (p : R[X]) :
    conwayDilationHom R m (conwayDilationHom R n p) = conwayDilationHom R (m * n) p :=
  RingHom.congr_fun (conwayDilationHom_comp R m n) p

@[simp, grind =] theorem eval_zero_conwayDilationHom (n : ℕ) (p : R[X]) :
    (conwayDilationHom R n p).eval 0 = p.eval 0 := by
  rw [← LaurentPolynomial.evalOne_conwayLiftHom_eq_eval_zero, conwayLiftHom_conwayDilationHom,
    LaurentPolynomial.evalOne_dilationHom, LaurentPolynomial.evalOne_conwayLiftHom_eq_eval_zero]

end ConwayDilation

end Polynomial

/-! ### Canonical Pre-$\lambda$-Ring and Adams $\lambda$-Ring on $\mathbb{Z}[T; T^{-1}]$ -/

namespace LaurentPolynomial

/-- The elementary linear unit $1 + T^k t \in \mathbb{Z}[T; T^{-1}][[t]]^\times$. -/
noncomputable def monomialLambdaUnit (k : ℤ) : (PowerSeries ℤ[T;T⁻¹])ˣ where
  val := 1 + PowerSeries.C (T k) * PowerSeries.X
  inv := PowerSeries.invOfUnit (1 + PowerSeries.C (T k) * PowerSeries.X) 1
  val_inv := PowerSeries.mul_invOfUnit _ 1 (by simp)
  inv_val := PowerSeries.invOfUnit_mul _ 1 (by simp)

@[simp, grind =] theorem val_monomialLambdaUnit (k : ℤ) :
    (monomialLambdaUnit k : PowerSeries ℤ[T;T⁻¹]) = 1 + PowerSeries.C (T k) * PowerSeries.X := rfl

/-- The multiplicative exponential $\lambda$-unit
$\prod_{k \in \mathrm{supp}(p)} (1 + T^k t)^{p_k} \in \mathbb{Z}[T; T^{-1}][[t]]^\times$. -/
noncomputable def laurentLambdaUnit (p : ℤ[T;T⁻¹]) : (PowerSeries ℤ[T;T⁻¹])ˣ :=
  p.coeff.prod fun k a ↦ monomialLambdaUnit k ^ a

/-- Unfolding equation for `LaurentPolynomial.laurentLambdaUnit`. -/
theorem laurentLambdaUnit_def (p : ℤ[T;T⁻¹]) :
    laurentLambdaUnit p = p.coeff.prod fun k a ↦ monomialLambdaUnit k ^ a := rfl

@[simp, grind =] theorem laurentLambdaUnit_zero : laurentLambdaUnit (0 : ℤ[T;T⁻¹]) = 1 := by
  rw [laurentLambdaUnit_def, AddMonoidAlgebra.coeff_zero, Finsupp.prod_zero_index]

@[simp, grind =] theorem laurentLambdaUnit_add (p q : ℤ[T;T⁻¹]) :
    laurentLambdaUnit (p + q) = laurentLambdaUnit p * laurentLambdaUnit q := by
  rw [laurentLambdaUnit_def, laurentLambdaUnit_def, laurentLambdaUnit_def,
    AddMonoidAlgebra.coeff_add]
  exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)

@[simp, grind =] theorem laurentLambdaUnit_T (k : ℤ) :
    laurentLambdaUnit (T k) = monomialLambdaUnit k := by
  rw [laurentLambdaUnit_def]; exact (Finsupp.prod_single_index (zpow_zero _)).trans (zpow_one _)

@[grind =] theorem laurentLambdaUnit_C_mul_T (a : ℤ) (k : ℤ) :
    laurentLambdaUnit (C a * T k) = monomialLambdaUnit k ^ a := by
  rw [laurentLambdaUnit_def, ← single_eq_C_mul_T]; exact Finsupp.prod_single_index (zpow_zero _)

private lemma constantCoeff_unit_zpow_eq_one {R : Type*} [CommRing R] (u : (PowerSeries R)ˣ)
    (hu : PowerSeries.constantCoeff (u : PowerSeries R) = 1) (a : ℤ) :
    PowerSeries.constantCoeff (((u ^ a : (PowerSeries R)ˣ) : PowerSeries R)) = 1 := by
  let φ : (PowerSeries R)ˣ →* Rˣ := Units.map (PowerSeries.constantCoeff (R := R)).toMonoidHom
  have h1 : φ u = 1 := Units.ext hu
  exact congrArg Units.val (by rw [map_zpow, h1, one_zpow] : φ (u ^ a) = 1)

private lemma constantCoeff_laurentLambdaUnit (p : ℤ[T;T⁻¹]) :
    PowerSeries.constantCoeff (laurentLambdaUnit p : PowerSeries ℤ[T;T⁻¹]) = 1 := by
  let φ : (PowerSeries ℤ[T;T⁻¹])ˣ →* (ℤ[T;T⁻¹])ˣ :=
    Units.map (PowerSeries.constantCoeff (R := ℤ[T;T⁻¹])).toMonoidHom
  have h : φ (laurentLambdaUnit p) = 1 := by
    rw [laurentLambdaUnit_def, Finsupp.prod, map_prod]
    exact Finset.prod_eq_one fun k _ ↦
      Units.ext (constantCoeff_unit_zpow_eq_one (monomialLambdaUnit k) (by simp) _)
  exact congrArg Units.val h

private lemma coeff_one_mul_of_constantCoeff_eq_one {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.coeff 1 (f * g) = PowerSeries.coeff 1 f + PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g) 1,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, hf, hg, add_comm]

private lemma coeff_one_unit_zpow {R : Type*} [CommRing R] (u : (PowerSeries R)ˣ)
    (hu : PowerSeries.constantCoeff (u : PowerSeries R) = 1) (a : ℤ) :
    PowerSeries.coeff 1 (((u ^ a : (PowerSeries R)ˣ) : PowerSeries R)) =
      a • PowerSeries.coeff 1 (u : PowerSeries R) := by
  let φ : (PowerSeries R)ˣ →* Rˣ := Units.map (PowerSeries.constantCoeff (R := R)).toMonoidHom
  let ψ : φ.ker →* Multiplicative R :=
    { toFun := fun v ↦ Multiplicative.ofAdd (PowerSeries.coeff 1 (v.1 : PowerSeries R))
      map_one' := by
        change Multiplicative.ofAdd (PowerSeries.coeff 1 (1 : PowerSeries R)) = 1
        rw [PowerSeries.coeff_one, ite_eq_right (by omega)]; rfl
      map_mul' := fun v w ↦ by
        change Multiplicative.ofAdd
            (PowerSeries.coeff 1 ((v.1 : PowerSeries R) * (w.1 : PowerSeries R))) =
          Multiplicative.ofAdd (PowerSeries.coeff 1 (v.1 : PowerSeries R)) *
            Multiplicative.ofAdd (PowerSeries.coeff 1 (w.1 : PowerSeries R))
        rw [coeff_one_mul_of_constantCoeff_eq_one (congrArg Units.val v.2) (congrArg Units.val w.2)]
        rfl }
  exact congrArg Multiplicative.toAdd (ψ.map_zpow ⟨u, Units.ext hu⟩ a)

/-- Degree-one coefficient of `laurentLambdaUnit p` recovers `p`. -/
theorem coeff_one_laurentLambdaUnit (p : ℤ[T;T⁻¹]) :
    PowerSeries.coeff 1 (laurentLambdaUnit p : PowerSeries ℤ[T;T⁻¹]) = p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [laurentLambdaUnit_add, Units.val_mul,
      coeff_one_mul_of_constantCoeff_eq_one
        (constantCoeff_laurentLambdaUnit p) (constantCoeff_laurentLambdaUnit q), hp, hq]
  | C_mul_T k a =>
    rw [laurentLambdaUnit_C_mul_T, coeff_one_unit_zpow (monomialLambdaUnit k) (by simp)]
    have h1 : PowerSeries.coeff 1 (monomialLambdaUnit k : PowerSeries ℤ[T;T⁻¹]) = T k := by
      rw [val_monomialLambdaUnit, map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
        mul_comm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C]
    rw [h1, smul_eq_C_mul]

/-- Canonical pre-$\lambda$-ring structure on $\mathbb{Z}[T; T^{-1}]$ with
$\lambda_t(\sum a_k T^k) = \prod (1 + T^k t)^{a_k}$. -/
noncomputable instance instPreLambdaRingLaurentInt : PreLambdaRing ℤ[T;T⁻¹] where
  lambda n p := PowerSeries.coeff n (laurentLambdaUnit p : PowerSeries ℤ[T;T⁻¹])
  lambda_zero p := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_laurentLambdaUnit]
  lambda_one p := coeff_one_laurentLambdaUnit p
  lambda_add n p q := by rw [laurentLambdaUnit_add, Units.val_mul, PowerSeries.coeff_mul]

@[simp, grind =] theorem lambdaSeries_eq_laurentLambdaUnit (p : ℤ[T;T⁻¹]) :
    PreLambdaRing.lambdaSeries p = (laurentLambdaUnit p : PowerSeries ℤ[T;T⁻¹]) := by
  ext n; rw [PreLambdaRing.coeff_lambdaSeries]; rfl

@[grind =] theorem lambdaSeries_T (k : ℤ) :
    PreLambdaRing.lambdaSeries (T k : ℤ[T;T⁻¹]) = 1 + PowerSeries.C (T k) * PowerSeries.X := by
  rw [lambdaSeries_eq_laurentLambdaUnit, laurentLambdaUnit_T, val_monomialLambdaUnit]

@[simp, grind =] theorem lambda_T_of_two_le {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    PreLambdaRing.lambda n (T k : ℤ[T;T⁻¹]) = 0 := by
  rw [← PreLambdaRing.coeff_lambdaSeries, lambdaSeries_T, map_add, PowerSeries.coeff_one,
    ite_eq_right (by omega), zero_add]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mul_comm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, ite_eq_right (by omega)]

/-- Signed $\lambda$-series on a basis monomial $T^k$: $\tilde{\lambda}_t(T^k) = 1 - T^k t$. -/
@[simp, grind =]
theorem signedLambdaSeries_T (k : ℤ) :
    PreLambdaRing.signedLambdaSeries (T k : ℤ[T;T⁻¹]) =
      1 - PowerSeries.C (T k) * PowerSeries.X := by
  ext n; rw [PreLambdaRing.coeff_signedLambdaSeries]
  match n with
  | 0 => simp
  | 1 =>
    rw [pow_one, PreLambdaRing.lambda_one, map_sub, PowerSeries.coeff_one,
      ite_eq_right (by omega), zero_sub, mul_comm (PowerSeries.C (T k)),
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C, neg_one_mul]
  | m + 2 =>
    rw [lambda_T_of_two_le (by omega), mul_zero, map_sub, PowerSeries.coeff_one,
      ite_eq_right (by omega), zero_sub, mul_comm (PowerSeries.C (T k)),
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, ite_eq_right (by omega), neg_zero]

private lemma signedLambdaUnits_C_mul_T (a : ℤ) (k : ℤ) :
    PreLambdaRing.signedLambdaUnits (C a * T k : ℤ[T;T⁻¹]) =
      PreLambdaRing.signedLambdaUnits (T k : ℤ[T;T⁻¹]) ^ a := by
  rw [← smul_eq_C_mul]
  let f : ℤ[T;T⁻¹] →+ Additive (PowerSeries ℤ[T;T⁻¹])ˣ :=
    { toFun := fun p ↦ Additive.ofMul (PreLambdaRing.signedLambdaUnits p)
      map_zero' := by simp [← ofMul_one]
      map_add' := fun p q ↦ by simp [← ofMul_mul] }
  exact congrArg Additive.toMul (map_zsmul f a (T k))

/-- Product formula for the signed $\lambda$-unit in $\mathbb{Z}[T; T^{-1}][[t]]^\times$:
$\tilde{\lambda}_t(\sum a_k T^k) = \prod_k (1 - T^k t)^{a_k}$. -/
theorem signedLambdaUnits_eq_prod (p : ℤ[T;T⁻¹]) :
    PreLambdaRing.signedLambdaUnits p =
      p.coeff.prod fun k a ↦ PreLambdaRing.signedLambdaUnits (T k : ℤ[T;T⁻¹]) ^ a := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [PreLambdaRing.signedLambdaUnits_add, hp, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)]
  | C_mul_T k a =>
    rw [signedLambdaUnits_C_mul_T, ← single_eq_C_mul_T]
    have hc : (AddMonoidAlgebra.single k a : ℤ[T;T⁻¹]).coeff = Finsupp.single k a := rfl
    rw [hc, Finsupp.prod_single_index (zpow_zero _)]

/-- Product formula for the symmetric-power series $S_t(p) = \tilde{\lambda}_t(-p)$ in
$\mathbb{Z}[T; T^{-1}][[t]]^\times$: $S_t(\sum a_k T^k) = \prod_k (1 - T^k t)^{-a_k}$. -/
theorem signedLambdaUnits_neg_eq_prod (p : ℤ[T;T⁻¹]) :
    PreLambdaRing.signedLambdaUnits (-p) =
      p.coeff.prod fun k a ↦ PreLambdaRing.signedLambdaUnits (T k : ℤ[T;T⁻¹]) ^ (-a) := by
  rw [PreLambdaRing.signedLambdaUnits_neg, signedLambdaUnits_eq_prod, Finsupp.prod,
    Finsupp.prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [← zpow_neg]

@[simp, grind =] theorem adamsOp_laurentInt_T {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    PreLambdaRing.adamsOp n (T k : ℤ[T;T⁻¹]) = T ((n : ℤ) * k) := by
  rw [PreLambdaRing.adamsOp_eq_pow_of_lambda_eq_zero (fun m hm ↦ lambda_T_of_two_le hm k) hn, T_pow]

/-- On $\mathbb{Z}[T; T^{-1}]$, every positive-index Adams operation coincides with exponent
dilation: $\psi^n(p) = \mathrm{dilationHom}\ n\ p$ for all $n \ge 1$. -/
theorem adamsOp_laurentInt_eq_dilationHom {n : ℕ} (hn : 1 ≤ n) (p : ℤ[T;T⁻¹]) :
    PreLambdaRing.adamsOp n p = dilationHom n p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [PreLambdaRing.adamsOp_add, map_add, hp, hq]
  | C_mul_T k a =>
    rw [← smul_eq_C_mul, ← PreLambdaRing.adamsAddHom_apply, map_zsmul,
      PreLambdaRing.adamsAddHom_apply, adamsOp_laurentInt_T hn k, map_zsmul, dilationHom_T]

/-- $\mathbb{Z}[T; T^{-1}]$ with its canonical pre-$\lambda$-structure is an Adams $\lambda$-ring.
-/
instance instIsAdamsLambdaRingLaurentInt : IsAdamsLambdaRing ℤ[T;T⁻¹] where
  adamsOp_one_right hn := by rw [adamsOp_laurentInt_eq_dilationHom hn, map_one]
  adamsOp_mul hn x y := by
    rw [adamsOp_laurentInt_eq_dilationHom hn, adamsOp_laurentInt_eq_dilationHom hn,
      adamsOp_laurentInt_eq_dilationHom hn, map_mul]
  adamsOp_comp hm hn x := by
    rw [adamsOp_laurentInt_eq_dilationHom hm, adamsOp_laurentInt_eq_dilationHom hn,
      adamsOp_laurentInt_eq_dilationHom (Nat.mul_pos hm hn), dilationHom_dilationHom]

/-! ### Betti Factor Identity and Product Formula -/

/-- The unit $1 - t \in R[[t]]^\times$ for any commutative ring `R`. -/
noncomputable def oneSubXUnit (R : Type*) [CommRing R] : (PowerSeries R)ˣ where
  val := 1 - PowerSeries.X
  inv := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
  val_inv := PowerSeries.mul_invOfUnit _ 1 (by simp)
  inv_val := PowerSeries.invOfUnit_mul _ 1 (by simp)

@[simp, grind =] theorem val_oneSubXUnit (R : Type*) [CommRing R] :
    (oneSubXUnit R : PowerSeries R) = 1 - PowerSeries.X := rfl

@[grind =] theorem map_oneSubXUnit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Units.map (PowerSeries.map f).toMonoidHom (oneSubXUnit R) = oneSubXUnit S :=
  Units.ext (by simp)

/-- The unnormalized Betti factor $(1 - t)^2 - s\, q_n(s)\, t \in \mathbb{Z}[X][[t]]$. -/
noncomputable def bettiFactorSeries (n : ℕ) : PowerSeries ℤ[X] :=
  (1 - PowerSeries.X) ^ 2 -
    PowerSeries.C (Polynomial.X * Polynomial.chebyshevQPoly n) * PowerSeries.X

/-- Unfolding equation for `LaurentPolynomial.bettiFactorSeries`. -/
theorem bettiFactorSeries_def (n : ℕ) :
    bettiFactorSeries n = (1 - PowerSeries.X) ^ 2 -
      PowerSeries.C (Polynomial.X * Polynomial.chebyshevQPoly n) * PowerSeries.X := rfl

@[simp, grind =] theorem constantCoeff_bettiFactorSeries (n : ℕ) :
    PowerSeries.constantCoeff (bettiFactorSeries n) = 1 := by simp [bettiFactorSeries_def]

/-- `bettiFactorSeries n` bundled as an explicit unit of $\mathbb{Z}[X][[t]]^\times$. -/
noncomputable def bettiFactorUnit (n : ℕ) : (PowerSeries ℤ[X])ˣ where
  val := bettiFactorSeries n
  inv := PowerSeries.invOfUnit (bettiFactorSeries n) 1
  val_inv := PowerSeries.mul_invOfUnit _ 1 (constantCoeff_bettiFactorSeries n)
  inv_val := PowerSeries.invOfUnit_mul _ 1 (constantCoeff_bettiFactorSeries n)

@[simp, grind =] theorem val_bettiFactorUnit (n : ℕ) :
    (bettiFactorUnit n : PowerSeries ℤ[X]) = bettiFactorSeries n := rfl

/-- The normalized Betti factor $1 - \frac{s\, q_n(s)\, t}{(1 - t)^2}$ bundled as a unit of
$\mathbb{Z}[X][[t]]^\times$. -/
noncomputable def bettiNormFactorUnit (n : ℕ) : (PowerSeries ℤ[X])ˣ :=
  oneSubXUnit ℤ[X] ^ (-2 : ℤ) * bettiFactorUnit n

/-- Unfolding equation for `LaurentPolynomial.bettiNormFactorUnit`. -/
theorem bettiNormFactorUnit_def (n : ℕ) :
    bettiNormFactorUnit n = oneSubXUnit ℤ[X] ^ (-2 : ℤ) * bettiFactorUnit n := rfl

/-- Underlying power series of `bettiNormFactorUnit n`: $1 - s\, q_n(s)\, t\, (1 - t)^{-2}$. -/
theorem val_bettiNormFactorUnit (n : ℕ) :
    (bettiNormFactorUnit n : PowerSeries ℤ[X]) =
      1 - PowerSeries.C (Polynomial.X * Polynomial.chebyshevQPoly n) * PowerSeries.X *
        (((oneSubXUnit ℤ[X] ^ (-2 : ℤ) : (PowerSeries ℤ[X])ˣ) : PowerSeries ℤ[X])) := by
  rw [bettiNormFactorUnit_def, Units.val_mul, val_bettiFactorUnit, bettiFactorSeries_def]
  have hinv : (((oneSubXUnit ℤ[X] ^ (-2 : ℤ) : (PowerSeries ℤ[X])ˣ) : PowerSeries ℤ[X])) *
      (1 - PowerSeries.X) ^ 2 = 1 := by
    have hsq : (((oneSubXUnit ℤ[X] ^ (2 : ℤ) : (PowerSeries ℤ[X])ˣ) : PowerSeries ℤ[X])) =
        (1 - PowerSeries.X) ^ 2 := by simp [sq]
    rw [← hsq, ← Units.val_mul, ← zpow_add]; simp
  linear_combination hinv

/-- Factorization `bettiFactorUnit n = oneSubXUnit ℤ[X] ^ 2 * bettiNormFactorUnit n`. -/
theorem bettiFactorUnit_eq_oneSubXUnit_sq_mul (n : ℕ) :
    bettiFactorUnit n = oneSubXUnit ℤ[X] ^ (2 : ℤ) * bettiNormFactorUnit n := by
  rw [bettiNormFactorUnit_def, ← mul_assoc, ← zpow_add]; simp

@[simp, grind =] theorem bettiNormFactorUnit_zero : bettiNormFactorUnit 0 = 1 :=
  Units.ext (by simp [val_bettiNormFactorUnit])

/-- Core Betti factor identity: mapping `bettiFactorSeries n` along `conwayLiftHom ℤ` sends
$(1 - t)^2 - s\, q_n(s)\, t$ to $(1 - T^n t)(1 - T^{-n} t)$. -/
theorem map_conwayLiftHom_bettiFactorSeries (n : ℕ) :
    PowerSeries.map (conwayLiftHom ℤ) (bettiFactorSeries n) =
      (1 - PowerSeries.C (T (n : ℤ)) * PowerSeries.X) *
        (1 - PowerSeries.C (T (-(n : ℤ))) * PowerSeries.X) := by
  rw [bettiFactorSeries_def, map_sub, map_pow, map_sub, map_one, PowerSeries.map_X, map_mul,
    PowerSeries.map_C, conwayLiftHom_X_mul_chebyshevQPoly, PowerSeries.map_X]
  have hTT : (PowerSeries.C (T (n : ℤ)) : PowerSeries ℤ[T;T⁻¹]) *
      PowerSeries.C (T (-(n : ℤ))) = 1 := by
    rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  have hCsub : (PowerSeries.C (T (n : ℤ) + T (-(n : ℤ)) - 2 : ℤ[T;T⁻¹]) :
        PowerSeries ℤ[T;T⁻¹]) =
      PowerSeries.C (T (n : ℤ)) + PowerSeries.C (T (-(n : ℤ))) - 2 := by
    simp only [map_sub, map_add, map_ofNat]
  rw [hCsub]; linear_combination -PowerSeries.X ^ 2 * hTT

/-- Mapped unit identity: `bettiFactorUnit n` maps under `conwayLiftHom ℤ` to
`PreLambdaRing.signedLambdaUnits (T n + T (-n))`. -/
theorem map_conwayLiftHom_bettiFactorUnit (n : ℕ) :
    Units.map (PowerSeries.map (conwayLiftHom ℤ)).toMonoidHom (bettiFactorUnit n) =
      PreLambdaRing.signedLambdaUnits (T (n : ℤ) + T (-(n : ℤ)) : ℤ[T;T⁻¹]) := by
  refine Units.ext ?_
  rw [Units.coe_map, PreLambdaRing.val_signedLambdaUnits, PreLambdaRing.signedLambdaSeries_add,
    signedLambdaSeries_T, signedLambdaSeries_T]
  exact map_conwayLiftHom_bettiFactorSeries n

/-- Mapped inverse-unit identity: `(bettiFactorUnit n)⁻¹` maps under `conwayLiftHom ℤ` to
$S_t(T^n + T^{-n}) = \tilde{\lambda}_t(-(T^n + T^{-n}))$. -/
theorem map_conwayLiftHom_bettiFactorUnit_inv (n : ℕ) :
    Units.map (PowerSeries.map (conwayLiftHom ℤ)).toMonoidHom (bettiFactorUnit n)⁻¹ =
      PreLambdaRing.signedLambdaUnits (-(T (n : ℤ) + T (-(n : ℤ))) : ℤ[T;T⁻¹]) := by
  rw [map_inv, map_conwayLiftHom_bettiFactorUnit, PreLambdaRing.signedLambdaUnits_neg]

/-- Normalized inverse-unit identity: $(1 - t)^{-2} (1 - s\, q_n(s)\, t / (1 - t)^2)^{-1}$ maps
under `conwayLiftHom ℤ` to $\tilde{\lambda}_t(-(T^n + T^{-n}))$. -/
theorem map_conwayLiftHom_oneSubXUnit_mul_bettiNormFactorUnit_inv (n : ℕ) :
    Units.map (PowerSeries.map (conwayLiftHom ℤ)).toMonoidHom
      (oneSubXUnit ℤ[X] ^ (-2 : ℤ) * (bettiNormFactorUnit n)⁻¹) =
      PreLambdaRing.signedLambdaUnits (-(T (n : ℤ) + T (-(n : ℤ))) : ℤ[T;T⁻¹]) := by
  have h : oneSubXUnit ℤ[X] ^ (-2 : ℤ) * (bettiNormFactorUnit n)⁻¹ = (bettiFactorUnit n)⁻¹ := by
    rw [bettiFactorUnit_eq_oneSubXUnit_sq_mul, mul_inv_rev, zpow_neg,
      mul_comm _ (bettiNormFactorUnit n)⁻¹, ← zpow_neg]
  rw [h, map_conwayLiftHom_bettiFactorUnit_inv]

private lemma prod_zpow_eq_zpow_sum {G ι : Type*} [CommGroup G] (s : Finset ι) (u : G)
    (f : ι → ℤ) : ∏ i ∈ s, u ^ (f i) = u ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, zpow_add, ih]

private lemma signedLambdaUnits_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[T;T⁻¹]) :
    PreLambdaRing.signedLambdaUnits (∑ i ∈ s, f i) =
      ∏ i ∈ s, PreLambdaRing.signedLambdaUnits (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, PreLambdaRing.signedLambdaUnits_add, ih, Finset.prod_insert has]

/-- Symmetric decomposition into constant term plus positive-exponent palindromic pairs. -/
theorem eq_coeff_zero_add_sum_pos_of_isSymmetric {R : Type*} [CommRing R] {p : R[T;T⁻¹]}
    (hp : p.IsSymmetric) :
    p = C (p.coeff 0) +
      ∑ n ∈ (trunc p).support with 0 < n,
        C (p.coeff (n : ℤ)) * (T (n : ℤ) + T (-(n : ℤ))) := by
  have herase : {n ∈ (trunc p).support | 0 < n} = (trunc p).support.erase 0 := by
    ext n; simp only [Finset.mem_filter, Finset.mem_erase, Nat.pos_iff_ne_zero, and_comm]
  have hsum : (trunc p).toLaurent + invert (trunc p).toLaurent =
      ∑ n ∈ (trunc p).support, C (p.coeff (n : ℤ)) * (T (n : ℤ) + T (-(n : ℤ))) := by
    rw [invert_toLaurent_trunc_eq_sum, toLaurent_trunc_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfull : (trunc p).toLaurent + invert (trunc p).toLaurent =
      2 * C (p.coeff 0) + ∑ n ∈ (trunc p).support with 0 < n,
        C (p.coeff (n : ℤ)) * (T (n : ℤ) + T (-(n : ℤ))) := by
    rw [hsum, herase]
    by_cases h0 : (0 : ℕ) ∈ (trunc p).support
    · rw [← Finset.add_sum_erase _ _ h0, Nat.cast_zero, neg_zero, T_zero]; ring
    · have hz : p.coeff 0 = 0 := by
        have := Polynomial.notMem_support_iff.mp h0; rwa [coeff_trunc, Nat.cast_zero] at this
      rw [Finset.erase_eq_of_notMem h0, hz, map_zero, mul_zero, zero_add]
  have hsym := toLaurent_trunc_add_invert p
  rw [hp.invert_eq, hfull] at hsym; linear_combination -hsym

/-- Product formula for the symmetric-power series $S_t(p) = \tilde{\lambda}_t(-p)$ of any
symmetric integer Laurent polynomial $p \in \mathbb{Z}[T; T^{-1}]$:
$$S_t(p) = \iota\Bigl((1 - t)^{-p(1)} \prod_{n > 0}
  \Bigl(1 - \frac{s\, q_n(s)\, t}{(1 - t)^2}\Bigr)^{-p_n}\Bigr).$$ -/
theorem signedLambdaUnits_neg_of_isSymmetric {p : ℤ[T;T⁻¹]} (hp : p.IsSymmetric) :
    PreLambdaRing.signedLambdaUnits (-p) =
      Units.map (PowerSeries.map (conwayLiftHom ℤ)).toMonoidHom
        (oneSubXUnit ℤ[X] ^ (-p.evalOne) *
          ∏ n ∈ (trunc p).support with 0 < n, bettiNormFactorUnit n ^ (-p.coeff (n : ℤ))) := by
  have hp_decomp := eq_coeff_zero_add_sum_pos_of_isSymmetric hp
  have heval :
      p.evalOne = p.coeff 0 + 2 * ∑ n ∈ (trunc p).support with 0 < n, p.coeff (n : ℤ) := by
    have h := congrArg evalOne hp_decomp
    simp only [map_add, map_sum, map_mul, evalOne_C, evalOne_T] at h
    rw [Finset.mul_sum]; simpa [mul_comm, one_add_one_eq_two] using h
  have hC1 : PreLambdaRing.signedLambdaUnits (1 : ℤ[T;T⁻¹]) = oneSubXUnit ℤ[T;T⁻¹] :=
    Units.ext <| by
      rw [PreLambdaRing.val_signedLambdaUnits, ← T_zero, signedLambdaSeries_T, T_zero, map_one,
        one_mul, val_oneSubXUnit]
  have hCa : ∀ a : ℤ,
      PreLambdaRing.signedLambdaUnits (-(C a : ℤ[T;T⁻¹])) = oneSubXUnit ℤ[T;T⁻¹] ^ (-a) :=
    fun a ↦ by
      rw [show -(C a : ℤ[T;T⁻¹]) = C (-a) * T 0 by simp, signedLambdaUnits_C_mul_T, T_zero, hC1]
  let φ : (PowerSeries ℤ[X])ˣ →* (PowerSeries ℤ[T;T⁻¹])ˣ :=
    Units.map (PowerSeries.map (conwayLiftHom ℤ)).toMonoidHom
  have hterm : ∀ (n : ℕ) (a : ℤ),
      PreLambdaRing.signedLambdaUnits (-(C a * (T (n : ℤ) + T (-(n : ℤ))) : ℤ[T;T⁻¹])) =
        φ (oneSubXUnit ℤ[X] ^ (-2 * a) * bettiNormFactorUnit n ^ (-a)) := fun n a ↦ by
    have hadd : -(C a * (T (n : ℤ) + T (-(n : ℤ))) : ℤ[T;T⁻¹]) =
        C (-a) * T (n : ℤ) + C (-a) * T (-(n : ℤ)) := by simp [map_neg]; ring
    rw [hadd, PreLambdaRing.signedLambdaUnits_add, signedLambdaUnits_C_mul_T,
      signedLambdaUnits_C_mul_T, ← mul_zpow, ← PreLambdaRing.signedLambdaUnits_add, zpow_neg,
      ← inv_zpow, ← PreLambdaRing.signedLambdaUnits_neg,
      ← map_conwayLiftHom_oneSubXUnit_mul_bettiNormFactorUnit_inv n]
    change (φ (oneSubXUnit ℤ[X] ^ (-2 : ℤ) * (bettiNormFactorUnit n)⁻¹)) ^ a = _
    rw [← map_zpow, mul_zpow, ← zpow_mul, inv_zpow, ← zpow_neg]
  have hneg : -p = -(C (p.coeff 0)) + ∑ n ∈ (trunc p).support with 0 < n,
      -(C (p.coeff (n : ℤ)) * (T (n : ℤ) + T (-(n : ℤ)))) := by
    conv_lhs => rw [hp_decomp]
    rw [neg_add, Finset.sum_neg_distrib]
  have hprod :
      (∏ n ∈ (trunc p).support with 0 < n, PreLambdaRing.signedLambdaUnits
          (-(C (p.coeff (n : ℤ)) * (T (n : ℤ) + T (-(n : ℤ))) : ℤ[T;T⁻¹]))) =
        φ (oneSubXUnit ℤ[X] ^ (-(2 * ∑ n ∈ (trunc p).support with 0 < n, p.coeff (n : ℤ))) *
            ∏ n ∈ (trunc p).support with 0 < n, bettiNormFactorUnit n ^ (-p.coeff (n : ℤ))) := by
    calc (∏ n ∈ (trunc p).support with 0 < n, PreLambdaRing.signedLambdaUnits
            (-(C (p.coeff (n : ℤ)) * (T (n : ℤ) + T (-(n : ℤ))) : ℤ[T;T⁻¹])))
        = ∏ n ∈ (trunc p).support with 0 < n,
            φ (oneSubXUnit ℤ[X] ^ (-2 * p.coeff (n : ℤ)) *
              bettiNormFactorUnit n ^ (-p.coeff (n : ℤ))) :=
          Finset.prod_congr rfl fun n _ ↦ hterm n (p.coeff (n : ℤ))
      _ = φ ((∏ n ∈ (trunc p).support with 0 < n, oneSubXUnit ℤ[X] ^ (-2 * p.coeff (n : ℤ))) *
              ∏ n ∈ (trunc p).support with 0 < n, bettiNormFactorUnit n ^ (-p.coeff (n : ℤ))) := by
          rw [← map_prod φ, Finset.prod_mul_distrib]
      _ = _ := by
          congr 2; rw [prod_zpow_eq_zpow_sum]; congr 1; rw [← Finset.mul_sum]; ring
  have hC0 : oneSubXUnit ℤ[T;T⁻¹] ^ (-p.coeff 0) = φ (oneSubXUnit ℤ[X] ^ (-p.coeff 0)) := by
    rw [map_zpow]; congr 1; exact (map_oneSubXUnit (conwayLiftHom ℤ)).symm
  rw [hneg, PreLambdaRing.signedLambdaUnits_add, hCa, signedLambdaUnits_sum, hC0, hprod,
    ← map_mul, ← mul_assoc, ← zpow_add]
  congr 3; omega

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, `conwayLiftHom R X ≠ 0`. -/
theorem conwayLiftHom_X_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    conwayLiftHom R Polynomial.X ≠ 0 := fun h ↦
  Polynomial.X_ne_zero (conwayLiftHom_injective (by simpa using h))

/-- Negative witness: `T 1 : ℤ[T;T⁻¹]` does not lie in the image of `conwayLiftHom ℤ`. -/
theorem not_exists_conwayLiftHom_eq_T_one : ¬ ∃ q : ℤ[X], conwayLiftHom ℤ q = T 1 := by
  rw [← isSymmetric_iff_exists_conwayLiftHom]; exact not_isSymmetric_T_one

private lemma conwayPullback_T_neg_one : conwayPullback (T (-1) : ℤ[T;T⁻¹]) = 0 := by
  have htr : trunc (T (-1) : ℤ[T;T⁻¹]) = 0 := by
    ext n; rw [coeff_trunc, Polynomial.coeff_zero, T_apply]
    have hne : (-1 : ℤ) ≠ (n : ℤ) := by omega
    simp [hne]
  rw [conwayPullback_def, htr, Polynomial.sum_zero_index]

/-- Sharpness witness: on the non-symmetric Laurent polynomial `T (-1) : ℤ[T;T⁻¹]`,
`conwayPullback` vanishes and `conwayLiftHom ℤ (conwayPullback (T (-1))) ≠ T (-1)`. -/
theorem exists_not_isSymmetric_conwayLiftHom_conwayPullback_ne :
    ∃ p : ℤ[T;T⁻¹], ¬ p.IsSymmetric ∧ conwayLiftHom ℤ (conwayPullback p) ≠ p := by
  refine ⟨T (-1), mt isSymmetric_T_iff.mp (by decide), ?_⟩
  rw [conwayPullback_T_neg_one, map_zero]
  intro h; have hc := congrArg (fun r : ℤ[T;T⁻¹] ↦ r.coeff (-1)) h; simp at hc

/-- Sharpness witness: `conwayPullback` is not multiplicative on arbitrary non-symmetric Laurent
polynomials, as witnessed by `T 1` and `T (-1)`. -/
theorem exists_conwayPullback_mul_ne :
    ∃ p q : ℤ[T;T⁻¹], conwayPullback (p * q) ≠ conwayPullback p * conwayPullback q := by
  refine ⟨T 1, T (-1), ?_⟩
  have hmul : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  rw [hmul, conwayPullback_one, conwayPullback_T_neg_one, mul_zero]; exact one_ne_zero

/-- Positive witness: `PreLambdaRing.adamsOp 2 (T 1) = T 2` and `T 2 ≠ T 1` in `ℤ[T;T⁻¹]`. -/
theorem adamsOp_two_T_one_ne :
    PreLambdaRing.adamsOp 2 (T 1 : ℤ[T;T⁻¹]) = T 2 ∧ (T 2 : ℤ[T;T⁻¹]) ≠ T 1 := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have hc := congrArg (fun r : ℤ[T;T⁻¹] ↦ r.coeff 2) h; simp at hc

/-- Sharpness witness for `1 ≤ n` in `adamsOp_laurentInt_eq_dilationHom`: at `n = 0`,
`PreLambdaRing.adamsOp 0 (1 : ℤ[T;T⁻¹]) = 0 ≠ 1 = dilationHom 0 1`. -/
theorem adamsOp_zero_ne_dilationHom_zero :
    PreLambdaRing.adamsOp 0 (1 : ℤ[T;T⁻¹]) ≠ dilationHom 0 (1 : ℤ[T;T⁻¹]) := by simp

end Witnesses

end LaurentPolynomial
