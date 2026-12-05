module

public import PaperLib.NumberTheory.Zsqrtd.SignedPell
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.RingTheory.Polynomial.Dickson

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.Height.Absolute

/-!
# Dickson Polynomials, Quadratic Unit Weil Heights, and Real Quadratic Regulators

Building on `PaperLib.NumberTheory.Zsqrtd.SignedPell`, this module formalizes:
1. **Dickson coefficients and signed Pell polynomials**: explicit expansions of $D_k(X, a)$,
   signed Pell polynomials $P_k^\varepsilon(X)$ with $2 P_k^\varepsilon(X) = D_k(2 X, \varepsilon)$
   and $P_k^{\varepsilon(d)}(x_1(d)) = x_k(d)$, and doubling, tripling, parity, $2$-adic valuation,
   and odd-multiple divisibility laws for `Pell.pellX` and `Pell.pellY`.
2. **Algebraic integrality, quadratic degree, and Weil heights**: unit structure in
   `integralClosure ℤ ℝ`, quadratic degree $[\mathbb{Q}(\delta) : \mathbb{Q}] = 2$, and
   canonical height `NumberField.absLogHeight₁ δ = Real.log δ / 2` for real quadratic units,
   specialized to `Pell.fundUnit` and `Real.goldenRatio` with biquadratic degree bounds.
3. **Real quadratic $\pm 4$ Pell equations and regulators**: solutions to $m^2 - d n^2 = \pm 4$,
   minimal positive coordinates `Pell.minPellFourM` and `Pell.minPellFourN`, order fundamental unit
   `Pell.quadraticFundamentalUnit` and regulator `Pell.quadraticRegulator`, existence for nonsquares
   and `Int.IsFundamentalDiscr`, and universal logarithmic lower bounds.

## Main declarations

- `Pell.dicksonBinomCoeff`, `Pell.signedPellPoly`, `Pell.dickson_one_eq_sum_dicksonBinomCoeff`,
  `Pell.dickson_one_rat_eq_sum`, `Pell.two_mul_signedPellPoly_eq_dickson_comp`,
  `Pell.eval_signedPellPoly_fundX`, `Pell.pellX_dvd_pellX_odd_mul`,
  `Pell.padicValInt_two_pellX_three_mul`: Dickson expansions, signed Pell polynomials, odd-multiple
  divisibility, and $2$-adic valuation invariance under tripling.
- `Pell.isIntegral_int_of_quadratic_unit`, `Pell.isUnit_integralClosure_of_quadratic_unit`,
  `Pell.finrank_adjoin_of_quadratic_unit`, `Pell.absLogHeight₁_of_quadratic_unit`,
  `Pell.irrational_fundUnit`, `Pell.absLogHeight₁_fundUnit`, `Pell.absLogHeight₁_goldenRatio`,
  `Pell.fundUnit_zpow_mul_goldenRatio_zpow_ne_intCast`,
  `Pell.finrank_adjoin_fundUnit_goldenRatio_le_four`: algebraic unit structure, field degrees, and
  canonical `NumberField.absLogHeight₁` evaluations.
- `Pell.IsPosPellFourSol`, `Pell.IsNegPellFourSol`, `Pell.IsPellFourSol`, `Pell.minPellFourM`,
  `Pell.minPellFourN`, `Pell.quadraticFundamentalUnit`, `Pell.quadraticRegulator`,
  `Pell.exists_isPellFourSol_of_isFundamentalDiscr`,
  `Pell.half_log_sub_log_two_lt_quadraticRegulator`, `Pell.quadraticRegulator_ge_half_sub_mul_log`:
  $\pm 4$ Pell equations, minimal positive solutions, and universal regulator lower bounds.
-/

@[expose] public section

namespace Pell

section DicksonAndSignedPellPoly

open Polynomial

/-- Explicit binomial coefficient $c(k, i) \in \mathbb{N}$ of the Dickson polynomial $D_k(X, a)$,
equal to $\frac{k}{k - i} \binom{k - i}{i}$ for $k \ge 1$ and $2 i \le k$. -/
def dicksonBinomCoeff (k : ℕ) : ℕ → ℕ
  | 0 => if k = 0 then 2 else 1
  | i + 1 =>
      if 2 * (i + 1) ≤ k then Nat.choose (k - (i + 1)) (i + 1) + Nat.choose (k - i - 2) i else 0

/-- Definitional formula for `Pell.dicksonBinomCoeff`. -/
lemma dicksonBinomCoeff_def (k i : ℕ) :
    dicksonBinomCoeff k i =
      match i with
      | 0 => if k = 0 then 2 else 1
      | i + 1 =>
          if 2 * (i + 1) ≤ k then Nat.choose (k - (i + 1)) (i + 1) + Nat.choose (k - i - 2) i
          else 0 := rfl

/-- Base value $c(0, 0) = 2$ of `Pell.dicksonBinomCoeff`. -/
@[simp, grind =]
lemma dicksonBinomCoeff_zero_zero : dicksonBinomCoeff 0 0 = 2 := rfl

/-- Constant-index value $c(k + 1, 0) = 1$ of `Pell.dicksonBinomCoeff`. -/
@[simp, grind =]
lemma dicksonBinomCoeff_succ_zero (k : ℕ) : dicksonBinomCoeff (k + 1) 0 = 1 := rfl

/-- Vanishing $c(0, i + 1) = 0$ of `Pell.dicksonBinomCoeff`. -/
@[simp, grind =]
lemma dicksonBinomCoeff_zero_succ (i : ℕ) : dicksonBinomCoeff 0 (i + 1) = 0 := rfl

/-- For every integer $k \ge 1$, `dicksonBinomCoeff k 0` equals $1$. -/
lemma dicksonBinomCoeff_zero_right {k : ℕ} (hk : 1 ≤ k) : dicksonBinomCoeff k 0 = 1 := by
  rcases k with _ | k; · omega
  rfl

/-- For $k \ge 1$ and $2 i > k$, `dicksonBinomCoeff k i` vanishes. -/
lemma dicksonBinomCoeff_eq_zero_of_lt {k i : ℕ} (hk : 1 ≤ k) (hlt : k < 2 * i) :
    dicksonBinomCoeff k i = 0 := by
  rcases i with _ | i; · omega
  simp [dicksonBinomCoeff, show ¬ (2 * (i + 1) ≤ k) by omega]

private lemma dicksonBinomCoeff_succ_add (k i : ℕ) :
    dicksonBinomCoeff (k + 2) (i + 1) =
      dicksonBinomCoeff (k + 1) (i + 1) + dicksonBinomCoeff k i := by
  rcases k with _ | k
  · rcases i with _ | i <;> simp [dicksonBinomCoeff]
  · by_cases h1 : 2 * (i + 1) ≤ k + 2
    · have h2 : 2 * (i + 1) ≤ k + 1 + 2 := by omega
      rcases i with _ | i
      · simp [dicksonBinomCoeff, h1, h2, Nat.choose_one_right]
      · have h3 : 2 * (i + 1) ≤ k + 1 := by omega
        simp only [dicksonBinomCoeff, h1, h2, h3, ↓reduceIte]
        obtain ⟨r, rfl⟩ : ∃ r, k = 2 * i + 2 + r := ⟨k - (2 * i + 2), by omega⟩
        rw [show 2 * i + 2 + r + 1 + 2 - (i + 1 + 1) = (i + 2 + r) + 1 by omega,
          show 2 * i + 2 + r + 1 + 2 - (i + 1) - 2 = (i + 1 + r) + 1 by omega,
          show 2 * i + 2 + r + 2 - (i + 1 + 1) = i + 2 + r by omega,
          show 2 * i + 2 + r + 2 - (i + 1) - 2 = i + 1 + r by omega,
          show 2 * i + 2 + r + 1 - (i + 1) = i + 2 + r by omega,
          show 2 * i + 2 + r + 1 - i - 2 = i + 1 + r by omega,
          Nat.choose_succ_succ (i + 2 + r) (i + 1), Nat.choose_succ_succ (i + 1 + r) i]
        ring
    · by_cases h2 : 2 * (i + 1) ≤ k + 1 + 2
      · rcases i with _ | i; · omega
        have h3 : 2 * (i + 1) ≤ k + 1 := by omega
        simp only [dicksonBinomCoeff, h1, h2, h3, ↓reduceIte]
        rw [show k + 1 + 2 - (i + 1 + 1) = i + 2 by omega,
          show k + 1 + 2 - (i + 1) - 2 = i + 1 by omega,
          show k + 1 - (i + 1) = i + 1 by omega, show k + 1 - i - 2 = i by omega]
        simp [Nat.choose_self]
      · rcases i with _ | i; · omega
        simp [dicksonBinomCoeff, h1, h2, show ¬ (2 * (i + 1) ≤ k + 1) by omega]

private lemma dicksonBinomCoeff_cast_rat {k i : ℕ} (hk : 1 ≤ k) (hi : 2 * i ≤ k) :
    (dicksonBinomCoeff k i : ℚ) =
      ((k : ℚ) / ((k - i : ℕ) : ℚ)) * (Nat.choose (k - i) i : ℚ) := by
  rcases i with _ | i
  · rw [dicksonBinomCoeff_zero_right hk]
    simp [div_self (Nat.cast_ne_zero.mpr (by omega) : (k : ℚ) ≠ 0)]
  · simp only [dicksonBinomCoeff, hi, ↓reduceIte]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k - (i + 1) by omega)
    rw [show k - (i + 1) = m + 1 by omega, show k - i - 2 = m by omega]
    have hchooseQ : ((m + 1 : ℕ) : ℚ) * (Nat.choose m i : ℚ) =
        ((i + 1 : ℕ) : ℚ) * (Nat.choose (m + 1) (i + 1) : ℚ) := by
      exact_mod_cast (by linarith [Nat.add_one_mul_choose_eq m i] :
        (m + 1) * Nat.choose m i = (i + 1) * Nat.choose (m + 1) (i + 1))
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0), Nat.cast_add,
      show (k : ℚ) = ((m + 1 : ℕ) : ℚ) + ((i + 1 : ℕ) : ℚ) from
        by exact_mod_cast (show k = (m + 1) + (i + 1) by omega)]
    linear_combination hchooseQ

/-- Explicit polynomial expansion
$D_k(X, a) = \sum_{i = 0}^{\lfloor k/2 \rfloor} c(k, i) (-a)^i X^{k - 2 i}$ in $R[X]$. -/
theorem dickson_one_eq_sum_dicksonBinomCoeff {R : Type*} [CommRing R] (a : R) :
    ∀ k : ℕ, dickson 1 a k =
      ∑ i ∈ Finset.range (k / 2 + 1),
        C ((dicksonBinomCoeff k i : R) * (-a) ^ i) * X ^ (k - 2 * i)
  | 0 => by simp; norm_num
  | 1 => by simp
  | k + 2 => by
    rw [dickson_add_two, dickson_one_eq_sum_dicksonBinomCoeff a (k + 1),
      dickson_one_eq_sum_dicksonBinomCoeff a k, show (k + 2) / 2 = k / 2 + 1 by omega]
    have hsum1 : X * ∑ i ∈ Finset.range ((k + 1) / 2 + 1),
          C ((dicksonBinomCoeff (k + 1) i : R) * (-a) ^ i) * X ^ (k + 1 - 2 * i) =
        ∑ i ∈ Finset.range (k / 2 + 2),
          C ((dicksonBinomCoeff (k + 1) i : R) * (-a) ^ i) * X ^ (k + 2 - 2 * i) := by
      rw [Finset.mul_sum]
      have hmul : ∑ i ∈ Finset.range ((k + 1) / 2 + 1),
            X * (C ((dicksonBinomCoeff (k + 1) i : R) * (-a) ^ i) * X ^ (k + 1 - 2 * i)) =
          ∑ i ∈ Finset.range ((k + 1) / 2 + 1),
            C ((dicksonBinomCoeff (k + 1) i : R) * (-a) ^ i) * X ^ (k + 2 - 2 * i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [← mul_assoc, mul_comm X (C _), mul_assoc, ← pow_succ',
          show k + 1 - 2 * i + 1 = k + 2 - 2 * i by omega]
      rw [hmul]
      by_cases hlen : (k + 1) / 2 + 1 = k / 2 + 2
      · rw [hlen]
      · rw [show (k + 1) / 2 + 1 = k / 2 + 1 by omega, eq_comm,
          show k / 2 + 2 = (k / 2 + 1) + 1 by omega, Finset.sum_range_succ,
          dicksonBinomCoeff_eq_zero_of_lt (by omega) (by omega : k + 1 < 2 * (k / 2 + 1)),
          Nat.cast_zero, zero_mul, C_0, zero_mul, add_zero]
    have hsum2 : -(C a * ∑ i ∈ Finset.range (k / 2 + 1),
          C ((dicksonBinomCoeff k i : R) * (-a) ^ i) * X ^ (k - 2 * i)) =
        ∑ i ∈ Finset.range (k / 2 + 1),
          C ((dicksonBinomCoeff k i : R) * (-a) ^ (i + 1)) * X ^ (k + 2 - 2 * (i + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← C_mul, ← neg_mul, ← C_neg,
        show -(a * ((dicksonBinomCoeff k i : R) * (-a) ^ i)) =
          (dicksonBinomCoeff k i : R) * (-a) ^ (i + 1) by ring,
        show k + 2 - 2 * (i + 1) = k - 2 * i by omega]
    rw [sub_eq_add_neg, hsum1, hsum2, show k / 2 + 1 + 1 = (k / 2 + 1) + 1 from rfl,
      Finset.sum_range_succ' _ (k / 2 + 1), Finset.sum_range_succ' _ (k / 2 + 1)]
    simp only [dicksonBinomCoeff_succ_zero, Nat.cast_one, pow_zero, one_mul, C_1,
      Nat.mul_zero, Nat.sub_zero]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dicksonBinomCoeff_succ_add, Nat.cast_add, add_mul, C_add, add_mul]

/-- Explicit closed-form summation formula for $D_k(X, a) \in \mathbb{Q}[X]$ ($k \ge 1$). -/
theorem dickson_one_rat_eq_sum {k : ℕ} (hk : 1 ≤ k) (a : ℚ) :
    dickson 1 a k =
      ∑ i ∈ Finset.range (k / 2 + 1),
        C (((k : ℚ) / ((k - i : ℕ) : ℚ)) * (Nat.choose (k - i) i : ℚ) * (-a) ^ i) *
          X ^ (k - 2 * i) := by
  rw [dickson_one_eq_sum_dicksonBinomCoeff]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; rw [dicksonBinomCoeff_cast_rat hk (by omega)]

/-- Signed Pell polynomial $P_k^\varepsilon(X) \in R[X]$ ($P_0 = 1$, $P_1 = X$,
$P_{k+2} = 2 X P_{k+1} - \varepsilon P_k$). -/
noncomputable def signedPellPoly {R : Type*} [CommRing R] (ε : R) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | k + 2 => 2 * X * signedPellPoly ε (k + 1) - C ε * signedPellPoly ε k

/-- Definitional formula for `Pell.signedPellPoly`. -/
lemma signedPellPoly_def {R : Type*} [CommRing R] (ε : R) (k : ℕ) :
    signedPellPoly ε k =
      match k with
      | 0 => 1
      | 1 => X
      | k + 2 => 2 * X * signedPellPoly ε (k + 1) - C ε * signedPellPoly ε k := by
  rcases k with _ | _ | k <;> rfl

/-- The $0$-th signed Pell polynomial $P_0^\varepsilon(X)$ equals $1$. -/
@[simp, grind =]
lemma signedPellPoly_zero {R : Type*} [CommRing R] (ε : R) : signedPellPoly ε 0 = 1 := rfl

/-- The $1$-st signed Pell polynomial $P_1^\varepsilon(X)$ equals $X$. -/
@[simp, grind =]
lemma signedPellPoly_one {R : Type*} [CommRing R] (ε : R) : signedPellPoly ε 1 = X := rfl

/-- Three-term recurrence $P_{k + 2}^\varepsilon(X) = 2 X P_{k + 1}^\varepsilon(X) -
\varepsilon P_k^\varepsilon(X)$ for `Pell.signedPellPoly`. -/
@[simp, grind =]
lemma signedPellPoly_add_two {R : Type*} [CommRing R] (ε : R) (k : ℕ) :
    signedPellPoly ε (k + 2) =
      2 * X * signedPellPoly ε (k + 1) - C ε * signedPellPoly ε k := rfl

/-- Ring homomorphism compatibility of `Pell.signedPellPoly`. -/
theorem map_signedPellPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (ε : R) :
    ∀ k : ℕ, (signedPellPoly ε k).map f = signedPellPoly (f ε) k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    simp [Polynomial.map_sub, Polynomial.map_mul, map_signedPellPoly f ε (k + 1),
      map_signedPellPoly f ε k]

/-- Polynomial identity $2 P_k^\varepsilon(X) = D_k(2 X, \varepsilon)$ over $R$. -/
theorem two_mul_signedPellPoly_eq_dickson_comp {R : Type*} [CommRing R] (ε : R) :
    ∀ k : ℕ, 2 * signedPellPoly ε k = (dickson 1 ε k).comp (2 * X)
  | 0 => by simp; norm_num
  | 1 => by simp
  | k + 2 => by
    rw [signedPellPoly_add_two, dickson_add_two, sub_comp, mul_comp, mul_comp, X_comp, C_comp,
      ← two_mul_signedPellPoly_eq_dickson_comp ε (k + 1),
      ← two_mul_signedPellPoly_eq_dickson_comp ε k]
    ring

/-- Twice the $k$-th signed Pell $x$-coordinate equals $D_k(2 x_1, \varepsilon)$. -/
theorem two_mul_pellX_eq_dickson_eval (d : ℤ) :
    ∀ k : ℕ, 2 * pellX d k = (dickson 1 (fundSign d) k).eval (2 * fundX d)
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [dickson_add_two, eval_sub, eval_mul, eval_mul, eval_X, eval_C,
      ← two_mul_pellX_eq_dickson_eval d (k + 1), ← two_mul_pellX_eq_dickson_eval d k]
    have hrec : pellX d (k + 2) = 2 * fundX d * pellX d (k + 1) - fundSign d * pellX d k := by
      rw [show k + 2 = (k + 1) + 1 by omega, pellX_succ, pellX_succ, pellY_succ, fundSign_def]; ring
    rw [hrec]; ring

/-- Polynomial parameterization $x_k = P_k^\varepsilon(x_1)$ of `Pell.pellX`. -/
theorem eval_signedPellPoly_fundX (d : ℤ) (k : ℕ) :
    (signedPellPoly (fundSign d) k).eval (fundX d) = pellX d k := by
  have h2 : 2 * (signedPellPoly (fundSign d) k).eval (fundX d) = 2 * pellX d k :=
    calc 2 * (signedPellPoly (fundSign d) k).eval (fundX d)
        = ((dickson 1 (fundSign d) k).comp (2 * X)).eval (fundX d) := by
          rw [← two_mul_signedPellPoly_eq_dickson_comp]; simp
      _ = 2 * pellX d k := by simp [eval_comp, two_mul_pellX_eq_dickson_eval]
  omega

/-- Closed-form polynomial expression $P_2^\varepsilon(X) = 2 X^2 - \varepsilon$. -/
theorem signedPellPoly_two {R : Type*} [CommRing R] (ε : R) :
    signedPellPoly ε 2 = 2 * X ^ 2 - C ε := by
  rw [signedPellPoly_add_two ε 0, signedPellPoly_one, signedPellPoly_zero]; ring

/-- Closed-form polynomial expression $P_3^\varepsilon(X) = 4 X^3 - 3 \varepsilon X$. -/
theorem signedPellPoly_three {R : Type*} [CommRing R] (ε : R) :
    signedPellPoly ε 3 = 4 * X ^ 3 - 3 * C ε * X := by
  rw [signedPellPoly_add_two ε 1, signedPellPoly_two, signedPellPoly_one]; ring

/-- Closed-form second signed Pell $x$-coordinate $x_2 = 2 x_1^2 - \varepsilon$. -/
theorem pellX_two (d : ℤ) : pellX d 2 = 2 * fundX d ^ 2 - fundSign d := by
  rw [← eval_signedPellPoly_fundX d 2, signedPellPoly_two]; simp

/-- Closed-form third signed Pell $x$-coordinate $x_3 = 4 x_1^3 - 3 \varepsilon x_1$. -/
theorem pellX_three (d : ℤ) : pellX d 3 = 4 * fundX d ^ 3 - 3 * fundSign d * fundX d := by
  rw [← eval_signedPellPoly_fundX d 3, signedPellPoly_three]; simp

/-- General doubling formula $x_{2 g} = 2 x_g^2 - \varepsilon^g$ for `Pell.pellX`. -/
theorem pellX_two_mul (d : ℤ) (g : ℕ) :
    pellX d (2 * g) = 2 * pellX d g ^ 2 - fundSign d ^ g := by
  rw [two_mul, pellX_add, ← pellX_sq_sub_mul_pellY_sq d g]; ring

/-- General doubling formula $y_{2 g} = 2 x_g y_g$ for `Pell.pellY`. -/
theorem pellY_two_mul (d : ℤ) (g : ℕ) : pellY d (2 * g) = 2 * pellX d g * pellY d g := by
  rw [two_mul, pellY_add]; ring

/-- Closed-form second signed Pell $y$-coordinate $y_2 = 2 x_1 y_1$. -/
theorem pellY_two (d : ℤ) : pellY d 2 = 2 * fundX d * fundY d := by simpa using pellY_two_mul d 1

/-- General tripling formula $x_{3 g} = x_g (4 x_g^2 - 3 \varepsilon^g)$ for `Pell.pellX`. -/
theorem pellX_three_mul (d : ℤ) (g : ℕ) :
    pellX d (3 * g) = pellX d g * (4 * pellX d g ^ 2 - 3 * fundSign d ^ g) := by
  have hd_sq : d * pellY d g ^ 2 = pellX d g ^ 2 - fundSign d ^ g := by
    linarith [pellX_sq_sub_mul_pellY_sq d g]
  rw [show 3 * g = 2 * g + g by omega, pellX_add, pellX_two_mul, pellY_two_mul]
  linear_combination 2 * pellX d g * hd_sq

/-- Odd-multiple divisibility $x_g \mid x_{(2 m + 1) g}$ for signed Pell $x$-coordinates. -/
theorem pellX_dvd_pellX_odd_mul (d : ℤ) (g : ℕ) :
    ∀ m : ℕ, pellX d g ∣ pellX d ((2 * m + 1) * g)
  | 0 => by simp
  | m + 1 => by
    have ih := pellX_dvd_pellX_odd_mul d g m
    rw [show (2 * (m + 1) + 1) * g = (2 * m + 1) * g + 2 * g by ring, pellX_add, pellX_two_mul,
      pellY_two_mul, show pellX d ((2 * m + 1) * g) * (2 * pellX d g ^ 2 - fundSign d ^ g) +
        d * pellY d ((2 * m + 1) * g) * (2 * pellX d g * pellY d g) =
      pellX d g * (2 * pellX d ((2 * m + 1) * g) * pellX d g +
        2 * d * pellY d ((2 * m + 1) * g) * pellY d g) -
        fundSign d ^ g * pellX d ((2 * m + 1) * g) by ring]
    exact dvd_sub (dvd_mul_right _ _) (ih.mul_left _)

/-- For nonsquare $d \ge 2$ and every $g \in \mathbb{N}$, $x_{2 g}$ is odd. -/
theorem odd_pellX_two_mul {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) (g : ℕ) :
    Odd (pellX d (2 * g)) := by
  rw [pellX_two_mul]
  rcases fundSign_pow_eq_one_or_neg_one hd hsq g with h | h <;> rw [h]
  · exact ⟨pellX d g ^ 2 - 1, by ring⟩
  · exact ⟨pellX d g ^ 2, by ring⟩

/-- In particular, $x_2$ is odd for any nonsquare $d \ge 2$. -/
theorem odd_pellX_two {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) : Odd (pellX d 2) := by
  simpa using odd_pellX_two_mul hd hsq 1

/-- Exact $2$-adic valuation preservation $v_2(x_{3 g}) = v_2(x_g)$ for nonsquare $d \ge 2$. -/
theorem padicValInt_two_pellX_three_mul {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) (g : ℕ) :
    padicValInt 2 (pellX d (3 * g)) = padicValInt 2 (pellX d g) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : ¬ ((2 : ℤ) ∣ 4 * pellX d g ^ 2 - 3 * fundSign d ^ g) := by
    rcases fundSign_pow_eq_one_or_neg_one hd hsq g with h | h <;> omega
  have hxg_ne : pellX d g ≠ 0 := by linarith [one_le_pellX (by omega : 0 ≤ d) g]
  rw [pellX_three_mul, padicValInt.mul hxg_ne (by omega), padicValInt.eq_zero_of_not_dvd hodd,
    add_zero]

/-- In particular, $v_2(x_3) = v_2(x_1)$ for any nonsquare $d \ge 2$. -/
theorem padicValInt_two_pellX_three {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    padicValInt 2 (pellX d 3) = padicValInt 2 (fundX d) := by
  simpa using padicValInt_two_pellX_three_mul hd hsq 1

end DicksonAndSignedPellPoly

section QuadraticUnitWeilHeights

open IntermediateField NumberField Polynomial

/-- Any real number $\delta$ satisfying $\delta^2 - t \delta + \varepsilon = 0$ with
$t, \varepsilon \in \mathbb{Z}$ is integral over $\mathbb{Z}$. -/
theorem isIntegral_int_of_quadratic_unit {δ : ℝ} {t ε : ℤ}
    (hpoly : δ ^ 2 - (t : ℝ) * δ + (ε : ℝ) = 0) : IsIntegral ℤ δ := by
  let pZ : ℤ[X] := X ^ 2 - C t * X + C ε
  refine ⟨pZ, by dsimp [pZ]; monicity!, ?_⟩
  have h1 : aeval δ pZ = δ ^ 2 - (t : ℝ) * δ + (ε : ℝ) := by dsimp [pZ]; simp
  exact h1.trans hpoly

/-- Any real number $\delta$ satisfying $\delta^2 - t \delta + \varepsilon = 0$ with
$t \in \mathbb{Z}$ and $\varepsilon \in \{1, -1\}$ has $\delta^{-1}$ integral over $\mathbb{Z}$. -/
theorem isIntegral_int_inv_of_quadratic_unit {δ : ℝ} {t ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hpoly : δ ^ 2 - (t : ℝ) * δ + (ε : ℝ) = 0) :
    IsIntegral ℤ δ⁻¹ := by
  have hε2 : (ε : ℝ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hmul : δ * ((ε : ℝ) * ((t : ℝ) - δ)) = 1 := by
    linear_combination -(ε : ℝ) * hpoly + hε2
  have hinv : δ⁻¹ = ((ε * t : ℤ) : ℝ) - (ε : ℝ) * δ := by
    rw [inv_eq_of_mul_eq_one_right hmul]; push_cast; ring
  rw [hinv]
  exact (isIntegral_algebraMap (x := ε * t)).sub
    ((isIntegral_algebraMap (x := ε)).mul (isIntegral_int_of_quadratic_unit hpoly))

/-- Any real number $\delta$ satisfying $\delta^2 - t \delta + \varepsilon = 0$ with
$t \in \mathbb{Z}$ and $\varepsilon \in \{1, -1\}$ is a unit in `integralClosure ℤ ℝ`. -/
theorem isUnit_integralClosure_of_quadratic_unit {δ : ℝ} {t ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hpoly : δ ^ 2 - (t : ℝ) * δ + (ε : ℝ) = 0) :
    IsUnit (⟨δ, isIntegral_int_of_quadratic_unit hpoly⟩ : integralClosure ℤ ℝ) := by
  have hδ0 : δ ≠ 0 := by rintro rfl; rcases hε with rfl | rfl <;> norm_num at hpoly
  refine IsUnit.of_mul_eq_one (⟨δ⁻¹, isIntegral_int_inv_of_quadratic_unit hε hpoly⟩ :
    integralClosure ℤ ℝ) ?_
  ext; exact mul_inv_cancel₀ hδ0

private lemma minpoly_rat_of_quadratic_unit {δ : ℝ} {t ε : ℤ}
    (hpoly : δ ^ 2 - (t : ℝ) * δ + (ε : ℝ) = 0) (hirr : Irrational δ) :
    minpoly ℚ δ = X ^ 2 - C (t : ℚ) * X + C (ε : ℚ) := by
  let pQ : ℚ[X] := X ^ 2 - C (t : ℚ) * X + C (ε : ℚ)
  have hpQ_monic : pQ.Monic := by dsimp [pQ]; monicity!
  have hpQ_deg : pQ.natDegree = 2 := by dsimp [pQ]; compute_degree!
  have hpQ_eval : aeval δ pQ = 0 := by dsimp [pQ]; simp [hpoly]
  have hpQ_irred : Irreducible pQ := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hpQ_deg]; decide) fun q hq ↦ ?_
    have hq0 : q ^ 2 - (t : ℚ) * q + (ε : ℚ) = 0 := by simpa [pQ] using hq.eq_zero
    have hqR : (q : ℝ) ^ 2 - (t : ℝ) * (q : ℝ) + (ε : ℝ) = 0 := by exact_mod_cast hq0
    have hfac : (δ - (q : ℝ)) * (δ + (q : ℝ) - (t : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · exact hirr ⟨q, by linarith⟩
    · exact hirr ⟨t - q, by push_cast; linarith⟩
  exact (minpoly.eq_of_irreducible_of_monic hpQ_irred hpQ_eval hpQ_monic).symm

/-- Any irrational $\delta \in \mathbb{R}$ satisfying $\delta^2 - t \delta + \varepsilon = 0$
($t, \varepsilon \in \mathbb{Z}$) satisfies $[\mathbb{Q}(\delta) : \mathbb{Q}] = 2$. -/
theorem finrank_adjoin_of_quadratic_unit {δ : ℝ} {t ε : ℤ}
    (hpoly : δ ^ 2 - (t : ℝ) * δ + (ε : ℝ) = 0) (hirr : Irrational δ) :
    Module.finrank ℚ ℚ⟮δ⟯ = 2 := by
  have hintQ : IsIntegral ℚ δ := (isIntegral_int_of_quadratic_unit hpoly).tower_top
  rw [adjoin.finrank hintQ, minpoly_rat_of_quadratic_unit hpoly hirr]
  compute_degree!

/-- Logarithmic Weil height $h(\delta) = \frac{1}{2} \log \delta$ for any irrational quadratic unit
$\delta > 1$ satisfying $\delta^2 - t \delta + \varepsilon = 0$ ($t \in \mathbb{Z}$,
$\varepsilon \in \{\pm 1\}$). -/
theorem absLogHeight₁_of_quadratic_unit {δ : ℝ} (hδ : 1 < δ) {t ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hpoly : δ ^ 2 - (t : ℝ) * δ + (ε : ℝ) = 0)
    (hirr : Irrational δ) :
    absLogHeight₁ δ = Real.log δ / 2 := by
  have hlogM := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ δ
  have hminQ := minpoly_rat_of_quadratic_unit hpoly hirr
  have hdeg : (minpoly ℚ δ).natDegree = 2 := by rw [hminQ]; compute_degree!
  have hprim : (TauCeti.primitiveMinpoly δ).leadingCoeff = 1 := by
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int (isIntegral_int_of_quadratic_unit hpoly),
      (minpoly.monic (isIntegral_int_of_quadratic_unit hpoly)).leadingCoeff]
  have hfact : (minpoly ℚ δ).map (algebraMap ℚ ℂ) =
      (X - C (δ : ℂ)) * (X - C (((t : ℝ) - δ : ℝ) : ℂ)) := by
    rw [hminQ]
    have hmul : C ((δ : ℂ) * (((t : ℝ) - δ : ℝ) : ℂ)) = C (ε : ℂ) := by
      congr 1; exact_mod_cast (by linarith : δ * ((t : ℝ) - δ) = (ε : ℝ))
    have hsum : C ((δ : ℂ) + (((t : ℝ) - δ : ℝ) : ℂ)) = C (t : ℂ) := by
      congr 1; push_cast; ring
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C, eq_ratCast, Rat.cast_intCast]
    rw [← hmul, ← hsum, C_mul, C_add]; ring
  have hM : TauCeti.mahlerMeasure δ = δ := by
    rw [TauCeti.mahlerMeasure_def]
    have hmapC : (TauCeti.primitiveMinpoly δ).map (Int.castRingHom ℂ) =
        (minpoly ℚ δ).map (algebraMap ℚ ℂ) := by
      have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
        RingHom.ext_int _ _
      rw [hcomp, ← Polynomial.map_map,
        TauCeti.map_primitiveMinpoly (isIntegral_int_of_quadratic_unit hpoly).tower_top.isAlgebraic,
        hprim]
      simp
    have hnorm₂ : ‖(((t : ℝ) - δ : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have habs_mul : |δ| * |(t : ℝ) - δ| = |(ε : ℝ)| := by
        rw [← abs_mul]; congr 1; linarith
      have hε_abs : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
      rw [abs_of_pos (by linarith), hε_abs] at habs_mul
      nlinarith [abs_nonneg ((t : ℝ) - δ)]
    rw [hmapC, hfact, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
      Polynomial.mahlerMeasure_X_sub_C, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith), max_eq_right hδ.le, max_eq_left hnorm₂, mul_one]
  rw [hM, hdeg, Nat.cast_ofNat] at hlogM
  linarith

/-- For nonsquare $d \ge 2$, the signed Pell fundamental unit `Pell.fundUnit` is irrational. -/
theorem irrational_fundUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    Irrational (fundUnit d) := by
  have hirr_d : Irrational (Real.sqrt d) :=
    (irrational_sqrt_intCast_iff_of_nonneg (by omega)).mpr hsq
  have hy_ne : (fundY d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by linarith [one_le_fundY hd hsq])
  have hrew : fundUnit d = ((fundX d : ℚ) : ℝ) + ((fundY d : ℚ) : ℝ) * Real.sqrt d := by
    simp [fundUnit_def]
  rw [hrew]
  exact (hirr_d.ratCast_mul hy_ne).ratCast_add (fundX d : ℚ)

private lemma fundUnit_poly_intCast {d : ℤ} (hd : 0 ≤ d) :
    fundUnit d ^ 2 - ((2 * fundX d : ℤ) : ℝ) * fundUnit d + (fundSign d : ℝ) = 0 := by
  simpa using fundUnit_sq_sub_two_mul_fundX_add_fundSign hd

private lemma isIntegral_int_zpow_of_inv {x : ℝ}
    (hx : IsIntegral ℤ x) (hinv : IsIntegral ℤ x⁻¹) (n : ℤ) : IsIntegral ℤ (x ^ n) := by
  rcases n with k | k
  · simpa using hx.pow k
  · rw [zpow_negSucc, ← inv_pow]; exact hinv.pow (k + 1)

/-- For every $d \ge 0$, `Pell.fundUnit` is integral over $\mathbb{Z}$. -/
theorem isIntegral_int_fundUnit {d : ℤ} (hd : 0 ≤ d) : IsIntegral ℤ (fundUnit d) :=
  isIntegral_int_of_quadratic_unit (fundUnit_poly_intCast hd)

/-- For nonsquare $d \ge 2$, `(fundUnit d)⁻¹` is integral over $\mathbb{Z}$. -/
theorem isIntegral_int_inv_fundUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    IsIntegral ℤ (fundUnit d)⁻¹ :=
  isIntegral_int_inv_of_quadratic_unit (fundSign_eq_one_or_neg_one hd hsq)
    (fundUnit_poly_intCast (by omega))

/-- For nonsquare $d \ge 2$ and $n \in \mathbb{Z}$, $\delta(d)^n$ is integral over $\mathbb{Z}$. -/
theorem isIntegral_int_zpow_fundUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) (n : ℤ) :
    IsIntegral ℤ (fundUnit d ^ n) :=
  isIntegral_int_zpow_of_inv (isIntegral_int_fundUnit (by omega))
    (isIntegral_int_inv_fundUnit hd hsq) n

/-- For nonsquare $d \ge 2$, `Pell.fundUnit` is a unit in `integralClosure ℤ ℝ`. -/
theorem isUnit_integralClosure_fundUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    IsUnit (⟨fundUnit d, isIntegral_int_fundUnit (by omega)⟩ : integralClosure ℤ ℝ) :=
  isUnit_integralClosure_of_quadratic_unit (fundSign_eq_one_or_neg_one hd hsq)
    (fundUnit_poly_intCast (by omega))

/-- For nonsquare $d \ge 2$, $[\mathbb{Q}(\delta(d)) : \mathbb{Q}] = 2$. -/
theorem finrank_adjoin_fundUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    Module.finrank ℚ ℚ⟮fundUnit d⟯ = 2 :=
  finrank_adjoin_of_quadratic_unit (fundUnit_poly_intCast (by omega)) (irrational_fundUnit hd hsq)

/-- Weil height $h(\delta(d)) = \frac{1}{2} \log \delta(d)$ of `Pell.fundUnit` for nonsquare
$d \ge 2$. -/
theorem absLogHeight₁_fundUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    absLogHeight₁ (fundUnit d) = Real.log (fundUnit d) / 2 :=
  absLogHeight₁_of_quadratic_unit (one_lt_fundUnit hd hsq) (fundSign_eq_one_or_neg_one hd hsq)
    (fundUnit_poly_intCast (by omega)) (irrational_fundUnit hd hsq)

private lemma goldenRatio_poly_intCast :
    Real.goldenRatio ^ 2 - ((1 : ℤ) : ℝ) * Real.goldenRatio + ((-1 : ℤ) : ℝ) = 0 := by
  push_cast; linarith [Real.goldenRatio_sq]

/-- The golden ratio $\varphi = (1 + \sqrt{5})/2$ is integral over $\mathbb{Z}$. -/
theorem isIntegral_int_goldenRatio : IsIntegral ℤ Real.goldenRatio :=
  isIntegral_int_of_quadratic_unit goldenRatio_poly_intCast

/-- The inverse $\varphi^{-1}$ of `Real.goldenRatio` is integral over $\mathbb{Z}$. -/
theorem isIntegral_int_inv_goldenRatio : IsIntegral ℤ Real.goldenRatio⁻¹ :=
  isIntegral_int_inv_of_quadratic_unit (Or.inr rfl) goldenRatio_poly_intCast

/-- Every integer power $\varphi^n$ ($n \in \mathbb{Z}$) is integral over $\mathbb{Z}$. -/
theorem isIntegral_int_zpow_goldenRatio (n : ℤ) : IsIntegral ℤ (Real.goldenRatio ^ n) :=
  isIntegral_int_zpow_of_inv isIntegral_int_goldenRatio isIntegral_int_inv_goldenRatio n

/-- The golden ratio `Real.goldenRatio` is a unit in `integralClosure ℤ ℝ`. -/
theorem isUnit_integralClosure_goldenRatio :
    IsUnit (⟨Real.goldenRatio, isIntegral_int_goldenRatio⟩ : integralClosure ℤ ℝ) :=
  isUnit_integralClosure_of_quadratic_unit (Or.inr rfl) goldenRatio_poly_intCast

private lemma not_isIntegral_int_inv_intCast {m : ℤ} (hm : 1 < |m|) :
    ¬ IsIntegral ℤ ((m : ℝ)⁻¹) := by
  intro hint
  have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
  have hrat : ((m : ℝ)⁻¹) = algebraMap ℚ ℝ ((m : ℚ)⁻¹) := by simp
  rw [hrat, isIntegral_algebraMap_iff] at hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hmul : (z : ℚ) * (m : ℚ) = 1 := by
    rw [show (z : ℚ) = algebraMap ℤ ℚ z from rfl, hz,
      inv_mul_cancel₀ (by exact_mod_cast hm0)]
  have hmulZ : z * m = 1 := by exact_mod_cast hmul
  have habs1 : |m| = 1 := by
    have h1 := congr_arg abs hmulZ
    rw [abs_mul, abs_one] at h1
    exact Int.eq_one_of_mul_eq_one_left (abs_nonneg m) h1
  omega

/-- No product $\delta(d)^a \varphi^b$ ($a, b \in \mathbb{Z}$) equals an integer $m \in \mathbb{Z}$
with $|m| > 1$ when $d \ge 2$ is nonsquare. -/
theorem fundUnit_zpow_mul_goldenRatio_zpow_ne_intCast {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d)
    (a b : ℤ) {m : ℤ} (hm : 1 < |m|) :
    fundUnit d ^ a * Real.goldenRatio ^ b ≠ (m : ℝ) := by
  intro heq
  refine not_isIntegral_int_inv_intCast hm ?_
  rw [← heq, mul_inv, ← zpow_neg, ← zpow_neg]
  exact (isIntegral_int_zpow_fundUnit hd hsq (-a)).mul (isIntegral_int_zpow_goldenRatio (-b))

/-- The quadratic field $\mathbb{Q}(\varphi)$ has degree $2$ over $\mathbb{Q}$. -/
theorem finrank_adjoin_goldenRatio : Module.finrank ℚ ℚ⟮Real.goldenRatio⟯ = 2 :=
  finrank_adjoin_of_quadratic_unit goldenRatio_poly_intCast Real.goldenRatio_irrational

/-- Absolute logarithmic Weil height $h(\varphi) = \frac{1}{2} \log \varphi$. -/
theorem absLogHeight₁_goldenRatio :
    absLogHeight₁ Real.goldenRatio = Real.log Real.goldenRatio / 2 :=
  absLogHeight₁_of_quadratic_unit Real.one_lt_goldenRatio (Or.inr rfl) goldenRatio_poly_intCast
    Real.goldenRatio_irrational

/-- For nonsquare $d \ge 2$, the biquadratic compositum $\mathbb{Q}(\delta(d), \varphi)$ has degree
$[\mathbb{Q}(\delta(d), \varphi) : \mathbb{Q}] \le 4$. -/
theorem finrank_adjoin_fundUnit_goldenRatio_le_four {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    Module.finrank ℚ ℚ⟮fundUnit d, Real.goldenRatio⟯ ≤ 4 := by
  have hsup : ℚ⟮fundUnit d, Real.goldenRatio⟯ =
      ℚ⟮fundUnit d⟯ ⊔ ℚ⟮Real.goldenRatio⟯ := by
    rw [← Set.singleton_union, adjoin_union]
  rw [hsup]
  calc Module.finrank ℚ ↥(ℚ⟮fundUnit d⟯ ⊔ ℚ⟮Real.goldenRatio⟯)
      ≤ Module.finrank ℚ ℚ⟮fundUnit d⟯ * Module.finrank ℚ ℚ⟮Real.goldenRatio⟯ :=
        IntermediateField.finrank_sup_le _ _
    _ = 2 * 2 := by rw [finrank_adjoin_fundUnit hd hsq, finrank_adjoin_goldenRatio]
    _ = 4 := by norm_num

end QuadraticUnitWeilHeights

section PellFourAndRegulatorBounds

/-- A pair $(m, n) \in \mathbb{N}^2$ is a positive solution to $m^2 - d n^2 = 4$ if $m \ge 1$,
$n \ge 1$, and $m^2 = d n^2 + 4$. -/
def IsPosPellFourSol (d m n : ℕ) : Prop := 1 ≤ m ∧ 1 ≤ n ∧ m ^ 2 = d * n ^ 2 + 4

/-- Decidability of `Pell.IsPosPellFourSol`. -/
instance instDecidableIsPosPellFourSol (d m n : ℕ) : Decidable (IsPosPellFourSol d m n) :=
  inferInstanceAs (Decidable (1 ≤ m ∧ 1 ≤ n ∧ m ^ 2 = d * n ^ 2 + 4))

/-- Characterizing equivalence for `Pell.IsPosPellFourSol`. -/
@[simp, grind =]
lemma isPosPellFourSol_iff {d m n : ℕ} :
    IsPosPellFourSol d m n ↔ 1 ≤ m ∧ 1 ≤ n ∧ m ^ 2 = d * n ^ 2 + 4 := Iff.rfl

private lemma isPosPellFourSol_iff_int {d m n : ℕ} :
    IsPosPellFourSol d m n ↔
      1 ≤ m ∧ 1 ≤ n ∧ (m : ℤ) ^ 2 - (d : ℤ) * (n : ℤ) ^ 2 = 4 := by
  rw [isPosPellFourSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← Nat.cast_inj (R := ℤ)]; push_cast; omega

/-- A pair $(m, n) \in \mathbb{N}^2$ is a positive solution to $m^2 - d n^2 = -4$ if $m \ge 1$,
$n \ge 1$, and $m^2 + 4 = d n^2$. -/
def IsNegPellFourSol (d m n : ℕ) : Prop := 1 ≤ m ∧ 1 ≤ n ∧ m ^ 2 + 4 = d * n ^ 2

/-- Decidability of `Pell.IsNegPellFourSol`. -/
instance instDecidableIsNegPellFourSol (d m n : ℕ) : Decidable (IsNegPellFourSol d m n) :=
  inferInstanceAs (Decidable (1 ≤ m ∧ 1 ≤ n ∧ m ^ 2 + 4 = d * n ^ 2))

/-- Characterizing equivalence for `Pell.IsNegPellFourSol`. -/
@[simp, grind =]
lemma isNegPellFourSol_iff {d m n : ℕ} :
    IsNegPellFourSol d m n ↔ 1 ≤ m ∧ 1 ≤ n ∧ m ^ 2 + 4 = d * n ^ 2 := Iff.rfl

/-- A pair $(m, n) \in \mathbb{N}^2$ is a positive solution to $m^2 - d n^2 = \pm 4$ if either
`Pell.IsPosPellFourSol` or `Pell.IsNegPellFourSol` holds. -/
def IsPellFourSol (d m n : ℕ) : Prop := IsPosPellFourSol d m n ∨ IsNegPellFourSol d m n

/-- Definitional formula for `Pell.IsPellFourSol`. -/
lemma isPellFourSol_def (d m n : ℕ) :
    IsPellFourSol d m n ↔ IsPosPellFourSol d m n ∨ IsNegPellFourSol d m n := Iff.rfl

/-- Decidability of `Pell.IsPellFourSol`. -/
instance instDecidableIsPellFourSol (d m n : ℕ) : Decidable (IsPellFourSol d m n) :=
  inferInstanceAs (Decidable (IsPosPellFourSol d m n ∨ IsNegPellFourSol d m n))

/-- Expanded coordinate characterization of `Pell.IsPellFourSol`. -/
@[simp, grind =]
lemma isPellFourSol_iff {d m n : ℕ} :
    IsPellFourSol d m n ↔
      (1 ≤ m ∧ 1 ≤ n ∧ m ^ 2 = d * n ^ 2 + 4) ∨
        (1 ≤ m ∧ 1 ≤ n ∧ m ^ 2 + 4 = d * n ^ 2) := Iff.rfl

/-- Every positive $+4$ Pell solution is a $\pm 4$ Pell solution. -/
lemma IsPosPellFourSol.isPellFourSol {d m n : ℕ} (h : IsPosPellFourSol d m n) :
    IsPellFourSol d m n := Or.inl h

/-- Every positive $-4$ Pell solution is a $\pm 4$ Pell solution. -/
lemma IsNegPellFourSol.isPellFourSol {d m n : ℕ} (h : IsNegPellFourSol d m n) :
    IsPellFourSol d m n := Or.inr h

/-- Every $\pm 4$ Pell solution $(m, n)$ has $1 \le m$. -/
lemma IsPellFourSol.one_le_left {d m n : ℕ} (h : IsPellFourSol d m n) : 1 ≤ m := by
  rcases h with h | h <;> exact h.1

/-- Every $\pm 4$ Pell solution $(m, n)$ has $1 \le n$. -/
lemma IsPellFourSol.one_le_right {d m n : ℕ} (h : IsPellFourSol d m n) : 1 ≤ n := by
  rcases h with h | h <;> exact h.2.1

/-- Positive witness for `Pell.IsPosPellFourSol`: $(6, 4)$ solves $m^2 - 2 n^2 = 4$. -/
lemma exists_isPosPellFourSol : ∃ d m n : ℕ, m ≠ n ∧ IsPosPellFourSol d m n :=
  ⟨2, 6, 4, by decide, by decide⟩

/-- Negative witness for `Pell.IsPosPellFourSol`. -/
lemma exists_not_isPosPellFourSol : ∃ d m n : ℕ, ¬ IsPosPellFourSol d m n :=
  ⟨2, 0, 1, by decide⟩

/-- Positive witness for `Pell.IsNegPellFourSol`: $(4, 2)$ solves $m^2 - 5 n^2 = -4$. -/
lemma exists_isNegPellFourSol : ∃ d m n : ℕ, m ≠ n ∧ IsNegPellFourSol d m n :=
  ⟨5, 4, 2, by decide, by decide⟩

/-- Negative witness for `Pell.IsNegPellFourSol`. -/
lemma exists_not_isNegPellFourSol : ∃ d m n : ℕ, ¬ IsNegPellFourSol d m n :=
  ⟨5, 0, 1, by decide⟩

/-- Positive witness for `Pell.IsPellFourSol`: $(4, 2)$ solves $m^2 - 5 n^2 = -4$. -/
lemma exists_isPellFourSol : ∃ d m n : ℕ, m ≠ n ∧ IsPellFourSol d m n :=
  ⟨5, 4, 2, by decide, by decide⟩

/-- Negative witness for `Pell.IsPellFourSol`. -/
lemma exists_not_isPellFourSol : ∃ d m n : ℕ, ¬ IsPellFourSol d m n := ⟨5, 0, 1, by decide⟩

private lemma two_le_of_not_isSquare_nat {d : ℕ} (hd : ¬ IsSquare d) : 2 ≤ d := by
  by_contra! hlt
  interval_cases d <;> [exact hd ⟨0, by ring⟩; exact hd ⟨1, by ring⟩]

private lemma not_isSquare_of_isFundamentalDiscr_nat {d : ℕ} (hd : (d : ℤ).IsFundamentalDiscr)
    (hd1 : d ≠ 1) : ¬ IsSquare d := by
  rintro ⟨k, rfl⟩
  exact Int.IsFundamentalDiscr.not_isSquare_rat hd (by omega) ⟨(k : ℚ), by push_cast; rfl⟩

/-- Every nonsquare $d \in \mathbb{N}$ admits a positive solution $(m, n)$ to $m^2 - d n^2 = 4$. -/
theorem exists_isPosPellFourSol_of_not_isSquare {d : ℕ} (hd : ¬ IsSquare d) :
    ∃ m n : ℕ, IsPosPellFourSol d m n := by
  have hd2 : 2 ≤ d := two_le_of_not_isSquare_nat hd
  have hd_pos : (0 : ℤ) < (d : ℤ) := by positivity
  obtain ⟨x, y, hxy, hy0⟩ := exists_of_not_isSquare hd_pos (mt Int.isSquare_natCast_iff.mp hd)
  have hx0 : x ≠ 0 := by rintro rfl; linarith [mul_pos hd_pos (sq_pos_of_ne_zero hy0)]
  refine ⟨2 * x.natAbs, 2 * y.natAbs, isPosPellFourSol_iff_int.mpr ⟨by omega, by omega, ?_⟩⟩
  calc (((2 * x.natAbs : ℕ) : ℤ)) ^ 2 - (d : ℤ) * (((2 * y.natAbs : ℕ) : ℤ)) ^ 2
      = 4 * (((x.natAbs : ℕ) : ℤ) ^ 2 - (d : ℤ) * ((y.natAbs : ℕ) : ℤ) ^ 2) := by
          push_cast; ring
    _ = 4 * (x ^ 2 - (d : ℤ) * y ^ 2) := by rw [Int.natAbs_sq x, Int.natAbs_sq y]
    _ = 4 := by rw [hxy, mul_one]

/-- Every nonsquare $d \in \mathbb{N}$ admits a positive solution to $m^2 - d n^2 = \pm 4$. -/
theorem exists_isPellFourSol_of_not_isSquare {d : ℕ} (hd : ¬ IsSquare d) :
    ∃ m n : ℕ, IsPellFourSol d m n :=
  let ⟨m, n, hmn⟩ := exists_isPosPellFourSol_of_not_isSquare hd; ⟨m, n, hmn.isPellFourSol⟩

/-- Every fundamental discriminant $(d : \mathbb{Z})$ with $d \ne 1$ admits a positive solution
$(m, n)$ to $m^2 - d n^2 = \pm 4$. -/
theorem exists_isPellFourSol_of_isFundamentalDiscr {d : ℕ} (hd : (d : ℤ).IsFundamentalDiscr)
    (hd1 : d ≠ 1) : ∃ m n : ℕ, IsPellFourSol d m n :=
  exists_isPellFourSol_of_not_isSquare (not_isSquare_of_isFundamentalDiscr_nat hd hd1)

/-- Minimal positive $m$-coordinate $a_d$ of a solution $(m, n)$ to $m^2 - d n^2 = \pm 4$
(defaulting to $0$ when no solution exists). -/
noncomputable def minPellFourM (d : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ n : ℕ, IsPellFourSol d m n}

/-- Minimal positive $n$-coordinate $b_d$ solving $(a_d)^2 - d n^2 = \pm 4$ where
$a_d = \mathrm{minPellFourM}(d)$ (defaulting to $0$ when no solution exists). -/
noncomputable def minPellFourN (d : ℕ) : ℕ :=
  sInf {n : ℕ | IsPellFourSol d (minPellFourM d) n}

/-- Definitional formula for `Pell.minPellFourM`. -/
lemma minPellFourM_def (d : ℕ) :
    minPellFourM d = sInf {m : ℕ | ∃ n : ℕ, IsPellFourSol d m n} := rfl

/-- Definitional formula for `Pell.minPellFourN`. -/
lemma minPellFourN_def (d : ℕ) :
    minPellFourN d = sInf {n : ℕ | IsPellFourSol d (minPellFourM d) n} := rfl

/-- At $d = 0$, the minimal $\pm 4$ Pell $m$-coordinate `Pell.minPellFourM 0` equals $2$. -/
@[simp, grind =]
lemma minPellFourM_zero : minPellFourM 0 = 2 := by
  rw [minPellFourM_def]
  have hmem : (2 : ℕ) ∈ {m : ℕ | ∃ n : ℕ, IsPellFourSol 0 m n} :=
    ⟨1, Or.inl ⟨by decide, by decide⟩⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨n, hn⟩ := Nat.sInf_mem ⟨2, hmem⟩
  rcases hn with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> nlinarith

/-- At $d = 0$, the minimal $\pm 4$ Pell $n$-coordinate `Pell.minPellFourN 0` equals $1$. -/
@[simp, grind =]
lemma minPellFourN_zero : minPellFourN 0 = 1 := by
  rw [minPellFourN_def, minPellFourM_zero]
  have hmem : (1 : ℕ) ∈ {n : ℕ | IsPellFourSol 0 2 n} := Or.inl ⟨by decide, by decide⟩
  exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).one_le_right

/-- For nonsquare $d$, `(minPellFourM d, minPellFourN d)` solves $m^2 - d n^2 = \pm 4$. -/
theorem isPellFourSol_minPellFour_of_not_isSquare {d : ℕ} (hd : ¬ IsSquare d) :
    IsPellFourSol d (minPellFourM d) (minPellFourN d) := by
  obtain ⟨m, n, hmn⟩ := exists_isPellFourSol_of_not_isSquare hd
  have hneM : {m' : ℕ | ∃ n' : ℕ, IsPellFourSol d m' n'}.Nonempty := ⟨m, n, hmn⟩
  obtain ⟨n', hn'⟩ : minPellFourM d ∈ {m' : ℕ | ∃ n' : ℕ, IsPellFourSol d m' n'} := by
    rw [minPellFourM_def]; exact Nat.sInf_mem hneM
  have hneN : {n'' : ℕ | IsPellFourSol d (minPellFourM d) n''}.Nonempty := ⟨n', hn'⟩
  rw [minPellFourN_def]
  exact Nat.sInf_mem hneN

/-- For nonsquare $d \in \mathbb{N}$, `1 ≤ minPellFourM d`. -/
theorem one_le_minPellFourM_of_not_isSquare {d : ℕ} (hd : ¬ IsSquare d) : 1 ≤ minPellFourM d :=
  (isPellFourSol_minPellFour_of_not_isSquare hd).one_le_left

/-- For nonsquare $d \in \mathbb{N}$, `1 ≤ minPellFourN d`. -/
theorem one_le_minPellFourN_of_not_isSquare {d : ℕ} (hd : ¬ IsSquare d) : 1 ≤ minPellFourN d :=
  (isPellFourSol_minPellFour_of_not_isSquare hd).one_le_right

/-- Real quadratic order fundamental unit $\varepsilon_d = (a_d + b_d \sqrt{d}) / 2 \in \mathbb{R}$
associated with `(minPellFourM d, minPellFourN d)`. -/
noncomputable def quadraticFundamentalUnit (d : ℕ) : ℝ :=
  ((minPellFourM d : ℝ) + (minPellFourN d : ℝ) * Real.sqrt (d : ℝ)) / 2

/-- Definitional formula for `Pell.quadraticFundamentalUnit`. -/
lemma quadraticFundamentalUnit_def (d : ℕ) :
    quadraticFundamentalUnit d =
      ((minPellFourM d : ℝ) + (minPellFourN d : ℝ) * Real.sqrt (d : ℝ)) / 2 := rfl

/-- At $d = 0$, `Pell.quadraticFundamentalUnit 0` equals $1$. -/
@[simp, grind =]
lemma quadraticFundamentalUnit_zero : quadraticFundamentalUnit 0 = 1 := by
  simp [quadraticFundamentalUnit_def]

/-- Real quadratic regulator $R_d = \log \varepsilon_d \in \mathbb{R}$ associated with $d$. -/
noncomputable def quadraticRegulator (d : ℕ) : ℝ := Real.log (quadraticFundamentalUnit d)

/-- Definitional formula for `Pell.quadraticRegulator`. -/
lemma quadraticRegulator_def (d : ℕ) :
    quadraticRegulator d = Real.log (quadraticFundamentalUnit d) := rfl

/-- At $d = 0$, `Pell.quadraticRegulator 0` equals $0$. -/
@[simp, grind =]
lemma quadraticRegulator_zero : quadraticRegulator 0 = 0 := by simp [quadraticRegulator_def]

/-- For every nonsquare $d \in \mathbb{N}$, $\sqrt{d} / 2 < \varepsilon_d$. -/
theorem half_sqrt_lt_quadraticFundamentalUnit {d : ℕ} (hd : ¬ IsSquare d) :
    Real.sqrt d / 2 < quadraticFundamentalUnit d := by
  rw [quadraticFundamentalUnit_def]
  have ha : (1 : ℝ) ≤ minPellFourM d := by exact_mod_cast one_le_minPellFourM_of_not_isSquare hd
  have hb : (1 : ℝ) ≤ minPellFourN d := by exact_mod_cast one_le_minPellFourN_of_not_isSquare hd
  linarith [le_mul_of_one_le_left (Real.sqrt_nonneg d) hb]

/-- For every nonsquare $d \in \mathbb{N}$, $1 < \varepsilon_d$. -/
theorem one_lt_quadraticFundamentalUnit_of_not_isSquare {d : ℕ} (hd : ¬ IsSquare d) :
    1 < quadraticFundamentalUnit d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast two_le_of_not_isSquare_nat hd
  have ha : (1 : ℝ) ≤ minPellFourM d := by exact_mod_cast one_le_minPellFourM_of_not_isSquare hd
  have hb : (1 : ℝ) ≤ minPellFourN d := by exact_mod_cast one_le_minPellFourN_of_not_isSquare hd
  have hsqrt : (1 : ℝ) < Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [quadraticFundamentalUnit_def]
  linarith [le_mul_of_one_le_left (Real.sqrt_nonneg d) hb]

/-- For every nonsquare $d \in \mathbb{N}$, the regulator $R_d$ is strictly positive. -/
theorem quadraticRegulator_pos_of_not_isSquare {d : ℕ} (hd : ¬ IsSquare d) :
    0 < quadraticRegulator d :=
  Real.log_pos (one_lt_quadraticFundamentalUnit_of_not_isSquare hd)

/-- Strict lower bound $R_d > \frac{1}{2} \log d - \log 2$ for nonsquare $d \in \mathbb{N}$. -/
theorem half_log_sub_log_two_lt_quadraticRegulator {d : ℕ} (hd : ¬ IsSquare d) :
    (1 / 2 : ℝ) * Real.log d - Real.log 2 < quadraticRegulator d := by
  rw [quadraticRegulator_def]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast two_le_of_not_isSquare_nat hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hlt := Real.log_lt_log (by positivity) (half_sqrt_lt_quadraticFundamentalUnit hd)
  rw [Real.log_div (Real.sqrt_pos.mpr hd_pos).ne' (by norm_num), Real.log_sqrt hd_pos.le] at hlt
  linarith

/-- For every fundamental discriminant $d > 1$, $R_d > \frac{1}{2} \log d - \log 2$. -/
theorem half_log_sub_log_two_lt_quadraticRegulator_of_isFundamentalDiscr {d : ℕ}
    (hd1 : 1 < d) (hfund : (d : ℤ).IsFundamentalDiscr) :
    (1 / 2 : ℝ) * Real.log d - Real.log 2 < quadraticRegulator d :=
  half_log_sub_log_two_lt_quadraticRegulator
    (not_isSquare_of_isFundamentalDiscr_nat hfund (by omega))

/-- Factored universal lower bound
$\left(\frac{1}{2} - \frac{\log 2}{\log d}\right) \log d < R_d$ for nonsquare $d \in \mathbb{N}$. -/
theorem half_sub_log_two_div_log_lt_quadraticRegulator {d : ℕ} (hd : ¬ IsSquare d) :
    (1 / 2 - Real.log 2 / Real.log (d : ℝ)) * Real.log (d : ℝ) < quadraticRegulator d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast two_le_of_not_isSquare_nat hd
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  rw [sub_mul, div_mul_cancel₀ _ hlog.ne']
  exact half_log_sub_log_two_lt_quadraticRegulator hd

/-- Factored lower bound $\left(\frac{1}{2} - \frac{\log 2}{\log d}\right) \log d < R_d$ for
fundamental discriminants $d > 1$. -/
theorem half_sub_log_two_div_log_lt_quadraticRegulator_of_isFundamentalDiscr {d : ℕ}
    (hd1 : 1 < d) (hfund : (d : ℤ).IsFundamentalDiscr) :
    (1 / 2 - Real.log 2 / Real.log (d : ℝ)) * Real.log (d : ℝ) < quadraticRegulator d :=
  half_sub_log_two_div_log_lt_quadraticRegulator
    (not_isSquare_of_isFundamentalDiscr_nat hfund (by omega))

/-- Uniform regulator lower bound $R_d \ge (1 / 2 - \varepsilon) \log d$ for $\varepsilon > 0$ and
nonsquare $d \in \mathbb{N}$ with $(d : \mathbb{R}) \ge 2^{1 / \varepsilon}$. -/
theorem quadraticRegulator_ge_half_sub_mul_log {d : ℕ} (hd : ¬ IsSquare d) {ε : ℝ}
    (hε : 0 < ε) (hd_ge : (2 : ℝ) ^ (1 / ε) ≤ (d : ℝ)) :
    (1 / 2 - ε) * Real.log (d : ℝ) ≤ quadraticRegulator d := by
  have hge := (half_sub_log_two_div_log_lt_quadraticRegulator hd).le
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast two_le_of_not_isSquare_nat hd
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((2 : ℝ) ^ (1 / ε)) ≤ Real.log (d : ℝ) :=
    Real.log_le_log (by positivity) hd_ge
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
  have hlog2 : Real.log 2 ≤ ε * Real.log (d : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le hε.le
    have hcancel : ε * (1 / ε * Real.log 2) = Real.log 2 := by
      rw [← mul_assoc, mul_one_div_cancel hε.ne', one_mul]
    linarith
  have hdiv : Real.log 2 / Real.log (d : ℝ) ≤ ε := (div_le_iff₀ hlog_pos).mpr hlog2
  exact (mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le).trans hge

end PellFourAndRegulatorBounds

end Pell
