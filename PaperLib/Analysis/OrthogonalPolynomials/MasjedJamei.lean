module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Masjed-Jamei Finite Orthogonal Polynomials

This module defines the univariate Masjed-Jamei finite orthogonal polynomials
`PaperLib.Polynomial.masjedJameiN K p s` in `K[X]` over any characteristic-zero field `K` and
parameter `p : K`, and establishes (under standard Lean axioms) their degree properties,
functoriality, reciprocal generalized-Laguerre bridges, real Gamma-ratio expansion, confluent
hypergeometric (`₁F₁`) representations, derivative shift and second-order differential equation,
and finite orthogonality on `(0, ∞)` against `w ^ (-p) * Real.exp (-1 / w)` for `2 * s + 1 < p`,
together with sharpness and explicit witnesses.

## Main definitions

* `PaperLib.Polynomial.masjedJameiN`: the `s`-th Masjed-Jamei finite orthogonal polynomial
  $N_s^{(p)}(X) \in K[X]$ over a characteristic-zero field `K`.

## Main results

* `PaperLib.Polynomial.masjedJameiN_eq_alt_sum`,
  `PaperLib.Polynomial.coeff_masjedJameiN`, `PaperLib.Polynomial.masjedJameiN_zero`,
  `PaperLib.Polynomial.masjedJameiN_one`, `PaperLib.Polynomial.eval_zero_masjedJameiN`,
  `PaperLib.Polynomial.map_masjedJameiN`, `PaperLib.Polynomial.natDegree_masjedJameiN_le`,
  `PaperLib.Polynomial.degree_masjedJameiN_of_choose_ne_zero`,
  `PaperLib.Polynomial.natDegree_masjedJameiN_of_choose_ne_zero`,
  `PaperLib.Polynomial.degree_masjedJameiN_of_gt`,
  `PaperLib.Polynomial.natDegree_masjedJameiN_of_gt`,
  `PaperLib.Polynomial.leadingCoeff_masjedJameiN_of_gt`:
  closed-form coefficients, degree API, and functoriality.
* `PaperLib.Polynomial.eval_masjedJameiN_eq_genLaguerre_inv`,
  `PaperLib.Polynomial.eval_genLaguerre_eq_masjedJameiN_inv`,
  `PaperLib.Polynomial.eval_masjedJameiN_eq_gamma_sum`,
  `PaperLib.Polynomial.eval_masjedJameiN_complex_eq_kummerM`,
  `PaperLib.Polynomial.eval_masjedJameiN_eq_kummerM`,
  `PaperLib.Polynomial.eval_masjedJameiN_eq_kummerM_of_gt`:
  reciprocal generalized-Laguerre, Gamma-ratio, and confluent hypergeometric representations.
* `PaperLib.Polynomial.derivative_masjedJameiN_succ`,
  `PaperLib.Polynomial.derivative_masjedJameiN`,
  `PaperLib.Polynomial.deriv_eval_masjedJameiN`, `PaperLib.Polynomial.masjedJameiN_ode`,
  `PaperLib.Polynomial.ode_eval_masjedJameiN`: derivative shift and second-order ODE.
* `PaperLib.Polynomial.integrableOn_masjedJameiN_mul`,
  `PaperLib.Polynomial.integral_masjedJameiN_mul`,
  `PaperLib.Polynomial.not_integrableOn_masjedJameiN_sq_of_le`,
  `PaperLib.Polynomial.not_integrableOn_masjedJameiN_zero_of_le_one`,
  `PaperLib.Polynomial.integral_masjedJameiN_one_zero_at_two`:
  finite `L²` orthogonality on `(0, ∞)`, threshold sharpness, and sub-threshold counterexample.

## References

* M. Masjed-Jamei, *Three finite classes of hypergeometric orthogonal polynomials and their
  application in functions approximation*, Integral Transforms and Special Functions 13(2)
  (2002), 169–190, `doi:10.1080/10652460212898`.
* R. Koekoek, P. A. Lesky, and R. F. Swarttouw, *Hypergeometric Orthogonal Polynomials and
  Their q-Analogues*, Springer, 2010, `doi:10.1007/978-3-642-05014-5`.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, `doi:10.1017/cbo9781107325982`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace PaperLib.Polynomial

section Helpers

private lemma negOnePow_sub_eq_mul {K : Type*} [Ring K] {s k : ℕ} (hk : k ≤ s) :
    (-1 : K) ^ (s - k) = (-1 : K) ^ s * (-1 : K) ^ k := by
  nth_rw 2 [← Nat.sub_add_cancel hk]
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma factorial_mul_choose_eq_ascPochhammer {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_neg_natCast_eq {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hk : k ≤ n) :
    (ascPochhammer K k).eval (-(n : K)) =
      (-1 : K) ^ k * ((n ! : K) / ((n - k)! : K)) := by
  induction k with
  | zero => simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  | succ j ih =>
    have hjn : j ≤ n := Nat.le_of_succ_le hk
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    have hfac_ne : ((n - (j + 1))! : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (n - (j + 1)).factorial_ne_zero
    have hnj_ne : ((n - j : ℕ) : K) ≠ 0 := by
      have hpos : 0 < n - j := by omega
      exact_mod_cast hpos.ne'
    rw [ascPochhammer_succ_eval, ih hjn, pow_succ]
    have hfac : ((n - j)! : K) = ((n - j : ℕ) : K) * ((n - (j + 1))! : K) := by
      rw [hsub, Nat.factorial_succ]; push_cast; ring
    have hcast : -((n : K)) + (j : K) = -((n - j : ℕ) : K) := by
      rw [Nat.cast_sub hjn]; ring
    rw [hfac, hcast]
    field_simp [hfac_ne, hnj_ne]

private lemma ascPochhammer_eval_mul_split {K : Type*} [Field K]
    (c : K) {n k : ℕ} (hk : k ≤ n) :
    (ascPochhammer K n).eval c =
      (ascPochhammer K k).eval c * (ascPochhammer K (n - k)).eval (c + k) := by
  have hmul := (congrArg (eval c) (ascPochhammer_mul K k (n - k))).symm
  rwa [eval_mul, show (X + (k : K[X])) = (X + (k : ℕ[X])).map (algebraMap ℕ K) by simp,
    ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast, Nat.add_sub_of_le hk] at hmul

private lemma ring_choose_succ_mul_eq {K : Type*} [Field K] [CharZero K] (r : K) (m : ℕ) :
    ((m : K) + 1) * Ring.choose r (m + 1) = (r - m) * Ring.choose r m := by
  have h := Ring.choose_smul_choose r (show m ≤ m + 1 from Nat.le_succ m)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  linear_combination h

private lemma mul_ring_choose_eq_mul_pred {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose (a + 1) (k + 1) = (a + 1) * Ring.choose a k := by
  have h := Ring.choose_smul_choose (a + 1) (show 1 ≤ k + 1 from Nat.succ_le_succ k.zero_le)
  rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul, Nat.add_sub_cancel,
    Nat.cast_one, add_sub_cancel_right] at h
  push_cast at h
  exact h

private lemma gamma_add_nat_eq_factorial_mul_choose {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + m) = (m ! : ℝ) * Ring.choose (x + m - 1) m * Real.Gamma x := by
  have hne : ∀ k : ℕ, x ≠ -(k : ℝ) := fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 := factorial_mul_choose_eq_ascPochhammer x m
  have h2 := Real.Gamma_add_nat_div_Gamma_eq x hne (n := m)
  rw [← h1] at h2
  have hΓ : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  rw [div_eq_iff hΓ] at h2
  exact h2

end Helpers

/-! ### Section 1: Definition, Coefficients, Degree, and Functoriality -/

section Algebraic

variable (K : Type*) [Field K] [CharZero K]

/-- The `s`-th Masjed-Jamei finite orthogonal polynomial $N_s^{(p)}(X) \in K[X]$ over a
characteristic-zero field `K` with parameter `p : K`. -/
@[expose]
def masjedJameiN (p : K) (s : ℕ) : K[X] :=
  ∑ k ∈ range (s + 1),
    C ((-1 : K) ^ (s - k) * (k ! : K) * Ring.choose (p - (s : K) - 1) k * (s.choose k : K)) *
      X ^ k

/-- Alternating-variable series form of `PaperLib.Polynomial.masjedJameiN`:
`N_s^{(p)}(X) = (-1) ^ s * ∑ k ≤ s, k! * choose (p - s - 1) k * choose s (s - k) * (-X) ^ k`. -/
theorem masjedJameiN_eq_alt_sum (p : K) (s : ℕ) :
    masjedJameiN K p s =
      C ((-1 : K) ^ s) *
        ∑ k ∈ range (s + 1),
          C ((k ! : K) * Ring.choose (p - (s : K) - 1) k * (s.choose (s - k) : K)) *
            (-X) ^ k := by
  rw [masjedJameiN, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hnegX : (-X : K[X]) ^ k = C ((-1 : K) ^ k) * X ^ k := by
    rw [neg_pow, map_pow, map_neg, map_one]
  rw [hnegX, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, Nat.choose_symm hks,
    negOnePow_sub_eq_mul hks]
  congr 2
  ring

/-- Closed-form `k`-th coefficient of `PaperLib.Polynomial.masjedJameiN`. -/
@[simp, grind =]
theorem coeff_masjedJameiN (p : K) (s k : ℕ) :
    (masjedJameiN K p s).coeff k =
      if k ≤ s then
        (-1 : K) ^ (s - k) * (k ! : K) * Ring.choose (p - (s : K) - 1) k * (s.choose k : K)
      else 0 := by
  rw [masjedJameiN, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ s
  · rw [ite_eq_left hk, sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk.symm]
    · intro hnot
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · rw [ite_eq_right hk]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := by
      have := mem_range.mp hj
      omega
    simp [hjk]

/-- The degree-`0` Masjed-Jamei polynomial is `1`. -/
@[simp, grind =]
theorem masjedJameiN_zero (p : K) : masjedJameiN K p 0 = 1 := by
  rw [masjedJameiN, range_one, sum_singleton]
  simp

/-- The degree-`1` Masjed-Jamei polynomial is `C (p - 2) * X - 1`. -/
theorem masjedJameiN_one (p : K) : masjedJameiN K p 1 = C (p - 2) * X - 1 := by
  rw [masjedJameiN, sum_range_succ, sum_range_one]
  simp only [Nat.cast_one, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul,
    Nat.factorial_zero, Nat.factorial_one, Ring.choose_zero_right, Ring.choose_one_right,
    Nat.choose_zero_right, Nat.choose_self, map_neg, map_one]
  rw [show p - (1 : K) - 1 = p - 2 by ring]
  ring

/-- Constant-term evaluation `(masjedJameiN K p s).eval 0 = (-1 : K) ^ s`. -/
@[simp]
theorem eval_zero_masjedJameiN (p : K) (s : ℕ) :
    (masjedJameiN K p s).eval 0 = (-1 : K) ^ s := by
  rw [← coeff_zero_eq_eval_zero, coeff_masjedJameiN]
  simp

/-- Upper degree bound `(masjedJameiN K p s).natDegree ≤ s`. -/
theorem natDegree_masjedJameiN_le (p : K) (s : ℕ) : (masjedJameiN K p s).natDegree ≤ s :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_masjedJameiN, ite_eq_right (not_le.mpr hk)]

/-- Exact degree of `masjedJameiN K p s` in `WithBot ℕ` when the top binomial coefficient
`Ring.choose (p - (s : K) - 1) s` is nonzero. -/
theorem degree_masjedJameiN_of_choose_ne_zero {p : K} {s : ℕ}
    (hp : Ring.choose (p - (s : K) - 1) s ≠ 0) :
    (masjedJameiN K p s).degree = s := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · rw [degree_le_iff_coeff_zero]
    intro k hk
    norm_cast at hk
    rw [coeff_masjedJameiN, ite_eq_right (not_le.mpr hk)]
  · rw [coeff_masjedJameiN, ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_mul,
      Nat.choose_self, Nat.cast_one, mul_one]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr s.factorial_ne_zero) hp

/-- Exact natural degree of `masjedJameiN K p s` when `Ring.choose (p - (s : K) - 1) s ≠ 0`. -/
theorem natDegree_masjedJameiN_of_choose_ne_zero {p : K} {s : ℕ}
    (hp : Ring.choose (p - (s : K) - 1) s ≠ 0) :
    (masjedJameiN K p s).natDegree = s :=
  natDegree_eq_of_degree_eq_some (degree_masjedJameiN_of_choose_ne_zero K hp)

end Algebraic

/-- Functoriality of `PaperLib.Polynomial.masjedJameiN` under ring homomorphisms between
characteristic-zero fields. -/
@[simp]
theorem map_masjedJameiN {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (p : K) (s : ℕ) :
    (masjedJameiN K p s).map f = masjedJameiN L (f p) s := by
  ext k
  rw [coeff_map, coeff_masjedJameiN, coeff_masjedJameiN]
  by_cases hk : k ≤ s
  · rw [ite_eq_left hk, ite_eq_left hk, map_mul, map_mul, map_mul, map_pow, map_neg, map_one,
      map_natCast, Ring.map_choose, map_sub, map_sub, map_natCast, map_one, map_natCast]
  · rw [ite_eq_right hk, ite_eq_right hk, map_zero]

section RealDegree

private lemma ring_choose_masjed_pos {p : ℝ} {s : ℕ} (hp : 2 * (s : ℝ) < p) :
    0 < Ring.choose (p - (s : ℝ) - 1) s := by
  have h := ring_choose_add_sub_one_pos (r := p - 2 * (s : ℝ)) (by linarith) s
  rwa [show (s : ℝ) + (p - 2 * (s : ℝ)) - 1 = p - (s : ℝ) - 1 by ring] at h

/-- Exact degree of `masjedJameiN ℝ p s` in `WithBot ℕ` for `2 * (s : ℝ) < p`. -/
theorem degree_masjedJameiN_of_gt {p : ℝ} {s : ℕ} (hp : 2 * (s : ℝ) < p) :
    (masjedJameiN ℝ p s).degree = s :=
  degree_masjedJameiN_of_choose_ne_zero ℝ (ring_choose_masjed_pos hp).ne'

/-- Exact natural degree of `masjedJameiN ℝ p s` for `2 * (s : ℝ) < p`. -/
theorem natDegree_masjedJameiN_of_gt {p : ℝ} {s : ℕ} (hp : 2 * (s : ℝ) < p) :
    (masjedJameiN ℝ p s).natDegree = s :=
  natDegree_masjedJameiN_of_choose_ne_zero ℝ (ring_choose_masjed_pos hp).ne'

/-- Leading coefficient of `masjedJameiN ℝ p s` for `2 * (s : ℝ) < p`. -/
theorem leadingCoeff_masjedJameiN_of_gt {p : ℝ} {s : ℕ} (hp : 2 * (s : ℝ) < p) :
    (masjedJameiN ℝ p s).leadingCoeff = (s ! : ℝ) * Ring.choose (p - (s : ℝ) - 1) s := by
  rw [leadingCoeff, natDegree_masjedJameiN_of_gt hp, coeff_masjedJameiN, ite_eq_left le_rfl]
  simp

end RealDegree

/-! ### Section 2: Reciprocal Laguerre, Gamma, and Hypergeometric Bridges -/

section SpecialFunctionBridges

section FieldBridges

variable (K : Type*) [Field K] [CharZero K]

/-- Reciprocal generalized-Laguerre bridge: for any nonzero `w : K`,
`(masjedJameiN K p s).eval w = s! * w ^ s * (genLaguerre K (p - 2 * s - 1) s).eval w⁻¹`. -/
theorem eval_masjedJameiN_eq_genLaguerre_inv (p : K) (s : ℕ) {w : K} (hw : w ≠ 0) :
    (masjedJameiN K p s).eval w =
      (s ! : K) * w ^ s * (genLaguerre K (p - 2 * (s : K) - 1) s).eval w⁻¹ := by
  rw [masjedJameiN, genLaguerre_def, eval_finsetSum, eval_finsetSum, mul_sum]
  nth_rw 2 [← sum_range_reflect _ (s + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have href : s + 1 - 1 - k = s - k := by omega
  have hsub : s - (s - k) = k := by omega
  have hbin : (s.choose k : K) * (k ! : K) * ((s - k)! : K) = (s ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hks
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hskf : ((s - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (s - k).factorial_ne_zero
  have harg : p - 2 * (s : K) - 1 + (s : K) = p - (s : K) - 1 := by ring
  simp only [eval_mul, eval_C, eval_pow, eval_X, href, hsub, harg, inv_pow]
  have hwpow : w ^ s * (w ^ (s - k))⁻¹ = w ^ k := by
    rw [← div_eq_mul_inv]
    nth_rw 1 [← Nat.sub_add_cancel hks]
    rw [pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hw)]
  calc (-1 : K) ^ (s - k) * (k ! : K) * Ring.choose (p - (s : K) - 1) k *
        (s.choose k : K) * w ^ k
      = (-1 : K) ^ (s - k) * Ring.choose (p - (s : K) - 1) k *
          ((s.choose k : K) * (k ! : K)) * w ^ k := by ring
    _ = (-1 : K) ^ (s - k) * Ring.choose (p - (s : K) - 1) k *
          ((s ! : K) / ((s - k)! : K)) * (w ^ s * (w ^ (s - k))⁻¹) := by
        rw [← hbin, hwpow]
        field_simp [hskf]
    _ = (s ! : K) * w ^ s *
          ((-1 : K) ^ (s - k) * Ring.choose (p - (s : K) - 1) k / ((s - k)! : K) *
            (w ^ (s - k))⁻¹) := by ring

/-- Inverse reciprocal generalized-Laguerre bridge: for any nonzero `w : K`,
`(genLaguerre K p s).eval w = w ^ s / s! * (masjedJameiN K (p + 2 * s + 1) s).eval w⁻¹`. -/
theorem eval_genLaguerre_eq_masjedJameiN_inv (p : K) (s : ℕ) {w : K} (hw : w ≠ 0) :
    (genLaguerre K p s).eval w =
      w ^ s / (s ! : K) * (masjedJameiN K (p + 2 * (s : K) + 1) s).eval w⁻¹ := by
  have h := eval_masjedJameiN_eq_genLaguerre_inv K (p + 2 * (s : K) + 1) s (inv_ne_zero hw)
  rw [show p + 2 * (s : K) + 1 - 2 * (s : K) - 1 = p by ring, inv_inv] at h
  have hsf : (s ! : K) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have hws : w ^ s ≠ 0 := pow_ne_zero s hw
  rw [h, inv_pow]
  field_simp [hsf, hws]

end FieldBridges

/-- Real Gamma-ratio coefficient expansion of `PaperLib.Polynomial.masjedJameiN` for
`2 * (s : ℝ) < p` and arbitrary `w : ℝ`. -/
theorem eval_masjedJameiN_eq_gamma_sum {p : ℝ} {s : ℕ} (hp : 2 * (s : ℝ) < p) (w : ℝ) :
    (masjedJameiN ℝ p s).eval w =
      Real.Gamma (p - (s : ℝ)) *
        ∑ k ∈ range (s + 1),
          (ascPochhammer ℝ k).eval (-(s : ℝ)) * w ^ (s - k) /
            ((k ! : ℝ) * Real.Gamma (p - 2 * (s : ℝ) + (k : ℝ))) := by
  rw [masjedJameiN, eval_finsetSum, ← sum_range_reflect _ (s + 1), mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have href : s + 1 - 1 - k = s - k := by omega
  have hsub : s - (s - k) = k := by omega
  simp only [eval_mul, eval_C, eval_pow, eval_X, href, hsub]
  have hx : 0 < p - 2 * (s : ℝ) + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hΓ := gamma_add_nat_eq_factorial_mul_choose hx (s - k)
  have harg1 : (p - 2 * (s : ℝ) + (k : ℝ)) + ((s - k : ℕ) : ℝ) = p - (s : ℝ) := by
    rw [Nat.cast_sub hks]; ring
  rw [harg1] at hΓ
  have hbin : (s.choose (s - k) : ℝ) * ((s - k)! : ℝ) * (k ! : ℝ) = (s ! : ℝ) := by
    rw [Nat.choose_symm hks, mul_right_comm]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hks
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hskf : ((s - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (s - k).factorial_ne_zero
  have hΓx : Real.Gamma (p - 2 * (s : ℝ) + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  rw [hΓ, ascPochhammer_neg_natCast_eq hks, ← hbin]
  field_simp [hkf, hskf]
  rw [show p - (s : ℝ) * 2 + (k : ℝ) = p - 2 * (s : ℝ) + (k : ℝ) by ring,
    mul_div_cancel_right₀ _ hΓx]

private lemma kummerM_neg_natCast_eq_sum (s : ℕ) (b z : ℂ) :
    Complex.kummerM (-(s : ℂ)) b z =
      ∑ k ∈ range (s + 1),
        (ascPochhammer ℂ k).eval (-(s : ℂ)) / ((ascPochhammer ℂ k).eval b * (k ! : ℂ)) * z ^ k := by
  rw [Complex.kummerM_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hsk : s < k := by
    simp only [mem_range, not_lt] at hk
    omega
  have hz : (ascPochhammer ℂ k).eval (-(s : ℂ)) = 0 := by
    rw [ascPochhammer_eval_eq_zero_iff]
    exact ⟨s, hsk, by ring⟩
  rw [hz, zero_div, zero_mul]

/-- Complex confluent hypergeometric representation of `PaperLib.Polynomial.masjedJameiN`:
for `p w : ℂ` with `w ≠ 0` and `p - 2 * s + k ≠ 0` for all `k < s`,
`(masjedJameiN ℂ p s).eval w = w ^ s * s! * choose (p - s - 1) s * M(-s, p - 2 * s, 1 / w)`. -/
theorem eval_masjedJameiN_complex_eq_kummerM {p : ℂ} {s : ℕ}
    (hp : ∀ k < s, p - 2 * (s : ℂ) + (k : ℂ) ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    (masjedJameiN ℂ p s).eval w =
      w ^ s * (s ! : ℂ) * Ring.choose (p - (s : ℂ) - 1) s *
        Complex.kummerM (-(s : ℂ)) (p - 2 * (s : ℂ)) (1 / w) := by
  rw [masjedJameiN, eval_finsetSum, ← sum_range_reflect _ (s + 1),
    kummerM_neg_natCast_eq_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have href : s + 1 - 1 - k = s - k := by omega
  have hsub : s - (s - k) = k := by omega
  simp only [eval_mul, eval_C, eval_pow, eval_X, href, hsub]
  set b : ℂ := p - 2 * (s : ℂ)
  have hpoch_s : (s ! : ℂ) * Ring.choose (p - (s : ℂ) - 1) s = (ascPochhammer ℂ s).eval b := by
    rw [show p - (s : ℂ) - 1 = b + (s : ℂ) - 1 by dsimp only [b]; ring]
    exact factorial_mul_choose_eq_ascPochhammer b s
  have hpoch_sk : ((s - k)! : ℂ) * Ring.choose (p - (s : ℂ) - 1) (s - k) =
      (ascPochhammer ℂ (s - k)).eval (b + (k : ℂ)) := by
    rw [show p - (s : ℂ) - 1 = (b + (k : ℂ)) + ((s - k : ℕ) : ℂ) - 1 by
      rw [Nat.cast_sub hks]; dsimp only [b]; ring]
    exact factorial_mul_choose_eq_ascPochhammer (b + (k : ℂ)) (s - k)
  have hpoch_k : (ascPochhammer ℂ k).eval b ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, hjk, hj⟩
    exact hp j (hjk.trans_le hks) (by dsimp only [b] at hj; linear_combination hj)
  have hsplit := ascPochhammer_eval_mul_split b hks
  have hbin : (s.choose (s - k) : ℂ) * ((s - k)! : ℂ) * (k ! : ℂ) = (s ! : ℂ) := by
    rw [Nat.choose_symm hks, mul_right_comm]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hks
  have hwpow : w ^ s * (1 / w) ^ k = w ^ (s - k) := by
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    nth_rw 1 [← Nat.sub_add_cancel hks]
    rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero k hw)]
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hskf : ((s - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (s - k).factorial_ne_zero
  rw [mul_assoc (w ^ s), hpoch_s, hsplit, ascPochhammer_neg_natCast_eq hks, ← hpoch_sk]
  calc (-1 : ℂ) ^ k * ((s - k)! : ℂ) * Ring.choose (p - (s : ℂ) - 1) (s - k) *
        (s.choose (s - k) : ℂ) * w ^ (s - k)
      = (-1 : ℂ) ^ k * (s ! : ℂ) / (k ! : ℂ) * Ring.choose (p - (s : ℂ) - 1) (s - k) *
          w ^ (s - k) := by
        rw [← hbin]; field_simp [hkf, hskf]
    _ = w ^ s * ((ascPochhammer ℂ k).eval b *
          (((s - k)! : ℂ) * Ring.choose (p - (s : ℂ) - 1) (s - k))) *
          ((-1 : ℂ) ^ k * ((s ! : ℂ) / ((s - k)! : ℂ)) /
            ((ascPochhammer ℂ k).eval b * (k ! : ℂ)) * (1 / w) ^ k) := by
        rw [← hwpow]; field_simp [hpoch_k, hkf, hskf]

/-- Real confluent hypergeometric representation of `PaperLib.Polynomial.masjedJameiN`:
for `p w : ℝ` with `w ≠ 0` and `p - 2 * s + k ≠ 0` for all `k < s`,
`(masjedJameiN ℝ p s).eval w = w ^ s * s! * choose (p - s - 1) s * M(-s, p - 2 * s, 1 / w)`. -/
theorem eval_masjedJameiN_eq_kummerM {p : ℝ} {s : ℕ}
    (hp : ∀ k < s, p - 2 * (s : ℝ) + (k : ℝ) ≠ 0) {w : ℝ} (hw : w ≠ 0) :
    (masjedJameiN ℝ p s).eval w =
      w ^ s * (s ! : ℝ) * Ring.choose (p - (s : ℝ) - 1) s *
        Real.kummerM (-(s : ℝ)) (p - 2 * (s : ℝ)) (1 / w) := by
  have hpC : ∀ k < s, (p : ℂ) - 2 * (s : ℂ) + (k : ℂ) ≠ 0 := fun k hk ↦ by
    exact_mod_cast hp k hk
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have hC := eval_masjedJameiN_complex_eq_kummerM hpC hwC
  have hp_map : (masjedJameiN ℝ p s).map Complex.ofRealHom = masjedJameiN ℂ (p : ℂ) s :=
    map_masjedJameiN Complex.ofRealHom p s
  have hmap : (((masjedJameiN ℝ p s).eval w : ℝ) : ℂ) =
      (masjedJameiN ℂ (p : ℂ) s).eval (w : ℂ) := by
    rw [← hp_map, eval_map]
    exact (eval₂_hom (p := masjedJameiN ℝ p s) (f := Complex.ofRealHom) w).symm
  have hkummer : Complex.kummerM (-(s : ℂ)) ((p : ℂ) - 2 * (s : ℂ)) (1 / (w : ℂ)) =
      (Real.kummerM (-(s : ℝ)) (p - 2 * (s : ℝ)) (1 / w) : ℂ) := by
    rw [show (-(s : ℂ)) = ((-(s : ℝ) : ℝ) : ℂ) by push_cast; ring,
      show (p : ℂ) - 2 * (s : ℂ) = ((p - 2 * (s : ℝ) : ℝ) : ℂ) by push_cast; ring,
      show 1 / (w : ℂ) = ((1 / w : ℝ) : ℂ) by push_cast; ring,
      Real.complex_kummerM_ofReal]
  have hch : ((Ring.choose (p - (s : ℝ) - 1) s : ℝ) : ℂ) =
      Ring.choose ((p : ℂ) - (s : ℂ) - 1) s := by
    simpa using Ring.map_choose Complex.ofRealHom (p - (s : ℝ) - 1) s
  rw [← hmap, hkummer] at hC
  have hcast :
      (((masjedJameiN ℝ p s).eval w : ℝ) : ℂ) =
        ((w ^ s * (s ! : ℝ) * Ring.choose (p - (s : ℝ) - 1) s *
          Real.kummerM (-(s : ℝ)) (p - 2 * (s : ℝ)) (1 / w) : ℝ) : ℂ) := by
    rw [hC]
    push_cast
    rw [hch]
  exact Complex.ofReal_injective hcast

/-- Convenience specialization of `PaperLib.Polynomial.eval_masjedJameiN_eq_kummerM` under
`2 * s < p`. -/
theorem eval_masjedJameiN_eq_kummerM_of_gt {p : ℝ} {s : ℕ} (hp : 2 * (s : ℝ) < p)
    {w : ℝ} (hw : w ≠ 0) :
    (masjedJameiN ℝ p s).eval w =
      w ^ s * (s ! : ℝ) * Ring.choose (p - (s : ℝ) - 1) s *
        Real.kummerM (-(s : ℝ)) (p - 2 * (s : ℝ)) (1 / w) :=
  eval_masjedJameiN_eq_kummerM (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) hw

end SpecialFunctionBridges

/-! ### Section 3: Derivative Shift and Second-Order Differential Equation -/

section Differential

variable (K : Type*) [Field K] [CharZero K]

/-- Derivative shift identity:
`(masjedJameiN K p (s + 1)).derivative =
C ((s + 1) * (p - (s + 1) - 1)) * masjedJameiN K (p - 2) s`. -/
theorem derivative_masjedJameiN_succ (p : K) (s : ℕ) :
    (masjedJameiN K p (s + 1)).derivative =
      C (((s + 1 : ℕ) : K) * (p - ((s + 1 : ℕ) : K) - 1)) * masjedJameiN K (p - 2) s := by
  ext m
  rw [coeff_derivative, coeff_C_mul, coeff_masjedJameiN, coeff_masjedJameiN]
  by_cases hm : m ≤ s
  · have hm1 : m + 1 ≤ s + 1 := Nat.succ_le_succ hm
    rw [ite_eq_left hm1, ite_eq_left hm, show s + 1 - (m + 1) = s - m by omega,
      show p - 2 - (s : K) - 1 = p - (s : K) - 3 by ring,
      show p - ((s + 1 : ℕ) : K) - 1 = p - (s : K) - 2 by push_cast; ring]
    have hbin : ((s + 1 : ℕ) : K) * (s.choose m : K) =
        ((s + 1).choose (m + 1) : K) * ((m : K) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq s m
    have hch := mul_ring_choose_eq_mul_pred (p - (s : K) - 3) m
    rw [show p - (s : K) - 3 + 1 = p - (s : K) - 2 by ring] at hch
    rw [Nat.factorial_succ]
    push_cast
    calc (-1 : K) ^ (s - m) * (((m : K) + 1) * (m ! : K)) *
          Ring.choose (p - (s : K) - 2) (m + 1) * ((s + 1).choose (m + 1) : K) * ((m : K) + 1)
        = (-1 : K) ^ (s - m) * (m ! : K) *
            (((s + 1).choose (m + 1) : K) * ((m : K) + 1)) *
            (((m : K) + 1) * Ring.choose (p - (s : K) - 2) (m + 1)) := by ring
      _ = (-1 : K) ^ (s - m) * (m ! : K) * (((s + 1 : ℕ) : K) * (s.choose m : K)) *
            ((p - (s : K) - 2) * Ring.choose (p - (s : K) - 3) m) := by
          rw [← hbin, hch]
      _ = ((s : K) + 1) * (p - (s : K) - 2) *
            ((-1 : K) ^ (s - m) * (m ! : K) * Ring.choose (p - (s : K) - 3) m *
              (s.choose m : K)) := by
          push_cast; ring
  · have hm1 : ¬ m + 1 ≤ s + 1 := by omega
    rw [ite_eq_right hm1, ite_eq_right hm, zero_mul, mul_zero]

/-- Universal derivative shift identity valid for all `s : ℕ`:
`(masjedJameiN K p s).derivative =
C ((s : K) * (p - (s : K) - 1)) * masjedJameiN K (p - 2) (s - 1)`. -/
theorem derivative_masjedJameiN (p : K) (s : ℕ) :
    (masjedJameiN K p s).derivative =
      C ((s : K) * (p - (s : K) - 1)) * masjedJameiN K (p - 2) (s - 1) := by
  cases s with
  | zero => simp
  | succ n => simpa using derivative_masjedJameiN_succ K p n

/-- Pointwise real derivative identity for `PaperLib.Polynomial.masjedJameiN`. -/
theorem deriv_eval_masjedJameiN (p : ℝ) (s : ℕ) (w : ℝ) :
    deriv (fun t : ℝ ↦ (masjedJameiN ℝ p s).eval t) w =
      (s : ℝ) * (p - (s : ℝ) - 1) * (masjedJameiN ℝ (p - 2) (s - 1)).eval w := by
  rw [((masjedJameiN ℝ p s).hasDerivAt w).deriv, derivative_masjedJameiN, eval_mul, eval_C]

private lemma coeff_masjedJameiN_succ_mul (p : K) (s k : ℕ) :
    ((k : K) + 1) * (masjedJameiN K p s).coeff (k + 1) =
      -((k : K) - (s : K)) * ((k : K) + (s : K) + 1 - p) * (masjedJameiN K p s).coeff k := by
  rw [coeff_masjedJameiN, coeff_masjedJameiN]
  by_cases hk : k + 1 ≤ s
  · have hks : k ≤ s := Nat.le_of_succ_le hk
    rw [ite_eq_left hk, ite_eq_left hks]
    have hpow : (-1 : K) ^ (s - k) = -(-1 : K) ^ (s - (k + 1)) := by
      rw [show s - k = (s - (k + 1)) + 1 by omega, pow_succ]
      ring
    have hch := ring_choose_succ_mul_eq (p - (s : K) - 1) k
    have hbin : (s.choose (k + 1) : K) * ((k : K) + 1) = (s.choose k : K) * ((s : K) - k) := by
      have hNat : ((s.choose (k + 1) : K) * ((k : K) + 1)) =
          (s.choose k : K) * (((s - k : ℕ) : K)) := by
        exact_mod_cast Nat.choose_succ_right_eq s k
      rwa [Nat.cast_sub hks] at hNat
    rw [Nat.factorial_succ]
    push_cast
    calc ((k : K) + 1) * ((-1 : K) ^ (s - (k + 1)) * (((k : K) + 1) * (k ! : K)) *
          Ring.choose (p - (s : K) - 1) (k + 1) * (s.choose (k + 1) : K))
        = (-1 : K) ^ (s - (k + 1)) * (k ! : K) *
            (((k : K) + 1) * Ring.choose (p - (s : K) - 1) (k + 1)) *
            ((s.choose (k + 1) : K) * ((k : K) + 1)) := by ring
      _ = (-1 : K) ^ (s - (k + 1)) * (k ! : K) *
            ((p - (s : K) - 1 - k) * Ring.choose (p - (s : K) - 1) k) *
            ((s.choose k : K) * ((s : K) - k)) := by rw [hch, hbin]
      _ = -((k : K) - (s : K)) * ((k : K) + (s : K) + 1 - p) *
            (-(-1 : K) ^ (s - (k + 1)) * (k ! : K) * Ring.choose (p - (s : K) - 1) k *
              (s.choose k : K)) := by ring
      _ = -((k : K) - (s : K)) * ((k : K) + (s : K) + 1 - p) *
            ((-1 : K) ^ (s - k) * (k ! : K) * Ring.choose (p - (s : K) - 1) k *
              (s.choose k : K)) := by rw [← hpow]
  · rcases eq_or_ne k s with rfl | hne
    · simp
    · have hks : ¬ k ≤ s := by omega
      rw [ite_eq_right hk, ite_eq_right hks, mul_zero, mul_zero]

private lemma coeff_X_pow_two_mul_derivative_derivative (P : K[X]) (k : ℕ) :
    (X ^ 2 * P.derivative.derivative).coeff k = (k : K) * ((k : K) - 1) * P.coeff k := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp [coeff_X_pow_mul']
    | succ r =>
      rw [show r + 1 + 1 = r + 2 by rfl, coeff_X_pow_mul, coeff_derivative, coeff_derivative]
      push_cast
      ring

private lemma coeff_X_mul_derivative (P : K[X]) (k : ℕ) :
    (X * P.derivative).coeff k = (k : K) * P.coeff k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- **Masjed-Jamei second-order differential equation**:
`X ^ 2 * N'' + (C (2 - p) * X + 1) * N' - C (s * (s + 1 - p)) * N = 0`. -/
theorem masjedJameiN_ode (p : K) (s : ℕ) :
    X ^ 2 * (masjedJameiN K p s).derivative.derivative +
      (C (2 - p) * X + 1) * (masjedJameiN K p s).derivative -
      C ((s : K) * ((s : K) + 1 - p)) * masjedJameiN K p s = 0 := by
  ext k
  have hmul : (C (2 - p) * X + 1) * (masjedJameiN K p s).derivative =
      C (2 - p) * (X * (masjedJameiN K p s).derivative) + (masjedJameiN K p s).derivative := by
    ring
  rw [coeff_sub, coeff_add, hmul, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_X_pow_two_mul_derivative_derivative, coeff_X_mul_derivative, coeff_derivative, coeff_zero]
  have hstep := coeff_masjedJameiN_succ_mul K p s k
  linear_combination (norm := ring) hstep

/-- Pointwise real second-order differential equation for `PaperLib.Polynomial.masjedJameiN`. -/
theorem ode_eval_masjedJameiN (p : ℝ) (s : ℕ) (w : ℝ) :
    w ^ 2 * deriv (deriv fun t : ℝ ↦ (masjedJameiN ℝ p s).eval t) w +
      ((2 - p) * w + 1) * deriv (fun t : ℝ ↦ (masjedJameiN ℝ p s).eval t) w -
      (s : ℝ) * ((s : ℝ) + 1 - p) * (masjedJameiN ℝ p s).eval w = 0 := by
  have hd1 : deriv (fun t : ℝ ↦ (masjedJameiN ℝ p s).eval t) =
      fun t : ℝ ↦ (masjedJameiN ℝ p s).derivative.eval t := by
    ext t
    exact ((masjedJameiN ℝ p s).hasDerivAt t).deriv
  have hd2 : deriv (deriv fun t : ℝ ↦ (masjedJameiN ℝ p s).eval t) w =
      (masjedJameiN ℝ p s).derivative.derivative.eval w := by
    rw [hd1]
    exact ((masjedJameiN ℝ p s).derivative.hasDerivAt w).deriv
  have hev := congrArg (eval w) (masjedJameiN_ode ℝ p s)
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at hev
  rw [hd2, congrFun hd1 w]
  exact hev

end Differential

/-! ### Section 4: Finite Orthogonality on `(0, ∞)` and Threshold Sharpness -/

section RealOrthogonality

private def masjedRevPoly (p : ℝ) (n m : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C ((masjedJameiN ℝ p n).coeff k) * X ^ (m - k)

private lemma natDegree_masjedRevPoly_le (p : ℝ) (n m : ℕ) :
    (masjedRevPoly p n m).natDegree ≤ m := by
  refine natDegree_le_of_degree_le ((degree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_))
  refine (degree_C_mul_X_pow_le (m - k) _).trans ?_
  exact WithBot.coe_le_coe.mpr (Nat.sub_le m k)

private lemma eval_masjedRevPoly {p : ℝ} {n m : ℕ} (hnm : n ≤ m) {u : ℝ} (hu : 0 < u) :
    (masjedRevPoly p n m).eval u = u ^ m * (masjedJameiN ℝ p n).eval u⁻¹ := by
  rw [masjedRevPoly, eval_finsetSum,
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_masjedJameiN_le ℝ p n)), mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hkm : k ≤ m := hkn.trans hnm
  simp only [eval_mul, eval_C, eval_pow, eval_X, inv_pow]
  have hpow : u ^ (m - k) = u ^ m * (u ^ k)⁻¹ := by
    rw [← div_eq_mul_inv]
    nth_rw 2 [← Nat.sub_add_cancel hkm]
    rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero k hu.ne')]
  rw [hpow]
  ring

private def masjedTailPoly (p : ℝ) (s : ℕ) : ℝ[X] :=
  ∑ k ∈ range s, C ((masjedJameiN ℝ p s).coeff k) * X ^ (s - 1 - k)

private lemma natDegree_masjedTailPoly_lt (p : ℝ) {s : ℕ} (hs : 0 < s) :
    (masjedTailPoly p s).natDegree < s := by
  refine lt_of_le_of_lt (natDegree_le_of_degree_le ((degree_sum_le _ _).trans
    (Finset.sup_le fun k _ ↦ ?_))) (Nat.sub_lt hs one_pos)
  refine (degree_C_mul_X_pow_le (s - 1 - k) _).trans ?_
  exact WithBot.coe_le_coe.mpr (Nat.sub_le (s - 1) k)

private lemma eval_masjedTailPoly (p : ℝ) (s : ℕ) {u : ℝ} (hu : 0 < u) :
    u ^ s * (masjedJameiN ℝ p s).eval u⁻¹ =
      (masjedJameiN ℝ p s).coeff s + u * (masjedTailPoly p s).eval u := by
  rw [← eval_masjedRevPoly le_rfl hu, masjedRevPoly, eval_finsetSum, sum_range_succ,
    masjedTailPoly, eval_finsetSum, mul_sum, add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun k hk ↦ ?_
    have hks : k < s := mem_range.mp hk
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [show s - k = (s - 1 - k) + 1 by omega, pow_succ']
    ring

private lemma genLaguerre_add_one_eq_sum (K : Type*) [Field K] [CharZero K] (α : K) (s : ℕ) :
    genLaguerre K (α + 1) s = ∑ j ∈ range (s + 1), genLaguerre K α j := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    have h := genLaguerre_succ_eq_sub K α n
    linear_combination -h

private lemma integral_genLaguerre_add_one_mul_laguerreWeight {β : ℝ} (hβ : -1 < β) (s : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), (genLaguerre ℝ (β + 1) s).eval u * (u ^ β * Real.exp (-u)) =
      Real.Gamma (β + 1) := by
  have hsum : ∀ u : ℝ, (genLaguerre ℝ (β + 1) s).eval u * (u ^ β * Real.exp (-u)) =
      ∑ j ∈ range (s + 1),
        (genLaguerre ℝ β j).eval u * (genLaguerre ℝ β 0).eval u *
          (u ^ β * Real.exp (-u)) := by
    intro u
    rw [genLaguerre_add_one_eq_sum ℝ β s, eval_finsetSum, sum_mul]
    simp [genLaguerre_zero]
  have hint : ∀ j ∈ range (s + 1), IntegrableOn (fun u : ℝ ↦
      (genLaguerre ℝ β j).eval u * (genLaguerre ℝ β 0).eval u *
        (u ^ β * Real.exp (-u))) (Set.Ioi 0) := fun j _ ↦
    (integrableOn_poly_mul_laguerreWeight hβ (genLaguerre ℝ β j * genLaguerre ℝ β 0)).congr_fun
      (fun u _ ↦ by simp) measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ hsum u), integral_finsetSum _ hint,
    sum_eq_single 0]
  · simpa using integral_genLaguerre_mul hβ 0 0
  · intro j _ hj0
    exact integral_genLaguerre_mul_eq_zero hβ hj0
  · intro h0
    exact absurd (mem_range.mpr (Nat.succ_pos s)) h0

private lemma masjed_rpow_inv_subst (p : ℝ) (a b : ℕ) {u : ℝ} (hu : 0 < u) :
    u ^ (-2 : ℝ) * (u⁻¹ ^ (-p) * Real.exp (-1 / u⁻¹)) =
      u ^ (p - (a : ℝ) - (b : ℝ) - 2) * Real.exp (-u) * (u ^ a * u ^ b) := by
  have hinvp : u⁻¹ ^ (-p) = u ^ p := by
    rw [Real.inv_rpow hu.le (-p), Real.rpow_neg hu.le p, inv_inv]
  have hdiv : (-1 : ℝ) / u⁻¹ = -u := by
    rw [div_eq_mul_inv, inv_inv, neg_one_mul]
  have hp2 : u ^ (-2 : ℝ) * u ^ p = u ^ (p - (a : ℝ) - (b : ℝ) - 2) * (u ^ a * u ^ b) := by
    rw [← Real.rpow_natCast u a, ← Real.rpow_natCast u b, ← Real.rpow_add hu,
      ← Real.rpow_add hu, ← Real.rpow_add hu]
    congr 1
    ring
  rw [hinvp, hdiv]
  calc u ^ (-2 : ℝ) * (u ^ p * Real.exp (-u))
      = (u ^ (-2 : ℝ) * u ^ p) * Real.exp (-u) := by ring
    _ = u ^ (p - (a : ℝ) - (b : ℝ) - 2) * Real.exp (-u) * (u ^ a * u ^ b) := by
        rw [hp2]; ring

/-- **Integrability** of the weighted Masjed-Jamei product on `(0, ∞)` whenever
`2 * s + 1 < p` and `2 * n + 1 < p`. -/
theorem integrableOn_masjedJameiN_mul {p : ℝ} {s n : ℕ}
    (hs : 2 * (s : ℝ) + 1 < p) (hn : 2 * (n : ℝ) + 1 < p) :
    IntegrableOn (fun w : ℝ ↦
      w ^ (-p) * Real.exp (-1 / w) *
        (masjedJameiN ℝ p s).eval w * (masjedJameiN ℝ p n).eval w) (Set.Ioi 0) := by
  rw [← integrableOn_Ioi_comp_rpow_iff _ (p := -1) (by norm_num)]
  have hint : IntegrableOn (fun u : ℝ ↦
      (masjedRevPoly p s s * masjedRevPoly p n n).eval u *
        (u ^ (p - (s : ℝ) - (n : ℝ) - 2) * Real.exp (-u))) (Set.Ioi 0) :=
    integrableOn_poly_mul_laguerreWeight (by linarith) (masjedRevPoly p s s * masjedRevPoly p n n)
  refine hint.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  simp only [abs_neg, abs_one, one_mul, show (-1 - 1 : ℝ) = -2 by norm_num, Real.rpow_neg_one,
    smul_eq_mul, eval_mul]
  have hsub := masjed_rpow_inv_subst p s n hu
  have hPs := eval_masjedRevPoly (p := p) (n := s) (m := s) le_rfl hu
  have hPn := eval_masjedRevPoly (p := p) (n := n) (m := n) le_rfl hu
  calc (masjedRevPoly p s s).eval u * (masjedRevPoly p n n).eval u *
        (u ^ (p - (s : ℝ) - (n : ℝ) - 2) * Real.exp (-u))
      = (u ^ s * (masjedJameiN ℝ p s).eval u⁻¹) * (u ^ n * (masjedJameiN ℝ p n).eval u⁻¹) *
          (u ^ (p - (s : ℝ) - (n : ℝ) - 2) * Real.exp (-u)) := by rw [hPs, hPn]
    _ = (u ^ (p - (s : ℝ) - (n : ℝ) - 2) * Real.exp (-u) * (u ^ s * u ^ n)) *
          (masjedJameiN ℝ p s).eval u⁻¹ * (masjedJameiN ℝ p n).eval u⁻¹ := by ring
    _ = u ^ (-2 : ℝ) * (u⁻¹ ^ (-p) * Real.exp (-1 / u⁻¹) *
          (masjedJameiN ℝ p s).eval u⁻¹ * (masjedJameiN ℝ p n).eval u⁻¹) := by
        rw [← hsub]; ring

private lemma masjed_rpow_genLaguerre_integrand (p : ℝ) (s n m : ℕ) {u : ℝ} (hu : 0 < u) :
    (|(-1 : ℝ)| * u ^ (-1 - 1 : ℝ)) • ((u ^ (-1 : ℝ)) ^ (-p) *
        Real.exp (-1 / u ^ (-1 : ℝ)) * (masjedJameiN ℝ p s).eval (u ^ (-1 : ℝ)) *
          (masjedJameiN ℝ p n).eval (u ^ (-1 : ℝ))) =
      (s ! : ℝ) * ((u ^ m * (masjedJameiN ℝ p n).eval u⁻¹) *
        (genLaguerre ℝ (p - 2 * (s : ℝ) - 1) s).eval u *
        (u ^ (p - (s : ℝ) - (m : ℝ) - 2) * Real.exp (-u))) := by
  simp only [abs_neg, abs_one, one_mul, show (-1 - 1 : ℝ) = -2 by norm_num,
    Real.rpow_neg_one, smul_eq_mul]
  have hlag := eval_masjedJameiN_eq_genLaguerre_inv ℝ p s (inv_ne_zero hu.ne')
  rw [inv_inv] at hlag
  have hsub := masjed_rpow_inv_subst p s m hu
  calc u ^ (-2 : ℝ) * (u⁻¹ ^ (-p) * Real.exp (-1 / u⁻¹) *
        (masjedJameiN ℝ p s).eval u⁻¹ * (masjedJameiN ℝ p n).eval u⁻¹)
      = (u ^ (-2 : ℝ) * (u⁻¹ ^ (-p) * Real.exp (-1 / u⁻¹))) *
          ((s ! : ℝ) * u⁻¹ ^ s * (genLaguerre ℝ (p - 2 * (s : ℝ) - 1) s).eval u) *
          (masjedJameiN ℝ p n).eval u⁻¹ := by rw [hlag]; ring
    _ = (s ! : ℝ) * ((u ^ m * (masjedJameiN ℝ p n).eval u⁻¹) *
          (genLaguerre ℝ (p - 2 * (s : ℝ) - 1) s).eval u *
          (u ^ (p - (s : ℝ) - (m : ℝ) - 2) * Real.exp (-u)) * (u ^ s * u⁻¹ ^ s)) := by
        rw [hsub]; ring
    _ = (s ! : ℝ) * ((u ^ m * (masjedJameiN ℝ p n).eval u⁻¹) *
          (genLaguerre ℝ (p - 2 * (s : ℝ) - 1) s).eval u *
          (u ^ (p - (s : ℝ) - (m : ℝ) - 2) * Real.exp (-u))) := by
        rw [← mul_pow, mul_inv_cancel₀ hu.ne', one_pow, mul_one]

/-- **Finite orthogonality and squared `L²` norm** of Masjed-Jamei polynomials on `(0, ∞)`
against `w ^ (-p) * Real.exp (-1 / w)` for `2 * s + 1 < p` and `2 * n + 1 < p`. -/
theorem integral_masjedJameiN_mul {p : ℝ} {s n : ℕ}
    (hs : 2 * (s : ℝ) + 1 < p) (hn : 2 * (n : ℝ) + 1 < p) :
    ∫ w in Set.Ioi (0 : ℝ),
      w ^ (-p) * Real.exp (-1 / w) *
        (masjedJameiN ℝ p s).eval w * (masjedJameiN ℝ p n).eval w =
      if n = s then (s ! : ℝ) * Real.Gamma (p - (s : ℝ)) / (p - 2 * (s : ℝ) - 1) else 0 := by
  wlog hns : n ≤ s generalizing s n
  · have hsn : s ≤ n := le_of_not_ge hns
    have hsym : ∫ w in Set.Ioi (0 : ℝ),
        w ^ (-p) * Real.exp (-1 / w) *
          (masjedJameiN ℝ p s).eval w * (masjedJameiN ℝ p n).eval w =
        ∫ w in Set.Ioi (0 : ℝ),
          w ^ (-p) * Real.exp (-1 / w) *
            (masjedJameiN ℝ p n).eval w * (masjedJameiN ℝ p s).eval w :=
      setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by ring
    rw [hsym, this hn hs hsn]
    by_cases heq : s = n
    · subst heq; simp
    · simp [heq, Ne.symm heq]
  rw [← integral_comp_rpow_Ioi _ (p := -1) (by norm_num)]
  rcases hns.lt_or_eq with hlt | heq
  · rw [ite_eq_right hlt.ne]
    have hs1 : 1 ≤ s := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hlt)
    have hnm1 : n ≤ s - 1 := Nat.le_pred_of_lt hlt
    have hα : -1 < p - 2 * (s : ℝ) - 1 := by linarith
    have heq : ∫ u in Set.Ioi (0 : ℝ),
        (|(-1 : ℝ)| * u ^ (-1 - 1 : ℝ)) • ((u ^ (-1 : ℝ)) ^ (-p) *
          Real.exp (-1 / u ^ (-1 : ℝ)) * (masjedJameiN ℝ p s).eval (u ^ (-1 : ℝ)) *
            (masjedJameiN ℝ p n).eval (u ^ (-1 : ℝ))) =
        (s ! : ℝ) * ∫ u in Set.Ioi (0 : ℝ),
          (masjedRevPoly p n (s - 1)).eval u *
            (genLaguerre ℝ (p - 2 * (s : ℝ) - 1) s).eval u *
              (u ^ (p - 2 * (s : ℝ) - 1) * Real.exp (-u)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [masjed_rpow_genLaguerre_integrand p s n (s - 1) hu, eval_masjedRevPoly hnm1 hu,
        show p - (s : ℝ) - ((s - 1 : ℕ) : ℝ) - 2 = p - 2 * (s : ℝ) - 1 by
          rw [Nat.cast_sub hs1]; ring]
    have hdeg : (masjedRevPoly p n (s - 1)).natDegree < s :=
      lt_of_le_of_lt (natDegree_masjedRevPoly_le p n (s - 1)) (Nat.sub_lt hs1 one_pos)
    rw [heq, integral_poly_mul_genLaguerre_eq_zero hα hdeg, mul_zero]
  · obtain rfl := heq.symm
    rw [ite_eq_left rfl]
    set β : ℝ := p - 2 * (s : ℝ) - 2
    have hβ : -1 < β := by dsimp only [β]; linarith
    have hβ1 : -1 < β + 1 := by linarith
    set c : ℝ := (masjedJameiN ℝ p s).coeff s
    have hInt1 : IntegrableOn (fun u : ℝ ↦
        c * ((genLaguerre ℝ (β + 1) s).eval u * (u ^ β * Real.exp (-u)))) (Set.Ioi 0) :=
      (integrableOn_poly_mul_laguerreWeight hβ (genLaguerre ℝ (β + 1) s)).const_mul c
    have hInt2 : IntegrableOn (fun u : ℝ ↦
        (masjedTailPoly p s).eval u * (genLaguerre ℝ (β + 1) s).eval u *
          (u ^ (β + 1) * Real.exp (-u))) (Set.Ioi 0) :=
      (integrableOn_poly_mul_laguerreWeight hβ1
        (masjedTailPoly p s * genLaguerre ℝ (β + 1) s)).congr_fun
        (fun u _ ↦ by simp) measurableSet_Ioi
    have heq2 : ∫ u in Set.Ioi (0 : ℝ),
        (|(-1 : ℝ)| * u ^ (-1 - 1 : ℝ)) • ((u ^ (-1 : ℝ)) ^ (-p) *
          Real.exp (-1 / u ^ (-1 : ℝ)) * (masjedJameiN ℝ p s).eval (u ^ (-1 : ℝ)) *
            (masjedJameiN ℝ p s).eval (u ^ (-1 : ℝ))) =
        (s ! : ℝ) * ∫ u in Set.Ioi (0 : ℝ),
          (c * ((genLaguerre ℝ (β + 1) s).eval u * (u ^ β * Real.exp (-u))) +
            (masjedTailPoly p s).eval u * (genLaguerre ℝ (β + 1) s).eval u *
              (u ^ (β + 1) * Real.exp (-u))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [masjed_rpow_genLaguerre_integrand p s s s hu, eval_masjedTailPoly p s hu,
        show p - 2 * (s : ℝ) - 1 = β + 1 by dsimp only [β]; ring,
        show p - (s : ℝ) - (s : ℝ) - 2 = β by dsimp only [β]; ring,
        show u ^ (β + 1) = u * u ^ β by rw [Real.rpow_add hu, Real.rpow_one, mul_comm]]
      ring
    have hI2 : ∫ u in Set.Ioi (0 : ℝ),
        (masjedTailPoly p s).eval u * (genLaguerre ℝ (β + 1) s).eval u *
          (u ^ (β + 1) * Real.exp (-u)) = 0 := by
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simp [masjedTailPoly]
      · exact integral_poly_mul_genLaguerre_eq_zero hβ1 (natDegree_masjedTailPoly_lt p hs0)
    rw [heq2, integral_add hInt1 hInt2, hI2, add_zero, integral_const_mul,
      integral_genLaguerre_add_one_mul_laguerreWeight hβ s]
    have hc_eq : c = (s ! : ℝ) * Ring.choose (p - (s : ℝ) - 1) s := by
      dsimp only [c]
      rw [coeff_masjedJameiN, ite_eq_left le_rfl]
      simp
    have hx : 0 < p - 2 * (s : ℝ) := by linarith
    have hΓs := gamma_add_nat_eq_factorial_mul_choose hx s
    rw [show p - 2 * (s : ℝ) + (s : ℝ) = p - (s : ℝ) by ring, ← hc_eq] at hΓs
    have hβ1_eq : β + 1 = p - 2 * (s : ℝ) - 1 := by dsimp only [β]; ring
    have hΓ1 : Real.Gamma (p - 2 * (s : ℝ)) =
        (p - 2 * (s : ℝ) - 1) * Real.Gamma (p - 2 * (s : ℝ) - 1) := by
      have h := Real.Gamma_add_one (by linarith : p - 2 * (s : ℝ) - 1 ≠ 0)
      rwa [sub_add_cancel] at h
    have hden : p - 2 * (s : ℝ) - 1 ≠ 0 := by linarith
    rw [hβ1_eq, hΓs, hΓ1]
    field_simp [hden]

private lemma not_integrableOn_of_rpow_le {f : ℝ → ℝ} {c R α : ℝ}
    (hc : 0 < c) (hR : 0 ≤ R) (hα : -1 ≤ α) (hle : ∀ w ∈ Set.Ioi R, c * w ^ α ≤ f w) :
    ¬ IntegrableOn f (Set.Ioi 0) := by
  intro hf
  have hfR : IntegrableOn f (Set.Ioi R) := hf.mono (Set.Ioi_subset_Ioi hR) le_rfl
  have hmeas : AEStronglyMeasurable (fun w : ℝ ↦ c * w ^ α) (volume.restrict (Set.Ioi R)) :=
    (Measurable.aestronglyMeasurable (by fun_prop : Measurable fun w : ℝ ↦ c * w ^ α))
  have hdom : ∀ᵐ w ∂(volume.restrict (Set.Ioi R)), ‖c * w ^ α‖ ≤ f w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 ≤ w := hR.trans (Set.mem_Ioi.mp hw).le
    rw [Real.norm_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hw0 α))]
    exact hle w hw
  have hpow : IntegrableOn (fun w : ℝ ↦ w ^ α) (Set.Ioi R) := by
    refine IntegrableOn.congr_fun ((hfR.mono' hmeas hdom).const_mul c⁻¹)
      (fun w _ ↦ ?_) measurableSet_Ioi
    field_simp [hc.ne']
  exact not_integrableOn_Ioi_rpow_of_neg_one_le hα hpow

private lemma exists_masjed_tail_lower_bound {p : ℝ} {s : ℕ} (hp : 2 * (s : ℝ) < p) :
    ∃ R ≥ (1 : ℝ), ∃ L > 0, ∀ w ≥ R, L * w ^ s ≤ (masjedJameiN ℝ p s).eval w := by
  let P := masjedJameiN ℝ p s
  have hdeg : P.natDegree = s := natDegree_masjedJameiN_of_gt hp
  have hL : 0 < P.leadingCoeff := by
    rw [leadingCoeff_masjedJameiN_of_gt hp]
    exact mul_pos (Nat.cast_pos.mpr s.factorial_pos) (ring_choose_masjed_pos hp)
  cases s with
  | zero =>
    refine ⟨1, le_rfl, 1, one_pos, fun w _ ↦ ?_⟩
    simp
  | succ m =>
    let M : ℝ := ∑ k ∈ range (m + 1), |P.coeff k|
    let R : ℝ := max 1 (2 * M / P.leadingCoeff)
    refine ⟨R, le_max_left _ _, P.leadingCoeff / 2, half_pos hL, fun w hw ↦ ?_⟩
    have hw1 : 1 ≤ w := (le_max_left _ _).trans hw
    have hwM : M ≤ (P.leadingCoeff / 2) * w := by
      have hdiv : 2 * M / P.leadingCoeff ≤ w := (le_max_right _ _).trans hw
      rw [div_le_iff₀ hL] at hdiv
      linarith
    have hsum_le : |∑ k ∈ range (m + 1), P.coeff k * w ^ k| ≤ M * w ^ m := by
      calc |∑ k ∈ range (m + 1), P.coeff k * w ^ k|
          ≤ ∑ k ∈ range (m + 1), |P.coeff k * w ^ k| := abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ range (m + 1), |P.coeff k| * w ^ k := by
            refine sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hw1) k)]
        _ ≤ ∑ k ∈ range (m + 1), |P.coeff k| * w ^ m := by
            refine sum_le_sum fun k hk ↦ ?_
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 hkm) (abs_nonneg _)
        _ = M * w ^ m := (sum_mul _ _ _).symm
    have hev : P.eval w = P.leadingCoeff * w ^ (m + 1) +
        ∑ k ∈ range (m + 1), P.coeff k * w ^ k := by
      rw [eval_eq_sum_range, hdeg, sum_range_succ, leadingCoeff, hdeg, add_comm]
    have htail : -(∑ k ∈ range (m + 1), P.coeff k * w ^ k) ≤
        (P.leadingCoeff / 2) * w ^ (m + 1) := by
      calc -(∑ k ∈ range (m + 1), P.coeff k * w ^ k)
          ≤ |∑ k ∈ range (m + 1), P.coeff k * w ^ k| := neg_le_abs _
        _ ≤ M * w ^ m := hsum_le
        _ ≤ ((P.leadingCoeff / 2) * w) * w ^ m :=
            mul_le_mul_of_nonneg_right hwM (pow_nonneg (zero_le_one.trans hw1) m)
        _ = (P.leadingCoeff / 2) * w ^ (m + 1) := by rw [pow_succ']; ring
    linarith

/-- **Threshold sharpness** of `PaperLib.Polynomial.integrableOn_masjedJameiN_mul`:
for `2 * s < p` and `p ≤ 2 * s + 1`, the squared weight
`(masjedJameiN ℝ p s).eval w ^ 2 * w ^ (-p) * exp (-1 / w)`
fails to be integrable on `(0, ∞)`. -/
theorem not_integrableOn_masjedJameiN_sq_of_le {p : ℝ} {s : ℕ}
    (hgt : 2 * (s : ℝ) < p) (hle : p ≤ 2 * (s : ℝ) + 1) :
    ¬ IntegrableOn (fun w : ℝ ↦
      w ^ (-p) * Real.exp (-1 / w) * ((masjedJameiN ℝ p s).eval w) ^ 2) (Set.Ioi 0) := by
  obtain ⟨R, hR1, L, hL, hpoly⟩ := exists_masjed_tail_lower_bound hgt
  refine not_integrableOn_of_rpow_le (c := Real.exp (-1) * L ^ 2) (R := R)
    (α := 2 * (s : ℝ) - p) (by positivity) (zero_le_one.trans hR1) (by linarith) fun w hw ↦ ?_
  have hwR : R ≤ w := (Set.mem_Ioi.mp hw).le
  have hw1 : 1 ≤ w := hR1.trans hwR
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw1
  have hexp : Real.exp (-1) ≤ Real.exp (-1 / w) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_le_neg_iff]
    exact div_le_self zero_le_one hw1
  have hsq : L ^ 2 * w ^ (2 * s) ≤ ((masjedJameiN ℝ p s).eval w) ^ 2 := by
    calc L ^ 2 * w ^ (2 * s) = (L * w ^ s) ^ 2 := by rw [mul_pow, pow_mul]; ring
      _ ≤ ((masjedJameiN ℝ p s).eval w) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hL.le (pow_nonneg hw0.le s)) (hpoly w hwR) 2
  have hpow : w ^ (2 * (s : ℝ) - p) = w ^ (-p) * w ^ (2 * s) := by
    rw [show 2 * (s : ℝ) - p = -p + ((2 * s : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hw0, Real.rpow_natCast]
  rw [hpow]
  calc Real.exp (-1) * L ^ 2 * (w ^ (-p) * w ^ (2 * s))
      = w ^ (-p) * Real.exp (-1) * (L ^ 2 * w ^ (2 * s)) := by ring
    _ ≤ w ^ (-p) * Real.exp (-1 / w) * ((masjedJameiN ℝ p s).eval w) ^ 2 := by
        gcongr

/-- **Base threshold sharpness** at degree `s = 0`: for any `p ≤ 1`,
`w ^ (-p) * Real.exp (-1 / w) * ((masjedJameiN ℝ p 0).eval w) ^ 2` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_masjedJameiN_zero_of_le_one {p : ℝ} (hp : p ≤ 1) :
    ¬ IntegrableOn (fun w : ℝ ↦
      w ^ (-p) * Real.exp (-1 / w) * ((masjedJameiN ℝ p 0).eval w) ^ 2) (Set.Ioi 0) := by
  refine not_integrableOn_of_rpow_le (c := Real.exp (-1)) (R := 1) (α := -p)
    (Real.exp_pos _) zero_le_one (by linarith) fun w hw ↦ ?_
  have hw1 : 1 ≤ w := (Set.mem_Ioi.mp hw).le
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw1
  have hexp : Real.exp (-1) ≤ Real.exp (-1 / w) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_le_neg_iff]
    exact div_le_self zero_le_one hw1
  simp only [masjedJameiN_zero, eval_one, one_pow, mul_one]
  rw [mul_comm (Real.exp (-1))]
  exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hw0.le (-p))

/-- **Sub-threshold counterexample** at `p = 2, s = 1, n = 0`:
`masjedJameiN ℝ 2 1 = -1` (degree drops below `1`) and the orthogonality integral equals `-1 ≠ 0`,
showing orthogonality fails when `p ≤ 2 * s + 1`. -/
theorem integral_masjedJameiN_one_zero_at_two :
    ∫ w in Set.Ioi (0 : ℝ),
      w ^ (-2 : ℝ) * Real.exp (-1 / w) *
        (masjedJameiN ℝ 2 1).eval w * (masjedJameiN ℝ 2 0).eval w = -1 := by
  have hev : ∀ w ∈ Set.Ioi (0 : ℝ),
      w ^ (-2 : ℝ) * Real.exp (-1 / w) *
        (masjedJameiN ℝ 2 1).eval w * (masjedJameiN ℝ 2 0).eval w =
      -(w ^ (-(1 + 1 : ℝ)) * Real.exp (-(1 / w))) := by
    intro w _
    rw [masjedJameiN_one, masjedJameiN_zero, eval_sub, eval_mul, eval_C, eval_X, eval_one]
    norm_num [show (-(1 + 1 : ℝ)) = (-2 : ℝ) by norm_num, neg_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hev, integral_neg,
    TauCeti.integral_rpow_mul_exp_neg_div_Ioi one_pos one_pos]
  norm_num

/-- **Intended-domain non-vacuity witness** at `s = 1, p = 4` (`2 * 1 + 1 < 4`):
`∫ w in Set.Ioi 0, w ^ (-4 : ℝ) * exp (-1 / w) * (masjedJameiN ℝ 4 1).eval w ^ 2 = 2`. -/
private theorem integral_masjedJameiN_witness_one_four :
    ∫ w in Set.Ioi (0 : ℝ),
      w ^ (-4 : ℝ) * Real.exp (-1 / w) *
        (masjedJameiN ℝ 4 1).eval w * (masjedJameiN ℝ 4 1).eval w = 2 := by
  have h := integral_masjedJameiN_mul (p := (4 : ℝ)) (s := 1) (n := 1) (by norm_num) (by norm_num)
  norm_num [Real.Gamma_nat_eq_factorial] at h ⊢
  exact h

end RealOrthogonality

end PaperLib.Polynomial

end
