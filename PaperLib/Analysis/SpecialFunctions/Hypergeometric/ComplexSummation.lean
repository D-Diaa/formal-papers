module

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Sheppard's `₃F₂(1)` Transformation, Complex Euler Beta Integral, and Complex Gauss Summation

This module develops three foundational pillars of algebraic and complex-analytic hypergeometric
theory:

1. **Sheppard's terminating `₃F₂(1)` transformation and continuous dual Hahn symmetry**:
   - pole-free commutative-ring double-sum identity `Hypergeometric.sheppard_terminating_3F2_sum`;
   - quotient form `Hypergeometric.sheppard_terminating_3F2` over characteristic-zero fields;
   - full parameter-permutation symmetry (`a ↔ b`, `b ↔ c`, `a ↔ c`) of the pole-free continuous
     dual Hahn sum (`Hypergeometric.continuousDualHahn_sum_symm_ab`, `symm_bc`, `symm_ac`).
2. **Complex Euler Beta integral representation for `₂F₁(a, b; c; z)`**:
   - left-parameter Beta shift `Complex.betaIntegral_add_nat_left`;
   - integrability `Complex.integrableOn_eulerHypergeometricIntegrand` and integral representation
     `Complex.ordinaryHypergeometric_eq_betaIntegral` (and Gamma-normalized form
     `Complex.ordinaryHypergeometric_eq_gamma_mul_betaIntegral`) for `‖z‖ < 1`, `0 < b.re`,
     `0 < (c - b).re`.
3. **Complex Gauss summation theorem at `z = 1`**:
   - Euler-limit Gamma ratio asymptotic `Complex.isEquivalent_Gamma_natCast_add_one_add`;
   - absolute summability `Complex.summable_norm_ordinaryHypergeometricCoefficient` and
     `Complex.summable_ordinaryHypergeometricCoefficient` under `∀ n : ℕ, c + n ≠ 0` and
     `0 < (c - a - b).re`;
   - full complex Gauss summation `Complex.hasSum_ordinaryHypergeometricCoefficient`,
     `Complex.tsum_ordinaryHypergeometricCoefficient`, and positive-real-part specialization
     `Complex.hasSum_ordinaryHypergeometricCoefficient_of_re_pos`, together with non-vacuity and
     boundary-sharpness witnesses.

## Main declarations

* `Hypergeometric.sheppard_terminating_3F2_sum`, `Hypergeometric.sheppard_terminating_3F2`,
  `Hypergeometric.continuousDualHahn_sum_symm_ab`, `Hypergeometric.continuousDualHahn_sum_symm_bc`,
  `Hypergeometric.continuousDualHahn_sum_symm_ac`.
* `Complex.betaIntegral_add_nat_left`, `Complex.integrableOn_eulerHypergeometricIntegrand`,
  `Complex.ordinaryHypergeometric_eq_betaIntegral`,
  `Complex.ordinaryHypergeometric_eq_gamma_mul_betaIntegral`.
* `Complex.isEquivalent_Gamma_natCast_add_one_add`,
  `Complex.summable_norm_ordinaryHypergeometricCoefficient`,
  `Complex.summable_ordinaryHypergeometricCoefficient`,
  `Complex.hasSum_ordinaryHypergeometricCoefficient`,
  `Complex.tsum_ordinaryHypergeometricCoefficient`,
  `Complex.hasSum_ordinaryHypergeometricCoefficient_of_re_pos`,
  `Complex.tsum_ordinaryHypergeometricCoefficient_one_one_three`,
  `Complex.hasSum_ordinaryHypergeometricCoefficient_I_neg_I_one`,
  `Complex.not_summable_ordinaryHypergeometricCoefficient_one_one_two`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Asymptotics Nat Topology

/-! ### 1. Sheppard's Terminating `₃F₂(1)` Transformation and Continuous Dual Hahn Symmetry -/

namespace Hypergeometric

/-- **Pole-free Sheppard `₃F₂(1)` identity** over an arbitrary commutative ring `R`:
`∑ k ≤ n, C(n, k) (-1)^k (A)_k (B)_k (D + k)_{n - k} (E + k)_{n - k} =`
`∑ k ≤ n, C(n, k) (A)_k (D - B)_k (D + k)_{n - k} (E - A)_{n - k}`. -/
theorem sheppard_terminating_3F2_sum {R : Type*} [CommRing R] (n : ℕ) (A B D E : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval A * (ascPochhammer R k).eval B *
        (ascPochhammer R (n - k)).eval (D + k) * (ascPochhammer R (n - k)).eval (E + k) =
      ∑ k ∈ range (n + 1), (n.choose k : R) *
        (ascPochhammer R k).eval A * (ascPochhammer R k).eval (D - B) *
        (ascPochhammer R (n - k)).eval (D + k) * (ascPochhammer R (n - k)).eval (E - A) := by
  have hterm : ∀ k ∈ range (n + 1),
      (n.choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval A *
          (ascPochhammer R k).eval B * (ascPochhammer R (n - k)).eval (D + k) *
          (ascPochhammer R (n - k)).eval (E + k) =
        ∑ m ∈ Ico k (n + 1),
          (n.choose m : R) * (m.choose k : R) * (-1 : R) ^ k *
            (ascPochhammer R m).eval A * (ascPochhammer R k).eval B *
            (ascPochhammer R (m - k)).eval (D + k) *
            (ascPochhammer R (n - m)).eval (D + m) *
            (ascPochhammer R (n - m)).eval (E - A) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hE : (ascPochhammer R (n - k)).eval (E + k) =
        ∑ j ∈ range (n - k + 1), ((n - k).choose j : R) *
          (ascPochhammer R j).eval (A + k) *
          (ascPochhammer R (n - k - j)).eval (E - A) := by
      rw [show E + (k : R) = (A + k) + (E - A) by ring, ascPochhammer_eval_add_eq_sum]
    rw [hE, mul_sum, sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjnk : j ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hcomb : (n.choose k : R) * ((n - k).choose j : R) =
        (n.choose (k + j) : R) * ((k + j).choose k : R) := by
      have h1 := Nat.choose_mul (n := n) (k := k + j) (s := k) (Nat.le_add_right k j)
      rw [Nat.add_sub_cancel_left] at h1
      simpa only [Nat.cast_mul, mul_comm] using congrArg (Nat.cast : ℕ → R) h1.symm
    have hA : (ascPochhammer R k).eval A * (ascPochhammer R j).eval (A + k) =
        (ascPochhammer R (k + j)).eval A := (ascPochhammer_eval_add k j A).symm
    have hD : (ascPochhammer R (n - k)).eval (D + k) =
        (ascPochhammer R j).eval (D + k) *
          (ascPochhammer R (n - (k + j))).eval (D + ((k + j : ℕ) : R)) := by
      have hsub : n - k = j + (n - (k + j)) := by omega
      conv_lhs => rw [hsub, ascPochhammer_eval_add]
      rw [Nat.cast_add, add_assoc]
    rw [Nat.add_sub_cancel_left, show n - k - j = n - (k + j) by omega, hD]
    linear_combination
      ((-1 : R) ^ k * (ascPochhammer R (k + j)).eval A * (ascPochhammer R k).eval B *
        (ascPochhammer R j).eval (D + k) *
        (ascPochhammer R (n - (k + j))).eval (D + ↑(k + j)) *
        (ascPochhammer R (n - (k + j))).eval (E - A)) * hcomb +
      ((n.choose k : R) * ((n - k).choose j : R) * (-1 : R) ^ k * (ascPochhammer R k).eval B *
        (ascPochhammer R j).eval (D + k) *
        (ascPochhammer R (n - (k + j))).eval (D + ↑(k + j)) *
        (ascPochhammer R (n - (k + j))).eval (E - A)) * hA
  rw [sum_congr rfl hterm]; simp_rw [range_eq_Ico]
  rw [sum_Ico_Ico_comm]; simp_rw [← range_eq_Ico]
  refine sum_congr rfl fun m _ ↦ ?_
  have hinner : ∑ k ∈ range (m + 1),
      (n.choose m : R) * (m.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R m).eval A * (ascPochhammer R k).eval B *
        (ascPochhammer R (m - k)).eval (D + k) *
        (ascPochhammer R (n - m)).eval (D + m) *
        (ascPochhammer R (n - m)).eval (E - A) =
      (n.choose m : R) * (ascPochhammer R m).eval A *
        (ascPochhammer R (n - m)).eval (D + m) * (ascPochhammer R (n - m)).eval (E - A) *
        ∑ k ∈ range (m + 1), (m.choose k : R) * (-1 : R) ^ k *
          (ascPochhammer R k).eval (D - (D - B)) * (ascPochhammer R (m - k)).eval (D + k) := by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
    rw [sub_sub_cancel]; ring
  rw [hinner, sum_choose_neg_one_pow_ascPochhammer (D - B) D m]; ring

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

/-- **Sheppard's terminating `₃F₂(1)` transformation** over a characteristic-zero field `K`:
`(E)_n * ₃F₂(-n, A, B; D, E; 1) = (E - A)_n * ₃F₂(-n, A, D - B; D, 1 + A - E - n; 1)`
whenever the denominator Pochhammer factors `(D)_n`, `(E)_n`, and `(1 + A - E - n)_n` are
nonzero. -/
theorem sheppard_terminating_3F2 {K : Type*} [Field K] [CharZero K] (n : ℕ) (A B D E : K)
    (hD : ∀ k < n, D + k ≠ 0) (hE : ∀ k < n, E + k ≠ 0)
    (hEA : ∀ k < n, 1 + A - E - n + k ≠ 0) :
    (ascPochhammer K n).eval E *
        terminatingGeneralized n ![-(n : K), A, B] ![D, E] 1 =
      (ascPochhammer K n).eval (E - A) *
        terminatingGeneralized n ![-(n : K), A, D - B] ![D, 1 + A - E - n] 1 := by
  have hDn : (ascPochhammer K n).eval D ≠ 0 := ascPochhammer_eval_ne_zero hD
  have hEn : (ascPochhammer K n).eval E ≠ 0 := ascPochhammer_eval_ne_zero hE
  have hEAn0 : (ascPochhammer K n).eval (1 + A - E - n) ≠ 0 := ascPochhammer_eval_ne_zero hEA
  apply mul_left_cancel₀ hDn
  rw [← mul_assoc, ← mul_assoc, terminatingGeneralized_def, terminatingGeneralized_def,
    mul_sum, mul_sum]
  have hlhs : ∑ k ∈ range (n + 1),
      (ascPochhammer K n).eval D * (ascPochhammer K n).eval E *
        generalizedCoeff ![-(n : K), A, B] ![D, E] 1 k =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (-1 : K) ^ k *
        (ascPochhammer K k).eval A * (ascPochhammer K k).eval B *
        (ascPochhammer K (n - k)).eval (D + k) * (ascPochhammer K (n - k)).eval (E + k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hDk : (ascPochhammer K k).eval D ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkn hDn
    have hEk : (ascPochhammer K k).eval E ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkn hEn
    have hDs : (ascPochhammer K n).eval D =
        (ascPochhammer K k).eval D * (ascPochhammer K (n - k)).eval (D + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_eval_add]
    have hEs : (ascPochhammer K n).eval E =
        (ascPochhammer K k).eval E * (ascPochhammer K (n - k)).eval (E + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_eval_add]
    have hfk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hneg' : (ascPochhammer K k).eval (-(n : K)) =
        (-1 : K) ^ k * (n.choose k : K) * (k ! : K) :=
      (div_eq_iff hfk).mp (ascPochhammer_eval_neg_natCast_div_factorial (K := K) n k)
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    rw [hDs, hEs, hneg']; field_simp [hfk, hDk, hEk]
  have hrhs : ∑ k ∈ range (n + 1),
      (ascPochhammer K n).eval D * (ascPochhammer K n).eval (E - A) *
        generalizedCoeff ![-(n : K), A, D - B] ![D, 1 + A - E - n] 1 k =
      ∑ k ∈ range (n + 1), (n.choose k : K) *
        (ascPochhammer K k).eval A * (ascPochhammer K k).eval (D - B) *
        (ascPochhammer K (n - k)).eval (D + k) * (ascPochhammer K (n - k)).eval (E - A) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hDk : (ascPochhammer K k).eval D ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkn hDn
    have hEAk : (ascPochhammer K k).eval (1 + A - E - n) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hkn hEAn0
    have hDs : (ascPochhammer K n).eval D =
        (ascPochhammer K k).eval D * (ascPochhammer K (n - k)).eval (D + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_eval_add]
    have hEAn : (ascPochhammer K n).eval (E - A) =
        (-1 : K) ^ k * (ascPochhammer K k).eval (1 + A - E - n) *
          (ascPochhammer K (n - k)).eval (E - A) := by
      have h1 : (ascPochhammer K n).eval (1 + A - E - n) =
          (-1 : K) ^ n * (ascPochhammer K n).eval (E - A) := by
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
          ascPochhammer_eval_one_sub_sub_nat n (E - A)
      have h2 : (ascPochhammer K n).eval (1 + A - E - n) =
          (ascPochhammer K k).eval (1 + A - E - n) *
            (ascPochhammer K (n - k)).eval (1 + A - E - n + k) := by
        conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_eval_add]
        rw [Nat.add_sub_of_le hkn]
      have h3 : (ascPochhammer K (n - k)).eval (1 + A - E - n + k) =
          (-1 : K) ^ (n - k) * (ascPochhammer K (n - k)).eval (E - A) := by
        have harg : (1 : K) + A - E - (n : K) + k = 1 - (E - A) - ((n - k : ℕ) : K) := by
          rw [Nat.cast_sub hkn]; ring
        rw [harg, ascPochhammer_eval_one_sub_sub_nat]
      have hsign : (-1 : K) ^ n * (-1 : K) ^ (n - k) = (-1 : K) ^ k := by
        rw [← pow_add, show n + (n - k) = k + 2 * (n - k) by omega, pow_add, pow_mul]
        norm_num
      have h4 : (-1 : K) ^ n * ((-1 : K) ^ n * (ascPochhammer K n).eval (E - A)) =
          (ascPochhammer K n).eval (E - A) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      calc (ascPochhammer K n).eval (E - A)
          = (-1 : K) ^ n * (ascPochhammer K n).eval (1 + A - E - n) := by rw [h1, h4]
        _ = (-1 : K) ^ n * ((ascPochhammer K k).eval (1 + A - E - n) *
              ((-1 : K) ^ (n - k) * (ascPochhammer K (n - k)).eval (E - A))) := by rw [h2, h3]
        _ = ((-1 : K) ^ n * (-1 : K) ^ (n - k)) * (ascPochhammer K k).eval (1 + A - E - n) *
              (ascPochhammer K (n - k)).eval (E - A) := by ring
        _ = (-1 : K) ^ k * (ascPochhammer K k).eval (1 + A - E - n) *
              (ascPochhammer K (n - k)).eval (E - A) := by rw [hsign]
    have hfk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hneg' : (ascPochhammer K k).eval (-(n : K)) =
        (-1 : K) ^ k * (n.choose k : K) * (k ! : K) :=
      (div_eq_iff hfk).mp (ascPochhammer_eval_neg_natCast_div_factorial (K := K) n k)
    have hsq : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    rw [hDs, hEAn, hneg']
    field_simp [hfk, hDk, hEAk]
    linear_combination
      ((n.choose k : K) * (ascPochhammer K k).eval A * (ascPochhammer K k).eval (D - B) *
        (ascPochhammer K (n - k)).eval (D + k) * (ascPochhammer K (n - k)).eval (E - A)) * hsq
  rw [hlhs, hrhs, sheppard_terminating_3F2_sum]

/-- **Continuous dual Hahn symmetry (`a ↔ b`)**: the pole-free continuous dual Hahn hypergeometric
sum is invariant under exchanging `a` and `b` over any commutative ring `R`. -/
theorem continuousDualHahn_sum_symm_ab {R : Type*} [CommRing R] (n : ℕ) (a b c w : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (a + w) * (ascPochhammer R k).eval (a - w) *
        (ascPochhammer R (n - k)).eval (a + b + k) *
        (ascPochhammer R (n - k)).eval (a + c + k) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (b + w) * (ascPochhammer R k).eval (b - w) *
        (ascPochhammer R (n - k)).eval (b + a + k) *
        (ascPochhammer R (n - k)).eval (b + c + k) := by
  rw [sheppard_terminating_3F2_sum n (a + w) (a - w) (a + b) (a + c),
    sheppard_terminating_3F2_sum n (b + w) (b - w) (b + a) (b + c)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show a + b - (a - w) = b + w by ring, show a + c - (a + w) = c - w by ring,
    show b + a - (b - w) = a + w by ring, show b + c - (b + w) = c - w by ring,
    show b + a + (k : R) = a + b + k by ring]
  ring

/-- **Continuous dual Hahn symmetry (`b ↔ c`)**: the pole-free continuous dual Hahn hypergeometric
sum is invariant under exchanging `b` and `c` over any commutative ring `R`. -/
theorem continuousDualHahn_sum_symm_bc {R : Type*} [CommRing R] (n : ℕ) (a b c w : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (a + w) * (ascPochhammer R k).eval (a - w) *
        (ascPochhammer R (n - k)).eval (a + b + k) *
        (ascPochhammer R (n - k)).eval (a + c + k) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (a + w) * (ascPochhammer R k).eval (a - w) *
        (ascPochhammer R (n - k)).eval (a + c + k) *
        (ascPochhammer R (n - k)).eval (a + b + k) :=
  sum_congr rfl fun _ _ ↦ by ring

/-- **Continuous dual Hahn symmetry (`a ↔ c`)**: the pole-free continuous dual Hahn hypergeometric
sum is invariant under exchanging `a` and `c` over any commutative ring `R`. -/
theorem continuousDualHahn_sum_symm_ac {R : Type*} [CommRing R] (n : ℕ) (a b c w : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (a + w) * (ascPochhammer R k).eval (a - w) *
        (ascPochhammer R (n - k)).eval (a + b + k) *
        (ascPochhammer R (n - k)).eval (a + c + k) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (c + w) * (ascPochhammer R k).eval (c - w) *
        (ascPochhammer R (n - k)).eval (c + b + k) *
        (ascPochhammer R (n - k)).eval (c + a + k) := by
  calc _ = ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (a + w) * (ascPochhammer R k).eval (a - w) *
        (ascPochhammer R (n - k)).eval (a + c + k) *
        (ascPochhammer R (n - k)).eval (a + b + k) :=
        continuousDualHahn_sum_symm_bc n a b c w
    _ = ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (c + w) * (ascPochhammer R k).eval (c - w) *
        (ascPochhammer R (n - k)).eval (c + a + k) *
        (ascPochhammer R (n - k)).eval (c + b + k) :=
        continuousDualHahn_sum_symm_ab n a c b w
    _ = _ := continuousDualHahn_sum_symm_bc n c a b w

end Hypergeometric

/-! ### 2. Complex Euler Beta Integral Representation for `₂F₁(a, b; c; z)` -/

namespace Complex

private lemma neg_one_pow_mul_ringChoose_neg (a : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Ring.choose (-a) n = (ascPochhammer ℂ n).eval a / (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℂ) ^ n * Ring.choose (-a) n * (n ! : ℂ) = (ascPochhammer ℂ n).eval a :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℂ) * Ring.choose (-a) (n + 1) =
        Ring.choose (-a) n * (-a - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-a) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℂ) ^ n * (n ! : ℂ) * (-hchoose) + (a + (n : ℂ)) * hprev

private lemma hasSum_one_sub_cpow_neg (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * w ^ n) ((1 - w) ^ (-a)) := by
  have hw_ball : -w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hw
  have h := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum hw_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul w, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-a) n),
    neg_one_pow_mul_ringChoose_neg]

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ) * z ^ n‖) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a (1 : ℂ) (1 : ℂ)
  have hmem : z ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a (1 : ℂ) (1 : ℂ)).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hz)
  refine ((ordinaryHypergeometricSeries ℂ a (1 : ℂ) (1 : ℂ)).summable_norm_apply hmem).congr
    fun n ↦ ?_
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, ascPochhammer_eval_one]
  congr 1; field_simp [hn_ne]

private lemma ne_neg_natCast_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) : w ≠ -(k : ℂ) := by
  intro h
  have hre : w.re = -(k : ℝ) := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma add_natCast_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    w + (k : ℂ) ≠ 0 := by
  intro h
  have hre : w.re + (k : ℝ) = 0 := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma betaIntegral_eq_gamma_div {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    betaIntegral u v = Gamma u * Gamma v / Gamma (u + v) := by
  have huv : 0 < (u + v).re := by rw [add_re]; exact add_pos hu hv
  have hGuv : Gamma (u + v) ≠ 0 := Gamma_ne_zero (ne_neg_natCast_of_re_pos huv)
  rw [eq_div_iff hGuv, mul_comm, ← Gamma_mul_Gamma_eq_betaIntegral hu hv]

/-- **Left-parameter natural shift for `Complex.betaIntegral`**: for `0 < b.re` and
`0 < (c - b).re`, `Β(b + n, c - b) = ((b)_n / (c)_n) * Β(b, c - b)`. -/
theorem betaIntegral_add_nat_left {b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re) (n : ℕ) :
    betaIntegral (b + n) (c - b) =
      ((ascPochhammer ℂ n).eval b / (ascPochhammer ℂ n).eval c) * betaIntegral b (c - b) := by
  have hc : 0 < c.re := by
    have hre : (c - b).re = c.re - b.re := sub_re c b
    linarith
  have hbn : 0 < (b + n).re := by rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero (ne_neg_natCast_of_re_pos hb)
  have hGc : Gamma c ≠ 0 := Gamma_ne_zero (ne_neg_natCast_of_re_pos hc)
  have hpc : (ascPochhammer ℂ n).eval c ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero fun k _ ↦ add_natCast_ne_zero_of_re_pos hc k
  have hGbn : Gamma (b + n) = (ascPochhammer ℂ n).eval b * Gamma b :=
    (div_eq_iff hGb).mp (Gamma_add_nat_div_Gamma_eq b (ne_neg_natCast_of_re_pos hb))
  have hGcn : Gamma (c + n) = (ascPochhammer ℂ n).eval c * Gamma c :=
    (div_eq_iff hGc).mp (Gamma_add_nat_div_Gamma_eq c (ne_neg_natCast_of_re_pos hc))
  rw [betaIntegral_eq_gamma_div hbn hcb, betaIntegral_eq_gamma_div hb hcb,
    show b + (n : ℂ) + (c - b) = c + n by ring, show b + (c - b) = c by ring, hGbn, hGcn]
  field_simp [hGb, hGc, hpc]

/-- Integrability of the complex Euler hypergeometric integrand
`t ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - t * z) ^ (-a)` on `(0, 1)` when `‖z‖ < 1`,
`0 < b.re`, and `0 < (c - b).re`. -/
theorem integrableOn_eulerHypergeometricIntegrand {a b c z : ℂ} (hz : ‖z‖ < 1)
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
        (1 - (t : ℂ) * z) ^ (-a))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hbeta := betaIntegral_convergent hb hcb
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * z) ^ (-a)) (Set.uIcc 0 1) := by
    refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine ContinuousAt.cpow (by fun_prop) (by fun_prop) ?_
    have hnorm : ‖-((t : ℂ) * z)‖ < 1 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz
    simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one hnorm
  have hint := hbeta.mul_continuousOn hcont
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint
  exact hint.congr_fun (fun t _ ↦ by push_cast; rfl) measurableSet_Ioo

/-- **Complex Euler Beta integral representation for `₂F₁(a, b; c; z)`**: for `‖z‖ < 1`,
`0 < b.re`, and `0 < (c - b).re`,
`ordinaryHypergeometric a b c z = (Complex.betaIntegral b (c - b))⁻¹ *`
`∫ t in Ioo 0 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - t * z) ^ (-a)`. -/
theorem ordinaryHypergeometric_eq_betaIntegral {a b c z : ℂ} (hz : ‖z‖ < 1)
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    ordinaryHypergeometric a b c z =
      (betaIntegral b (c - b))⁻¹ *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) := by
  have hc : 0 < c.re := by
    have hre : (c - b).re = c.re - b.re := sub_re c b
    linarith
  have hB_ne : betaIntegral b (c - b) ≠ 0 := by
    rw [betaIntegral_eq_gamma_div hb hcb, show b + (c - b) = c by ring]
    exact div_ne_zero
      (mul_ne_zero (Gamma_ne_zero (ne_neg_natCast_of_re_pos hb))
        (Gamma_ne_zero (ne_neg_natCast_of_re_pos hcb)))
      (Gamma_ne_zero (ne_neg_natCast_of_re_pos hc))
  let F : ℕ → ℝ → ℂ := fun n t ↦
    ((ascPochhammer ℂ n).eval a / (n ! : ℂ) * z ^ n) *
      ((t : ℂ) ^ (b + n - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro n
    have hbn : 0 < (b + n).re := by rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hbi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent hbn hcb)
    exact (hbi.congr_fun (fun t _ ↦ by push_cast; rfl) measurableSet_Ioo).const_mul _
  have hreal_int : IntegrableOn (fun t : ℝ ↦ t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨hb, hcb⟩
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖) := by
    have hC := summable_norm_ascPochhammer_div_factorial_mul_pow a hz
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hC.mul_right (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1)))
    have hnorm_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ‖F n t‖ ≤ ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ) * z ^ n‖ *
          (t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1)) := by
      intro t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      simp only [F, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, norm_cpow_eq_rpow_re_of_pos h1t,
        sub_re, add_re, natCast_re, one_re]
      have ht_pow : t ^ (b.re + (n : ℝ) - 1) ≤ t ^ (b.re - 1) := by
        rw [show b.re + (n : ℝ) - 1 = (b.re - 1) + n by ring, Real.rpow_add ht.1,
          Real.rpow_natCast]
        exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) (pow_le_one₀ ht.1.le ht.2.le)
      have h1t_nn : 0 ≤ (1 - t) ^ ((c - b).re - 1) := Real.rpow_nonneg h1t.le _
      gcongr
    calc ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
            ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ) * z ^ n‖ *
              (t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1)) :=
          setIntegral_mono_on (hF_int n).norm (hreal_int.const_mul _) measurableSet_Ioo hnorm_le
      _ = ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ) * z ^ n‖ *
            ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1) :=
          integral_const_mul _ _
  have htsum_int := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpointwise : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, F n t) =
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) := by
    intro t ht
    have htz : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2.le).trans_lt hz
    have hs := (hasSum_one_sub_cpow_neg a htz).mul_left
      ((t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1))
    refine (hs.congr_fun fun n ↦ ?_).tsum_eq
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have hcpow : (t : ℂ) ^ (b - 1) * (t : ℂ) ^ n = (t : ℂ) ^ (b + n - 1) := by
      rw [← cpow_natCast (t : ℂ) n, ← cpow_add _ _ ht_ne]; congr 1; ring
    dsimp only [F]; rw [mul_pow, ← hcpow]; ring
  have hint_eq : (∫ t in Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, F n t) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) :=
    setIntegral_congr_fun measurableSet_Ioo hpointwise
  rw [hint_eq] at htsum_int
  have hscaled := htsum_int.mul_left (betaIntegral b (c - b))⁻¹
  refine (hasSum_ordinaryHypergeometric a b c hz).unique (hscaled.congr_fun fun n ↦ ?_)
  have hFn_int : (∫ t in Set.Ioo (0 : ℝ) 1, F n t) =
      ((ascPochhammer ℂ n).eval a / (n ! : ℂ) * z ^ n) * betaIntegral (b + n) (c - b) := by
    dsimp only [F]
    rw [integral_const_mul]; congr 1
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by push_cast; rfl
  have hpc : (ascPochhammer ℂ n).eval c ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero fun k _ ↦ add_natCast_ne_zero_of_re_pos hc k
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [hFn_int, betaIntegral_add_nat_left hb hcb n]
  simp only [ordinaryHypergeometricCoefficient]
  field_simp [hB_ne, hpc, hn_ne]

/-- **Gamma-normalized complex Euler Beta integral representation for `₂F₁(a, b; c; z)`**: for
`‖z‖ < 1`, `0 < b.re`, and `0 < (c - b).re`,
`ordinaryHypergeometric a b c z = Γ(c) / (Γ(b) * Γ(c - b)) *`
`∫ t in Ioo 0 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - t * z) ^ (-a)`. -/
theorem ordinaryHypergeometric_eq_gamma_mul_betaIntegral {a b c z : ℂ} (hz : ‖z‖ < 1)
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    ordinaryHypergeometric a b c z =
      Gamma c / (Gamma b * Gamma (c - b)) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) := by
  rw [ordinaryHypergeometric_eq_betaIntegral hz hb hcb, betaIntegral_eq_gamma_div hb hcb,
    show b + (c - b) = c by ring, inv_div]

/-! ### 3. Complex Gauss Summation Theorem at `z = 1` -/

private lemma isEquivalent_Gamma_natCast_add_one_add_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    (fun n : ℕ ↦ Gamma ((n : ℂ) + 1 + s)) ~[atTop] fun n : ℕ ↦ (n : ℂ) ^ s * (n ! : ℂ) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hs_ne : ∀ k : ℕ, s ≠ -(k : ℂ) := ne_neg_natCast_of_re_pos hs
  have hΓ : Gamma s ≠ 0 := Gamma_ne_zero hs_ne
  have hlim : Tendsto (fun n : ℕ ↦ Gamma s / GammaSeq s n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := Gamma s)).div (GammaSeq_tendsto_Gamma s) hΓ
    rwa [div_self hΓ] at h
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hprod : ∏ j ∈ range (n + 1), (s + j) = (ascPochhammer ℂ (n + 1)).eval s := by
    clear hn hlim
    induction n + 1 with
    | zero => simp
    | succ m ih => rw [prod_range_succ, ih, ascPochhammer_succ_eval]
  have hGsn : Gamma (s + ((n + 1 : ℕ) : ℂ)) = (ascPochhammer ℂ (n + 1)).eval s * Gamma s :=
    (div_eq_iff hΓ).mp (Gamma_add_nat_div_Gamma_eq s hs_ne)
  have hpoch_ne : (ascPochhammer ℂ (n + 1)).eval s ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero fun k _ ↦ add_natCast_ne_zero_of_re_pos hs k
  have hns_ne : (n : ℂ) ^ s ≠ 0 := by
    rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]; exact exp_ne_zero _
  have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [Pi.div_apply, GammaSeq, hprod]
  rw [show (n : ℂ) + 1 + s = s + ((n + 1 : ℕ) : ℂ) by push_cast; ring, hGsn]
  field_simp [hΓ, hpoch_ne, hns_ne, hfac_ne]

/-- **Complex Euler limit formula in ratio form**: for every `s : ℂ`,
`Complex.Gamma (n + 1 + s) ~[atTop] (n : ℂ) ^ s * n!`. -/
theorem isEquivalent_Gamma_natCast_add_one_add (s : ℂ) :
    (fun n : ℕ ↦ Gamma ((n : ℂ) + 1 + s)) ~[atTop] fun n : ℕ ↦ (n : ℂ) ^ s * (n ! : ℂ) := by
  suffices h : ∀ N : ℕ, ∀ s : ℂ, 0 < (s + N).re →
      (fun n : ℕ ↦ Gamma ((n : ℂ) + 1 + s)) ~[atTop] fun n : ℕ ↦ (n : ℂ) ^ s * (n ! : ℂ) by
    obtain ⟨N, hN⟩ := exists_nat_gt (-s.re)
    exact h N s (by rw [add_re, natCast_re]; linarith)
  intro N
  induction N with
  | zero => exact fun s hs ↦ isEquivalent_Gamma_natCast_add_one_add_of_re_pos (by simpa using hs)
  | succ N ih =>
    intro s hs
    have hshift := ih (s + 1) (by
      simp only [add_re, one_re, natCast_re, Nat.cast_succ] at hs ⊢; linarith)
    have hlin : (fun n : ℕ ↦ (n : ℂ) + (1 + s)) ~[atTop] fun n : ℕ ↦ (n : ℂ) := by
      refine Asymptotics.isEquivalent_of_tendsto_one ?_
      have hquot0 : Tendsto (fun n : ℕ ↦ (1 + s) / (n : ℂ)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hreal := tendsto_const_nhds (x := ‖1 + s‖).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ))
        exact hreal.congr fun n ↦ by simp
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℂ) + (1 + s) / (n : ℂ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hquot0
      rw [add_zero] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [Pi.div_apply]; field_simp [hn']
    refine ((hshift.div hlin).congr_left ?_).congr_right ?_
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (-(1 + s).re)] with n hn
      have hne : (n : ℂ) + 1 + s ≠ 0 := by
        intro h0
        have hre : (n : ℝ) + (1 + s).re = 0 := by
          simpa [add_assoc] using congrArg Complex.re h0
        linarith
      simp only [Pi.div_apply]
      rw [show (n : ℂ) + 1 + (s + 1) = (n + 1 + s) + 1 by ring, Gamma_add_one _ hne, add_assoc,
        mul_div_cancel_left₀ _ (by rwa [← add_assoc])]
    · filter_upwards [eventually_ne_atTop 0] with n hn
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [Pi.div_apply]
      rw [cpow_add _ _ hn', cpow_one]
      field_simp [hn']

private lemma isEquivalent_ordinaryHypergeometricCoefficient {a b c : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hc : ∀ k : ℕ, c + k ≠ 0) :
    (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n) ~[atTop]
      fun n : ℕ ↦ (Gamma c / (Gamma a * Gamma b)) * (n : ℂ) ^ (a + b - c - 1) := by
  have hc' : ∀ k : ℕ, c ≠ -k := fun k hk ↦ hc k (by linear_combination hk)
  have hGa := Gamma_ne_zero ha
  have hGb := Gamma_ne_zero hb
  have hGc := Gamma_ne_zero hc'
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
      Gamma c / (Gamma a * Gamma b))).mul
    (((isEquivalent_Gamma_natCast_add_one_add (a - 1)).mul
      (isEquivalent_Gamma_natCast_add_one_add (b - 1))).div
      ((isEquivalent_Gamma_natCast_add_one_add 0).mul
        (isEquivalent_Gamma_natCast_add_one_add (c - 1))))
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hGcn_ne : Gamma (c + n) ≠ 0 :=
      Gamma_ne_zero fun k hk ↦ hc (n + k) (by push_cast; linear_combination hk)
    have hfac : Gamma ((n : ℂ) + 1 + 0) = (n ! : ℂ) := by
      rw [add_zero, Gamma_nat_eq_factorial]
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [hfac, show (n : ℂ) + 1 + (a - 1) = a + n by ring,
      show (n : ℂ) + 1 + (b - 1) = b + n by ring, show (n : ℂ) + 1 + (c - 1) = c + n by ring,
      ordinaryHypergeometricCoefficient, ← Gamma_add_nat_div_Gamma_eq a ha,
      ← Gamma_add_nat_div_Gamma_eq b hb, ← Gamma_add_nat_div_Gamma_eq c hc']
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hGa, hGb, hGc, hGcn_ne, hn_ne]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [Pi.mul_apply, Pi.div_apply, cpow_zero, one_mul]
    congr 1
    rw [show (n : ℂ) ^ (a - 1) * (n ! : ℂ) * ((n : ℂ) ^ (b - 1) * (n ! : ℂ)) /
      ((n ! : ℂ) * ((n : ℂ) ^ (c - 1) * (n ! : ℂ))) =
      (n : ℂ) ^ (a - 1) * (n : ℂ) ^ (b - 1) / (n : ℂ) ^ (c - 1) by field_simp [hfac],
      ← cpow_add _ _ hn_ne, ← cpow_sub _ _ hn_ne]
    congr 1; ring

private lemma eventually_zero_of_neg_nat {a b c : ℂ}
    (hab : (∃ k : ℕ, a = -k) ∨ ∃ k : ℕ, b = -k) :
    ∃ K : ℕ, ∀ n, K < n → ordinaryHypergeometricCoefficient a b c n = 0 := by
  rcases hab with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> refine ⟨k, fun n hkn ↦ ?_⟩ <;>
    (have h0 := ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) hkn
     simp [ordinaryHypergeometricCoefficient, h0])

/-- At `z = 1`, `ordinaryHypergeometricCoefficient a b c` is absolutely summable over `ℂ` when
`c + n ≠ 0` (`∀ n : ℕ`) and `0 < (c - a - b).re`. -/
theorem summable_norm_ordinaryHypergeometricCoefficient {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n‖) := by
  by_cases hab : (∃ k : ℕ, a = -k) ∨ ∃ k : ℕ, b = -k
  · obtain ⟨K, hK⟩ := eventually_zero_of_neg_nat (c := c) hab
    refine summable_of_ne_finset_zero (s := range (K + 1)) fun n hn ↦ ?_
    rw [hK n (by rw [mem_range, not_lt] at hn; omega), norm_zero]
  push Not at hab
  have hexp : (a + b - c - 1).re < -1 := by
    simp only [sub_re, add_re, one_re] at hcab ⊢; linarith
  have hsum := (Real.summable_nat_rpow.mpr hexp).mul_left ‖Gamma c / (Gamma a * Gamma b)‖
  refine summable_of_isBigO_nat hsum ((isEquivalent_ordinaryHypergeometricCoefficient hab.1 hab.2
    hc).isBigO.norm_left.trans ?_)
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [one_mul, norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hn_pos.le _))]

/-- At `z = 1`, `ordinaryHypergeometricCoefficient a b c` is summable over `ℂ` when
`c + n ≠ 0` (`∀ n : ℕ`) and `0 < (c - a - b).re`. -/
theorem summable_ordinaryHypergeometricCoefficient {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    Summable (ordinaryHypergeometricCoefficient a b c) :=
  (summable_norm_ordinaryHypergeometricCoefficient hc hcab).of_norm

private lemma tendsto_natCast_mul_ordinaryHypergeometricCoefficient_zero {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1))
      atTop (𝓝 0) := by
  by_cases hab : (∃ k : ℕ, a = -k) ∨ ∃ k : ℕ, b = -k
  · obtain ⟨K, hK⟩ := eventually_zero_of_neg_nat (c := c) hab
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun n hn ↦ ?_
    rw [hK (n + 1) (by omega), mul_zero]
  push Not at hab
  suffices h : Tendsto (fun m : ℕ ↦ (m : ℂ) * ordinaryHypergeometricCoefficient a b c m)
      atTop (𝓝 0) from (h.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp
  have heq := (Asymptotics.IsEquivalent.refl (u := fun m : ℕ ↦ (m : ℂ))).mul
    (isEquivalent_ordinaryHypergeometricCoefficient hab.1 hab.2 hc)
  have hlim : Tendsto (fun m : ℕ ↦ (Gamma c / (Gamma a * Gamma b)) *
      (m : ℂ) ^ (a + b - c)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr := ((tendsto_rpow_neg_atTop hcab).comp tendsto_natCast_atTop_atTop).const_mul
      ‖Gamma c / (Gamma a * Gamma b)‖
    rw [mul_zero] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    simp only [Function.comp_apply, norm_mul]
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hm_pos]
    congr 2; simp only [sub_re, add_re]; ring
  refine heq.symm.tendsto_nhds (hlim.congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simp only [Pi.mul_apply]
  calc Gamma c / (Gamma a * Gamma b) * (m : ℂ) ^ (a + b - c)
      = Gamma c / (Gamma a * Gamma b) * ((m : ℂ) ^ (1 : ℂ) * (m : ℂ) ^ (a + b - c - 1)) := by
        rw [← cpow_add _ _ hm_ne, show (1 : ℂ) + (a + b - c - 1) = a + b - c by ring]
    _ = (m : ℂ) * (Gamma c / (Gamma a * Gamma b) * (m : ℂ) ^ (a + b - c - 1)) := by
        rw [cpow_one]; ring

private lemma tsum_ordinaryHypergeometricCoefficient_step {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n) =
      (c - a) * (c - b) / (c * (c - a - b)) *
        ∑' n : ℕ, ordinaryHypergeometricCoefficient a b (c + 1) n := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hcab_ne : c - a - b ≠ 0 := fun h ↦ by simp [h] at hcab
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hc (n + 1)
  have hcab1 : 0 < (c + 1 - a - b).re := by
    simp only [sub_re, add_re, one_re] at hcab ⊢; linarith
  have hs0 := summable_ordinaryHypergeometricCoefficient hc hcab
  have hs1 := summable_ordinaryHypergeometricCoefficient (a := a) (b := b) hc1 hcab1
  let w : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0
    | m + 1 => c * (((m : ℂ) + 1) * ordinaryHypergeometricCoefficient a b c (m + 1))
  have htele : ∀ n : ℕ, w n - w (n + 1) =
      c * (c - a - b) * ordinaryHypergeometricCoefficient a b c n -
        (c - a) * (c - b) * ordinaryHypergeometricCoefficient a b (c + 1) n := fun n ↦ by
    cases n with
    | zero =>
      dsimp only [w]
      simp only [ordinaryHypergeometricCoefficient, Nat.cast_zero, zero_add, one_mul,
        ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X, Nat.factorial_zero, Nat.cast_one,
        inv_one, Nat.factorial_one]; field_simp [hc0]; ring
    | succ m =>
      have hpoch_c1 : (ascPochhammer ℂ (m + 1)).eval (c + 1) ≠ 0 :=
        Hypergeometric.ascPochhammer_eval_ne_zero fun j _ ↦ hc1 j
      have hm_fac : ((m + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
      have hm2_ne : ((m : ℂ) + 1 + 1) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (m + 1)
      have hcm1_ne : c + ((m + 1 : ℕ) : ℂ) ≠ 0 := hc (m + 1)
      have hcs : (ascPochhammer ℂ (m + 1)).eval c =
          c * (ascPochhammer ℂ (m + 1)).eval (c + 1) / (c + ((m + 1 : ℕ) : ℂ)) :=
        (eq_div_iff hcm1_ne).mpr (ascPochhammer_eval_succ (m + 1) c).symm
      change w (m + 1) - w (m + 2) = _
      dsimp only [w, ordinaryHypergeometricCoefficient]
      rw [ascPochhammer_succ_eval (m + 1) a, ascPochhammer_succ_eval (m + 1) b,
        Hypergeometric.ascPochhammer_eval_succ_left (m + 1) c, Nat.factorial_succ (m + 1), hcs]
      push_cast at hcm1_ne ⊢; field_simp [hc0, hpoch_c1, hm_fac, hm2_ne, hcm1_ne]; ring
  have hw_lim : Tendsto w atTop (𝓝 0) := by
    have h := (tendsto_natCast_mul_ordinaryHypergeometricCoefficient_zero hc hcab).const_mul c
    rw [mul_zero] at h; exact (tendsto_add_atTop_iff_nat 1).mp h
  have hdiff_sum := (hs0.hasSum.mul_left (c * (c - a - b))).sub
    (hs1.hasSum.mul_left ((c - a) * (c - b)))
  have hsum_zero : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (w n - w (n + 1))) atTop (𝓝 0) := by
    have hsub : (fun N : ℕ ↦ ∑ n ∈ range N, (w n - w (n + 1))) = fun N ↦ -w N :=
      funext fun N ↦ by rw [sum_range_sub', show w 0 = 0 from rfl, zero_sub]
    rw [hsub]; simpa using hw_lim.neg
  have hdiff := tendsto_nhds_unique (hdiff_sum.congr_fun htele).tendsto_sum_nat hsum_zero
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hc0 hcab_ne)]; linear_combination hdiff

private lemma norm_le_norm_add_ofReal {w : ℂ} (hw : 0 < w.re) {r : ℝ} (hr : 0 ≤ r) :
    ‖w‖ ≤ ‖w + (r : ℂ)‖ := by
  have hsq : ‖w‖ ^ 2 ≤ ‖w + (r : ℂ)‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, add_re, add_im,
      ofReal_re, ofReal_im, add_zero]
    nlinarith
  nlinarith [norm_nonneg w, norm_nonneg (w + (r : ℂ))]

private lemma norm_ascPochhammer_le_add_ofReal (n : ℕ) {w : ℂ} (hw : 0 < w.re) {r : ℝ}
    (hr : 0 ≤ r) :
    ‖(ascPochhammer ℂ n).eval w‖ ≤ ‖(ascPochhammer ℂ n).eval (w + (r : ℂ))‖ := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul, norm_mul,
      show w + (r : ℂ) + (j : ℂ) = (w + (j : ℂ)) + (r : ℂ) by ring]
    have hwj : 0 < (w + (j : ℂ)).re := by
      rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) j]
    exact mul_le_mul ih (norm_le_norm_add_ofReal hwj hr) (norm_nonneg _) (norm_nonneg _)

/-- **Complex Gauss summation theorem at `z = 1`**: for all complex parameters `a, b, c : ℂ`
satisfying `∀ n : ℕ, c + n ≠ 0` and `0 < (c - a - b).re`,
`HasSum (ordinaryHypergeometricCoefficient a b c) (Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b)))`.
-/
theorem hasSum_ordinaryHypergeometricCoefficient {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    HasSum (ordinaryHypergeometricCoefficient a b c)
      (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) := by
  have hs := summable_ordinaryHypergeometricCoefficient hc hcab
  suffices htsum : (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n) =
      Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) from
    htsum ▸ hs.hasSum
  set F : ℂ → ℂ := fun γ ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b γ n
  have hiter : ∀ k : ℕ, F c =
      ((ascPochhammer ℂ k).eval (c - a) * (ascPochhammer ℂ k).eval (c - b)) /
        ((ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval (c - a - b)) * F (c + k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hck : ∀ n : ℕ, (c + k) + n ≠ 0 := fun n ↦ by
        simpa [add_assoc, ← Nat.cast_add] using hc (k + n)
      have hcab_k : 0 < (c + k - a - b).re := by
        simp only [sub_re, add_re, natCast_re] at hcab ⊢; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hstep := tsum_ordinaryHypergeometricCoefficient_step (a := a) (b := b) hck hcab_k
      change F (c + k) = _ * F (c + k + 1) at hstep
      rw [show c + (k : ℂ) - a - b = c - a - b + k by ring,
        show c + (k : ℂ) - a = c - a + k by ring,
        show c + (k : ℂ) - b = c - b + k by ring] at hstep
      rw [ih, hstep, Nat.cast_succ, ← add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have hc_ne : c + (k : ℂ) ≠ 0 := hc k
      have hcab_ne : c - a - b + (k : ℂ) ≠ 0 := add_natCast_ne_zero_of_re_pos hcab k
      have hpc : (ascPochhammer ℂ k).eval c ≠ 0 :=
        Hypergeometric.ascPochhammer_eval_ne_zero fun j _ ↦ hc j
      have hpcab : (ascPochhammer ℂ k).eval (c - a - b) ≠ 0 :=
        Hypergeometric.ascPochhammer_eval_ne_zero fun j _ ↦ add_natCast_ne_zero_of_re_pos hcab j
      field_simp [hc_ne, hcab_ne, hpc, hpcab]
  have hF_lim : Tendsto (fun k : ℕ ↦ F (c + k)) atTop (𝓝 1) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 - c.re)
    have hcK_re : 1 < (c + (K : ℂ)).re := by rw [add_re, natCast_re]; linarith
    have hcK_pos : 0 < (c + (K : ℂ)).re := by linarith
    have hmaj := summable_norm_ordinaryHypergeometricCoefficient (a := a) (b := b) (c := c + K)
      (fun n ↦ add_natCast_ne_zero_of_re_pos hcK_pos n)
      (by simp only [sub_re, add_re, natCast_re] at hcab ⊢; linarith [Nat.cast_nonneg (α := ℝ) K])
    suffices hshift : Tendsto (fun m : ℕ ↦ F (c + ↑(m + K))) atTop (𝓝 1) from
      (tendsto_add_atTop_iff_nat K).mp hshift
    have hdom : Tendsto
        (fun m : ℕ ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b (c + ↑(m + K)) n)
        atTop (𝓝 (∑' n : ℕ, if n = 0 then (1 : ℂ) else 0)) := by
      refine tendsto_tsum_of_dominated_convergence hmaj (fun n ↦ ?_)
        (Eventually.of_forall fun m n ↦ ?_)
      · cases n with
        | zero => simp [ordinaryHypergeometricCoefficient]
        | succ n =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hdiv : Tendsto
              (fun m : ℕ ↦ ‖(ascPochhammer ℂ (n + 1)).eval (c + ↑(m + K))‖) atTop atTop := by
            refine tendsto_atTop_mono (fun m ↦ ?_)
              (tendsto_atTop_add_const_left atTop c.re
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)))
            rw [Hypergeometric.ascPochhammer_eval_succ_left, norm_mul]
            have h1_le : ∀ j : ℕ, 1 ≤ ‖(ascPochhammer ℂ j).eval (c + ↑(m + K) + 1)‖ := by
              intro j; induction j with
              | zero => simp
              | succ j ihj =>
                rw [ascPochhammer_succ_eval, norm_mul]
                have hfac1 : (1 : ℝ) ≤ ‖c + ↑(m + K) + 1 + (j : ℂ)‖ := by
                  refine le_trans ?_ (re_le_norm _)
                  simp only [add_re, natCast_re, one_re, Nat.cast_add]
                  linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
                nlinarith
            have hre_le : c.re + ((m + K : ℕ) : ℝ) ≤ ‖c + ↑(m + K)‖ := by
              simpa [add_re, natCast_re] using re_le_norm (c + ↑(m + K))
            have hpos : 0 ≤ c.re + ((m + K : ℕ) : ℝ) := by
              push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
            dsimp only [Function.comp_apply]
            nlinarith [h1_le n]
          have hinv_zero : Tendsto
              (fun m : ℕ ↦ ((ascPochhammer ℂ (n + 1)).eval (c + ↑(m + K)))⁻¹) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            exact (tendsto_inv_atTop_zero.comp hdiv).congr fun m ↦ by simp
          simpa only [ordinaryHypergeometricCoefficient, mul_zero] using
            hinv_zero.const_mul
              (((n + 1)! : ℂ)⁻¹ * (ascPochhammer ℂ (n + 1)).eval a *
                (ascPochhammer ℂ (n + 1)).eval b)
      · have hle : ‖(ascPochhammer ℂ n).eval (c + (K : ℂ))‖ ≤
            ‖(ascPochhammer ℂ n).eval (c + ↑(m + K))‖ := by
          have heq : c + ↑(m + K) = (c + (K : ℂ)) + ((m : ℝ) : ℂ) := by push_cast; ring
          rw [heq]; exact norm_ascPochhammer_le_add_ofReal n hcK_pos (Nat.cast_nonneg m)
        have hpos : 0 < ‖(ascPochhammer ℂ n).eval (c + (K : ℂ))‖ :=
          norm_pos_iff.mpr (Hypergeometric.ascPochhammer_eval_ne_zero fun j _ ↦
            add_natCast_ne_zero_of_re_pos hcK_pos j)
        simp only [ordinaryHypergeometricCoefficient, norm_mul, norm_inv]
        gcongr
    simpa only [F, tsum_ite_eq] using hdom
  have hratio_lim : Tendsto (fun k : ℕ ↦
      ((ascPochhammer ℂ k).eval (c - a) * (ascPochhammer ℂ k).eval (c - b)) /
        ((ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval (c - a - b)))
      atTop (𝓝 (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)))) := by
    by_cases hca : ∃ j : ℕ, c - a = -j
    · obtain ⟨j, hj⟩ := hca; rw [hj, Gamma_neg_nat_eq_zero, zero_mul, div_zero]
      exact tendsto_atTop_of_eventually_const (i₀ := j + 1) fun k hk ↦ by
        rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), zero_mul, zero_div]
    by_cases hcb : ∃ j : ℕ, c - b = -j
    · obtain ⟨j, hj⟩ := hcb; rw [hj, Gamma_neg_nat_eq_zero, mul_zero, div_zero]
      exact tendsto_atTop_of_eventually_const (i₀ := j + 1) fun k hk ↦ by
        rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), mul_zero, zero_div]
    push Not at hca hcb
    have heq := (isEquivalent_ordinaryHypergeometricCoefficient (a := c - a) (b := c - b)
      (c := c) hca hcb hc).div
      (isEquivalent_ordinaryHypergeometricCoefficient (a := c - a - b) (b := 1) (c := 1)
        (ne_neg_natCast_of_re_pos hcab)
        (ne_neg_natCast_of_re_pos (by simp))
        (add_natCast_ne_zero_of_re_pos (by simp)))
    have hconst_lim : Tendsto (fun k : ℕ ↦
        ordinaryHypergeometricCoefficient (c - a) (c - b) c k /
          ordinaryHypergeometricCoefficient (c - a - b) 1 1 k) atTop
        (𝓝 (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)))) := by
      refine heq.symm.tendsto_nhds ((tendsto_const_nhds (x :=
        Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)))).congr' ?_)
      filter_upwards [eventually_ne_atTop 0] with k hk
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have hGcab : Gamma (c - a - b) ≠ 0 := Gamma_ne_zero (ne_neg_natCast_of_re_pos hcab)
      have hexp1 : c - a + (c - b) - c - 1 = c - a - b - 1 := by ring
      have hexp2 : c - a - b + 1 - 1 - 1 = c - a - b - 1 := by ring
      simp only [Pi.div_apply, Gamma_one, mul_one, hexp1, hexp2]
      have hrp : (k : ℂ) ^ (c - a - b - 1) ≠ 0 := by
        rw [cpow_def_of_ne_zero hk_ne]; exact exp_ne_zero _
      field_simp [hGcab, hrp]
    refine hconst_lim.congr fun k ↦ ?_
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    field_simp [hk_ne]
  have hprod := hratio_lim.mul hF_lim
  rw [mul_one] at hprod
  exact tendsto_nhds_unique tendsto_const_nhds (hprod.congr fun k ↦ (hiter k).symm)

/-- **Complex Gauss summation formula (`tsum` form)** at `z = 1`. -/
theorem tsum_ordinaryHypergeometricCoefficient {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n) =
      Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) :=
  (hasSum_ordinaryHypergeometricCoefficient hc hcab).tsum_eq

/-- **Complex Gauss summation theorem at `z = 1`** in the Euler-integral parameter regime
`0 < b.re`, `0 < (c - b).re`, and `0 < (c - a - b).re`. -/
theorem hasSum_ordinaryHypergeometricCoefficient_of_re_pos {a b c : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b).re) :
    HasSum (ordinaryHypergeometricCoefficient a b c)
      (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) := by
  have hc_re : 0 < c.re := by
    have hre : (c - b).re = c.re - b.re := sub_re c b
    linarith
  exact hasSum_ordinaryHypergeometricCoefficient (add_natCast_ne_zero_of_re_pos hc_re) hcab

/-- Non-vacuity witness for `Complex.tsum_ordinaryHypergeometricCoefficient`:
`₂F₁(1, 1; 3; 1) = 2`. -/
theorem tsum_ordinaryHypergeometricCoefficient_one_one_three :
    (∑' n : ℕ, ordinaryHypergeometricCoefficient (1 : ℂ) 1 3 n) = 2 := by
  rw [tsum_ordinaryHypergeometricCoefficient
    (add_natCast_ne_zero_of_re_pos (by norm_num : 0 < (3 : ℂ).re))
    (by norm_num : 0 < ((3 : ℂ) - 1 - 1).re)]
  have hG3 : Gamma (3 : ℂ) = 2 := by
    rw [show (3 : ℂ) = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have hG2 : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = (1 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num
  rw [show (3 : ℂ) - 1 - 1 = 1 by norm_num, show (3 : ℂ) - 1 = 2 by norm_num, hG3, hG2,
    Gamma_one]
  norm_num

/-- Non-real complex witness for `Complex.hasSum_ordinaryHypergeometricCoefficient`:
`HasSum (ordinaryHypergeometricCoefficient I (-I) 1) (1 / (Γ(1 - I) * Γ(1 + I)))`. -/
theorem hasSum_ordinaryHypergeometricCoefficient_I_neg_I_one :
    HasSum (ordinaryHypergeometricCoefficient I (-I) 1)
      (1 / (Gamma (1 - I) * Gamma (1 + I))) := by
  have h := hasSum_ordinaryHypergeometricCoefficient
    (a := I) (b := -I) (c := 1)
    (add_natCast_ne_zero_of_re_pos (by simp))
    (by simp)
  simpa [sub_neg_eq_add, Gamma_one] using h

/-- Sharpness witness for `0 < (c - a - b).re` in complex Gauss summation: at
`(a, b, c) = (1, 1, 2)` the non-pole condition holds and `(c - a - b).re = 0`, yet the series
reduces to the harmonic series `∑ (n + 1)⁻¹` and is not summable. -/
theorem not_summable_ordinaryHypergeometricCoefficient_one_one_two :
    ¬ Summable (ordinaryHypergeometricCoefficient (1 : ℂ) 1 2) := by
  intro hs
  have hre := Complex.reCLM.summable hs
  have hterm : (fun n : ℕ ↦ Complex.reCLM (ordinaryHypergeometricCoefficient (1 : ℂ) 1 2 n)) =
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
    funext n
    have h2 : (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1)! : ℂ) := by
      have h1 : (ascPochhammer ℂ (n + 1)).eval (1 : ℂ) =
          (1 : ℂ) * (ascPochhammer ℂ n).eval (2 : ℂ) := by
        simpa [one_add_one_eq_two] using
          Hypergeometric.ascPochhammer_eval_succ_left (R := ℂ) n (1 : ℂ)
      rw [ascPochhammer_eval_one, one_mul] at h1
      exact h1.symm
    have hcoeff : ordinaryHypergeometricCoefficient (1 : ℂ) 1 2 n = ((n : ℂ) + 1)⁻¹ := by
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, h2, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp [hn_ne, hn1_ne]
    rw [hcoeff, reCLM_apply]
    simp only [← ofReal_natCast, ← ofReal_one, ← ofReal_add, ← ofReal_inv, ofReal_re, one_div]
  rw [hterm] at hre
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hre))

end Complex

end
