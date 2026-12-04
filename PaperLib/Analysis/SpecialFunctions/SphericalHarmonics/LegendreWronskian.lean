module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AssocLegendreComplex
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.CutQuadSqrt
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.LegendreSecondKind

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Wronskian, Casorati, Large-Argument Decay, and Ray Nonvanishing for Legendre Functions

Develops the Wronskian and Casorati determinant identities, $O(|z|^{-(n+1)})$ and
$O(|z|^{-(n+2)})$ exterior decay bounds, and slit-plane / ray nonvanishing theorems for Hobson's
off-the-cut associated Legendre functions `Complex.assocLegendreP` and `Complex.assocLegendreQ`:

1. **Wronskian and Casorati identities**: `Complex.wronskian_assocLegendre` for all
   $|m| \le n$ and `Complex.casorati_assocLegendre` for all $n \ge 1$ and $1 - n \le m \le n$
   on $\mathbb{C} \setminus [-1, 1]$.
2. **Large-$|z|$ decay**: `Complex.exists_norm_assocLegendreQ_le` ($O(|z|^{-(n+1)})$) and
   `Complex.exists_norm_deriv_assocLegendreQ_le` ($O(|z|^{-(n+2)})$).
3. **Nonvanishing**: `Complex.assocLegendreP_ne_zero` on all of $\mathbb{C} \setminus [-1, 1]$
   via Rodrigues/Rolle root separation, and the four Sturm–Liouville ray nonvanishing theorems
   `Complex.assocLegendreQ_ofReal_ne_zero`, `Complex.assocLegendreQ_I_mul_ne_zero`,
   `Complex.deriv_assocLegendreQ_ofReal_ne_zero`, and `Complex.deriv_assocLegendreQ_I_mul_ne_zero`
   along $(1, \infty)$ and $i(0, \infty)$.

## Main declarations

* `Complex.wronskian_assocLegendre`, `Complex.casorati_assocLegendre`.
* `Complex.exists_norm_assocLegendreQ_le`, `Complex.exists_norm_deriv_assocLegendreQ_le`.
* `Complex.assocLegendreP_ne_zero`, `Complex.assocLegendreQ_ofReal_ne_zero`,
  `Complex.assocLegendreQ_I_mul_ne_zero`, `Complex.deriv_assocLegendreQ_ofReal_ne_zero`,
  `Complex.deriv_assocLegendreQ_I_mul_ne_zero`.

## References

* E. W. Hobson, *The Theory of Spherical and Ellipsoidal Harmonics*, Cambridge University Press
  (1931).
* F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark (eds.), *NIST Handbook of
  Mathematical Functions*, Cambridge University Press (2010), Chapter 14.
* J. Segura and A. Gil, *Evaluation of associated Legendre functions off the cut and parabolic
  cylinder functions*, Electron. Trans. Numer. Anal. 9 (1999), 137–146.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Nat Real Topology

namespace Complex

private lemma aeval_iterate_derivative_legendre_ode (n k : ℕ) (z : ℂ) :
    (1 - z ^ 2) * Polynomial.aeval z (Polynomial.derivative^[k + 2] (Polynomial.legendre n)) -
      2 * ((k : ℂ) + 1) * z *
        Polynomial.aeval z (Polynomial.derivative^[k + 1] (Polynomial.legendre n)) +
      ((n : ℂ) - k) * ((n : ℂ) + k + 1) *
        Polynomial.aeval z (Polynomial.derivative^[k] (Polynomial.legendre n)) = 0 := by
  have h := congr_arg (Polynomial.aeval z) (Polynomial.iterate_derivative_legendre_ode n k)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap, map_zero] at h
  push_cast at h
  exact h

private lemma continuous_poly_eval_real (p : Polynomial ℝ) : Continuous fun t : ℝ ↦ p.eval t :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

-- ### Wronskian and Casorati identities

private lemma casorati_legendre_order_zero {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ¬ InUnitCut z) :
    Polynomial.aeval z (Polynomial.legendre n) * legendreQ (n - 1) z -
      Polynomial.aeval z (Polynomial.legendre (n - 1)) * legendreQ n z = 1 / (n : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  induction m with
  | zero =>
    rw [Polynomial.legendre_one, Polynomial.legendre_zero, Polynomial.aeval_X, map_one,
      legendreQ_one hz]
    simp
  | succ k ih =>
    have hP := congr_arg (Polynomial.aeval z) (Polynomial.legendre_three_term_recurrence k)
    simp only [map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap, map_zero] at hP
    push_cast at hP
    have hQ := legendreQ_three_term_recurrence k hz
    have h1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    have h2 : ((k + 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 1 + 1 ≠ 0)
    have hstep : ((k : ℂ) + 2) *
        (Polynomial.aeval z (Polynomial.legendre (k + 2)) * legendreQ (k + 1) z -
          Polynomial.aeval z (Polynomial.legendre (k + 1)) * legendreQ (k + 2) z) =
        ((k : ℂ) + 1) *
          (Polynomial.aeval z (Polynomial.legendre (k + 1)) * legendreQ k z -
            Polynomial.aeval z (Polynomial.legendre k) * legendreQ (k + 1) z) := by
      linear_combination legendreQ (k + 1) z * hP -
        Polynomial.aeval z (Polynomial.legendre (k + 1)) * hQ
    have hih : ((k : ℂ) + 1) *
        (Polynomial.aeval z (Polynomial.legendre (k + 1)) * legendreQ k z -
          Polynomial.aeval z (Polynomial.legendre k) * legendreQ (k + 1) z) = 1 := by
      rw [ih]; push_cast at h1 ⊢; exact mul_one_div_cancel h1
    rw [eq_div_iff h2]
    push_cast
    linear_combination hstep + hih

private lemma wronskian_legendre_order_zero (n : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    (1 - z ^ 2) *
      (Polynomial.aeval z (Polynomial.legendre n) * iteratedDeriv 1 (legendreQ n) z -
        Polynomial.aeval z (Polynomial.derivative (Polynomial.legendre n)) *
          legendreQ n z) = 1 := by
  have hP0 := assocLegendreP_deriv_recurrence (n := n) (m := ((0 : ℕ) : ℤ)) (by simp) hz
  rw [(hasDerivAt_assocLegendreP_natCast n 0 hz).deriv,
    show ((0 : ℕ) : ℤ) = 0 from rfl, assocLegendreP_zero_right, assocLegendreP_zero_right] at hP0
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, pow_zero, one_mul,
    Function.iterate_one, Int.cast_zero, zero_sub] at hP0
  have hQ0 := assocLegendreQ_deriv_recurrence (n := n) (m := ((0 : ℕ) : ℤ)) (by simp) hz
  rw [(hasDerivAt_assocLegendreQ_natCast n 0 hz).deriv,
    show ((0 : ℕ) : ℤ) = 0 from rfl, assocLegendreQ_zero_right, assocLegendreQ_zero_right] at hQ0
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, pow_zero, one_mul, iteratedDeriv_zero,
    Int.cast_zero, zero_sub] at hQ0
  have hcas := casorati_legendre_order_zero (Nat.succ_le_succ (Nat.zero_le n)) hz
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hcas
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hcas' : ((n : ℂ) + 1) *
      (Polynomial.aeval z (Polynomial.legendre (n + 1)) * legendreQ n z -
        Polynomial.aeval z (Polynomial.legendre n) * legendreQ (n + 1) z) = 1 := by
    rw [hcas]; push_cast at hn1 ⊢; exact mul_one_div_cancel hn1
  linear_combination Polynomial.aeval z (Polynomial.legendre n) * hQ0 -
    legendreQ n z * hP0 + hcas'

private lemma wronskian_iteratedDeriv_legendre (n : ℕ) {k : ℕ} (hk : k ≤ n) {z : ℂ}
    (hz : ¬ InUnitCut z) :
    (1 - z ^ 2) ^ (k + 1) *
      (Polynomial.aeval z (Polynomial.derivative^[k] (Polynomial.legendre n)) *
          iteratedDeriv (k + 1) (legendreQ n) z -
        Polynomial.aeval z (Polynomial.derivative^[k + 1] (Polynomial.legendre n)) *
          iteratedDeriv k (legendreQ n) z) =
      ((n + k).factorial : ℂ) / ((n - k).factorial : ℂ) := by
  induction k with
  | zero =>
    have h0 := wronskian_legendre_order_zero n hz
    have hfn : ((n.factorial : ℂ) / (n.factorial : ℂ)) = 1 :=
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    simpa [Function.iterate_one, iteratedDeriv_zero, hfn] using h0
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    have hP := aeval_iterate_derivative_legendre_ode n k z
    have hQ := iteratedDeriv_legendreQ_ode n k hz
    have hstep : (1 - z ^ 2) *
        (Polynomial.aeval z (Polynomial.derivative^[k + 1] (Polynomial.legendre n)) *
            iteratedDeriv (k + 2) (legendreQ n) z -
          Polynomial.aeval z (Polynomial.derivative^[k + 2] (Polynomial.legendre n)) *
            iteratedDeriv (k + 1) (legendreQ n) z) =
        ((n : ℂ) - k) * ((n : ℂ) + k + 1) *
          (Polynomial.aeval z (Polynomial.derivative^[k] (Polynomial.legendre n)) *
              iteratedDeriv (k + 1) (legendreQ n) z -
            Polynomial.aeval z (Polynomial.derivative^[k + 1] (Polynomial.legendre n)) *
              iteratedDeriv k (legendreQ n) z) := by
      linear_combination
        Polynomial.aeval z (Polynomial.derivative^[k + 1] (Polynomial.legendre n)) * hQ -
        iteratedDeriv (k + 1) (legendreQ n) z * hP
    rw [pow_succ' (1 - z ^ 2) (k + 1), mul_assoc,
      mul_left_comm (1 - z ^ 2) ((1 - z ^ 2) ^ (k + 1)),
      show k + 1 + 1 = k + 2 by omega, hstep]
    calc (1 - z ^ 2) ^ (k + 1) *
          (((n : ℂ) - k) * ((n : ℂ) + k + 1) *
            (Polynomial.aeval z (Polynomial.derivative^[k] (Polynomial.legendre n)) *
                iteratedDeriv (k + 1) (legendreQ n) z -
              Polynomial.aeval z (Polynomial.derivative^[k + 1] (Polynomial.legendre n)) *
                iteratedDeriv k (legendreQ n) z))
        = ((n : ℂ) - k) * ((n : ℂ) + k + 1) *
            (((n + k).factorial : ℂ) / ((n - k).factorial : ℂ)) := by
          rw [mul_left_comm ((1 - z ^ 2) ^ (k + 1)), ihk]
      _ = ((n + (k + 1)).factorial : ℂ) / ((n - (k + 1)).factorial : ℂ) := by
          have hf1 : ((n + (k + 1)).factorial : ℂ) =
              ((n : ℂ) + k + 1) * ((n + k).factorial : ℂ) := by
            rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]
            push_cast; ring
          have hf2 : ((n - k).factorial : ℂ) =
              ((n : ℂ) - k) * ((n - (k + 1)).factorial : ℂ) := by
            rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
            push_cast [hk]; ring
          have hd1 : ((n - (k + 1)).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hnk0 : (n : ℂ) - k ≠ 0 := by
            intro h0
            have : (n : ℤ) = k := by exact_mod_cast sub_eq_zero.mp h0
            omega
          rw [hf1, hf2]
          field_simp [hd1, hnk0]

/-- Wronskian identity for off-the-cut associated Legendre functions ($|m| \le n$,
$z \notin [-1, 1]$):
$P_n^m(z) (Q_n^m)'(z) - (P_n^m)'(z) Q_n^m(z) = (-1)^m \frac{(n + m)!}{(n - m)!\,(1 - z^2)}$. -/
theorem wronskian_assocLegendre {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) {z : ℂ}
    (hz : ¬ InUnitCut z) :
    assocLegendreP n m z * deriv (assocLegendreQ n m) z -
      deriv (assocLegendreP n m) z * assocLegendreQ n m z =
      (-1 : ℂ) ^ m * ((n + m).toNat.factorial : ℂ) /
        (((n - m).toNat.factorial : ℂ) * (1 - z ^ 2)) := by
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_not_inUnitCut hz
  have hnat (k : ℕ) (hkn : k ≤ n) :
      assocLegendreP n (k : ℤ) z * deriv (assocLegendreQ n (k : ℤ)) z -
        deriv (assocLegendreP n (k : ℤ)) z * assocLegendreQ n (k : ℤ) z =
        (-1 : ℂ) ^ k * (((n + k).factorial : ℂ) /
          (((n - k).factorial : ℂ) * (1 - z ^ 2))) := by
    rw [assocLegendreP_natCast, assocLegendreQ_natCast,
      (hasDerivAt_assocLegendreP_natCast n k hz).deriv,
      (hasDerivAt_assocLegendreQ_natCast n k hz).deriv]
    have halg : cquadSqrt z ^ k *
            Polynomial.aeval z (Polynomial.derivative^[k] (Polynomial.legendre n)) *
          ((k : ℂ) * z * cquadSqrt z ^ k / (z ^ 2 - 1) * iteratedDeriv k (legendreQ n) z +
            cquadSqrt z ^ k * iteratedDeriv (k + 1) (legendreQ n) z) -
        ((k : ℂ) * z * cquadSqrt z ^ k / (z ^ 2 - 1) *
            Polynomial.aeval z (Polynomial.derivative^[k] (Polynomial.legendre n)) +
          cquadSqrt z ^ k *
            Polynomial.aeval z (Polynomial.derivative^[k + 1] (Polynomial.legendre n))) *
          (cquadSqrt z ^ k * iteratedDeriv k (legendreQ n) z) =
        cquadSqrt z ^ (2 * k) *
          (Polynomial.aeval z (Polynomial.derivative^[k] (Polynomial.legendre n)) *
              iteratedDeriv (k + 1) (legendreQ n) z -
            Polynomial.aeval z (Polynomial.derivative^[k + 1] (Polynomial.legendre n)) *
              iteratedDeriv k (legendreQ n) z) := by
      rw [two_mul, pow_add]; ring
    rw [halg, cquadSqrt_pow_two_mul]
    have hw := wronskian_iteratedDeriv_legendre n hkn hz
    have hd_fn : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hw' : (1 - z ^ 2) ^ k *
        (Polynomial.aeval z (Polynomial.derivative^[k] (Polynomial.legendre n)) *
            iteratedDeriv (k + 1) (legendreQ n) z -
          Polynomial.aeval z (Polynomial.derivative^[k + 1] (Polynomial.legendre n)) *
            iteratedDeriv k (legendreQ n) z) =
        ((n + k).factorial : ℂ) / (((n - k).factorial : ℂ) * (1 - z ^ 2)) := by
      rw [pow_succ' (1 - z ^ 2) k, mul_assoc] at hw
      rw [eq_div_iff (mul_ne_zero hd_fn h1z2)]
      field_simp [hd_fn] at hw
      linear_combination hw
    rw [mul_assoc, hw']
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have hkn : k ≤ n := by rw [abs_of_nonneg (Nat.cast_nonneg k)] at hm; exact_mod_cast hm
    rw [hnat k hkn, zpow_natCast, show ((n : ℤ) + (k : ℤ)).toNat = n + k by omega,
      show ((n : ℤ) - (k : ℤ)).toNat = n - k by omega, mul_div_assoc]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have hkn : k ≤ n := by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)] at hm; exact_mod_cast hm
    set c : ℂ := ((n - k).factorial : ℂ) / ((n + k).factorial : ℂ)
    have hfunP : assocLegendreP n (-(k : ℤ)) = fun w ↦ c * assocLegendreP n (k : ℤ) w := by
      ext w; rw [assocLegendreP_neg_natCast hkn, assocLegendreP_natCast, mul_assoc]
    have hfunQ : assocLegendreQ n (-(k : ℤ)) = fun w ↦ c * assocLegendreQ n (k : ℤ) w := by
      ext w; rw [assocLegendreQ_neg_natCast hkn, assocLegendreQ_natCast, mul_assoc]
    rw [hfunP, hfunQ, deriv_const_mul_field, deriv_const_mul_field,
      show c * assocLegendreP n (k : ℤ) z * (c * deriv (assocLegendreQ n (k : ℤ)) z) -
          c * deriv (assocLegendreP n (k : ℤ)) z * (c * assocLegendreQ n (k : ℤ) z) =
        c ^ 2 * (assocLegendreP n (k : ℤ) z * deriv (assocLegendreQ n (k : ℤ)) z -
          deriv (assocLegendreP n (k : ℤ)) z * assocLegendreQ n (k : ℤ) z) by ring,
      hnat k hkn, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one,
      show ((n : ℤ) + -(k : ℤ)).toNat = n - k by omega,
      show ((n : ℤ) - -(k : ℤ)).toNat = n + k by omega]
    have hd_plus : ((n + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd_minus : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp only [c]
    field_simp [hd_plus, hd_minus, h1z2]

/-- Casorati identity for off-the-cut associated Legendre functions ($n \ge 1$,
$1 - n \le m \le n$, $z \notin [-1, 1]$):
$P_n^m(z) Q_{n-1}^m(z) - P_{n-1}^m(z) Q_n^m(z) = (-1)^m \frac{(n + m - 1)!}{(n - m)!}$. -/
theorem casorati_assocLegendre {n : ℕ} {m : ℤ} (hn : 1 ≤ n) (hm1 : 1 - (n : ℤ) ≤ m)
    (hm2 : m ≤ (n : ℤ)) {z : ℂ} (hz : ¬ InUnitCut z) :
    assocLegendreP n m z * assocLegendreQ (n - 1) m z -
      assocLegendreP (n - 1) m z * assocLegendreQ n m z =
      (-1 : ℂ) ^ m * ((n + m - 1).toNat.factorial : ℂ) / ((n - m).toNat.factorial : ℂ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rcases eq_or_lt_of_le hm2 with rfl | hlt
  · have hp0 : assocLegendreP r ((r + 1 : ℕ) : ℤ) z = 0 :=
      assocLegendreP_eq_zero_of_gt (by omega) z
    rw [hp0, zero_mul, sub_zero, assocLegendreP_self (r + 1), assocLegendreQ_natCast]
    have hself : Polynomial.aeval z (Polynomial.derivative^[r] (Polynomial.legendre r)) =
        (Nat.doubleFactorial (2 * r - 1) : ℂ) := by
      have hs := assocLegendreP_self r z
      rw [assocLegendreP_natCast] at hs
      exact mul_left_cancel₀ (pow_ne_zero r (cquadSqrt_ne_zero hz)) (hs.trans (mul_comm _ _))
    have hw := wronskian_iteratedDeriv_legendre r le_rfl hz
    rw [hself,
      Polynomial.iterate_derivative_eq_zero (by rw [Polynomial.natDegree_legendre]; omega),
      map_zero, zero_mul, sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one,
      show r + r = 2 * r by omega] at hw
    have hdf : (Nat.doubleFactorial (2 * (r + 1) - 1) : ℂ) =
        (2 * (r : ℂ) + 1) * (Nat.doubleFactorial (2 * r - 1) : ℂ) := by
      rcases r with _ | j
      · simp
      · have h := Nat.doubleFactorial_add_two (2 * j + 1)
        rw [show 2 * (j + 1 + 1) - 1 = 2 * j + 1 + 2 by omega,
          show 2 * (j + 1) - 1 = 2 * j + 1 by omega, h]
        push_cast; ring
    have hfac : ((2 * r + 1).factorial : ℂ) =
        (2 * (r : ℂ) + 1) * ((2 * r).factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hc2 : cquadSqrt z ^ (r + 1) * cquadSqrt z ^ (r + 1) =
        (-1 : ℂ) ^ (r + 1) * (1 - z ^ 2) ^ (r + 1) := by
      rw [← pow_add, ← two_mul, cquadSqrt_pow_two_mul]
    rw [show ((r + 1 : ℕ) : ℤ) + ((r + 1 : ℕ) : ℤ) - 1 = ((2 * r + 1 : ℕ) : ℤ) by omega,
      sub_self, Int.toNat_zero, Int.toNat_natCast, Nat.factorial_zero, Nat.cast_one, div_one,
      zpow_natCast, hdf, hfac,
      show (2 * (r : ℂ) + 1) * (Nat.doubleFactorial (2 * r - 1) : ℂ) *
            cquadSqrt z ^ (r + 1) *
            (cquadSqrt z ^ (r + 1) * iteratedDeriv (r + 1) (legendreQ r) z) =
          (2 * (r : ℂ) + 1) * (cquadSqrt z ^ (r + 1) * cquadSqrt z ^ (r + 1)) *
            ((Nat.doubleFactorial (2 * r - 1) : ℂ) *
              iteratedDeriv (r + 1) (legendreQ r) z) by ring,
      hc2]
    simp only [Nat.succ_eq_add_one]
    linear_combination (-1 : ℂ) ^ (r + 1) * (2 * (r : ℂ) + 1) * hw
  · have hm_abs : |m| ≤ (r : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hw := wronskian_assocLegendre hm_abs hz
    have hdP := assocLegendreP_deriv_recurrence hm_abs hz
    have hdQ := assocLegendreQ_deriv_recurrence hm_abs hz
    have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_not_inUnitCut hz
    have hmr : (m : ℂ) - (r : ℂ) - 1 ≠ 0 := by
      intro h0
      have : m = (r : ℤ) + 1 := by
        have hZ : (m - (r : ℤ) - 1 : ℤ) = 0 := by exact_mod_cast h0
        omega
      omega
    have hmr_fac : (((r + 1 : ℕ) - m).toNat.factorial : ℂ) =
        ((r : ℂ) + 1 - m) * (((r : ℤ) - m).toNat.factorial : ℂ) := by
      have hsub : ((r + 1 : ℕ) - m).toNat = ((r : ℤ) - m).toNat + 1 := by omega
      rw [hsub, Nat.factorial_succ]
      have hcast : ((((r : ℤ) - m).toNat : ℂ) + 1) = (r : ℂ) + 1 - m := by
        have hZ : (((r : ℤ) - m).toNat : ℤ) + 1 = (r : ℤ) + 1 - m := by omega
        exact_mod_cast hZ
      push_cast; rw [hcast]
    have hcomb : (1 - z ^ 2) *
        (assocLegendreP r m z * deriv (assocLegendreQ r m) z -
          deriv (assocLegendreP r m) z * assocLegendreQ r m z) =
        ((r : ℂ) + 1 - m) *
          (assocLegendreP (r + 1) m z * assocLegendreQ r m z -
            assocLegendreP r m z * assocLegendreQ (r + 1) m z) := by
      linear_combination assocLegendreP r m z * hdQ - assocLegendreQ r m z * hdP
    have hd_rm : (((r : ℤ) - m).toNat.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd_r1m : (((r + 1 : ℕ) - m).toNat.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hplus : ((r + 1 : ℕ) + m - 1).toNat = ((r : ℤ) + m).toNat := by omega
    rw [hplus]
    field_simp [h1z2, hd_rm, hd_r1m] at hw ⊢
    rw [hmr_fac]
    linear_combination hw - (((r : ℤ) - m).toNat.factorial : ℂ) * hcomb

-- ### Large-|z| decay for associated Legendre functions of the second kind

private lemma norm_assocLegendreQ_natCast_le (n k : ℕ) :
    ∃ C > 0, ∀ z : ℂ, 2 ≤ ‖z‖ → ‖assocLegendreQ n (k : ℤ) z‖ ≤ C / ‖z‖ ^ (n + 1) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_norm_iteratedDeriv_legendreQ_le n k
  refine ⟨Real.sqrt 2 ^ k * C₀, by positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := by linarith
  have hc_le : ‖cquadSqrt z‖ ≤ Real.sqrt 2 * ‖z‖ := norm_cquadSqrt_le_of_one_le (by linarith)
  rw [assocLegendreQ_natCast, norm_mul, norm_pow]
  calc ‖cquadSqrt z‖ ^ k * ‖iteratedDeriv k (legendreQ n) z‖
      ≤ (Real.sqrt 2 * ‖z‖) ^ k * (C₀ / ‖z‖ ^ (n + 1 + k)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc_le k) (hb₀ z hz) (norm_nonneg _)
          (by positivity)
    _ = Real.sqrt 2 ^ k * C₀ / ‖z‖ ^ (n + 1) := by
        rw [mul_pow, pow_add ‖z‖ (n + 1) k]
        field_simp [hz_pos.ne']

/-- Large-$|z|$ decay bound $|Q_n^m(z)| \le C / |z|^{n + 1}$ for all $|z| \ge 2$. -/
theorem exists_norm_assocLegendreQ_le (n : ℕ) (m : ℤ) :
    ∃ C > 0, ∀ z : ℂ, 2 ≤ ‖z‖ → ‖assocLegendreQ n m z‖ ≤ C / ‖z‖ ^ (n + 1) := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact norm_assocLegendreQ_natCast_le n k
  · by_cases hk : m.natAbs ≤ n
    · obtain ⟨C₀, hC₀, hb₀⟩ := norm_assocLegendreQ_natCast_le n m.natAbs
      set c : ℂ := ((n - m.natAbs).factorial : ℂ) / ((n + m.natAbs).factorial : ℂ)
      refine ⟨‖c‖ * C₀ + 1, by positivity, fun z hz ↦ ?_⟩
      have hsub_z : m = -(m.natAbs : ℤ) := by omega
      have hmul : assocLegendreQ n m z = c * assocLegendreQ n (m.natAbs : ℤ) z := by
        conv_lhs => rw [hsub_z, assocLegendreQ_neg_natCast hk]
        rw [assocLegendreQ_natCast, mul_assoc]
      rw [hmul, norm_mul]
      have hz_pow : 0 < ‖z‖ ^ (n + 1) := pow_pos (by linarith) _
      calc ‖c‖ * ‖assocLegendreQ n (m.natAbs : ℤ) z‖
          ≤ ‖c‖ * (C₀ / ‖z‖ ^ (n + 1)) := mul_le_mul_of_nonneg_left (hb₀ z hz) (norm_nonneg _)
        _ = (‖c‖ * C₀) / ‖z‖ ^ (n + 1) := (mul_div_assoc _ _ _).symm
        _ ≤ (‖c‖ * C₀ + 1) / ‖z‖ ^ (n + 1) :=
            div_le_div_of_nonneg_right (by linarith) hz_pow.le
    · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
      rw [assocLegendreQ_eq_zero_of_lt (by omega : m < -(n : ℤ)), norm_zero]
      exact div_nonneg zero_le_one (pow_nonneg (norm_nonneg _) _)

private lemma norm_deriv_assocLegendreQ_natCast_le (n k : ℕ) :
    ∃ C > 0, ∀ z : ℂ, 2 ≤ ‖z‖ →
      ‖deriv (assocLegendreQ n (k : ℤ)) z‖ ≤ C / ‖z‖ ^ (n + 2) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_norm_iteratedDeriv_legendreQ_le n k
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_norm_iteratedDeriv_legendreQ_le n (k + 1)
  refine ⟨(4 / 3 : ℝ) * (k : ℝ) * Real.sqrt 2 ^ k * C₁ + Real.sqrt 2 ^ k * C₂,
    by positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_cut : ¬ InUnitCut z := not_inUnitCut_of_one_lt_norm (by linarith)
  rw [(hasDerivAt_assocLegendreQ_natCast n k hz_cut).deriv]
  have hc_le : ‖cquadSqrt z‖ ≤ Real.sqrt 2 * ‖z‖ := norm_cquadSqrt_le_of_one_le (by linarith)
  have hden : (3 / 4 : ℝ) * ‖z‖ ^ 2 ≤ ‖z ^ 2 - 1‖ := by
    have htri : ‖z ^ 2‖ - ‖(1 : ℂ)‖ ≤ ‖z ^ 2 - 1‖ := norm_sub_norm_le (z ^ 2) 1
    rw [norm_pow, norm_one] at htri
    nlinarith
  have hden_pos : 0 < (3 / 4 : ℝ) * ‖z‖ ^ 2 := by positivity
  have ht1 : ‖(k : ℂ) * z * cquadSqrt z ^ k / (z ^ 2 - 1) * iteratedDeriv k (legendreQ n) z‖ ≤
      ((4 / 3 : ℝ) * (k : ℝ) * Real.sqrt 2 ^ k * C₁) / ‖z‖ ^ (n + 2) := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hfrac : (k : ℝ) * ‖z‖ * ‖cquadSqrt z‖ ^ k / ‖z ^ 2 - 1‖ ≤
        (k : ℝ) * ‖z‖ * (Real.sqrt 2 * ‖z‖) ^ k / ((3 / 4 : ℝ) * ‖z‖ ^ 2) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hc_le k) (by positivity))
        hden_pos hden
    calc ((k : ℝ) * ‖z‖ * ‖cquadSqrt z‖ ^ k / ‖z ^ 2 - 1‖) * ‖iteratedDeriv k (legendreQ n) z‖
        ≤ ((k : ℝ) * ‖z‖ * (Real.sqrt 2 * ‖z‖) ^ k / ((3 / 4 : ℝ) * ‖z‖ ^ 2)) *
            (C₁ / ‖z‖ ^ (n + 1 + k)) :=
          mul_le_mul hfrac (hb₁ z hz) (norm_nonneg _) (by positivity)
      _ = ((4 / 3 : ℝ) * (k : ℝ) * Real.sqrt 2 ^ k * C₁) / ‖z‖ ^ (n + 2) := by
          rw [mul_pow, show n + 2 = n + 1 + 1 by omega, pow_add ‖z‖ (n + 1) k,
            pow_succ ‖z‖ (n + 1), pow_two ‖z‖]
          field_simp [hz_pos.ne']
  have ht2 : ‖cquadSqrt z ^ k * iteratedDeriv (k + 1) (legendreQ n) z‖ ≤
      (Real.sqrt 2 ^ k * C₂) / ‖z‖ ^ (n + 2) := by
    rw [norm_mul, norm_pow]
    calc ‖cquadSqrt z‖ ^ k * ‖iteratedDeriv (k + 1) (legendreQ n) z‖
        ≤ (Real.sqrt 2 * ‖z‖) ^ k * (C₂ / ‖z‖ ^ (n + 1 + (k + 1))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc_le k) (hb₂ z hz) (norm_nonneg _)
            (by positivity)
      _ = (Real.sqrt 2 ^ k * C₂) / ‖z‖ ^ (n + 2) := by
          rw [mul_pow, show n + 1 + (k + 1) = n + 2 + k by omega, pow_add ‖z‖ (n + 2) k]
          field_simp [hz_pos.ne']
  calc ‖(k : ℂ) * z * cquadSqrt z ^ k / (z ^ 2 - 1) * iteratedDeriv k (legendreQ n) z +
          cquadSqrt z ^ k * iteratedDeriv (k + 1) (legendreQ n) z‖
      ≤ ‖(k : ℂ) * z * cquadSqrt z ^ k / (z ^ 2 - 1) * iteratedDeriv k (legendreQ n) z‖ +
          ‖cquadSqrt z ^ k * iteratedDeriv (k + 1) (legendreQ n) z‖ := norm_add_le _ _
    _ ≤ ((4 / 3 : ℝ) * (k : ℝ) * Real.sqrt 2 ^ k * C₁) / ‖z‖ ^ (n + 2) +
          (Real.sqrt 2 ^ k * C₂) / ‖z‖ ^ (n + 2) := add_le_add ht1 ht2
    _ = ((4 / 3 : ℝ) * (k : ℝ) * Real.sqrt 2 ^ k * C₁ + Real.sqrt 2 ^ k * C₂) /
          ‖z‖ ^ (n + 2) := (add_div _ _ _).symm

/-- Large-$|z|$ derivative decay bound $|(Q_n^m)'(z)| \le C / |z|^{n + 2}$ for all
$|z| \ge 2$. -/
theorem exists_norm_deriv_assocLegendreQ_le (n : ℕ) (m : ℤ) :
    ∃ C > 0, ∀ z : ℂ, 2 ≤ ‖z‖ → ‖deriv (assocLegendreQ n m) z‖ ≤ C / ‖z‖ ^ (n + 2) := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact norm_deriv_assocLegendreQ_natCast_le n k
  · by_cases hk : m.natAbs ≤ n
    · obtain ⟨C₀, hC₀, hb₀⟩ := norm_deriv_assocLegendreQ_natCast_le n m.natAbs
      set c : ℂ := ((n - m.natAbs).factorial : ℂ) / ((n + m.natAbs).factorial : ℂ)
      refine ⟨‖c‖ * C₀ + 1, by positivity, fun z hz ↦ ?_⟩
      have hsub_z : m = -(m.natAbs : ℤ) := by omega
      have hfun : assocLegendreQ n m = fun w ↦ c * assocLegendreQ n (m.natAbs : ℤ) w := by
        ext w
        conv_lhs => rw [hsub_z, assocLegendreQ_neg_natCast hk]
        rw [assocLegendreQ_natCast, mul_assoc]
      rw [hfun, deriv_const_mul_field, norm_mul]
      have hz_pow : 0 < ‖z‖ ^ (n + 2) := pow_pos (by linarith) _
      calc ‖c‖ * ‖deriv (assocLegendreQ n (m.natAbs : ℤ)) z‖
          ≤ ‖c‖ * (C₀ / ‖z‖ ^ (n + 2)) := mul_le_mul_of_nonneg_left (hb₀ z hz) (norm_nonneg _)
        _ = (‖c‖ * C₀) / ‖z‖ ^ (n + 2) := (mul_div_assoc _ _ _).symm
        _ ≤ (‖c‖ * C₀ + 1) / ‖z‖ ^ (n + 2) :=
            div_le_div_of_nonneg_right (by linarith) hz_pow.le
    · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
      have hfun : assocLegendreQ n m = 0 := by
        ext w; exact assocLegendreQ_eq_zero_of_lt (by omega : m < -(n : ℤ)) w
      rw [hfun, Pi.zero_def, deriv_const', norm_zero]
      exact div_nonneg zero_le_one (pow_nonneg (norm_nonneg _) _)

-- ### Nonvanishing of `assocLegendreP` off the cut via interior root separation

private lemma strictMono_pad_unit_endpoints {k : ℕ} {z : Fin k → ℝ} (hz_mono : StrictMono z)
    (hz_Ioo : ∀ i, z i ∈ Set.Ioo (-1 : ℝ) 1) :
    StrictMono (fun i : Fin (k + 2) ↦
      if hi0 : i.val = 0 then (-1 : ℝ)
      else if hik : i.val = k + 1 then 1
      else z ⟨i.val - 1, by have := i.isLt; omega⟩) := by
  intro i j hij
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  have hval : i.val < j.val := hij
  dsimp only
  split_ifs with hi0 hik hj0 hjk
  · omega
  · norm_num
  · exact (hz_Ioo _).1
  · omega
  · omega
  · omega
  · omega
  · exact (hz_Ioo _).2
  · exact hz_mono (by simp [Fin.lt_def]; omega)

private lemma exists_strictMono_roots_derivative_on_unit {k : ℕ} {p : Polynomial ℝ}
    {x : Fin (k + 1) → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1)
    (hx_root : ∀ i, p.eval (x i) = 0) :
    ∃ y : Fin k → ℝ, StrictMono y ∧ (∀ i, y i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ i, p.derivative.eval (y i) = 0) := by
  have hrolle : ∀ i : Fin k,
      ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), p.derivative.eval y = 0 := fun i ↦ by
    obtain ⟨y, hy_mem, hy_deriv⟩ := exists_deriv_eq_zero (f := fun t ↦ p.eval t)
      (hx_mono Fin.castSucc_lt_succ) (continuous_poly_eval_real p).continuousOn
      ((hx_root i.castSucc).trans (hx_root i.succ).symm)
    exact ⟨y, hy_mem, by rwa [(p.hasDerivAt y).deriv] at hy_deriv⟩
  choose y hy_mem hy_root using hrolle
  refine ⟨y, fun i j hij ↦ (hy_mem i).2.trans
      ((hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1),
    fun i ↦ ⟨lt_of_le_of_lt (hx_mem i.castSucc).1 (hy_mem i).1,
      lt_of_lt_of_le (hy_mem i).2 (hx_mem i.succ).2⟩, hy_root⟩

private lemma exists_mul_eq_iterate_derivative_rodrigues_unit (k : ℕ) :
    ∀ a b : ℕ, k ≤ a → k ≤ b →
      ∃ r : Polynomial ℝ,
        Polynomial.derivative^[k] ((Polynomial.X - 1 : Polynomial ℝ) ^ a *
          (Polynomial.X + 1 : Polynomial ℝ) ^ b) =
          (Polynomial.X - 1) ^ (a - k) * (Polynomial.X + 1) ^ (b - k) * r := by
  induction k with
  | zero =>
    intro a b _ _
    exact ⟨1, by simp⟩
  | succ k ih =>
    intro a b ha hb
    obtain ⟨r, hr⟩ := ih a b (Nat.le_of_succ_le ha) (Nat.le_of_succ_le hb)
    have hak : a - k = (a - (k + 1)) + 1 := by omega
    have hbk : b - k = (b - (k + 1)) + 1 := by omega
    refine ⟨Polynomial.C ((a - k : ℕ) : ℝ) * (Polynomial.X + 1) * r +
        (Polynomial.X - 1) * (Polynomial.C ((b - k : ℕ) : ℝ) * r +
          (Polynomial.X + 1) * r.derivative), ?_⟩
    rw [Function.iterate_succ_apply', hr, hak, hbk]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one, add_zero,
      sub_zero, mul_one, Nat.add_sub_cancel, Polynomial.C_eq_natCast]
    ring

private lemma rodrigues_legendre_eq (n : ℕ) :
    Polynomial.C ((2 : ℝ) ^ n * (n.factorial : ℝ)) * Polynomial.legendre n =
      Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ n) := by
  have hshift := congr_arg (Polynomial.map (algebraMap ℤ ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  have hmap_iter : ∀ (k : ℕ) (p : Polynomial ℤ),
      (Polynomial.derivative^[k] p).map (algebraMap ℤ ℝ) =
        Polynomial.derivative^[k] (p.map (algebraMap ℤ ℝ)) := by
    intro k p
    induction k generalizing p with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← Polynomial.derivative_map, ih]
  rw [Polynomial.map_mul, Polynomial.map_natCast, hmap_iter] at hshift
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_X] at hshift
  set q : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  have hq_der : Polynomial.derivative q = Polynomial.C (-1 / 2 : ℝ) := by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X]
    simp [neg_div]
  have hcomp_iter : ∀ (k : ℕ) (P : Polynomial ℝ),
      (Polynomial.derivative^[k] P).comp q =
        Polynomial.C ((-2 : ℝ) ^ k) * Polynomial.derivative^[k] (P.comp q) := by
    intro k P
    induction k generalizing P with
    | zero => simp
    | succ k ih =>
      have hd := congr_arg Polynomial.derivative (ih P)
      rw [Polynomial.derivative_comp, hq_der, Polynomial.derivative_C_mul,
        ← Function.iterate_succ_apply' Polynomial.derivative k (P.comp q)] at hd
      rw [Function.iterate_succ_apply' Polynomial.derivative k P]
      have hc : Polynomial.C ((-2 : ℝ) ^ (k + 1)) =
          Polynomial.C (-2 : ℝ) * Polynomial.C ((-2 : ℝ) ^ k) := by
        rw [← Polynomial.C_mul, pow_succ']
      rw [hc]
      apply Polynomial.funext; intro t
      have hev := congr_arg (Polynomial.eval t) hd
      simp only [Polynomial.eval_mul, Polynomial.eval_C] at hev ⊢
      linarith
  have hcomp := congr_arg (fun P : Polynomial ℝ ↦ P.comp q) hshift
  rw [Polynomial.mul_comp, Polynomial.natCast_comp, ← Polynomial.legendre_def,
    hcomp_iter n] at hcomp
  have hbase : ((Polynomial.X : Polynomial ℝ) ^ n * (1 - Polynomial.X) ^ n).comp q =
      Polynomial.C ((-1 / 4 : ℝ) ^ n) * (Polynomial.X ^ 2 - 1) ^ n := by
    apply Polynomial.funext; intro t
    simp only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    rw [← mul_pow, ← mul_pow]
    congr 1; ring
  rw [hbase, Polynomial.iterate_derivative_C_mul] at hcomp
  apply Polynomial.funext; intro t
  have hev := congr_arg (Polynomial.eval t) hcomp
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast] at hev ⊢
  have hpow : (-2 : ℝ) ^ n * (-1 / 4 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
    rw [← mul_pow, ← mul_pow]; norm_num
  linear_combination (2 : ℝ) ^ n * hev +
    ((Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval t) * hpow

private lemma exists_strictMono_roots_iterate_derivative_legendre (n : ℕ) :
    ∀ k ≤ n, ∃ ξ : Fin (n - k) → ℝ, StrictMono ξ ∧ (∀ j, ξ j ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ j, (Polynomial.derivative^[k] (Polynomial.legendre n)).eval (ξ j) = 0 := by
  have hrod_roots : ∀ m ≤ n, ∃ ξ : Fin m → ℝ, StrictMono ξ ∧ (∀ j, ξ j ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ j, (Polynomial.derivative^[m] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval (ξ j) =
        0 := by
    intro m hm
    induction m with
    | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m ihm =>
      obtain ⟨z, hz_mono, hz_Ioo, hz_root⟩ := ihm (Nat.le_of_succ_le hm)
      have hlt : m < n := Nat.lt_of_succ_le hm
      obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_rodrigues_unit m n n hlt.le hlt.le
      have hfac : (Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ n =
          (Polynomial.X - 1) ^ n * (Polynomial.X + 1) ^ n := by
        rw [← mul_pow]; congr 1; ring
      have hpos : n - m ≠ 0 := by omega
      have h_end1 : (Polynomial.derivative^[m]
          ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval 1 = 0 := by
        rw [hfac, hr]; simp [zero_pow hpos]
      have h_end2 : (Polynomial.derivative^[m]
          ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval (-1) = 0 := by
        rw [hfac, hr]; simp [zero_pow hpos]
      let x : Fin (m + 2) → ℝ := fun i ↦
        if hi0 : i.val = 0 then -1
        else if him : i.val = m + 1 then 1
        else z ⟨i.val - 1, by have := i.isLt; omega⟩
      have hx_mem : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
        dsimp only [x]; split_ifs
        · exact ⟨le_rfl, by norm_num⟩
        · exact ⟨by norm_num, le_rfl⟩
        · exact Set.Ioo_subset_Icc_self (hz_Ioo _)
      have hx_root : ∀ i, (Polynomial.derivative^[m]
          ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval (x i) = 0 := fun i ↦ by
        dsimp only [x]; split_ifs <;> [exact h_end2; exact h_end1; exact hz_root _]
      obtain ⟨y, hy_mono, hy_Ioo, hy_root⟩ := exists_strictMono_roots_derivative_on_unit
        (strictMono_pad_unit_endpoints hz_mono hz_Ioo) hx_mem hx_root
      exact ⟨y, hy_mono, hy_Ioo, fun j ↦ by simpa [Function.iterate_succ_apply'] using hy_root j⟩
  intro k hk
  induction k with
  | zero =>
    obtain ⟨ξ, hξ_mono, hξ_Ioo, hξ_rod⟩ := hrod_roots n le_rfl
    have hc_ne : (2 : ℝ) ^ n * (n.factorial : ℝ) ≠ 0 :=
      mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    refine ⟨ξ, hξ_mono, hξ_Ioo, fun j ↦ ?_⟩
    have hj := congr_arg (Polynomial.eval (ξ j)) (rodrigues_legendre_eq n)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hξ_rod j] at hj
    simpa using (mul_eq_zero.mp hj).resolve_left hc_ne
  | succ k ihk =>
    obtain ⟨z, hz_mono, hz_Ioo, hz_root⟩ := ihk (Nat.le_of_succ_le hk)
    have hlen : n - k = (n - (k + 1)) + 1 := by omega
    let z' : Fin ((n - (k + 1)) + 1) → ℝ := z ∘ Fin.cast hlen.symm
    have hz'_mono : StrictMono z' := hz_mono.comp (Fin.cast_strictMono _)
    have hz'_mem : ∀ i, z' i ∈ Set.Icc (-1 : ℝ) 1 :=
      fun i ↦ Set.Ioo_subset_Icc_self (hz_Ioo _)
    have hz'_root : ∀ i,
        (Polynomial.derivative^[k] (Polynomial.legendre n)).eval (z' i) = 0 :=
      fun i ↦ hz_root _
    obtain ⟨y, hy_mono, hy_Ioo, hy_root⟩ :=
      exists_strictMono_roots_derivative_on_unit hz'_mono hz'_mem hz'_root
    exact ⟨y, hy_mono, hy_Ioo, fun j ↦ by simpa [Function.iterate_succ_apply'] using hy_root j⟩

private lemma aeval_iterate_derivative_legendre_ne_zero {n k : ℕ} (hk : k ≤ n) {z : ℂ}
    (hz : ¬ InUnitCut z) :
    Polynomial.aeval z (Polynomial.derivative^[k] (Polynomial.legendre n)) ≠ 0 := by
  classical
  set p : Polynomial ℝ := Polynomial.derivative^[k] (Polynomial.legendre n)
  obtain ⟨ξ, hξ_mono, hξ_Ioo, hξ_root⟩ := exists_strictMono_roots_iterate_derivative_legendre n k hk
  have hp0 : p ≠ 0 := by
    intro h0
    have hiter : Polynomial.derivative^[n] (Polynomial.legendre n) =
        Polynomial.derivative^[n - k] p := by
      dsimp only [p]
      rw [← Function.iterate_add_apply, show n - k + k = n by omega]
    rw [h0, Polynomial.iterate_derivative_zero] at hiter
    have hs := assocLegendreP_self n (2 : ℂ)
    rw [assocLegendreP_natCast, hiter, map_zero, mul_zero] at hs
    have h2cut : ¬ InUnitCut (2 : ℂ) :=
      not_inUnitCut_ofReal_of_one_lt (by norm_num : (1 : ℝ) < 2)
    have hpow0 : cquadSqrt (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (cquadSqrt_ne_zero h2cut)
    have hdf0 : (Nat.doubleFactorial (2 * n - 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    exact (mul_ne_zero hdf0 hpow0) hs.symm
  have hsub : Finset.univ.image ξ ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hξ_root j))
  have hp_deg : p.natDegree = n - k := by
    have hle : p.natDegree ≤ n - k := by
      simpa [p, Polynomial.natDegree_legendre] using
        Polynomial.natDegree_iterate_derivative (Polynomial.legendre n) k
    have hge : n - k ≤ p.natDegree := by
      calc n - k = (Finset.univ.image ξ).card := by
            rw [Finset.card_image_of_injective _ hξ_mono.injective, Finset.card_univ,
              Fintype.card_fin]
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le p.roots
        _ ≤ p.natDegree := Polynomial.card_roots' p
    exact le_antisymm hle hge
  have hcard_roots : Multiset.card p.roots = p.natDegree := by
    apply le_antisymm (Polynomial.card_roots' p)
    calc p.natDegree = n - k := hp_deg
      _ = (Finset.univ.image ξ).card := by
          rw [Finset.card_image_of_injective _ hξ_mono.injective, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le p.roots
  have hcard_fin : p.roots.toFinset.card = p.natDegree := by
    apply le_antisymm ((Multiset.toFinset_card_le p.roots).trans hcard_roots.le)
    rw [hp_deg]
    calc n - k = (Finset.univ.image ξ).card := by
          rw [Finset.card_image_of_injective _ hξ_mono.injective, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have heq_set : Finset.univ.image ξ = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard_fin, hp_deg, Finset.card_image_of_injective _ hξ_mono.injective,
        Finset.card_univ, Fintype.card_fin])
  have hsplit := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_roots).symm
  rw [hsplit, map_mul, Polynomial.aeval_C, Complex.coe_algebraMap]
  apply mul_ne_zero
  · exact ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  · have hprod_ne : ∀ m : Multiset ℝ, (∀ r ∈ m, r ∈ Set.Icc (-1 : ℝ) 1) →
        Polynomial.aeval z (m.map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod ≠ 0 := by
      intro m hm_mem
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ihs =>
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C, Complex.coe_algebraMap]
        exact mul_ne_zero (sub_ne_zero_of_not_inUnitCut hz (hm_mem a (Multiset.mem_cons_self a s)))
          (ihs fun r hr ↦ hm_mem r (Multiset.mem_cons_of_mem hr))
    refine hprod_ne p.roots fun r hr ↦ ?_
    have hr_fin : r ∈ Finset.univ.image ξ := by
      rw [heq_set]; exact Multiset.mem_toFinset.mpr hr
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr_fin
    exact Set.Ioo_subset_Icc_self (hξ_Ioo j)

/-- Every off-the-cut associated Legendre function of the first kind `Complex.assocLegendreP n m z`
with $|m| \le n$ is strictly nonzero on $\mathbb{C} \setminus [-1, 1]$. -/
theorem assocLegendreP_ne_zero {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) {z : ℂ}
    (hz : ¬ InUnitCut z) : assocLegendreP n m z ≠ 0 := by
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have hkn : k ≤ n := by rw [abs_of_nonneg (Nat.cast_nonneg k)] at hm; exact_mod_cast hm
    rw [assocLegendreP_natCast]
    exact mul_ne_zero (pow_ne_zero k (cquadSqrt_ne_zero hz))
      (aeval_iterate_derivative_legendre_ne_zero hkn hz)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have hkn : k ≤ n := by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)] at hm; exact_mod_cast hm
    rw [assocLegendreP_neg_natCast hkn]
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero k (cquadSqrt_ne_zero hz)))
      (aeval_iterate_derivative_legendre_ne_zero hkn hz)
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

-- ### Sturm–Liouville ray nonvanishing for `assocLegendreQ` and `deriv assocLegendreQ`

private lemma differentiableAt_deriv_assocLegendreQ {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ))
    {z : ℂ} (hz : ¬ InUnitCut z) :
    DifferentiableAt ℂ (deriv (assocLegendreQ n m)) z := by
  let F : ℂ → ℂ := fun w ↦
    (((m : ℂ) - n - 1) * assocLegendreQ (n + 1) m w +
      ((n : ℂ) + 1) * w * assocLegendreQ n m w) / (1 - w ^ 2)
  have heq : deriv (assocLegendreQ n m) =ᶠ[𝓝 z] F := by
    refine Filter.eventually_of_mem (isOpen_compl_inUnitCut.mem_nhds hz) fun w hw ↦ ?_
    have hrec := assocLegendreQ_deriv_recurrence hm hw
    exact (eq_div_iff (one_sub_sq_ne_zero_of_not_inUnitCut hw)).mpr
      (by linear_combination hrec)
  have hF : DifferentiableAt ℂ F z :=
    ((((differentiableAt_assocLegendreQ (n + 1) m hz).const_mul _).add
      ((differentiableAt_id.const_mul _).mul
        (differentiableAt_assocLegendreQ n m hz))).div
      ((differentiableAt_const 1).sub (differentiableAt_id.pow 2))
      (one_sub_sq_ne_zero_of_not_inUnitCut hz))
  exact hF.congr_of_eventuallyEq heq

private lemma sturm_ray_nonvanishing {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ))
    {c : ℂ} {σ u₀ : ℝ} (hc2 : c ^ 2 = -((σ : ℝ) : ℂ)) (hσ : σ = -1 ∨ σ = 1)
    (hnorm_c : ‖c‖ = 1)
    (hdom : ∀ u : ℝ, u₀ ≤ u → 0 < u ^ 2 + σ ∧ ¬ InUnitCut (c * (u : ℂ))) :
    assocLegendreQ n m (c * (u₀ : ℂ)) ≠ 0 ∧
      deriv (assocLegendreQ n m) (c * (u₀ : ℂ)) ≠ 0 := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_c]; exact one_ne_zero)
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let g : ℝ → ℂ := fun u ↦ assocLegendreQ n m (c * (u : ℂ))
  let g₁ : ℝ → ℂ := fun u ↦ c * deriv (assocLegendreQ n m) (c * (u : ℂ))
  let g₂ : ℝ → ℂ := fun u ↦ c ^ 2 * deriv (deriv (assocLegendreQ n m)) (c * (u : ℂ))
  let E : ℝ → ℝ := fun u ↦ (u ^ 2 + σ) * (star (g u) * g₁ u).re
  let E' : ℝ → ℝ := fun u ↦
    (u ^ 2 + σ) * ‖g₁ u‖ ^ 2 +
      ((n : ℝ) * ((n : ℝ) + 1) - σ * (m : ℝ) ^ 2 / (u ^ 2 + σ)) * ‖g u‖ ^ 2
  have hg_deriv : ∀ u : ℝ, u₀ ≤ u → HasDerivAt g (g₁ u) u := fun u hu ↦ by
    have hz := (hdom u hu).2
    have hmap : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_mul c
    exact (((differentiableAt_assocLegendreQ n m hz).hasDerivAt.comp u hmap).congr_deriv
      (mul_comm _ _))
  have hg₁_deriv : ∀ u : ℝ, u₀ ≤ u → HasDerivAt g₁ (g₂ u) u := fun u hu ↦ by
    have hz := (hdom u hu).2
    have hmap : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_mul c
    have hd := (differentiableAt_deriv_assocLegendreQ hm hz).hasDerivAt.comp u hmap
    refine (hd.const_mul c).congr_deriv ?_
    dsimp only [g₂]; ring
  have hE_deriv : ∀ u : ℝ, u₀ ≤ u → HasDerivAt E (E' u) u := fun u hu ↦ by
    obtain ⟨huσ, hz⟩ := hdom u hu
    have hconj : HasDerivAt (fun t : ℝ ↦ star (g t)) (star (g₁ u)) u := by
      simpa [Function.comp_def, Complex.conjCLE_apply, Complex.star_def] using
        (Complex.conjCLE.hasFDerivAt (x := g u)).comp_hasDerivAt u (hg_deriv u hu)
    have hprod : HasDerivAt (fun t : ℝ ↦ star (g t) * g₁ t)
        (star (g₁ u) * g₁ u + star (g u) * g₂ u) u :=
      hconj.mul (hg₁_deriv u hu)
    have hre : HasDerivAt (fun t : ℝ ↦ (star (g t) * g₁ t).re)
        ((star (g₁ u) * g₁ u + star (g u) * g₂ u).re) u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hprod
    have hpoly : HasDerivAt (fun t : ℝ ↦ t ^ 2 + σ) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const σ
    refine (hpoly.mul hre).congr_deriv ?_
    have hode := assocLegendreQ_ode n m hz
    set z : ℂ := c * (u : ℂ)
    have h1z2_eq : 1 - z ^ 2 = (σ : ℂ) * ((u : ℂ) ^ 2 + (σ : ℂ)) := by
      have hσ_c : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
      calc 1 - (c * (u : ℂ)) ^ 2 = 1 - c ^ 2 * (u : ℂ) ^ 2 := by ring
        _ = 1 + (σ : ℂ) * (u : ℂ) ^ 2 := by rw [hc2]; ring
        _ = (σ : ℂ) ^ 2 + (σ : ℂ) * (u : ℂ) ^ 2 := by rw [hσ_c]
        _ = (σ : ℂ) * ((u : ℂ) ^ 2 + (σ : ℂ)) := by ring
    have h1z2_ne : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_not_inUnitCut hz
    have huσ_c : (u : ℂ) ^ 2 + (σ : ℂ) ≠ 0 := by exact_mod_cast huσ.ne'
    have hσ_c : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ_c2 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
    have hode_g : ((u : ℂ) ^ 2 + (σ : ℂ)) * g₂ u + (2 * (u : ℂ)) * g₁ u =
        ((((n : ℝ) * ((n : ℝ) + 1) - σ * (m : ℝ) ^ 2 / (u ^ 2 + σ) : ℝ) : ℂ)) * g u := by
      have hsub1 : (1 - z ^ 2) * deriv (deriv (assocLegendreQ n m)) z =
          -((u : ℂ) ^ 2 + (σ : ℂ)) * g₂ u := by
        dsimp only [g₂]
        rw [h1z2_eq]
        have hσc2 : (σ : ℂ) + c ^ 2 = 0 := by rw [hc2]; ring
        linear_combination ((u : ℂ) ^ 2 + (σ : ℂ)) * deriv (deriv (assocLegendreQ n m)) z * hσc2
      have hsub2 : 2 * z * deriv (assocLegendreQ n m) z = 2 * (u : ℂ) * g₁ u := by
        dsimp only [z, g₁]
        have hmul_c : 2 * (c * (u : ℂ)) * deriv (assocLegendreQ n m) (c * (u : ℂ)) =
            2 * (u : ℂ) * (c * deriv (assocLegendreQ n m) (c * (u : ℂ))) := by ring
        exact hmul_c
      have hsub3 : (1 - z ^ 2)⁻¹ = (σ : ℂ) / ((u : ℂ) ^ 2 + (σ : ℂ)) := by
        rw [h1z2_eq]
        field_simp [hσ_c, huσ_c]
        rw [hσ_c2]
      push_cast
      rw [hsub1, hsub2, div_eq_mul_inv, hsub3] at hode
      linear_combination -hode
    have hsq1 : (star (g₁ u) * g₁ u).re = ‖g₁ u‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hmul_re : (star (g u) * (((u : ℂ) ^ 2 + (σ : ℂ)) * g₂ u + (2 * (u : ℂ)) * g₁ u)).re =
        ((n : ℝ) * ((n : ℝ) + 1) - σ * (m : ℝ) ^ 2 / (u ^ 2 + σ)) * ‖g u‖ ^ 2 := by
      rw [hode_g, ← mul_assoc, mul_comm (star (g u)), mul_assoc,
        Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    dsimp only [E']
    rw [Complex.add_re, hsq1]
    calc 2 * u * (star (g u) * g₁ u).re +
          (u ^ 2 + σ) * (‖g₁ u‖ ^ 2 + (star (g u) * g₂ u).re)
        = (u ^ 2 + σ) * ‖g₁ u‖ ^ 2 +
            (2 * u * (star (g u) * g₁ u).re + (u ^ 2 + σ) * (star (g u) * g₂ u).re) := by ring
      _ = (u ^ 2 + σ) * ‖g₁ u‖ ^ 2 +
            (star (g u) * (((u : ℂ) ^ 2 + (σ : ℂ)) * g₂ u +
              (2 * (u : ℂ)) * g₁ u)).re := by
          congr 1
          rw [mul_add, Complex.add_re]
          have h1 : (star (g u) * (((u : ℂ) ^ 2 + (σ : ℂ)) * g₂ u)).re =
              (u ^ 2 + σ) * (star (g u) * g₂ u).re := by
            rw [← mul_assoc, mul_comm (star (g u)), mul_assoc]
            norm_cast
            exact Complex.re_ofReal_mul (u ^ 2 + σ) (star (g u) * g₂ u)
          have h2 : (star (g u) * ((2 * (u : ℂ)) * g₁ u)).re =
              2 * u * (star (g u) * g₁ u).re := by
            rw [← mul_assoc, mul_comm (star (g u)), mul_assoc]
            norm_cast
            exact Complex.re_ofReal_mul (2 * u) (star (g u) * g₁ u)
          rw [h1, h2]; ring
      _ = (u ^ 2 + σ) * ‖g₁ u‖ ^ 2 +
            ((n : ℝ) * ((n : ℝ) + 1) - σ * (m : ℝ) ^ 2 / (u ^ 2 + σ)) * ‖g u‖ ^ 2 := by
          rw [hmul_re]
  have hE'_nonneg : ∀ u : ℝ, u₀ ≤ u → 0 ≤ E' u := fun u hu ↦ by
    have huσ := (hdom u hu).1
    have ht1 : 0 ≤ (u ^ 2 + σ) * ‖g₁ u‖ ^ 2 := mul_nonneg huσ.le (sq_nonneg _)
    have hm_sq : (m : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by
      have hm_le : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
        have hZ : m ^ 2 ≤ (n : ℤ) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ n)]; exact hm)
        exact_mod_cast hZ
      nlinarith
    have ht2_coeff : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) - σ * (m : ℝ) ^ 2 / (u ^ 2 + σ) := by
      rcases hσ with rfl | rfl
      · have hpos : 0 ≤ (m : ℝ) ^ 2 / (u ^ 2 + -1) := div_nonneg (sq_nonneg _) huσ.le
        have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) := by positivity
        linarith [show (n : ℝ) * ((n : ℝ) + 1) - (-1 : ℝ) * (m : ℝ) ^ 2 / (u ^ 2 + -1) =
          (n : ℝ) * ((n : ℝ) + 1) + (m : ℝ) ^ 2 / (u ^ 2 + -1) by ring]
      · have hge1 : 1 ≤ u ^ 2 + 1 := by nlinarith [sq_nonneg u]
        have hdiv : (1 : ℝ) * (m : ℝ) ^ 2 / (u ^ 2 + 1) ≤ (m : ℝ) ^ 2 := by
          rw [one_mul]
          exact div_le_self (sq_nonneg _) hge1
        linarith
    exact add_nonneg ht1 (mul_nonneg ht2_coeff (sq_nonneg _))
  have hmono : MonotoneOn E (Ici u₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici u₀) ?_ ?_ ?_
    · exact fun u hu ↦ (hE_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hE_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u₀ ≤ u := interior_subset hu
      rw [(hE_deriv u hu').deriv]
      exact hE'_nonneg u hu'
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_norm_assocLegendreQ_le n m
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_norm_deriv_assocLegendreQ_le n m
  have hg_decay : ∀ u : ℝ, 2 ≤ u → ‖g u‖ ≤ C₁ / u := fun u hu ↦ by
    have hz_norm : ‖c * (u : ℂ)‖ = u := by
      rw [norm_mul, hnorm_c, one_mul, norm_real, Real.norm_of_nonneg (by linarith)]
    have hpow : u ^ 1 ≤ u ^ (n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc ‖g u‖ ≤ C₁ / ‖c * (u : ℂ)‖ ^ (n + 1) := hb₁ _ (by rw [hz_norm]; exact hu)
      _ = C₁ / u ^ (n + 1) := by rw [hz_norm]
      _ ≤ C₁ / u := by
          simpa using div_le_div_of_nonneg_left hC₁.le (by linarith : 0 < u ^ 1) hpow
  have hg₁_decay : ∀ u : ℝ, 2 ≤ u → ‖g₁ u‖ ≤ C₂ / u ^ 2 := fun u hu ↦ by
    have hz_norm : ‖c * (u : ℂ)‖ = u := by
      rw [norm_mul, hnorm_c, one_mul, norm_real, Real.norm_of_nonneg (by linarith)]
    have hpow : u ^ 2 ≤ u ^ (n + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    calc ‖g₁ u‖ = ‖c‖ * ‖deriv (assocLegendreQ n m) (c * (u : ℂ))‖ := norm_mul _ _
      _ = ‖deriv (assocLegendreQ n m) (c * (u : ℂ))‖ := by rw [hnorm_c, one_mul]
      _ ≤ C₂ / ‖c * (u : ℂ)‖ ^ (n + 2) := hb₂ _ (by rw [hz_norm]; exact hu)
      _ = C₂ / u ^ (n + 2) := by rw [hz_norm]
      _ ≤ C₂ / u ^ 2 := div_le_div_of_nonneg_left hC₂.le (by positivity) hpow
  have hE_decay : Tendsto E atTop (𝓝 0) := by
    have hbound : ∀ᶠ u in atTop, |E u| ≤ (2 * C₁ * C₂) / u := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      have huσ_le : |u ^ 2 + σ| ≤ 2 * u ^ 2 := by
        have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        calc |u ^ 2 + σ| ≤ |u ^ 2| + |σ| := abs_add_le _ _
          _ = u ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg u), hσ_abs]
          _ ≤ 2 * u ^ 2 := by nlinarith
      have hre_le : |(star (g u) * g₁ u).re| ≤ ‖g u‖ * ‖g₁ u‖ := by
        calc |(star (g u) * g₁ u).re| ≤ ‖star (g u) * g₁ u‖ := Complex.abs_re_le_norm _
          _ = ‖g u‖ * ‖g₁ u‖ := by rw [norm_mul, norm_star]
      calc |E u| = |u ^ 2 + σ| * |(star (g u) * g₁ u).re| := abs_mul _ _
        _ ≤ (2 * u ^ 2) * ((C₁ / u) * (C₂ / u ^ 2)) :=
            mul_le_mul huσ_le (hre_le.trans (mul_le_mul (hg_decay u hu) (hg₁_decay u hu)
              (norm_nonneg _) (by positivity))) (abs_nonneg _) (by positivity)
        _ = (2 * C₁ * C₂) / u := by field_simp [hu_pos.ne']
    have hdiv : Tendsto (fun u : ℝ ↦ (2 * C₁ * C₂) / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hdiv)
  by_contra h
  rw [not_and_or, not_not, not_not] at h
  have hE0 : E u₀ = 0 := by rcases h with h0 | h0 <;> simp [E, g, g₁, h0]
  have hE_zero : ∀ u : ℝ, u₀ ≤ u → E u = 0 := fun u hu ↦ by
    have h1 : 0 ≤ E u := hE0 ▸ hmono (le_rfl : u₀ ∈ Ici u₀) hu hu
    have h2 : E u ≤ 0 := ge_of_tendsto hE_decay
      ((eventually_ge_atTop u).mono fun v hv ↦ hmono hu (hu.trans hv) hv)
    exact le_antisymm h2 h1
  set u₁ : ℝ := max 2 u₀
  have hu₁_ge : u₀ ≤ u₁ := le_max_right _ _
  have hg₁_zero : ∀ u ∈ Ioi u₁, g₁ u = 0 := fun u hu ↦ by
    have hu_ge : u₀ ≤ u := hu₁_ge.trans hu.le
    have hev : E =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu) fun v hv ↦
        hE_zero v (hu₁_ge.trans hv.le)
    have hdE0 : E' u = 0 := by
      rw [← (hE_deriv u hu_ge).deriv, hev.deriv_eq, deriv_const']
    have huσ := (hdom u hu_ge).1
    have hprod0 : (u ^ 2 + σ) * ‖g₁ u‖ ^ 2 = 0 := by
      have ht2 : 0 ≤ ((n : ℝ) * ((n : ℝ) + 1) - σ * (m : ℝ) ^ 2 / (u ^ 2 + σ)) *
          ‖g u‖ ^ 2 := by
        rcases hσ with rfl | rfl
        · have hdiv : 0 ≤ (m : ℝ) ^ 2 / (u ^ 2 + -1) := div_nonneg (sq_nonneg _) huσ.le
          have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) := by positivity
          refine mul_nonneg ?_ (sq_nonneg _)
          linarith [show (n : ℝ) * ((n : ℝ) + 1) - (-1 : ℝ) * (m : ℝ) ^ 2 / (u ^ 2 + -1) =
            (n : ℝ) * ((n : ℝ) + 1) + (m : ℝ) ^ 2 / (u ^ 2 + -1) by ring]
        · have hm_sq : (m : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by
            have hZ : m ^ 2 ≤ (n : ℤ) ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ n)]; exact hm)
            have : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hZ
            nlinarith
          have hge1 : 1 ≤ u ^ 2 + 1 := by nlinarith [sq_nonneg u]
          have hdiv : (1 : ℝ) * (m : ℝ) ^ 2 / (u ^ 2 + 1) ≤ (m : ℝ) ^ 2 := by
            rw [one_mul]; exact div_le_self (sq_nonneg _) hge1
          exact mul_nonneg (by linarith) (sq_nonneg _)
      dsimp only [E'] at hdE0
      have ht1 : 0 ≤ (u ^ 2 + σ) * ‖g₁ u‖ ^ 2 := mul_nonneg huσ.le (sq_nonneg _)
      linarith
    have hnorm0 : ‖g₁ u‖ ^ 2 = 0 := (mul_eq_zero.mp hprod0).resolve_left huσ.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hg_const : ∀ u ∈ Ioi u₁, g u = g (u₁ + 1) := fun u hu ↦
    (convex_Ioi u₁).is_const_of_fderivWithin_eq_zero (fun v hv ↦
      (hg_deriv v (hu₁_ge.trans hv.le)).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioi hv,
          (hg_deriv v (hu₁_ge.trans hv.le)).hasFDerivAt.fderiv, hg₁_zero v hv]
        simp) hu (Set.mem_Ioi.mpr (by linarith : u₁ < u₁ + 1))
  have hg_tend : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (2 : ℝ)).mono fun u hu ↦ hg_decay u hu)
        (tendsto_const_nhds.div_atTop tendsto_id))
  have hg_at : g (u₁ + 1) = 0 := by
    have ht2 : Tendsto g atTop (𝓝 (g (u₁ + 1))) :=
      tendsto_const_nhds.congr' ((eventually_gt_atTop u₁).mono fun u hu ↦ (hg_const u hu).symm)
    exact tendsto_nhds_unique ht2 hg_tend
  have hg₁_at : g₁ (u₁ + 1) = 0 := hg₁_zero (u₁ + 1) (Set.mem_Ioi.mpr (by linarith))
  have hd_at : deriv (assocLegendreQ n m) (c * ((u₁ + 1 : ℝ) : ℂ)) = 0 :=
    (mul_eq_zero.mp hg₁_at).resolve_left hc0
  have hw := wronskian_assocLegendre hm (hdom (u₁ + 1) (by linarith)).2
  change g (u₁ + 1) = 0 at hg_at
  dsimp only [g] at hg_at
  rw [hg_at, hd_at, mul_zero, mul_zero, sub_self] at hw
  have hrhs_ne : (-1 : ℂ) ^ m * ((n + m).toNat.factorial : ℂ) /
      (((n - m).toNat.factorial : ℂ) * (1 - (c * ((u₁ + 1 : ℝ) : ℂ)) ^ 2)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (zpow_ne_zero m (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (one_sub_sq_ne_zero_of_not_inUnitCut (hdom (u₁ + 1) (by linarith)).2))
  exact hrhs_ne hw.symm

/-- Nonvanishing of `Complex.assocLegendreQ n m u` along the prolate ray $u \in (1, \infty)$
for all $|m| \le n$. -/
theorem assocLegendreQ_ofReal_ne_zero {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) {u : ℝ} (hu : 1 < u) :
    assocLegendreQ n m (u : ℂ) ≠ 0 := by
  have h := (sturm_ray_nonvanishing hm (c := 1) (σ := -1) (u₀ := u) (by norm_num) (Or.inl rfl)
    norm_one fun v hv ↦
      ⟨by nlinarith, by simpa using not_inUnitCut_ofReal_of_one_lt (by linarith)⟩).1
  simpa using h

/-- Nonvanishing of `deriv (Complex.assocLegendreQ n m) u` along the prolate ray
$u \in (1, \infty)$ for all $|m| \le n$. -/
theorem deriv_assocLegendreQ_ofReal_ne_zero {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) {u : ℝ}
    (hu : 1 < u) : deriv (assocLegendreQ n m) (u : ℂ) ≠ 0 := by
  have h := (sturm_ray_nonvanishing hm (c := 1) (σ := -1) (u₀ := u) (by norm_num) (Or.inl rfl)
    norm_one fun v hv ↦
      ⟨by nlinarith, by simpa using not_inUnitCut_ofReal_of_one_lt (by linarith)⟩).2
  simpa using h

/-- Nonvanishing of `Complex.assocLegendreQ n m (I * u)` along the oblate ray
$i u$ ($u > 0$) for all $|m| \le n$. -/
theorem assocLegendreQ_I_mul_ne_zero {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) {u : ℝ} (hu : 0 < u) :
    assocLegendreQ n m (I * (u : ℂ)) ≠ 0 :=
  (sturm_ray_nonvanishing hm (c := I) (σ := 1) (u₀ := u) (by norm_num [I_sq]) (Or.inr rfl)
    norm_I fun v hv ↦ ⟨by positivity, not_inUnitCut_I_mul_of_pos (by linarith)⟩).1

/-- Nonvanishing of `deriv (Complex.assocLegendreQ n m) (I * u)` along the oblate ray
$i u$ ($u > 0$) for all $|m| \le n$. -/
theorem deriv_assocLegendreQ_I_mul_ne_zero {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) {u : ℝ}
    (hu : 0 < u) : deriv (assocLegendreQ n m) (I * (u : ℂ)) ≠ 0 :=
  (sturm_ray_nonvanishing hm (c := I) (σ := 1) (u₀ := u) (by norm_num [I_sq]) (Or.inr rfl)
    norm_I fun v hv ↦ ⟨by positivity, not_inUnitCut_I_mul_of_pos (by linarith)⟩).2

end Complex

end
