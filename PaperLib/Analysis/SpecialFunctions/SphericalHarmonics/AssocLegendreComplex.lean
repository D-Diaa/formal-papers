module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.CutQuadSqrt
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.LegendreSecondKind
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Off-Cut Associated Legendre Functions (Hobson Convention)

Develops Hobson's off-the-cut associated Legendre functions of the first and second kind
`Complex.assocLegendreP` and `Complex.assocLegendreQ` (without $(-1)^m$ Condon–Shortley phase)
on the slit complex plane $\mathbb{C} \setminus [-1, 1]$ for all $n \in \mathbb{N}$ and
$m \in \mathbb{Z}$: nonnegative/negative-order representations, sectoral closed forms $P_m^m$
and $P_{m+1}^m$, complex differentiability, the associated Legendre Sturm–Liouville ODE,
Bonnet's three-term degree recurrence, and first-derivative recurrences.

## Main declarations

* `Complex.assocLegendreP`, `Complex.assocLegendreQ`, `Complex.assocLegendreP_def`,
  `Complex.assocLegendreQ_def`, `Complex.assocLegendreP_natCast`,
  `Complex.assocLegendreQ_natCast`, `Complex.assocLegendreP_neg_natCast`,
  `Complex.assocLegendreQ_neg_natCast`, `Complex.assocLegendreP_zero_right`,
  `Complex.assocLegendreQ_zero_right`, `Complex.assocLegendreP_eq_zero_of_gt`,
  `Complex.assocLegendreP_eq_zero_of_lt`, `Complex.assocLegendreQ_eq_zero_of_lt`.
* `Complex.assocLegendreP_self`, `Complex.assocLegendreP_succ_self`.
* `Complex.hasDerivAt_assocLegendreP_natCast`, `Complex.hasDerivAt_assocLegendreQ_natCast`,
  `Complex.differentiableAt_assocLegendreP`, `Complex.differentiableAt_assocLegendreQ`.
* `Complex.assocLegendreP_ode`, `Complex.assocLegendreQ_ode`,
  `Complex.assocLegendreP_three_term_recurrence`, `Complex.assocLegendreQ_three_term_recurrence`,
  `Complex.assocLegendreP_deriv_recurrence`, `Complex.assocLegendreQ_deriv_recurrence`.

## References

* E. W. Hobson, *The Theory of Spherical and Ellipsoidal Harmonics*, Cambridge University Press
  (1931).
* F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark (eds.), *NIST Handbook of
  Mathematical Functions*, Cambridge University Press (2010), Chapter 14.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Nat Real Topology

namespace Complex

/-- Off-the-cut associated Legendre function of the first kind $P_n^m(z)$ in Hobson's convention
(no $(-1)^m$ Condon–Shortley phase), defined for $n \in \mathbb{N}$, $m \in \mathbb{Z}$, and
$z \in \mathbb{C}$. -/
def assocLegendreP (n : ℕ) (m : ℤ) (z : ℂ) : ℂ :=
  if 0 ≤ m then
    cquadSqrt z ^ m.natAbs *
      Polynomial.aeval z (Polynomial.derivative^[m.natAbs] (Polynomial.legendre n))
  else if m.natAbs ≤ n then
    (((n - m.natAbs).factorial : ℂ) / ((n + m.natAbs).factorial : ℂ)) *
      cquadSqrt z ^ m.natAbs *
      Polynomial.aeval z (Polynomial.derivative^[m.natAbs] (Polynomial.legendre n))
  else 0

/-- Off-the-cut associated Legendre function of the second kind $Q_n^m(z)$ in Hobson's convention
(no $(-1)^m$ Condon–Shortley phase), defined for $n \in \mathbb{N}$, $m \in \mathbb{Z}$, and
$z \in \mathbb{C}$. -/
def assocLegendreQ (n : ℕ) (m : ℤ) (z : ℂ) : ℂ :=
  if 0 ≤ m then
    cquadSqrt z ^ m.natAbs * iteratedDeriv m.natAbs (legendreQ n) z
  else if m.natAbs ≤ n then
    (((n - m.natAbs).factorial : ℂ) / ((n + m.natAbs).factorial : ℂ)) *
      cquadSqrt z ^ m.natAbs * iteratedDeriv m.natAbs (legendreQ n) z
  else 0

/-- Definitional unfolding of `Complex.assocLegendreP`. -/
theorem assocLegendreP_def (n : ℕ) (m : ℤ) (z : ℂ) :
    assocLegendreP n m z =
      if 0 ≤ m then
        cquadSqrt z ^ m.natAbs *
          Polynomial.aeval z (Polynomial.derivative^[m.natAbs] (Polynomial.legendre n))
      else if m.natAbs ≤ n then
        (((n - m.natAbs).factorial : ℂ) / ((n + m.natAbs).factorial : ℂ)) *
          cquadSqrt z ^ m.natAbs *
          Polynomial.aeval z (Polynomial.derivative^[m.natAbs] (Polynomial.legendre n))
      else 0 := by rfl

/-- Definitional unfolding of `Complex.assocLegendreQ`. -/
theorem assocLegendreQ_def (n : ℕ) (m : ℤ) (z : ℂ) :
    assocLegendreQ n m z =
      if 0 ≤ m then
        cquadSqrt z ^ m.natAbs * iteratedDeriv m.natAbs (legendreQ n) z
      else if m.natAbs ≤ n then
        (((n - m.natAbs).factorial : ℂ) / ((n + m.natAbs).factorial : ℂ)) *
          cquadSqrt z ^ m.natAbs * iteratedDeriv m.natAbs (legendreQ n) z
      else 0 := by rfl

/-- Formula for `Complex.assocLegendreP` at nonnegative order `k : ℕ`. -/
@[simp, grind =]
theorem assocLegendreP_natCast (n k : ℕ) (z : ℂ) :
    assocLegendreP n (k : ℤ) z =
      cquadSqrt z ^ k * Polynomial.aeval z (Polynomial.derivative^[k] (Polynomial.legendre n)) := by
  simp [assocLegendreP_def]

/-- Formula for `Complex.assocLegendreQ` at nonnegative order `k : ℕ`. -/
@[simp, grind =]
theorem assocLegendreQ_natCast (n k : ℕ) (z : ℂ) :
    assocLegendreQ n (k : ℤ) z = cquadSqrt z ^ k * iteratedDeriv k (legendreQ n) z := by
  simp [assocLegendreQ_def]

/-- Formula for `Complex.assocLegendreP` at nonpositive order `-(k : ℤ)` with `k ≤ n`. -/
theorem assocLegendreP_neg_natCast {n k : ℕ} (hk : k ≤ n) (z : ℂ) :
    assocLegendreP n (-(k : ℤ)) z =
      (((n - k).factorial : ℂ) / ((n + k).factorial : ℂ)) * cquadSqrt z ^ k *
        Polynomial.aeval z (Polynomial.derivative^[k] (Polynomial.legendre n)) := by
  rw [assocLegendreP_def]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · simp only [Int.natAbs_neg, Int.natAbs_natCast]
    rw [ite_eq_right (by omega), ite_eq_left hk]

/-- Formula for `Complex.assocLegendreQ` at nonpositive order `-(k : ℤ)` with `k ≤ n`. -/
theorem assocLegendreQ_neg_natCast {n k : ℕ} (hk : k ≤ n) (z : ℂ) :
    assocLegendreQ n (-(k : ℤ)) z =
      (((n - k).factorial : ℂ) / ((n + k).factorial : ℂ)) * cquadSqrt z ^ k *
        iteratedDeriv k (legendreQ n) z := by
  rw [assocLegendreQ_def]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · simp only [Int.natAbs_neg, Int.natAbs_natCast]
    rw [ite_eq_right (by omega), ite_eq_left hk]

@[simp, grind =]
theorem assocLegendreP_zero_right (n : ℕ) (z : ℂ) :
    assocLegendreP n 0 z = Polynomial.aeval z (Polynomial.legendre n) := by
  simpa using assocLegendreP_natCast n 0 z

@[simp, grind =]
theorem assocLegendreQ_zero_right (n : ℕ) (z : ℂ) :
    assocLegendreQ n 0 z = legendreQ n z := by
  simpa using assocLegendreQ_natCast n 0 z

/-- Vanishing of `Complex.assocLegendreP n m z` for `m > n`. -/
@[simp, grind =]
theorem assocLegendreP_eq_zero_of_gt {n : ℕ} {m : ℤ} (hm : (n : ℤ) < m) (z : ℂ) :
    assocLegendreP n m z = 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  rw [assocLegendreP_natCast, Polynomial.iterate_derivative_eq_zero
    (by rw [Polynomial.natDegree_legendre]; omega), map_zero, mul_zero]

/-- Vanishing of `Complex.assocLegendreP n m z` for `m < -n`. -/
@[simp, grind =]
theorem assocLegendreP_eq_zero_of_lt {n : ℕ} {m : ℤ} (hm : m < -(n : ℤ)) (z : ℂ) :
    assocLegendreP n m z = 0 := by
  rw [assocLegendreP_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Vanishing of `Complex.assocLegendreQ n m z` for `m < -n`. -/
@[simp, grind =]
theorem assocLegendreQ_eq_zero_of_lt {n : ℕ} {m : ℤ} (hm : m < -(n : ℤ)) (z : ℂ) :
    assocLegendreQ n m z = 0 := by
  rw [assocLegendreQ_def, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma iterate_derivative_add (p q : Polynomial ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (p + q) =
      Polynomial.derivative^[k] p + Polynomial.derivative^[k] q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_add,
      ← Function.iterate_succ_apply' Polynomial.derivative k p,
      ← Function.iterate_succ_apply' Polynomial.derivative k q]

private lemma derivative_legendre_succ_two_sub (n : ℕ) :
    Polynomial.derivative (Polynomial.legendre (n + 2)) -
        Polynomial.derivative (Polynomial.legendre n) =
      Polynomial.C (2 * (n : ℝ) + 3) * Polynomial.legendre (n + 1) := by
  apply Polynomial.funext; intro t
  have hrel (m : ℕ) :
      (1 - t) * ((Polynomial.derivative (Polynomial.legendre (m + 1))).eval t +
          (Polynomial.derivative (Polynomial.legendre m)).eval t) =
        ((m : ℝ) + 1) * ((Polynomial.legendre m).eval t -
          (Polynomial.legendre (m + 1)).eval t) := by
    simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C] using
      congr_arg (Polynomial.eval t) (Polynomial.one_sub_X_mul_derivative_legendre_add m)
  have hd_neg (m : ℕ) : (Polynomial.derivative (Polynomial.legendre m)).eval (-t) =
      (-1 : ℝ) ^ (m + 1) * (Polynomial.derivative (Polynomial.legendre m)).eval t := by
    simpa [Function.iterate_one, Polynomial.eval_comp] using
      congr_arg (Polynomial.eval t) (Polynomial.iterate_derivative_legendre_comp_neg m 1)
  have hrel_neg (m : ℕ) :
      (1 + t) * ((Polynomial.derivative (Polynomial.legendre (m + 1))).eval t -
          (Polynomial.derivative (Polynomial.legendre m)).eval t) =
        ((m : ℝ) + 1) * ((Polynomial.legendre m).eval t +
          (Polynomial.legendre (m + 1)).eval t) := by
    have h := congr_arg (Polynomial.eval (-t))
      (Polynomial.one_sub_X_mul_derivative_legendre_add m)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.legendre_eval_neg, hd_neg, pow_succ] at h
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    have h2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m *
        ((1 + t) * ((Polynomial.derivative (Polynomial.legendre (m + 1))).eval t -
          (Polynomial.derivative (Polynomial.legendre m)).eval t)) =
        (-1 : ℝ) ^ m * (-1 : ℝ) ^ m *
          (((m : ℝ) + 1) * ((Polynomial.legendre m).eval t +
            (Polynomial.legendre (m + 1)).eval t)) := by
      linear_combination (-1 : ℝ) ^ m * h
    rwa [hsign, one_mul, one_mul] at h2
  have h1 := hrel n
  have h2 := hrel_neg n
  have h3 := hrel (n + 1)
  have h4 := hrel_neg (n + 1)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_add,
    Nat.cast_one] at h3 h4 ⊢
  linear_combination (h3 + h4 + h2 - h1) / 2

private lemma iterate_derivative_legendre_self (n : ℕ) :
    Polynomial.derivative^[n] (Polynomial.legendre n) =
      Polynomial.C ((Nat.doubleFactorial (2 * n - 1) : ℝ)) := by
  have hdeg : (Polynomial.derivative^[n] (Polynomial.legendre n)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by
      have h := Polynomial.natDegree_iterate_derivative (Polynomial.legendre n) n
      rwa [Polynomial.natDegree_legendre, Nat.sub_self] at h)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_iterate_derivative, zero_add]
  have hlc : (Polynomial.legendre n).coeff n = ((2 * n).choose n : ℝ) / (2 : ℝ) ^ n := by
    have hmap_deg : ((Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)).natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
        Polynomial.natDegree_shiftedLegendre]
    have hlin : Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) =
        Polynomial.C (-1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Polynomial.C_neg]; ring
    have hq_deg : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree = 1 := by
      rw [hlin, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by norm_num)]
    have hq_lc : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).leadingCoeff = -1 / 2 := by
      rw [Polynomial.leadingCoeff, hq_deg, hlin, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]; norm_num
    rw [show (Polynomial.legendre n).coeff n = (Polynomial.legendre n).leadingCoeff by
        rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre],
      Polynomial.legendre_def,
      Polynomial.leadingCoeff_comp (by rw [hq_deg]; exact Nat.one_ne_zero),
      hmap_deg, hq_lc, Polynomial.leadingCoeff, hmap_deg, Polynomial.coeff_map,
      Polynomial.coeff_shiftedLegendre]
    simp only [Nat.choose_self, show n + n = 2 * n by omega, Nat.cast_one, mul_one, map_mul,
      map_pow, map_neg, map_one, map_natCast]
    rw [mul_comm ((-1 : ℝ) ^ n), mul_assoc,
      show (-1 : ℝ) ^ n * (-1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n by rw [← mul_pow]; congr 1; ring,
      one_div, inv_pow, div_eq_mul_inv]
  have hdf : ((2 * n).factorial : ℝ) =
      (2 : ℝ) ^ n * (n.factorial : ℝ) * (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
    rcases n with _ | k
    · simp
    · have h := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul] at h
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, h]
      push_cast; ring
  rw [hlc, Nat.descFactorial_self, Nat.choose_eq_factorial_div_factorial (by omega : n ≤ 2 * n),
    show 2 * n - n = n by omega, nsmul_eq_mul,
    Nat.cast_div (by simpa [show 2 * n - n = n by omega] using
      Nat.factorial_mul_factorial_dvd_factorial (by omega : n ≤ 2 * n)) (by positivity),
    Nat.cast_mul, hdf]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  congr 1; field_simp [hfn, h2]

/-- Sectoral closed form $P_m^m(z) = (2m - 1)!!\,\mathrm{cquadSqrt}(z)^m$ for all $m \in \mathbb{N}$
(including $m = 0$ via `Nat.doubleFactorial 0 = 1`). -/
theorem assocLegendreP_self (m : ℕ) (z : ℂ) :
    assocLegendreP m (m : ℤ) z = (Nat.doubleFactorial (2 * m - 1) : ℂ) * cquadSqrt z ^ m := by
  rw [assocLegendreP_natCast, iterate_derivative_legendre_self, Polynomial.aeval_C,
    Complex.coe_algebraMap, ofReal_natCast, mul_comm]

private lemma iterate_derivative_legendre_succ_self (m : ℕ) :
    Polynomial.derivative^[m] (Polynomial.legendre (m + 1)) =
      Polynomial.C ((2 * (m : ℝ) + 1) * (Nat.doubleFactorial (2 * m - 1) : ℝ)) * Polynomial.X := by
  induction m with
  | zero => simp
  | succ k _ =>
    have hdiff := congr_arg (Polynomial.derivative^[k + 1])
      (derivative_legendre_succ_two_sub k)
    have hdeg0 : Polynomial.derivative^[k + 2] (Polynomial.legendre k) = 0 :=
      Polynomial.iterate_derivative_eq_zero (by rw [Polynomial.natDegree_legendre]; omega)
    rw [Polynomial.iterate_derivative_sub,
      ← Function.iterate_succ_apply Polynomial.derivative (k + 1),
      ← Function.iterate_succ_apply Polynomial.derivative (k + 1),
      Nat.succ_eq_add_one, show k + 1 + 1 = k + 2 by omega, hdeg0, sub_zero,
      Polynomial.iterate_derivative_C_mul, iterate_derivative_legendre_self (k + 1)] at hdiff
    have hdeg : (Polynomial.derivative^[k + 1] (Polynomial.legendre (k + 2))).natDegree ≤ 1 := by
      have h := Polynomial.natDegree_iterate_derivative (Polynomial.legendre (k + 2)) (k + 1)
      rwa [Polynomial.natDegree_legendre, show k + 2 - (k + 1) = 1 by omega] at h
    have hodd := Polynomial.iterate_derivative_legendre_comp_neg (k + 2) (k + 1)
    have heval0 : (Polynomial.derivative^[k + 1] (Polynomial.legendre (k + 2))).eval 0 = 0 := by
      have hev := congr_arg (Polynomial.eval 0) hodd
      simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_zero,
        Polynomial.eval_mul, Polynomial.eval_C,
        show (-1 : ℝ) ^ (k + 2 + (k + 1)) = -1 by
          rw [show k + 2 + (k + 1) = 2 * k + 2 + 1 by omega, pow_succ, pow_add, pow_mul]
          norm_num] at hev
      linarith
    set q := Polynomial.derivative^[k + 1] (Polynomial.legendre (k + 2))
    have hq_eq : q = Polynomial.C (q.coeff 1) * Polynomial.X := by
      ext i
      rcases i with _ | _ | i
      · simp [Polynomial.coeff_zero_eq_eval_zero, heval0]
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    have hq_der : Polynomial.derivative q = Polynomial.C (q.coeff 1) := by
      conv_lhs => rw [hq_eq]
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
    have hq1 : Polynomial.C (q.coeff 1) =
        Polynomial.C ((2 * ((k + 1 : ℕ) : ℝ) + 1) *
          (Nat.doubleFactorial (2 * (k + 1) - 1) : ℝ)) := by
      rw [← hq_der]
      have h2 : Polynomial.derivative q =
          Polynomial.C (2 * (k : ℝ) + 3) *
            Polynomial.C (Nat.doubleFactorial (2 * (k + 1) - 1) : ℝ) := by
        simpa [q, Function.iterate_succ_apply', Nat.succ_eq_add_one,
          show k + 1 + 1 = k + 2 by omega] using hdiff
      rw [h2, ← Polynomial.C_mul]
      congr 1; push_cast; ring
    rw [hq_eq, hq1]

/-- Sub-sectoral closed form $P_{m+1}^m(z) = (2m + 1) z P_m^m(z)$ for all $m \in \mathbb{N}$. -/
theorem assocLegendreP_succ_self (m : ℕ) (z : ℂ) :
    assocLegendreP (m + 1) (m : ℤ) z = (2 * (m : ℂ) + 1) * z * assocLegendreP m (m : ℤ) z := by
  rw [assocLegendreP_natCast, assocLegendreP_self, iterate_derivative_legendre_succ_self]
  simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
  push_cast; ring

-- ### Differentiability, ODE, and Recurrences for `assocLegendreP` and `assocLegendreQ`

private lemma hasDerivAt_aeval_poly_complex (p : Polynomial ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Polynomial.aeval w p)
      (Polynomial.aeval z (Polynomial.derivative p)) z := by
  let q : Polynomial ℂ := p.map (algebraMap ℝ ℂ)
  have hfun : (fun w : ℂ ↦ Polynomial.aeval w p) = fun w : ℂ ↦ q.eval w := by
    ext w; simp only [q]; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [hfun]
  refine (q.hasDerivAt z).congr_deriv ?_
  simp only [q, Polynomial.derivative_map]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- Explicit complex derivative of `Complex.assocLegendreP n (k : ℤ)` off $[-1, 1]$. -/
theorem hasDerivAt_assocLegendreP_natCast (n k : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    HasDerivAt (assocLegendreP n (k : ℤ))
      ((k : ℂ) * z * cquadSqrt z ^ k / (z ^ 2 - 1) *
          Polynomial.aeval z (Polynomial.derivative^[k] (Polynomial.legendre n)) +
        cquadSqrt z ^ k *
          Polynomial.aeval z (Polynomial.derivative^[k + 1] (Polynomial.legendre n))) z := by
  have hfun : assocLegendreP n (k : ℤ) = fun w : ℂ ↦
      cquadSqrt w ^ k * Polynomial.aeval w (Polynomial.derivative^[k] (Polynomial.legendre n)) :=
    funext (assocLegendreP_natCast n k)
  rw [hfun]
  have hd2 := hasDerivAt_aeval_poly_complex (Polynomial.derivative^[k] (Polynomial.legendre n)) z
  rw [← Function.iterate_succ_apply' Polynomial.derivative k] at hd2
  exact (hasDerivAt_cquadSqrt_pow k hz).mul hd2

/-- Explicit complex derivative of `Complex.assocLegendreQ n (k : ℤ)` off $[-1, 1]$. -/
theorem hasDerivAt_assocLegendreQ_natCast (n k : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    HasDerivAt (assocLegendreQ n (k : ℤ))
      ((k : ℂ) * z * cquadSqrt z ^ k / (z ^ 2 - 1) * iteratedDeriv k (legendreQ n) z +
        cquadSqrt z ^ k * iteratedDeriv (k + 1) (legendreQ n) z) z := by
  have hfun : assocLegendreQ n (k : ℤ) = fun w : ℂ ↦
      cquadSqrt w ^ k * iteratedDeriv k (legendreQ n) w :=
    funext (assocLegendreQ_natCast n k)
  rw [hfun]
  exact (hasDerivAt_cquadSqrt_pow k hz).mul (hasDerivAt_iteratedDeriv_legendreQ n k hz)

private lemma assocLegendreP_eq_scale_natAbs (n : ℕ) (m : ℤ) :
    ∃ c : ℂ, assocLegendreP n m = fun w : ℂ ↦ c * assocLegendreP n (m.natAbs : ℤ) w := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact ⟨1, by ext w; simp⟩
  · by_cases hk : m.natAbs ≤ n
    · refine ⟨((n - m.natAbs).factorial : ℂ) / ((n + m.natAbs).factorial : ℂ), ?_⟩
      ext w
      rw [assocLegendreP_def, ite_eq_right (not_le_of_gt hm), ite_eq_left hk,
        assocLegendreP_natCast, mul_assoc]
    · exact ⟨0, by ext w; rw [assocLegendreP_def, ite_eq_right (not_le_of_gt hm),
        ite_eq_right hk, zero_mul]⟩

private lemma assocLegendreQ_eq_scale_natAbs (n : ℕ) (m : ℤ) :
    ∃ c : ℂ, assocLegendreQ n m = fun w : ℂ ↦ c * assocLegendreQ n (m.natAbs : ℤ) w := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact ⟨1, by ext w; simp⟩
  · by_cases hk : m.natAbs ≤ n
    · refine ⟨((n - m.natAbs).factorial : ℂ) / ((n + m.natAbs).factorial : ℂ), ?_⟩
      ext w
      rw [assocLegendreQ_def, ite_eq_right (not_le_of_gt hm), ite_eq_left hk,
        assocLegendreQ_natCast, mul_assoc]
    · exact ⟨0, by ext w; rw [assocLegendreQ_def, ite_eq_right (not_le_of_gt hm),
        ite_eq_right hk, zero_mul]⟩

/-- `Complex.assocLegendreP n m` is complex differentiable at every $z \notin [-1, 1]$. -/
theorem differentiableAt_assocLegendreP (n : ℕ) (m : ℤ) {z : ℂ} (hz : ¬ InUnitCut z) :
    DifferentiableAt ℂ (assocLegendreP n m) z := by
  obtain ⟨c, hc⟩ := assocLegendreP_eq_scale_natAbs n m
  rw [hc]
  exact ((hasDerivAt_assocLegendreP_natCast n m.natAbs hz).const_mul c).differentiableAt

/-- `Complex.assocLegendreQ n m` is complex differentiable at every $z \notin [-1, 1]$. -/
theorem differentiableAt_assocLegendreQ (n : ℕ) (m : ℤ) {z : ℂ} (hz : ¬ InUnitCut z) :
    DifferentiableAt ℂ (assocLegendreQ n m) z := by
  obtain ⟨c, hc⟩ := assocLegendreQ_eq_scale_natAbs n m
  rw [hc]
  exact ((hasDerivAt_assocLegendreQ_natCast n m.natAbs hz).const_mul c).differentiableAt

private lemma hasDerivAt_cquadSqrt_mul_sturm {f : ℂ → ℂ} {f1 : ℂ → ℂ} {f2 : ℂ → ℂ}
    (k : ℕ) {z : ℂ} (hz : ¬ InUnitCut z)
    (hf0 : ∀ w : ℂ, ¬ InUnitCut w → HasDerivAt f (f1 w) w)
    (hf1 : HasDerivAt f1 (f2 z) z) :
    HasDerivAt (deriv (fun w ↦ cquadSqrt w ^ k * f w))
      ((((k : ℂ) ^ 2 * z ^ 2 + (k : ℂ) * (z ^ 2 - 1) - 2 * (k : ℂ) * z ^ 2) *
          cquadSqrt z ^ k / (z ^ 2 - 1) ^ 2) * f z +
        (2 * (k : ℂ) * z * cquadSqrt z ^ k / (z ^ 2 - 1)) * f1 z +
        cquadSqrt z ^ k * f2 z) z := by
  let g : ℂ → ℂ := fun w ↦
    (k : ℂ) * w * cquadSqrt w ^ k / (w ^ 2 - 1) * f w + cquadSqrt w ^ k * f1 w
  have heq : deriv (fun w ↦ cquadSqrt w ^ k * f w) =ᶠ[𝓝 z] g :=
    Filter.eventually_of_mem (isOpen_compl_inUnitCut.mem_nhds hz) fun w hw ↦
      ((hasDerivAt_cquadSqrt_pow k hw).mul (hf0 w hw)).deriv
  have hsq0 : z ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero_of_not_inUnitCut hz
  have hd_num : HasDerivAt (fun w : ℂ ↦ (k : ℂ) * w * cquadSqrt w ^ k)
      ((k : ℂ) * cquadSqrt z ^ k +
        (k : ℂ) * z * ((k : ℂ) * z * cquadSqrt z ^ k / (z ^ 2 - 1))) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (k : ℂ) * w) (k : ℂ) z :=
      ((hasDerivAt_id z).const_mul (k : ℂ)).congr_deriv (mul_one _)
    exact h1.mul (hasDerivAt_cquadSqrt_pow k hz)
  have hd_den : HasDerivAt (fun w : ℂ ↦ w ^ 2 - 1) (2 * z) z :=
    ((hasDerivAt_pow 2 z).sub_const 1).congr_deriv (by ring)
  have hd_quot := hd_num.div hd_den hsq0
  have hd_g := (hd_quot.mul (hf0 z hz)).add ((hasDerivAt_cquadSqrt_pow k hz).mul hf1)
  refine (hd_g.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply]
  field_simp [hsq0]
  ring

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

/-- Associated Legendre differential equation for `Complex.assocLegendreP` on
$\mathbb{C} \setminus [-1, 1]$ for all $n \in \mathbb{N}$ and $m \in \mathbb{Z}$. -/
theorem assocLegendreP_ode (n : ℕ) (m : ℤ) {z : ℂ} (hz : ¬ InUnitCut z) :
    (1 - z ^ 2) * deriv (deriv (assocLegendreP n m)) z -
      2 * z * deriv (assocLegendreP n m) z +
      ((n : ℂ) * (n + 1) - (m : ℂ) ^ 2 / (1 - z ^ 2)) * assocLegendreP n m z = 0 := by
  obtain ⟨c, hc⟩ := assocLegendreP_eq_scale_natAbs n m
  set k := m.natAbs
  have hm_sq : (m : ℂ) ^ 2 = (k : ℂ) ^ 2 := by
    have habs : (k : ℤ) ^ 2 = m ^ 2 := by simp [k]
    exact_mod_cast habs.symm
  let f : ℂ → ℂ := fun w ↦
    Polynomial.aeval w (Polynomial.derivative^[k] (Polynomial.legendre n))
  let f1 : ℂ → ℂ := fun w ↦
    Polynomial.aeval w (Polynomial.derivative^[k + 1] (Polynomial.legendre n))
  let f2 : ℂ → ℂ := fun w ↦
    Polynomial.aeval w (Polynomial.derivative^[k + 2] (Polynomial.legendre n))
  have hf0 : ∀ w : ℂ, ¬ InUnitCut w → HasDerivAt f (f1 w) w := fun w _ ↦ by
    simpa [f, f1, ← Function.iterate_succ_apply' Polynomial.derivative] using
      hasDerivAt_aeval_poly_complex (Polynomial.derivative^[k] (Polynomial.legendre n)) w
  have hf1 : HasDerivAt f1 (f2 z) z := by
    simpa [f1, f2, ← Function.iterate_succ_apply' Polynomial.derivative] using
      hasDerivAt_aeval_poly_complex (Polynomial.derivative^[k + 1] (Polynomial.legendre n)) z
  have hd1 := ((hasDerivAt_cquadSqrt_pow k hz).mul (hf0 z hz)).const_mul c
  dsimp only [Pi.mul_apply] at hd1
  have hP_eq : assocLegendreP n m = fun w ↦ c * (cquadSqrt w ^ k * f w) := by
    rw [hc]; ext w; rw [assocLegendreP_natCast]
  have hd2_base := hasDerivAt_cquadSqrt_mul_sturm k hz hf0 hf1
  have hderiv1_eq : deriv (assocLegendreP n m) = fun w ↦
      c * deriv (fun u ↦ cquadSqrt u ^ k * f u) w := by
    ext w; rw [hP_eq, deriv_const_mul_field]
  have hd2 := hd2_base.const_mul c
  rw [← hderiv1_eq] at hd2
  rw [← hP_eq] at hd1
  rw [hd2.deriv, hd1.deriv, hP_eq, hm_sq]
  have hsq1 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_not_inUnitCut hz
  have hsq2 : z ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero_of_not_inUnitCut hz
  have hode := aeval_iterate_derivative_legendre_ode n k z
  dsimp only [f, f1, f2] at hode ⊢
  field_simp [hsq1, hsq2]
  linear_combination c * cquadSqrt z ^ k * (1 - z ^ 2) * (z ^ 2 - 1) ^ 2 * hode

/-- Associated Legendre differential equation for `Complex.assocLegendreQ` on
$\mathbb{C} \setminus [-1, 1]$ for all $n \in \mathbb{N}$ and $m \in \mathbb{Z}$. -/
theorem assocLegendreQ_ode (n : ℕ) (m : ℤ) {z : ℂ} (hz : ¬ InUnitCut z) :
    (1 - z ^ 2) * deriv (deriv (assocLegendreQ n m)) z -
      2 * z * deriv (assocLegendreQ n m) z +
      ((n : ℂ) * (n + 1) - (m : ℂ) ^ 2 / (1 - z ^ 2)) * assocLegendreQ n m z = 0 := by
  obtain ⟨c, hc⟩ := assocLegendreQ_eq_scale_natAbs n m
  set k := m.natAbs
  have hm_sq : (m : ℂ) ^ 2 = (k : ℂ) ^ 2 := by
    have habs : (k : ℤ) ^ 2 = m ^ 2 := by simp [k]
    exact_mod_cast habs.symm
  let f : ℂ → ℂ := iteratedDeriv k (legendreQ n)
  let f1 : ℂ → ℂ := iteratedDeriv (k + 1) (legendreQ n)
  let f2 : ℂ → ℂ := iteratedDeriv (k + 2) (legendreQ n)
  have hf0 : ∀ w : ℂ, ¬ InUnitCut w → HasDerivAt f (f1 w) w :=
    fun w hw ↦ hasDerivAt_iteratedDeriv_legendreQ n k hw
  have hf1 : HasDerivAt f1 (f2 z) z := hasDerivAt_iteratedDeriv_legendreQ n (k + 1) hz
  have hd1 := ((hasDerivAt_cquadSqrt_pow k hz).mul (hf0 z hz)).const_mul c
  dsimp only [Pi.mul_apply] at hd1
  have hQ_eq : assocLegendreQ n m = fun w ↦ c * (cquadSqrt w ^ k * f w) := by
    rw [hc]; ext w; rw [assocLegendreQ_natCast]
  have hd2_base := hasDerivAt_cquadSqrt_mul_sturm k hz hf0 hf1
  have hderiv1_eq : deriv (assocLegendreQ n m) = fun w ↦
      c * deriv (fun u ↦ cquadSqrt u ^ k * f u) w := by
    ext w; rw [hQ_eq, deriv_const_mul_field]
  have hd2 := hd2_base.const_mul c
  rw [← hderiv1_eq] at hd2
  rw [← hQ_eq] at hd1
  rw [hd2.deriv, hd1.deriv, hQ_eq, hm_sq]
  have hsq1 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_not_inUnitCut hz
  have hsq2 : z ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero_of_not_inUnitCut hz
  have hode := iteratedDeriv_legendreQ_ode n k hz
  dsimp only [f, f1, f2] at hode ⊢
  field_simp [hsq1, hsq2]
  linear_combination c * cquadSqrt z ^ k * (1 - z ^ 2) * (z ^ 2 - 1) ^ 2 * hode

-- ### Differentiated recurrences and degree/derivative recurrences

private lemma iterate_derivative_X_mul_poly (k : ℕ) (p : Polynomial ℝ) :
    Polynomial.derivative^[k] (Polynomial.X * p) =
      Polynomial.X * Polynomial.derivative^[k] p +
        Polynomial.C (k : ℝ) * Polynomial.derivative^[k - 1] p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' Polynomial.derivative k, ih, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_C_mul, ← Function.iterate_succ_apply' Polynomial.derivative k,
      Nat.add_sub_cancel]
    rcases k with _ | k
    · simp only [Function.iterate_zero, id_eq, Function.iterate_one, Nat.cast_zero, Nat.cast_one,
        map_zero, map_one, zero_mul, add_zero, zero_add, one_mul]
      ring
    · rw [Nat.add_sub_cancel, ← Function.iterate_succ_apply' Polynomial.derivative k,
        show Polynomial.C (((k + 1 + 1 : ℕ) : ℝ)) =
          Polynomial.C (((k + 1 : ℕ) : ℝ)) + 1 by
          push_cast; rw [Polynomial.C_add, map_one]]
      ring

private lemma iterate_derivative_legendre_three_term_step (n k : ℕ) :
    Polynomial.C ((n : ℝ) + 2 - k) *
        Polynomial.derivative^[k] (Polynomial.legendre (n + 2)) -
      Polynomial.C (2 * (n : ℝ) + 3) * Polynomial.X *
        Polynomial.derivative^[k] (Polynomial.legendre (n + 1)) +
      Polynomial.C ((n : ℝ) + 1 + k) *
        Polynomial.derivative^[k] (Polynomial.legendre n) = 0 := by
  rcases k with _ | k
  · simpa using Polynomial.legendre_three_term_recurrence n
  · have hbonnet := congr_arg (Polynomial.derivative^[k + 1])
      (Polynomial.legendre_three_term_recurrence n)
    rw [iterate_derivative_add, Polynomial.iterate_derivative_sub,
      Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_C_mul,
      mul_assoc (Polynomial.C (2 * (n : ℝ) + 3)), Polynomial.iterate_derivative_C_mul,
      iterate_derivative_X_mul_poly (k + 1), Nat.add_sub_cancel,
      Polynomial.iterate_derivative_zero] at hbonnet
    have hdiff := congr_arg (Polynomial.derivative^[k])
      (derivative_legendre_succ_two_sub n)
    rw [Polynomial.iterate_derivative_sub,
      ← Function.iterate_succ_apply Polynomial.derivative k,
      ← Function.iterate_succ_apply Polynomial.derivative k,
      Nat.succ_eq_add_one, Polynomial.iterate_derivative_C_mul] at hdiff
    apply Polynomial.funext; intro t
    have hb := congr_arg (Polynomial.eval t) hbonnet
    have hd := congr_arg (Polynomial.eval t) hdiff
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_zero, Nat.cast_add, Nat.cast_one] at hb hd ⊢
    linear_combination hb - ((k : ℝ) + 1) * hd

private lemma iterate_derivative_legendre_three_term_sub_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Polynomial.C ((n : ℝ) - k + 1) *
        Polynomial.derivative^[k] (Polynomial.legendre (n + 1)) -
      Polynomial.C (2 * (n : ℝ) + 1) * Polynomial.X *
        Polynomial.derivative^[k] (Polynomial.legendre n) +
      Polynomial.C ((n : ℝ) + k) *
        Polynomial.derivative^[k] (Polynomial.legendre (n - 1)) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := iterate_derivative_legendre_three_term_step r k
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, show r + 1 + 1 = r + 2 by omega]
  rw [show Polynomial.C (((r + 1 : ℕ) : ℝ) - (k : ℝ) + 1) =
        Polynomial.C ((r : ℝ) + 2 - k) by congr 1; push_cast; ring,
    show Polynomial.C (2 * ((r + 1 : ℕ) : ℝ) + 1) =
        Polynomial.C (2 * (r : ℝ) + 3) by congr 1; push_cast; ring,
    show Polynomial.C (((r + 1 : ℕ) : ℝ) + (k : ℝ)) =
        Polynomial.C ((r : ℝ) + 1 + k) by congr 1; push_cast; ring]
  exact h

private lemma continuous_poly_eval_real (p : Polynomial ℝ) : Continuous fun t : ℝ ↦ p.eval t :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma continuous_legendre_ofReal (n : ℕ) :
    Continuous fun t : ℝ ↦ (((Polynomial.legendre n).eval t : ℝ) : ℂ) :=
  continuous_ofReal.comp (continuous_poly_eval_real (Polynomial.legendre n))

private lemma legendreQ_deriv_sub_step (n : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    iteratedDeriv 1 (legendreQ (n + 2)) z - iteratedDeriv 1 (legendreQ n) z =
      (2 * (n : ℂ) + 3) * legendreQ (n + 1) z := by
  rw [iteratedDeriv_legendreQ_eq_integral (n + 2) 1 hz,
    iteratedDeriv_legendreQ_eq_integral n 1 hz, legendreQ_def]
  set P2 := Polynomial.legendre (n + 2)
  set P0 := Polynomial.legendre n
  set P1 := Polynomial.legendre (n + 1)
  let u : ℝ → ℂ := fun t ↦ (((P2.eval t - P0.eval t : ℝ)) : ℂ) / (z - (t : ℂ))
  let du : ℝ → ℂ := fun t ↦
    (2 * (n : ℂ) + 3) * ((P1.eval t : ℝ) : ℂ) / (z - (t : ℂ)) +
      (((P2.eval t - P0.eval t : ℝ)) : ℂ) / (z - (t : ℂ)) ^ 2
  have hu_deriv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt u (du t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hne := sub_ne_zero_of_not_inUnitCut hz ht
    have hd_num : HasDerivAt (fun s : ℝ ↦ (((P2.eval s - P0.eval s : ℝ)) : ℂ))
        ((2 * (n : ℂ) + 3) * ((P1.eval t : ℝ) : ℂ)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ P2.eval s - P0.eval s)
          ((2 * (n : ℝ) + 3) * P1.eval t) t := by
        refine ((P2.hasDerivAt t).sub (P0.hasDerivAt t)).congr_deriv ?_
        have hdiff := congr_arg (Polynomial.eval t) (derivative_legendre_succ_two_sub n)
        simpa [P2, P0, P1] using hdiff
      refine hp.ofReal_comp.congr_deriv ?_
      push_cast; rfl
    have hd_sub : HasDerivAt (fun s : ℝ ↦ z - (s : ℂ)) (-1 : ℂ) t :=
      ((hasDerivAt_id t).ofReal_comp.const_sub z).congr_deriv (by simp)
    refine (hd_num.div hd_sub hne).congr_deriv ?_
    dsimp only [du]
    field_simp [hne]; ring
  have hc1 : ContinuousOn
      (fun t : ℝ ↦ (2 * (n : ℂ) + 3) * (((P1.eval t : ℝ) : ℂ) / (z - (t : ℂ))))
      (Set.Icc (-1) 1) :=
    continuousOn_const.mul <| (continuous_legendre_ofReal (n + 1)).continuousOn.div
      (continuousOn_const.sub continuous_ofReal.continuousOn)
      fun t ht ↦ sub_ne_zero_of_not_inUnitCut hz ht
  have hc2a : ContinuousOn (fun t : ℝ ↦ ((P2.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 2)
      (Set.Icc (-1) 1) :=
    (continuous_legendre_ofReal (n + 2)).continuousOn.div
      ((continuousOn_const.sub continuous_ofReal.continuousOn).pow 2)
      fun t ht ↦ pow_ne_zero 2 (sub_ne_zero_of_not_inUnitCut hz ht)
  have hc2b : ContinuousOn (fun t : ℝ ↦ ((P0.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 2)
      (Set.Icc (-1) 1) :=
    (continuous_legendre_ofReal n).continuousOn.div
      ((continuousOn_const.sub continuous_ofReal.continuousOn).pow 2)
      fun t ht ↦ pow_ne_zero 2 (sub_ne_zero_of_not_inUnitCut hz ht)
  have hdu_eq : du = fun t ↦
      (2 * (n : ℂ) + 3) * (((P1.eval t : ℝ) : ℂ) / (z - (t : ℂ))) +
        (((P2.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 2 -
          ((P0.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 2) := by
    ext t; dsimp only [du]; push_cast; ring
  have hint_du : IntervalIntegrable du volume (-1) 1 := by
    rw [hdu_eq]
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hc1.add (hc2a.sub hc2b)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hu_deriv hint_du
  have hu1 : u 1 = 0 := by
    have h1 : P2.eval 1 = 1 := Polynomial.legendre_eval_one (n + 2)
    have h0 : P0.eval 1 = 1 := Polynomial.legendre_eval_one n
    simp [u, h1, h0]
  have hun1 : u (-1) = 0 := by
    have h1 : P2.eval (-1) = (-1 : ℝ) ^ (n + 2) := Polynomial.legendre_eval_neg_one (n + 2)
    have h0 : P0.eval (-1) = (-1 : ℝ) ^ n := Polynomial.legendre_eval_neg_one n
    have hpow : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by rw [pow_add]; norm_num
    simp [u, h1, h0, hpow]
  rw [hu1, hun1, sub_self, hdu_eq] at hftc
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ (2 * (n : ℂ) + 3) * (((P1.eval t : ℝ) : ℂ) / (z - (t : ℂ))))
      volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)])
  have hi2a : IntervalIntegrable (fun t : ℝ ↦ ((P2.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 2)
      volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)])
  have hi2b : IntervalIntegrable (fun t : ℝ ↦ ((P0.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 2)
      volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)])
  rw [intervalIntegral.integral_add hi1 (hi2a.sub hi2b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi2a hi2b] at hftc
  dsimp only [P2, P0, P1] at hftc
  have hfac1 : ((1 : ℕ).factorial : ℂ) = 1 := by norm_num [Nat.factorial]
  rw [hfac1, pow_one, show (1 + 1 : ℕ) = 2 by rfl]
  linear_combination -(1 / 2 : ℂ) * hftc

private lemma iteratedDeriv_legendreQ_deriv_sub_step (n k : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    iteratedDeriv (k + 1) (legendreQ (n + 2)) z - iteratedDeriv (k + 1) (legendreQ n) z =
      (2 * (n : ℂ) + 3) * iteratedDeriv k (legendreQ (n + 1)) z := by
  induction k generalizing z with
  | zero => simpa using legendreQ_deriv_sub_step n hz
  | succ k ih =>
    have heq : (fun w ↦ iteratedDeriv (k + 1) (legendreQ (n + 2)) w -
          iteratedDeriv (k + 1) (legendreQ n) w) =ᶠ[𝓝 z]
        fun w ↦ (2 * (n : ℂ) + 3) * iteratedDeriv k (legendreQ (n + 1)) w :=
      Filter.eventually_of_mem (isOpen_compl_inUnitCut.mem_nhds hz) fun w hw ↦ ih hw
    have hd1 := (hasDerivAt_iteratedDeriv_legendreQ (n + 2) (k + 1) hz).sub
      (hasDerivAt_iteratedDeriv_legendreQ n (k + 1) hz)
    have hd2 := (hasDerivAt_iteratedDeriv_legendreQ (n + 1) k hz).const_mul (2 * (n : ℂ) + 3)
    exact (hd1.congr_of_eventuallyEq heq.symm).unique hd2

private lemma iteratedDeriv_legendreQ_three_term_step (n k : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    ((n : ℂ) + 2 - k) * iteratedDeriv k (legendreQ (n + 2)) z -
      (2 * (n : ℂ) + 3) * z * iteratedDeriv k (legendreQ (n + 1)) z +
      ((n : ℂ) + 1 + k) * iteratedDeriv k (legendreQ n) z = 0 := by
  induction k generalizing z with
  | zero =>
    simpa using legendreQ_three_term_recurrence n hz
  | succ k ih =>
    let F : ℂ → ℂ := fun w ↦
      ((n : ℂ) + 2 - k) * iteratedDeriv k (legendreQ (n + 2)) w -
        (2 * (n : ℂ) + 3) * (w * iteratedDeriv k (legendreQ (n + 1)) w) +
        ((n : ℂ) + 1 + k) * iteratedDeriv k (legendreQ n) w
    have hF0 : (fun _ : ℂ ↦ (0 : ℂ)) =ᶠ[𝓝 z] F :=
      Filter.eventually_of_mem (isOpen_compl_inUnitCut.mem_nhds hz) fun w hw ↦ by
        dsimp only [F]; linear_combination -(ih hw)
    have hdF : HasDerivAt F
        (((n : ℂ) + 2 - k) * iteratedDeriv (k + 1) (legendreQ (n + 2)) z -
          (2 * (n : ℂ) + 3) * (1 * iteratedDeriv k (legendreQ (n + 1)) z +
            z * iteratedDeriv (k + 1) (legendreQ (n + 1)) z) +
          ((n : ℂ) + 1 + k) * iteratedDeriv (k + 1) (legendreQ n) z) z :=
      (((hasDerivAt_iteratedDeriv_legendreQ (n + 2) k hz).const_mul _).sub
        (((hasDerivAt_id z).mul (hasDerivAt_iteratedDeriv_legendreQ (n + 1) k hz)).const_mul
          _)).add ((hasDerivAt_iteratedDeriv_legendreQ n k hz).const_mul _)
    have h0 := (hdF.congr_of_eventuallyEq hF0).unique (hasDerivAt_const z 0)
    have hdiff := iteratedDeriv_legendreQ_deriv_sub_step n k hz
    push_cast
    linear_combination h0 - hdiff

private lemma iteratedDeriv_legendreQ_three_term_sub_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {z : ℂ} (hz : ¬ InUnitCut z) :
    ((n : ℂ) - k + 1) * iteratedDeriv k (legendreQ (n + 1)) z -
      (2 * (n : ℂ) + 1) * z * iteratedDeriv k (legendreQ n) z +
      ((n : ℂ) + k) * iteratedDeriv k (legendreQ (n - 1)) z = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := iteratedDeriv_legendreQ_three_term_step r k hz
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, show r + 1 + 1 = r + 2 by omega]
  push_cast
  linear_combination h

/-- Three-term degree recurrence for `Complex.assocLegendreP` ($n \ge 1$, $|m| \le n$):
$(n - m + 1) P_{n+1}^m(z) - (2n + 1) z P_n^m(z) + (n + m) P_{n-1}^m(z) = 0$. -/
theorem assocLegendreP_three_term_recurrence {n : ℕ} {m : ℤ} (hn : 1 ≤ n) (hm : |m| ≤ (n : ℤ))
    (z : ℂ) :
    ((n : ℂ) - m + 1) * assocLegendreP (n + 1) m z -
      (2 * (n : ℂ) + 1) * z * assocLegendreP n m z +
      ((n : ℂ) + m) * assocLegendreP (n - 1) m z = 0 := by
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    simp only [assocLegendreP_natCast, Int.cast_natCast]
    have h := congr_arg (Polynomial.aeval z) (iterate_derivative_legendre_three_term_sub_one hn k)
    simp only [map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap, map_zero] at h
    push_cast at h
    linear_combination cquadSqrt z ^ k * h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have hkn : k ≤ n := by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)] at hm; exact_mod_cast hm
    have h := congr_arg (Polynomial.aeval z) (iterate_derivative_legendre_three_term_sub_one hn k)
    simp only [map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap, map_zero] at h
    push_cast at h
    rw [assocLegendreP_neg_natCast (by omega : k ≤ n + 1), assocLegendreP_neg_natCast hkn]
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp only [Int.cast_neg, Int.cast_natCast, add_neg_cancel, zero_mul, add_zero]
      have hf1 : ((k + 1 - k).factorial : ℂ) = 1 := by simp
      have hf2 : ((k - k).factorial : ℂ) = 1 := by simp
      have hf3 : ((k + 1 + k).factorial : ℂ) = (2 * (k : ℂ) + 1) * ((k + k).factorial : ℂ) := by
        rw [show k + 1 + k = (k + k) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      have hden0 : ((k + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2k1 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
      have hc1 : ((k : ℂ) - -(k : ℂ) + 1) *
          (((k + 1 - k).factorial : ℂ) / ((k + 1 + k).factorial : ℂ)) =
          (1 / ((k + k).factorial : ℂ)) := by
        rw [hf1, hf3, show (k : ℂ) - -(k : ℂ) + 1 = 2 * (k : ℂ) + 1 by ring]
        field_simp [hden0, h2k1]
      simp only [← mul_assoc]
      rw [hc1, hf2]
      have hdeg0 : Polynomial.derivative^[k] (Polynomial.legendre (k - 1)) = 0 :=
        Polynomial.iterate_derivative_eq_zero (by rw [Polynomial.natDegree_legendre]; omega)
      rw [hdeg0, map_zero, mul_zero, add_zero] at h
      simp only [sub_self, zero_add, one_mul] at h
      linear_combination (1 / ((k + k).factorial : ℂ)) * cquadSqrt z ^ k * h
    · rw [assocLegendreP_neg_natCast (by omega : k ≤ n - 1)]
      simp only [Int.cast_neg, Int.cast_natCast]
      set c : ℂ := ((n - k).factorial : ℂ) / ((n + k).factorial : ℂ)
      have hf_sub1 : ((n + 1 - k).factorial : ℂ) =
          ((n : ℂ) - k + 1) * ((n - k).factorial : ℂ) := by
        rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
        push_cast [hkn]; ring
      have hf_sub2 : ((n - k).factorial : ℂ) =
          ((n : ℂ) - k) * ((n - 1 - k).factorial : ℂ) := by
        rw [show n - k = (n - 1 - k) + 1 by omega, Nat.factorial_succ]
        push_cast [show k ≤ n - 1 by omega, hn]; ring
      have hf_add1 : ((n + 1 + k).factorial : ℂ) =
          ((n : ℂ) + k + 1) * ((n + k).factorial : ℂ) := by
        rw [show n + 1 + k = (n + k) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      have hf_add2 : ((n + k).factorial : ℂ) =
          ((n : ℂ) + k) * ((n - 1 + k).factorial : ℂ) := by
        rw [show n + k = (n - 1 + k) + 1 by omega, Nat.factorial_succ]
        push_cast [hn]; ring
      have hd2 : ((n + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd3 : ((n - 1 + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnkp1 : (n : ℂ) + k + 1 ≠ 0 := by exact_mod_cast (by omega : n + k + 1 ≠ 0)
      have hnk : (n : ℂ) + k ≠ 0 := by exact_mod_cast (by omega : n + k ≠ 0)
      have hc1 : ((n : ℂ) - -(k : ℂ) + 1) *
          (((n + 1 - k).factorial : ℂ) / ((n + 1 + k).factorial : ℂ)) =
          ((n : ℂ) - k + 1) * c := by
        dsimp only [c]; rw [hf_sub1, hf_add1]; field_simp [hd2, hnkp1]; ring
      have hc3 : ((n : ℂ) + -(k : ℂ)) *
          (((n - 1 - k).factorial : ℂ) / ((n - 1 + k).factorial : ℂ)) =
          ((n : ℂ) + k) * c := by
        dsimp only [c]; rw [hf_sub2, hf_add2]; field_simp [hd3, hnk]; ring
      simp only [← mul_assoc]
      rw [hc1, hc3]
      linear_combination c * cquadSqrt z ^ k * h

/-- Three-term degree recurrence for `Complex.assocLegendreQ` ($n \ge 1$, $1 - n \le m \le n$,
$z \notin [-1, 1]$):
$(n - m + 1) Q_{n+1}^m(z) - (2n + 1) z Q_n^m(z) + (n + m) Q_{n-1}^m(z) = 0$. -/
theorem assocLegendreQ_three_term_recurrence {n : ℕ} {m : ℤ} (hn : 1 ≤ n)
    (hm1 : 1 - (n : ℤ) ≤ m) (hm2 : m ≤ (n : ℤ)) {z : ℂ} (hz : ¬ InUnitCut z) :
    ((n : ℂ) - m + 1) * assocLegendreQ (n + 1) m z -
      (2 * (n : ℂ) + 1) * z * assocLegendreQ n m z +
      ((n : ℂ) + m) * assocLegendreQ (n - 1) m z = 0 := by
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    simp only [assocLegendreQ_natCast, Int.cast_natCast]
    have h := iteratedDeriv_legendreQ_three_term_sub_one hn k hz
    linear_combination cquadSqrt z ^ k * h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have hkn_sub : k ≤ n - 1 := by omega
    have hkn : k ≤ n := by omega
    have h := iteratedDeriv_legendreQ_three_term_sub_one hn k hz
    rw [assocLegendreQ_neg_natCast (by omega : k ≤ n + 1), assocLegendreQ_neg_natCast hkn,
      assocLegendreQ_neg_natCast hkn_sub]
    simp only [Int.cast_neg, Int.cast_natCast]
    set c : ℂ := ((n - k).factorial : ℂ) / ((n + k).factorial : ℂ)
    have hf_sub1 : ((n + 1 - k).factorial : ℂ) =
        ((n : ℂ) - k + 1) * ((n - k).factorial : ℂ) := by
      rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
      push_cast [hkn]; ring
    have hf_sub2 : ((n - k).factorial : ℂ) =
        ((n : ℂ) - k) * ((n - 1 - k).factorial : ℂ) := by
      rw [show n - k = (n - 1 - k) + 1 by omega, Nat.factorial_succ]
      push_cast [hkn_sub, hn]; ring
    have hf_add1 : ((n + 1 + k).factorial : ℂ) =
        ((n : ℂ) + k + 1) * ((n + k).factorial : ℂ) := by
      rw [show n + 1 + k = (n + k) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hf_add2 : ((n + k).factorial : ℂ) =
        ((n : ℂ) + k) * ((n - 1 + k).factorial : ℂ) := by
      rw [show n + k = (n - 1 + k) + 1 by omega, Nat.factorial_succ]
      push_cast [hn]; ring
    have hd2 : ((n + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd3 : ((n - 1 + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnkp1 : (n : ℂ) + k + 1 ≠ 0 := by exact_mod_cast (by omega : n + k + 1 ≠ 0)
    have hnk : (n : ℂ) + k ≠ 0 := by exact_mod_cast (by omega : n + k ≠ 0)
    have hc1 : ((n : ℂ) - -(k : ℂ) + 1) *
        (((n + 1 - k).factorial : ℂ) / ((n + 1 + k).factorial : ℂ)) =
        ((n : ℂ) - k + 1) * c := by
      dsimp only [c]; rw [hf_sub1, hf_add1]; field_simp [hd2, hnkp1]; ring
    have hc3 : ((n : ℂ) + -(k : ℂ)) *
        (((n - 1 - k).factorial : ℂ) / ((n - 1 + k).factorial : ℂ)) =
        ((n : ℂ) + k) * c := by
      dsimp only [c]; rw [hf_sub2, hf_add2]; field_simp [hd3, hnk]; ring
    simp only [← mul_assoc]
    rw [hc1, hc3]
    linear_combination c * cquadSqrt z ^ k * h

private lemma one_sub_X_sq_mul_derivative_legendre (n : ℕ) :
    (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.legendre n) =
      Polynomial.C ((n : ℝ) + 1) *
        (Polynomial.X * Polynomial.legendre n - Polynomial.legendre (n + 1)) := by
  apply Polynomial.funext; intro t
  have h1 := congr_arg (Polynomial.eval t) (Polynomial.one_sub_X_mul_derivative_legendre_add n)
  have h2 := congr_arg (Polynomial.eval (-t)) (Polynomial.one_sub_X_mul_derivative_legendre_add n)
  have hd_neg (m : ℕ) : (Polynomial.derivative (Polynomial.legendre m)).eval (-t) =
      (-1 : ℝ) ^ (m + 1) * (Polynomial.derivative (Polynomial.legendre m)).eval t := by
    simpa [Function.iterate_one, Polynomial.eval_comp] using
      congr_arg (Polynomial.eval t) (Polynomial.iterate_derivative_legendre_comp_neg m 1)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.legendre_eval_neg, hd_neg, pow_succ] at h1 h2 ⊢
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h2' : (1 + t) * ((Polynomial.derivative (Polynomial.legendre (n + 1))).eval t -
        (Polynomial.derivative (Polynomial.legendre n)).eval t) =
      ((n : ℝ) + 1) * ((Polynomial.legendre n).eval t + (Polynomial.legendre (n + 1)).eval t) := by
    have hm : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n *
        ((1 + t) * ((Polynomial.derivative (Polynomial.legendre (n + 1))).eval t -
          (Polynomial.derivative (Polynomial.legendre n)).eval t)) =
        (-1 : ℝ) ^ n * (-1 : ℝ) ^ n *
          (((n : ℝ) + 1) * ((Polynomial.legendre n).eval t +
            (Polynomial.legendre (n + 1)).eval t)) := by
      linear_combination (-1 : ℝ) ^ n * h2
    rwa [hsign, one_mul, one_mul] at hm
  linear_combination ((1 + t) * h1 - (1 - t) * h2') / 2

private lemma iterate_derivative_one_sub_X_sq_mul_legendre (n k : ℕ) :
    (1 - Polynomial.X ^ 2) * Polynomial.derivative^[k + 1] (Polynomial.legendre n) =
      Polynomial.C ((n : ℝ) + 1 + k) * Polynomial.X *
          Polynomial.derivative^[k] (Polynomial.legendre n) -
        Polynomial.C ((n : ℝ) + 1 - k) *
          Polynomial.derivative^[k] (Polynomial.legendre (n + 1)) := by
  induction k generalizing n with
  | zero =>
    simpa [mul_sub, mul_assoc] using one_sub_X_sq_mul_derivative_legendre n
  | succ k ih =>
    have h1X2 : (1 - Polynomial.X ^ 2 : Polynomial ℝ) ≠ 0 := by
      intro h0
      have hev := congr_arg (Polynomial.eval 0) h0
      simp at hev
    apply mul_left_cancel₀ h1X2
    apply Polynomial.funext; intro t
    have h_ih := congr_arg (Polynomial.eval t) (ih n)
    have hd_ih := congr_arg (Polynomial.eval t) (congr_arg Polynomial.derivative (ih n))
    have h_ih1 := congr_arg (Polynomial.eval t) (ih (n + 1))
    have h_3 := congr_arg (Polynomial.eval t) (iterate_derivative_legendre_three_term_step n k)
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_one,
      Polynomial.derivative_X_sq, zero_sub, Polynomial.derivative_C, Polynomial.derivative_X,
      mul_one, ← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero, Nat.cast_add, Nat.cast_one] at h_ih hd_ih h_ih1 h_3 ⊢
    rw [show n + 1 + 1 = n + 2 by rfl] at h_ih1
    rw [show k + 1 + 1 = k + 2 by rfl] at hd_ih ⊢
    linear_combination (1 - t ^ 2) * hd_ih - h_ih1 + h_3 + t * h_ih

private lemma one_sub_sq_mul_deriv_legendreQ (n : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    (1 - z ^ 2) * iteratedDeriv 1 (legendreQ n) z =
      ((n : ℂ) + 1) * (z * legendreQ n z - legendreQ (n + 1) z) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_one, (hasDerivAt_legendreQ_zero hz).deriv, legendreQ_one hz]
    have hsq : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_not_inUnitCut hz
    field_simp [hsq]; ring
  | succ m ih =>
    have hrec_w : ∀ w : ℂ, ¬ InUnitCut w →
        ((m : ℂ) + 2) * legendreQ (m + 2) w =
          (2 * (m : ℂ) + 3) * w * legendreQ (m + 1) w - ((m : ℂ) + 1) * legendreQ m w :=
      fun w hw ↦ by linear_combination legendreQ_three_term_recurrence m hw
    have hd_rec : ((m : ℂ) + 2) * iteratedDeriv 1 (legendreQ (m + 2)) z =
        (2 * (m : ℂ) + 3) * (legendreQ (m + 1) z + z * iteratedDeriv 1 (legendreQ (m + 1)) z) -
          ((m : ℂ) + 1) * iteratedDeriv 1 (legendreQ m) z := by
      have hdm1 : HasDerivAt (legendreQ (m + 1)) (iteratedDeriv 1 (legendreQ (m + 1)) z) z := by
        simpa [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv_legendreQ (m + 1) 0 hz
      have hdm0 : HasDerivAt (legendreQ m) (iteratedDeriv 1 (legendreQ m) z) z := by
        simpa [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv_legendreQ m 0 hz
      have hdm2 : HasDerivAt (legendreQ (m + 2)) (iteratedDeriv 1 (legendreQ (m + 2)) z) z := by
        simpa [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv_legendreQ (m + 2) 0 hz
      have heq : (fun w : ℂ ↦ (2 * (m : ℂ) + 3) * (w * legendreQ (m + 1) w) -
            ((m : ℂ) + 1) * legendreQ m w) =ᶠ[𝓝 z]
          fun w ↦ ((m : ℂ) + 2) * legendreQ (m + 2) w :=
        Filter.eventually_of_mem (isOpen_compl_inUnitCut.mem_nhds hz) fun w hw ↦ by
          dsimp only; rw [hrec_w w hw]; ring
      have hd1 := hdm2.const_mul ((m : ℂ) + 2)
      have hd2 := (((hasDerivAt_id z).mul hdm1).const_mul (2 * (m : ℂ) + 3)).sub
        (hdm0.const_mul ((m : ℂ) + 1))
      have hu := hd2.unique (hd1.congr_of_eventuallyEq heq)
      simpa using hu.symm
    have hdiff := legendreQ_deriv_sub_step m hz
    have hrec_z := legendreQ_three_term_recurrence m hz
    have hmul : (2 * (m : ℂ) + 3) * z *
        ((1 - z ^ 2) * iteratedDeriv 1 (legendreQ (m + 1)) z -
          (((m + 1 : ℕ) : ℂ) + 1) * (z * legendreQ (m + 1) z - legendreQ (m + 2) z)) = 0 := by
      push_cast
      linear_combination (1 - z ^ 2) * (((m : ℂ) + 2) * hdiff - hd_rec) +
        (2 * (m : ℂ) + 3) * ih + (2 * (m : ℂ) + 3) * z * hrec_z
    have hz0 : z ≠ 0 := by
      intro h0; apply hz; subst h0
      rw [inUnitCut_iff]; simp
    have h2m3 : (2 * (m : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2m3 hz0))

private lemma iteratedDeriv_one_sub_sq_mul_legendreQ (n k : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    (1 - z ^ 2) * iteratedDeriv (k + 1) (legendreQ n) z =
      ((n : ℂ) + 1 + k) * z * iteratedDeriv k (legendreQ n) z -
        ((n : ℂ) + 1 - k) * iteratedDeriv k (legendreQ (n + 1)) z := by
  induction k generalizing n z with
  | zero =>
    simpa [iteratedDeriv_zero, mul_sub, mul_assoc] using one_sub_sq_mul_deriv_legendreQ n hz
  | succ k ih =>
    have hsq : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_not_inUnitCut hz
    have h_ih := ih n hz
    have h_ih1 := ih (n + 1) hz
    have h_3 := iteratedDeriv_legendreQ_three_term_step n k hz
    have hd_ih : -2 * z * iteratedDeriv (k + 1) (legendreQ n) z +
        (1 - z ^ 2) * iteratedDeriv (k + 2) (legendreQ n) z =
        ((n : ℂ) + 1 + k) * (iteratedDeriv k (legendreQ n) z +
          z * iteratedDeriv (k + 1) (legendreQ n) z) -
        ((n : ℂ) + 1 - k) * iteratedDeriv (k + 1) (legendreQ (n + 1)) z := by
      have heq : (fun w ↦ (1 - w ^ 2) * iteratedDeriv (k + 1) (legendreQ n) w) =ᶠ[𝓝 z]
          fun w ↦ ((n : ℂ) + 1 + k) * (w * iteratedDeriv k (legendreQ n) w) -
            ((n : ℂ) + 1 - k) * iteratedDeriv k (legendreQ (n + 1)) w :=
        Filter.eventually_of_mem (isOpen_compl_inUnitCut.mem_nhds hz) fun w hw ↦ by
          dsimp only; rw [ih n hw]; ring
      have hd1_sub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z :=
        ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_pow 2 z)).congr_deriv (by norm_num)
      have hd1 := hd1_sub.mul (hasDerivAt_iteratedDeriv_legendreQ n (k + 1) hz)
      have hd2 := (((hasDerivAt_id z).mul
        (hasDerivAt_iteratedDeriv_legendreQ n k hz)).const_mul ((n : ℂ) + 1 + k)).sub
        ((hasDerivAt_iteratedDeriv_legendreQ (n + 1) k hz).const_mul ((n : ℂ) + 1 - k))
      simpa using (hd1.congr_of_eventuallyEq heq.symm).unique hd2
    rw [show k + 1 + 1 = k + 2 by rfl] at ⊢
    rw [show n + 1 + 1 = n + 2 by rfl] at h_ih1
    apply mul_left_cancel₀ hsq
    push_cast at h_ih1 ⊢
    linear_combination (1 - z ^ 2) * hd_ih - h_ih1 + h_3 + z * h_ih

/-- First-derivative recurrence for `Complex.assocLegendreP` ($|m| \le n$, $z \notin [-1, 1]$):
$(1 - z^2) \frac{d}{dz} P_n^m(z) = (m - n - 1) P_{n+1}^m(z) + (n + 1) z P_n^m(z)$. -/
theorem assocLegendreP_deriv_recurrence {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) {z : ℂ}
    (hz : ¬ InUnitCut z) :
    (1 - z ^ 2) * deriv (assocLegendreP n m) z =
      ((m : ℂ) - n - 1) * assocLegendreP (n + 1) m z +
        ((n : ℂ) + 1) * z * assocLegendreP n m z := by
  have hsq : z ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero_of_not_inUnitCut hz
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    rw [(hasDerivAt_assocLegendreP_natCast n k hz).deriv, assocLegendreP_natCast,
      assocLegendreP_natCast]
    have hrel := congr_arg (Polynomial.aeval z) (iterate_derivative_one_sub_X_sq_mul_legendre n k)
    simp only [map_sub, map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap, Int.cast_natCast] at hrel ⊢
    push_cast at hrel
    field_simp [hsq]
    linear_combination cquadSqrt z ^ k * (z ^ 2 - 1) * hrel
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have hkn : k ≤ n := by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)] at hm; exact_mod_cast hm
    set c : ℂ := ((n - k).factorial : ℂ) / ((n + k).factorial : ℂ)
    have hfun : assocLegendreP n (-(k : ℤ)) = fun w ↦ c * assocLegendreP n (k : ℤ) w := by
      ext w; rw [assocLegendreP_neg_natCast hkn, assocLegendreP_natCast, mul_assoc]
    conv_lhs =>
      rw [hfun, deriv_const_mul_field, (hasDerivAt_assocLegendreP_natCast n k hz).deriv]
    conv_rhs =>
      rw [assocLegendreP_neg_natCast (by omega : k ≤ n + 1), assocLegendreP_neg_natCast hkn]
    have hrel := congr_arg (Polynomial.aeval z) (iterate_derivative_one_sub_X_sq_mul_legendre n k)
    simp only [map_sub, map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap, Int.cast_neg, Int.cast_natCast] at hrel ⊢
    push_cast at hrel
    have hf1 : ((n + 1 - k).factorial : ℂ) = ((n : ℂ) + 1 - k) * ((n - k).factorial : ℂ) := by
      rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
      push_cast [hkn]; ring
    have hf2 : ((n + 1 + k).factorial : ℂ) = ((n : ℂ) + 1 + k) * ((n + k).factorial : ℂ) := by
      rw [show n + 1 + k = (n + k) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hd1 : ((n + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnkp1 : (n : ℂ) + 1 + k ≠ 0 := by exact_mod_cast (by omega : n + 1 + k ≠ 0)
    have hc1 : (-(k : ℂ) - n - 1) *
        (((n + 1 - k).factorial : ℂ) / ((n + 1 + k).factorial : ℂ)) =
        ((k : ℂ) - n - 1) * c := by
      dsimp only [c]; rw [hf1, hf2]; field_simp [hd1, hnkp1]; ring
    simp only [← mul_assoc]
    rw [hc1]
    dsimp only [c]
    field_simp [hsq, hd1]
    linear_combination ((n - k).factorial : ℂ) * cquadSqrt z ^ k * (z ^ 2 - 1) * hrel

/-- First-derivative recurrence for `Complex.assocLegendreQ` ($|m| \le n$, $z \notin [-1, 1]$):
$(1 - z^2) \frac{d}{dz} Q_n^m(z) = (m - n - 1) Q_{n+1}^m(z) + (n + 1) z Q_n^m(z)$. -/
theorem assocLegendreQ_deriv_recurrence {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) {z : ℂ}
    (hz : ¬ InUnitCut z) :
    (1 - z ^ 2) * deriv (assocLegendreQ n m) z =
      ((m : ℂ) - n - 1) * assocLegendreQ (n + 1) m z +
        ((n : ℂ) + 1) * z * assocLegendreQ n m z := by
  have hsq : z ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero_of_not_inUnitCut hz
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    rw [(hasDerivAt_assocLegendreQ_natCast n k hz).deriv, assocLegendreQ_natCast,
      assocLegendreQ_natCast]
    have hrel := iteratedDeriv_one_sub_sq_mul_legendreQ n k hz
    simp only [Int.cast_natCast]
    field_simp [hsq]
    linear_combination cquadSqrt z ^ k * (z ^ 2 - 1) * hrel
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have hkn : k ≤ n := by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)] at hm; exact_mod_cast hm
    set c : ℂ := ((n - k).factorial : ℂ) / ((n + k).factorial : ℂ)
    have hfun : assocLegendreQ n (-(k : ℤ)) = fun w ↦ c * assocLegendreQ n (k : ℤ) w := by
      ext w; rw [assocLegendreQ_neg_natCast hkn, assocLegendreQ_natCast, mul_assoc]
    conv_lhs =>
      rw [hfun, deriv_const_mul_field, (hasDerivAt_assocLegendreQ_natCast n k hz).deriv]
    conv_rhs =>
      rw [assocLegendreQ_neg_natCast (by omega : k ≤ n + 1), assocLegendreQ_neg_natCast hkn]
    have hrel := iteratedDeriv_one_sub_sq_mul_legendreQ n k hz
    simp only [Int.cast_neg, Int.cast_natCast]
    have hf1 : ((n + 1 - k).factorial : ℂ) = ((n : ℂ) + 1 - k) * ((n - k).factorial : ℂ) := by
      rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
      push_cast [hkn]; ring
    have hf2 : ((n + 1 + k).factorial : ℂ) = ((n : ℂ) + 1 + k) * ((n + k).factorial : ℂ) := by
      rw [show n + 1 + k = (n + k) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hd1 : ((n + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnkp1 : (n : ℂ) + 1 + k ≠ 0 := by exact_mod_cast (by omega : n + 1 + k ≠ 0)
    have hc1 : (-(k : ℂ) - n - 1) *
        (((n + 1 - k).factorial : ℂ) / ((n + 1 + k).factorial : ℂ)) =
        ((k : ℂ) - n - 1) * c := by
      dsimp only [c]; rw [hf1, hf2]; field_simp [hd1, hnkp1]; ring
    simp only [← mul_assoc]
    rw [hc1]
    dsimp only [c]
    field_simp [hsq, hd1]
    linear_combination ((n - k).factorial : ℂ) * cquadSqrt z ^ k * (z ^ 2 - 1) * hrel

end Complex

end
