module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import PaperLib.Analysis.Approximation.LegendreProjection
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Classical Legendre Polynomials: Explicit Sum, Recurrence, Ladder, and $L^2([-1,1])$ Basis

Develops the classical real Legendre polynomials `Polynomial.legendre : ℕ → ℝ[X]` (reusing
`PaperLib.Analysis.Approximation.LegendreProjection` and
`PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre`): Rodrigues' formula, the
explicit binomial expansion, the leading coefficient formula, Bonnet's three-term recurrence and
uniqueness, the linear basis `PaperLib.Polynomial.legendreBasis r` of `Polynomial.degreeLT ℝ r`,
the derivative ladder and indefinite integral identities on `[-1, u]`, and the $L^2([-1, 1])$
orthonormal system `PaperLib.Polynomial.legendreOrthonormal` and complete Hilbert basis
`PaperLib.Polynomial.legendreHilbertBasis` with Parseval's identity.

## Main definitions

* `PaperLib.Polynomial.legendreBasis`: explicit linear basis of `Polynomial.degreeLT ℝ r` formed
  by `{P_0, ..., P_{r-1}}`.
* `PaperLib.Polynomial.legendreOrthonormal`: the $L^2([-1, 1])$-orthonormal Legendre polynomial
  $\hat{p}_m(t) = \sqrt{(2m + 1) / 2}\, P_m(t)$.
* `PaperLib.Polynomial.legendreHilbertBasis`: complete orthonormal Hilbert basis of
  $L^2([-1, 1])$ formed by `PaperLib.Polynomial.legendreOrthonormal`.

## Main results

* **Rodrigues formula & explicit expansion**: `PaperLib.Polynomial.rodrigues_realLegendre`,
  `PaperLib.Polynomial.mul_rodrigues_legendre`, `PaperLib.Polynomial.legendre_eq_sum`,
  `PaperLib.Polynomial.legendre_eval_eq_sum`, `PaperLib.Polynomial.leadingCoeff_realLegendre`,
  `PaperLib.Polynomial.leadingCoeff_realLegendre_pos`.
* **Three-term recurrence & uniqueness**: `PaperLib.Polynomial.realLegendre_mul_add_two`,
  `PaperLib.Polynomial.realLegendre_add_two`,
  `PaperLib.Polynomial.realLegendre_succ_of_one_le`,
  `PaperLib.Polynomial.legendre_eval_succ_of_one_le`,
  `PaperLib.Polynomial.eq_legendre_of_recurrence`.
* **Linear basis of `Polynomial.degreeLT ℝ r`**: `PaperLib.Polynomial.mem_degreeLT_legendre`,
  `PaperLib.Polynomial.linearIndependent_legendre`,
  `PaperLib.Polynomial.linearIndependent_legendre_fin`,
  `PaperLib.Polynomial.span_legendre_eq_degreeLT`,
  `PaperLib.Polynomial.span_range_legendre_fin_eq_degreeLT`,
  `PaperLib.Polynomial.span_legendre_eq_top`, `PaperLib.Polynomial.coe_legendreBasis`,
  `PaperLib.Polynomial.legendreBasis_apply`.
* **Derivative ladder & integrals**: `PaperLib.Polynomial.derivative_legendre_succ_sub_X_mul`,
  `PaperLib.Polynomial.X_mul_derivative_legendre_succ_sub`,
  `PaperLib.Polynomial.derivative_legendre_sub_X_mul_of_one_le`,
  `PaperLib.Polynomial.X_mul_derivative_legendre_sub_of_one_le`,
  `PaperLib.Polynomial.derivative_legendre_succ_sub_of_one_le`,
  `PaperLib.Polynomial.integral_legendre_eq_of_one_le`,
  `PaperLib.Polynomial.integral_legendre_neg_one_one_eq_zero`.
* **$L^2([-1, 1])$ Hilbert basis**: `PaperLib.Polynomial.legendreOrthonormal_def`,
  `PaperLib.Polynomial.legendreOrthonormal_apply`, `PaperLib.Polynomial.legendreOrthonormal_zero`,
  `PaperLib.Polynomial.continuous_legendreOrthonormal`,
  `PaperLib.Polynomial.integral_legendreOrthonormal_mul`,
  `PaperLib.Polynomial.memLp_legendreOrthonormal`,
  `PaperLib.Polynomial.coeFn_legendreHilbertBasis`,
  `PaperLib.Polynomial.orthonormal_legendreHilbertBasis`,
  `PaperLib.Polynomial.dense_span_legendreHilbertBasis`,
  `PaperLib.Polynomial.inner_legendreHilbertBasis_eq`,
  `PaperLib.Polynomial.ae_eq_zero_of_forall_integral_legendreOrthonormal_mul_eq_zero`,
  `PaperLib.Polynomial.ae_eq_zero_of_forall_integral_legendre_mul_eq_zero`,
  `PaperLib.Polynomial.hasSum_sq_integral_legendreOrthonormal_mul`,
  `PaperLib.Polynomial.parseval_legendreOrthonormal`,
  `PaperLib.Polynomial.parseval_legendreOrthonormal_of_memLp`.

## References

* Gábor Szegő, *Orthogonal Polynomials*, American Mathematical Society, 1939
  (DOI: 10.1090/coll/023).
* Walter Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University
  Press, 2004 (DOI: 10.1093/oso/9780198506720.001.0001).
* Mourad E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005 (DOI: 10.1017/cbo9781107325982).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Nat Real ENNReal

namespace PaperLib.Polynomial

open _root_.Polynomial

-- ## Rodrigues' formula, explicit binomial expansion, and leading coefficients

section RodriguesAndExplicit

/-- Rodrigues' formula for classical real Legendre polynomials:
`P_m(X) = (2^m m!)⁻¹ (d/dX)^m ((X^2 - 1)^m)`. -/
theorem rodrigues_realLegendre (m : ℕ) :
    legendre m = C (((2 : ℝ) ^ m * (m ! : ℝ))⁻¹) * derivative^[m] ((X ^ 2 - 1) ^ m) := by
  have hmap := congrArg (_root_.Polynomial.map (algebraMap ℤ ℝ))
    (factorial_mul_shiftedLegendre_eq m)
  rw [_root_.Polynomial.map_mul, _root_.Polynomial.map_natCast, ← iterate_derivative_map,
    _root_.Polynomial.map_mul, _root_.Polynomial.map_pow, _root_.Polynomial.map_pow,
    _root_.Polynomial.map_sub, _root_.Polynomial.map_one, map_X] at hmap
  set q : ℝ[X] := C (1 / 2 : ℝ) * (1 - X)
  have hq : q = C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, C_neg]; dsimp [q]; ring
  have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp q) hmap
  rw [mul_comp, natCast_comp, ← C_eq_natCast, ← legendre_def] at hcomp
  have hlin := (X ^ m * (1 - (X : ℝ[X])) ^ m).iterate_derivative_comp_C_mul_X_add_C
    (-1 / 2 : ℝ) (1 / 2 : ℝ) m
  rw [← hq] at hlin
  have hqmul : q * (1 - q) = C (-1 / 4 : ℝ) * (X ^ 2 - 1) := by
    apply _root_.Polynomial.funext; intro t
    simp only [q, eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_pow]; ring
  have hpoly : (X ^ m * (1 - (X : ℝ[X])) ^ m).comp q =
      C ((-1 / 4 : ℝ) ^ m) * (X ^ 2 - 1) ^ m := by
    rw [mul_comp, pow_comp, pow_comp, sub_comp, one_comp, X_comp, ← mul_pow, hqmul, mul_pow,
      ← C_pow]
  rw [← hcomp, hpoly, iterate_derivative_C_mul] at hlin
  have hm2 : (-1 / 2 : ℝ) ^ m ≠ 0 := by positivity
  have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hne : (-1 / 2 : ℝ) ^ m * (m ! : ℝ) ≠ 0 := mul_ne_zero hm2 hfac
  have hscale := congrArg (C (((-1 / 2 : ℝ) ^ m * (m ! : ℝ))⁻¹) * ·) hlin
  have hlhs : C (((-1 / 2 : ℝ) ^ m * (m ! : ℝ))⁻¹) *
      (C ((-1 / 2 : ℝ) ^ m) * (C (m ! : ℝ) * legendre m)) = legendre m := by
    rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    have hinv : ((-1 / 2 : ℝ) ^ m * (m ! : ℝ))⁻¹ * (-1 / 2 : ℝ) ^ m * (m ! : ℝ) = 1 := by
      field_simp [hne]
    rw [hinv, C_1, one_mul]
  have hrhs : C (((-1 / 2 : ℝ) ^ m * (m ! : ℝ))⁻¹) *
      (C ((-1 / 4 : ℝ) ^ m) * derivative^[m] ((X ^ 2 - 1) ^ m)) =
      C (((2 : ℝ) ^ m * (m ! : ℝ))⁻¹) * derivative^[m] ((X ^ 2 - 1) ^ m) := by
    rw [← mul_assoc, ← C_mul]
    congr 2
    have hdiv : (-1 / 4 : ℝ) ^ m = (-1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ := by
      rw [← inv_pow, ← mul_pow]; congr 1; norm_num
    rw [hdiv]; field_simp [hfac, hm2]
  exact hlhs.symm.trans (hscale.symm.trans hrhs)

/-- Denominator-cleared Rodrigues formula: `2^m m! P_m(X) = (d/dX)^m ((X^2 - 1)^m)`. -/
theorem mul_rodrigues_legendre (m : ℕ) :
    C ((2 : ℝ) ^ m * (m ! : ℝ)) * legendre m = derivative^[m] ((X ^ 2 - 1) ^ m) := by
  have hne : (2 : ℝ) ^ m * (m ! : ℝ) ≠ 0 := by positivity
  rw [rodrigues_realLegendre, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hne, C_1, one_mul]

/-- Explicit binomial expansion of the degree-$m$ classical Legendre polynomial:
`P_m(X) = ∑ k ∈ range (m / 2 + 1), ((-1)^k (2m - 2k)! / (2^m k! (m - k)! (m - 2k)!)) X^(m - 2k)`.
-/
theorem legendre_eq_sum (m : ℕ) :
    legendre m = ∑ k ∈ Finset.range (m / 2 + 1),
      C ((-1 : ℝ) ^ k * ((2 * m - 2 * k)! : ℝ) /
        ((2 : ℝ) ^ m * (k ! : ℝ) * ((m - k)! : ℝ) * ((m - 2 * k)! : ℝ))) * X ^ (m - 2 * k) := by
  rw [rodrigues_realLegendre]
  have hexp : (X ^ 2 - 1 : ℝ[X]) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        C ((-1 : ℝ) ^ k * (m.choose k : ℝ)) * X ^ (2 * m - 2 * k) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show (-1 : ℝ[X]) ^ k = C ((-1 : ℝ) ^ k) by simp,
      show (m.choose k : ℝ[X]) = C (m.choose k : ℝ) by simp,
      ← pow_mul, show 2 * (m - k) = 2 * m - 2 * k by omega,
      mul_assoc, mul_comm (X ^ (2 * m - 2 * k)), ← mul_assoc, ← C_mul]
  rw [hexp, iterate_derivative_sum]
  simp_rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul]
  have hsub : m / 2 + 1 ≤ m + 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hsub]
  have htail : ∑ k ∈ Finset.Ico (m / 2 + 1) (m + 1),
      C ((-1 : ℝ) ^ k * (m.choose k : ℝ)) *
        (C ((2 * m - 2 * k).descFactorial m : ℝ) * X ^ (2 * m - 2 * k - m)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lo : m / 2 + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_hi : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
    have hlt : 2 * m - 2 * k < m := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, map_zero, zero_mul, mul_zero]
  rw [htail, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkm : k ≤ m := by omega
  have hm2k : m ≤ 2 * m - 2 * k := by omega
  have hsub_pow : 2 * m - 2 * k - m = m - 2 * k := by omega
  rw [hsub_pow, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  have hchoose := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial hkm)
  have hdesc := congrArg (Nat.cast : ℕ → ℝ) (Nat.factorial_mul_descFactorial hm2k)
  rw [hsub_pow] at hdesc
  push_cast at hchoose hdesc
  have hfac_m : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hfac_k : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfac_mk : ((m - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
  have hfac_m2k : ((m - 2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - 2 * k).factorial_ne_zero
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h1 : (m.choose k : ℝ) = (m ! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ)) := by
    field_simp [hfac_k, hfac_mk]; exact hchoose
  have h2 : ((2 * m - 2 * k).descFactorial m : ℝ) =
      ((2 * m - 2 * k)! : ℝ) / ((m - 2 * k)! : ℝ) := by
    field_simp [hfac_m2k]; linear_combination hdesc
  rw [h1, h2]
  field_simp [hfac_m, hfac_k, hfac_mk, hfac_m2k, h2m]

/-- Pointwise evaluation form of the explicit binomial expansion of `Polynomial.legendre m`. -/
theorem legendre_eval_eq_sum (m : ℕ) (t : ℝ) :
    (legendre m).eval t = ∑ k ∈ Finset.range (m / 2 + 1),
      ((-1 : ℝ) ^ k * ((2 * m - 2 * k)! : ℝ) /
        ((2 : ℝ) ^ m * (k ! : ℝ) * ((m - k)! : ℝ) * ((m - 2 * k)! : ℝ))) * t ^ (m - 2 * k) := by
  rw [legendre_eq_sum]
  have hev := map_sum (evalRingHom t)
    (fun k ↦ C ((-1 : ℝ) ^ k * ((2 * m - 2 * k)! : ℝ) /
      ((2 : ℝ) ^ m * (k ! : ℝ) * ((m - k)! : ℝ) * ((m - 2 * k)! : ℝ))) * X ^ (m - 2 * k))
    (Finset.range (m / 2 + 1))
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X] at hev
  exact hev

/-- Exact leading coefficient of `Polynomial.legendre m`: `(2m)! / (2^m (m!)^2)`. -/
theorem leadingCoeff_realLegendre (m : ℕ) :
    (legendre m).leadingCoeff = ((2 * m)! : ℝ) / ((2 : ℝ) ^ m * (m ! : ℝ) ^ 2) := by
  rw [leadingCoeff, natDegree_legendre, legendre_eq_sum, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, mul_zero,
      ↓reduceIte, sq]
    ring
  · intro k hk hk0
    have hlt : m - 2 * k ≠ m := by have := Finset.mem_range.mp hk; omega
    simp [hlt.symm]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- Strict positivity of the leading coefficient of `Polynomial.legendre m`. -/
theorem leadingCoeff_realLegendre_pos (m : ℕ) : 0 < (legendre m).leadingCoeff := by
  rw [leadingCoeff_realLegendre]
  positivity

end RodriguesAndExplicit

-- ## Three-term recurrence and uniqueness

section ThreeTermRecurrence

private lemma integral_odd_legendre_sq (m : ℕ) :
    ∫ t in (-1 : ℝ)..1, t * ((legendre m).eval t) ^ 2 = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun t : ℝ ↦ t * ((legendre m).eval t) ^ 2)
  rw [neg_neg] at hcomp
  have hneg : (fun t : ℝ ↦ (-t) * ((legendre m).eval (-t)) ^ 2) =
      fun t : ℝ ↦ -(t * ((legendre m).eval t) ^ 2) := by
    ext t
    rw [legendre_eval_neg, mul_pow, ← pow_mul, show m * 2 = 2 * m by ring, pow_mul]
    norm_num
  rw [hneg, intervalIntegral.integral_neg] at hcomp
  linarith

/-- Denominator-cleared Bonnet three-term recurrence for real Legendre polynomials:
`(m + 2) P_{m+2}(X) = (2m + 3) X P_{m+1}(X) - (m + 1) P_m(X)`. -/
theorem realLegendre_mul_add_two (m : ℕ) :
    C ((m : ℝ) + 2) * legendre (m + 2) =
      C (2 * (m : ℝ) + 3) * X * legendre (m + 1) - C ((m : ℝ) + 1) * legendre m := by
  have hdeg : (X * legendre (m + 1)).degree < ((m + 3 : ℕ) : WithBot ℕ) :=
    (degree_mul_le X (legendre (m + 1))).trans_lt <| by
      rw [degree_X, degree_legendre]; exact_mod_cast (by omega : 1 + (m + 1) < m + 3)
  obtain ⟨c, hc⟩ := exists_eq_sum_legendre hdeg
  have hint_sum (k : ℕ) (hk : k < m + 3) :
      ∫ t in (-1 : ℝ)..1, (X * legendre (m + 1)).eval t * (legendre k).eval t =
        c k * (2 / (2 * (k : ℝ) + 1)) := by
    rw [hc, show (fun t : ℝ ↦ (∑ j ∈ Finset.range (m + 3), C (c j) * legendre j).eval t *
          (legendre k).eval t) =
        fun t ↦ ∑ j ∈ Finset.range (m + 3), c j * ((legendre j).eval t * (legendre k).eval t) by
        ext t
        have hev : (∑ j ∈ Finset.range (m + 3), C (c j) * legendre j).eval t =
            ∑ j ∈ Finset.range (m + 3), c j * (legendre j).eval t := by
          simpa only [coe_evalRingHom, eval_mul, eval_C] using
            map_sum (evalRingHom t) (fun j ↦ C (c j) * legendre j) (Finset.range (m + 3))
        rw [hev, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum fun j _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦
          c j * ((legendre j).eval t * (legendre k).eval t)).intervalIntegrable (-1) 1]
    simp_rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun hmem ↦ absurd (Finset.mem_range.mpr hk) hmem)]
    simp
  have hc_lt : ∀ k < m, c k = 0 := fun k hk ↦ by
    have hk_deg : (X * legendre k).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
      (degree_mul_le X (legendre k)).trans_lt <| by
        rw [degree_X, degree_legendre]; exact_mod_cast (by omega : 1 + k < m + 1)
    obtain ⟨d, hd⟩ := exists_eq_sum_legendre hk_deg
    have h0 : ∫ t in (-1 : ℝ)..1, (X * legendre (m + 1)).eval t * (legendre k).eval t = 0 := by
      have hrew : (fun t : ℝ ↦ (X * legendre (m + 1)).eval t * (legendre k).eval t) =
          fun t ↦ ∑ j ∈ Finset.range (m + 1),
            d j * ((legendre j).eval t * (legendre (m + 1)).eval t) := by
        ext t
        have h1 : (X * legendre k).eval t =
            ∑ j ∈ Finset.range (m + 1), d j * (legendre j).eval t := by
          rw [hd]
          simpa only [coe_evalRingHom, eval_mul, eval_C] using
            map_sum (evalRingHom t) (fun j ↦ C (d j) * legendre j) (Finset.range (m + 1))
        simp only [eval_mul, eval_X] at h1 ⊢
        rw [show t * (legendre (m + 1)).eval t * (legendre k).eval t =
            (t * (legendre k).eval t) * (legendre (m + 1)).eval t by ring, h1, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew, intervalIntegral.integral_finsetSum fun j _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦
          d j * ((legendre j).eval t * (legendre (m + 1)).eval t)).intervalIntegrable (-1) 1]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
        have hjm : j ≠ m + 1 := by have := Finset.mem_range.mp hj; omega
        simp [hjm]
    have hsum := hint_sum k (by omega)
    rw [h0] at hsum
    exact (mul_eq_zero.mp hsum.symm).resolve_right (by positivity)
  have hc_mid : c (m + 1) = 0 := by
    have hsum := hint_sum (m + 1) (by omega)
    have h0 : ∫ t in (-1 : ℝ)..1,
        (X * legendre (m + 1)).eval t * (legendre (m + 1)).eval t = 0 := by
      simpa only [eval_mul, eval_X, mul_assoc, ← sq] using integral_odd_legendre_sq (m + 1)
    rw [h0] at hsum
    exact (mul_eq_zero.mp hsum.symm).resolve_right (by positivity)
  have hred : X * legendre (m + 1) = C (c m) * legendre m + C (c (m + 2)) * legendre (m + 2) := by
    rw [hc, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero fun k hk ↦ by rw [hc_lt k (Finset.mem_range.mp hk), map_zero, zero_mul],
      hc_mid]
    simp
  have hcoeff : c (m + 2) = ((m : ℝ) + 2) / (2 * (m : ℝ) + 3) := by
    have htop := congrArg (fun p : ℝ[X] ↦ p.coeff (m + 2)) hred
    have hlhs : (X * legendre (m + 1)).coeff (m + 2) = (legendre (m + 1)).leadingCoeff := by
      rw [mul_comm, coeff_mul_X, leadingCoeff, natDegree_legendre]
    have hm_zero : (legendre m).coeff (m + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_legendre]; omega)
    have hm2 : (legendre (m + 2)).coeff (m + 2) = (legendre (m + 2)).leadingCoeff := by
      rw [leadingCoeff, natDegree_legendre]
    simp only [coeff_add, coeff_C_mul, hlhs, hm_zero, hm2, mul_zero, zero_add] at htop
    rw [leadingCoeff_realLegendre (m + 1), leadingCoeff_realLegendre (m + 2)] at htop
    have hfac2 : ((2 * (m + 2))! : ℝ) =
        (2 * (m : ℝ) + 4) * (2 * (m : ℝ) + 3) * ((2 * (m + 1))! : ℝ) := by
      rw [show 2 * (m + 2) = (2 * (m + 1) + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have hfacm : ((m + 2)! : ℝ) = ((m : ℝ) + 2) * ((m + 1)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac2, hfacm, pow_succ (2 : ℝ) (m + 1)] at htop
    have hne1 : ((2 * (m + 1))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have hne4 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
    have hne5 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3, hne4, hne5] at htop
    have hmul : (2 * ((m : ℝ) + 2)) * (c (m + 2) * (2 * (m : ℝ) + 3)) =
        (2 * ((m : ℝ) + 2)) * ((m : ℝ) + 2) := by
      linarith
    exact eq_div_of_mul_eq hne4 (mul_left_cancel₀ (by positivity : 2 * ((m : ℝ) + 2) ≠ 0) hmul)
  have hev1 := congrArg (eval (1 : ℝ)) hred
  simp only [eval_mul, eval_X, eval_add, eval_C, legendre_eval_one, mul_one] at hev1
  have hcm : c m = ((m : ℝ) + 1) / (2 * (m : ℝ) + 3) := by
    rw [hcoeff] at hev1
    have hne : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hne] at hev1 ⊢
    linarith
  rw [hcm, hcoeff] at hred
  have hmul := congrArg (C (2 * (m : ℝ) + 3) * ·) hred
  have h2m3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  simp only [mul_add, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ h2m3] at hmul
  linear_combination -hmul

/-- Standard three-term Bonnet recurrence for `Polynomial.legendre`:
`P_{m+2}(X) = ((2m + 3) / (m + 2)) X P_{m+1}(X) - ((m + 1) / (m + 2)) P_m(X)`. -/
theorem realLegendre_add_two (m : ℕ) :
    legendre (m + 2) =
      C ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) * X * legendre (m + 1) -
        C (((m : ℝ) + 1) / ((m : ℝ) + 2)) * legendre m := by
  have hn2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h := congrArg (C (((m : ℝ) + 2)⁻¹) * ·) (realLegendre_mul_add_two m)
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hn2, C_1, one_mul, mul_sub,
    ← mul_assoc, ← mul_assoc, ← C_mul, inv_mul_eq_div,
    ← mul_assoc (C _), ← C_mul, inv_mul_eq_div] at h
  exact h

/-- Shifted Bonnet three-term recurrence for `1 ≤ m`:
`P_{m+1}(X) = ((2m + 1) / (m + 1)) X P_m(X) - (m / (m + 1)) P_{m-1}(X)`. -/
theorem realLegendre_succ_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    legendre (m + 1) =
      C ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * X * legendre m -
        C ((m : ℝ) / ((m : ℝ) + 1)) * legendre (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) + 1) =
      (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) := by push_cast; ring
  have h2 : (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) =
      ((k : ℝ) + 1) / ((k : ℝ) + 2) := by push_cast; ring
  simpa only [Nat.add_sub_cancel, Nat.add_assoc, h1, h2] using realLegendre_add_two k

/-- Pointwise evaluation form of `PaperLib.Polynomial.realLegendre_succ_of_one_le`. -/
theorem legendre_eval_succ_of_one_le {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (legendre (m + 1)).eval t =
      ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * t * (legendre m).eval t -
        ((m : ℝ) / ((m : ℝ) + 1)) * (legendre (m - 1)).eval t := by
  simpa only [eval_sub, eval_mul, eval_C, eval_X] using
    congrArg (eval t) (realLegendre_succ_of_one_le hm)

/-- Uniqueness of the Legendre polynomial sequence: any sequence `q : ℕ → ℝ[X]` satisfying
`q 0 = 1`, `q 1 = X`, and the Bonnet three-term recurrence agrees with `Polynomial.legendre`. -/
theorem eq_legendre_of_recurrence {q : ℕ → ℝ[X]} (hq0 : q 0 = 1) (hq1 : q 1 = X)
    (hrec : ∀ m : ℕ, 1 ≤ m →
      q (m + 1) = C ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * X * q m -
        C ((m : ℝ) / ((m : ℝ) + 1)) * q (m - 1)) (m : ℕ) :
    q m = legendre m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · exact hq0.trans legendre_zero.symm
    · exact hq1.trans legendre_one.symm
    · have hL := realLegendre_succ_of_one_le (m := k + 1) (by omega)
      rw [Nat.add_sub_cancel] at hL
      rw [hrec (k + 1) (by omega), Nat.add_sub_cancel, ih (k + 1) (by omega), ih k (by omega),
        ← hL]

end ThreeTermRecurrence

-- ## Basis of `Polynomial.degreeLT ℝ r`

section LinearBasis

/-- Every Legendre polynomial `legendre m` with `m < r` belongs to `Polynomial.degreeLT ℝ r`. -/
theorem mem_degreeLT_legendre {m r : ℕ} (hm : m < r) : legendre m ∈ degreeLT ℝ r := by
  rw [mem_degreeLT, degree_legendre, Nat.cast_lt]
  exact hm

/-- The classical Legendre polynomials `(legendre m)_{m ∈ ℕ}` are linearly independent over `ℝ`. -/
theorem linearIndependent_legendre : LinearIndependent ℝ legendre :=
  (⟨legendre, degree_legendre⟩ : Sequence ℝ).linearIndependent

/-- The first `r` classical Legendre polynomials form a linearly independent family in
`Polynomial.degreeLT ℝ r`. -/
theorem linearIndependent_legendre_fin (r : ℕ) :
    LinearIndependent ℝ
      (fun i : Fin r ↦ (⟨legendre i, mem_degreeLT_legendre i.isLt⟩ : degreeLT ℝ r)) :=
  (linearIndependent_legendre.comp (Fin.val : Fin r → ℕ) Fin.val_injective).of_comp
    (degreeLT ℝ r).subtype

/-- The first `r` classical Legendre polynomials span `Polynomial.degreeLT ℝ r`. -/
theorem span_legendre_eq_degreeLT (r : ℕ) :
    Submodule.span ℝ (legendre '' Set.Iio r) = degreeLT ℝ r :=
  (⟨legendre, degree_legendre⟩ : Sequence ℝ).span_degreeLT fun i _ ↦
    isUnit_iff_ne_zero.mpr (leadingCoeff_realLegendre_pos i).ne'

/-- Range form of `PaperLib.Polynomial.span_legendre_eq_degreeLT` indexed by `Fin r`. -/
theorem span_range_legendre_fin_eq_degreeLT (r : ℕ) :
    Submodule.span ℝ (Set.range (fun i : Fin r ↦ legendre i)) = degreeLT ℝ r := by
  rw [show Set.range (fun i : Fin r ↦ legendre i) = legendre '' Set.Iio r by
    ext p; simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, i.isLt, hi⟩, fun ⟨m, hm, hp⟩ ↦ ⟨⟨m, hm⟩, hp⟩⟩]
  exact span_legendre_eq_degreeLT r

/-- The classical Legendre polynomials span `ℝ[X]`. -/
theorem span_legendre_eq_top : Submodule.span ℝ (Set.range legendre) = ⊤ :=
  (⟨legendre, degree_legendre⟩ : Sequence ℝ).span fun i ↦
    isUnit_iff_ne_zero.mpr (leadingCoeff_realLegendre_pos i).ne'

private lemma span_legendre_fin_eq_top (r : ℕ) :
    ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin r ↦
      (⟨legendre i, mem_degreeLT_legendre i.isLt⟩ : degreeLT ℝ r)) := by
  intro ⟨p, hp0⟩ _
  have hp : p ∈ Submodule.span ℝ (Set.range fun i : Fin r ↦ legendre i) := by
    rw [span_range_legendre_fin_eq_degreeLT r]; exact hp0
  have hmap : Submodule.map (degreeLT ℝ r).subtype
      (Submodule.span ℝ (Set.range fun i : Fin r ↦
        (⟨legendre i, mem_degreeLT_legendre i.isLt⟩ : degreeLT ℝ r))) =
      Submodule.span ℝ (Set.range fun i : Fin r ↦ legendre i) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [← hmap] at hp
  obtain ⟨⟨q, hq⟩, hmem, hval⟩ := Submodule.mem_map.mp hp
  have heq : (⟨q, hq⟩ : degreeLT ℝ r) = ⟨p, hp0⟩ := Subtype.ext hval
  rwa [← heq]

/-- Explicit linear basis of `Polynomial.degreeLT ℝ r` formed by `{P_0, ..., P_{r-1}}`. -/
def legendreBasis (r : ℕ) : Module.Basis (Fin r) ℝ (degreeLT ℝ r) :=
  Module.Basis.mk (linearIndependent_legendre_fin r) (span_legendre_fin_eq_top r)

/-- Unwrapped polynomial value of the `i`-th vector of `PaperLib.Polynomial.legendreBasis r`. -/
@[simp]
theorem coe_legendreBasis (r : ℕ) (i : Fin r) :
    ((legendreBasis r i : degreeLT ℝ r) : ℝ[X]) = legendre i := by
  exact congrArg Subtype.val
    (Module.Basis.mk_apply (linearIndependent_legendre_fin r) (span_legendre_fin_eq_top r) i)

/-- The `i`-th vector of `PaperLib.Polynomial.legendreBasis r` equals `⟨legendre i, _⟩`. -/
theorem legendreBasis_apply (r : ℕ) (i : Fin r) :
    legendreBasis r i = ⟨legendre i, mem_degreeLT_legendre i.isLt⟩ := by
  exact Module.Basis.mk_apply (linearIndependent_legendre_fin r) (span_legendre_fin_eq_top r) i

end LinearBasis

-- ## Derivative ladder and integral identities

section DerivativeLadder

private lemma derivative_ladder_pair (m : ℕ) :
    (derivative (legendre (m + 1)) - X * derivative (legendre m) =
        C ((m : ℝ) + 1) * legendre m) ∧
      (X * derivative (legendre (m + 1)) - derivative (legendre m) =
        C ((m : ℝ) + 1) * legendre (m + 1)) := by
  induction m with
  | zero =>
    constructor <;> simp [legendre_zero, legendre_one]
  | succ m ih =>
    have hsub := derivative_legendre_succ_two_sub m
    have hrec := realLegendre_mul_add_two m
    have hc1 : C (2 * (m : ℝ) + 3) =
        C (((m + 1 : ℕ) : ℝ) + 1) + C ((m : ℝ) + 1) := by
      rw [← C_add]; congr 1; push_cast; ring
    have hc2 : C ((m : ℝ) + 2) = C (((m + 1 : ℕ) : ℝ) + 1) := by
      congr 1; push_cast; ring
    have hA : derivative (legendre (m + 2)) - X * derivative (legendre (m + 1)) =
        C (((m + 1 : ℕ) : ℝ) + 1) * legendre (m + 1) := by
      rw [hc1] at hsub
      linear_combination hsub - ih.2
    have hB : X * derivative (legendre (m + 2)) - derivative (legendre (m + 1)) =
        C (((m + 1 : ℕ) : ℝ) + 1) * legendre (m + 2) := by
      rw [hc2] at hrec
      linear_combination X * hsub - ih.1 - hrec
    exact ⟨hA, hB⟩

/-- First Legendre derivative ladder identity: `P_{m+1}' - X P_m' = (m + 1) P_m`. -/
theorem derivative_legendre_succ_sub_X_mul (m : ℕ) :
    derivative (legendre (m + 1)) - X * derivative (legendre m) =
      C ((m : ℝ) + 1) * legendre m :=
  (derivative_ladder_pair m).1

/-- Second Legendre derivative ladder identity: `X P_{m+1}' - P_m' = (m + 1) P_{m+1}`. -/
theorem X_mul_derivative_legendre_succ_sub (m : ℕ) :
    X * derivative (legendre (m + 1)) - derivative (legendre m) =
      C ((m : ℝ) + 1) * legendre (m + 1) :=
  (derivative_ladder_pair m).2

/-- First Legendre derivative ladder identity for `1 ≤ m`: `P_m' - X P_{m-1}' = m P_{m-1}`. -/
theorem derivative_legendre_sub_X_mul_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    derivative (legendre m) - X * derivative (legendre (m - 1)) =
      C (m : ℝ) * legendre (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [Nat.add_sub_cancel] using derivative_legendre_succ_sub_X_mul k

/-- Second Legendre derivative ladder identity for `1 ≤ m`: `X P_m' - P_{m-1}' = m P_m`. -/
theorem X_mul_derivative_legendre_sub_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    X * derivative (legendre m) - derivative (legendre (m - 1)) =
      C (m : ℝ) * legendre m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [Nat.add_sub_cancel] using X_mul_derivative_legendre_succ_sub k

/-- Telescoping derivative identity for `1 ≤ m`: `P_{m+1}' - P_{m-1}' = (2m + 1) P_m`. -/
theorem derivative_legendre_succ_sub_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    derivative (legendre (m + 1)) - derivative (legendre (m - 1)) =
      C (2 * (m : ℝ) + 1) * legendre m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 by rfl,
    show 2 * ((k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 3 by push_cast; ring]
  exact derivative_legendre_succ_two_sub k

/-- Exact indefinite integral of `P_m` from `-1` to `u` for `1 ≤ m`:
`∫ t in -1..u, P_m(t) = (P_{m+1}(u) - P_{m-1}(u)) / (2m + 1)`. -/
theorem integral_legendre_eq_of_one_le {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    ∫ t in (-1 : ℝ)..u, (legendre m).eval t =
      ((legendre (m + 1)).eval u - (legendre (m - 1)).eval u) / (2 * (m : ℝ) + 1) := by
  have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hderiv (t : ℝ) :
      HasDerivAt
        (fun s : ℝ ↦
          ((legendre (m + 1)).eval s - (legendre (m - 1)).eval s) / (2 * (m : ℝ) + 1))
        ((legendre m).eval t) t := by
    refine (((legendre (m + 1)).hasDerivAt t).sub ((legendre (m - 1)).hasDerivAt t)).div_const
      _ |>.congr_deriv ?_
    have hrel := congrArg (eval t) (derivative_legendre_succ_sub_of_one_le hm)
    simp only [eval_sub, eval_mul, eval_C] at hrel
    rw [hrel, mul_div_cancel_left₀ _ h2m1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := u)
    (fun t _ ↦ hderiv t)
    ((legendre m).continuous.intervalIntegrable (-1) u)
  have hneg :
      ((legendre (m + 1)).eval (-1) - (legendre (m - 1)).eval (-1)) / (2 * (m : ℝ) + 1) = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel, legendre_eval_neg_one, legendre_eval_neg_one,
      show k + 1 + 1 = k + 2 by ring, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one,
      sub_self, zero_div]
  rw [hftc, hneg, sub_zero]

/-- Vanishing of the integral of `P_m` over `[-1, 1]` for every `m ≥ 1`. -/
theorem integral_legendre_neg_one_one_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in (-1 : ℝ)..1, (legendre m).eval t = 0 := by
  rw [integral_legendre_eq_of_one_le hm 1, legendre_eval_one, legendre_eval_one, sub_self,
    zero_div]

end DerivativeLadder

-- ## $L^2([-1, 1])$ orthonormality and Hilbert basis completeness

section HilbertBasis

/-- The `m`-th $L^2([-1, 1])$-orthonormal Legendre polynomial:
$\hat{p}_m(t) = \sqrt{(2m + 1) / 2}\, P_m(t)$. -/
@[expose] def legendreOrthonormal (m : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ((2 * (m : ℝ) + 1) / 2) * (legendre m).eval t

/-- Definitional unfolding of `PaperLib.Polynomial.legendreOrthonormal`. -/
lemma legendreOrthonormal_def (m : ℕ) :
    legendreOrthonormal m =
      fun t ↦ Real.sqrt ((2 * (m : ℝ) + 1) / 2) * (legendre m).eval t :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.Polynomial.legendreOrthonormal`. -/
@[grind =]
lemma legendreOrthonormal_apply (m : ℕ) (t : ℝ) :
    legendreOrthonormal m t = Real.sqrt ((2 * (m : ℝ) + 1) / 2) * (legendre m).eval t :=
  rfl

/-- Degree-$0$ $L^2([-1, 1])$-orthonormal Legendre polynomial is the constant `√(1 / 2)`. -/
@[simp, grind =]
theorem legendreOrthonormal_zero (t : ℝ) :
    legendreOrthonormal 0 t = Real.sqrt (1 / 2) := by
  simp [legendreOrthonormal_apply]

/-- Continuity of `PaperLib.Polynomial.legendreOrthonormal m` on `ℝ`. -/
@[fun_prop]
theorem continuous_legendreOrthonormal (m : ℕ) : Continuous (legendreOrthonormal m) := by
  rw [legendreOrthonormal_def]
  fun_prop

/-- $L^2([-1, 1])$-orthonormality of `PaperLib.Polynomial.legendreOrthonormal`. -/
theorem integral_legendreOrthonormal_mul (m k : ℕ) :
    ∫ t in (-1 : ℝ)..1, legendreOrthonormal m t * legendreOrthonormal k t =
      if m = k then 1 else 0 := by
  rw [show (fun t : ℝ ↦ legendreOrthonormal m t * legendreOrthonormal k t) =
      fun t ↦ (Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Real.sqrt ((2 * (k : ℝ) + 1) / 2)) *
        ((legendre m).eval t * (legendre k).eval t) by
      ext t; rw [legendreOrthonormal_apply, legendreOrthonormal_apply]; ring,
    intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
  split_ifs with hmk
  · subst hmk
    have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) / 2 := by positivity
    rw [Real.mul_self_sqrt hpos.le]
    field_simp
  · simp

private lemma integral_legendre_mul_legendre_Icc (m k : ℕ) :
    ∫ t in Set.Icc (-1 : ℝ) 1, (legendre m).eval t * (legendre k).eval t * 1 =
      if m = k then 2 / (2 * (k : ℝ) + 1) else 0 := by
  simp_rw [mul_one]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_legendre_mul_legendre]
  split_ifs with hmk
  · subst hmk; rfl
  · rfl

private lemma exp_moment_Icc_neg_one_one :
    ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
        ((volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity fun _ ↦ ENNReal.ofReal 1) := by
  refine ⟨1, zero_lt_one, ?_⟩
  rw [show (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = 1 from funext fun _ ↦ ENNReal.ofReal_one,
    withDensity_one]
  exact (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (1 * |x|)).continuousOn.integrableOn_Icc

private lemma inv_sqrt_two_div_eq (m : ℕ) :
    (Real.sqrt (2 / (2 * (m : ℝ) + 1)))⁻¹ = Real.sqrt ((2 * (m : ℝ) + 1) / 2) := by
  rw [← Real.sqrt_inv, inv_div]

/-- Membership of `PaperLib.Polynomial.legendreOrthonormal m` in `L^2([-1, 1])`. -/
theorem memLp_legendreOrthonormal (m : ℕ) :
    MemLp (legendreOrthonormal m) 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hmem := TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) exp_moment_Icc_neg_one_one
    legendre (fun k ↦ 2 / (2 * (k : ℝ) + 1)) m
  rw [show (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = 1 from funext fun _ ↦ ENNReal.ofReal_one,
    withDensity_one] at hmem
  refine hmem.ae_eq (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv, inv_sqrt_two_div_eq,
    mul_comm, ← legendreOrthonormal_apply]

/-- Complete orthonormal Hilbert basis of $L^2([-1, 1])$ formed by the normalized classical
Legendre polynomials `PaperLib.Polynomial.legendreOrthonormal`. -/
def legendreHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :=
  TauCeti.hilbertBasisOfOrthogonalSystem
    (𝕜 := ℝ)
    (fun m t ↦ (legendre m).eval t)
    (fun _ ↦ 1)
    (fun m ↦ 2 / (2 * (m : ℝ) + 1))
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one)
    aemeasurable_const
    (fun _ ↦ by positivity)
    integral_legendre_mul_legendre_Icc
    (TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) exp_moment_Icc_neg_one_one
      legendre (fun m ↦ 2 / (2 * (m : ℝ) + 1)))
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ)
      legendre (fun _ ↦ 1) (fun m ↦ 2 / (2 * (m : ℝ) + 1))
      degree_legendre (fun _ ↦ by positivity) exp_moment_Icc_neg_one_one)

/-- Almost-everywhere representative of the `m`-th vector of
`PaperLib.Polynomial.legendreHilbertBasis` is `PaperLib.Polynomial.legendreOrthonormal m`. -/
theorem coeFn_legendreHilbertBasis (m : ℕ) :
    (legendreHilbertBasis m : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)]
      legendreOrthonormal m := by
  have hcoe := TauCeti.coeFn_hilbertBasisOfOrthogonalSystem
    (𝕜 := ℝ)
    (fun n t ↦ (legendre n).eval t)
    (fun _ ↦ 1)
    (fun n ↦ 2 / (2 * (n : ℝ) + 1))
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one)
    aemeasurable_const
    (fun _ ↦ by positivity)
    integral_legendre_mul_legendre_Icc
    (TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) exp_moment_Icc_neg_one_one
      legendre (fun k ↦ 2 / (2 * (k : ℝ) + 1)))
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ)
      legendre (fun _ ↦ 1) (fun k ↦ 2 / (2 * (k : ℝ) + 1))
      degree_legendre (fun _ ↦ by positivity) exp_moment_Icc_neg_one_one) m
  filter_upwards [hcoe] with t ht
  change (legendreHilbertBasis m : ℝ → ℝ) t = _ at ht
  rw [ht, Algebra.algebraMap_self, RingHom.id_apply, Real.sqrt_one, mul_one,
    div_eq_mul_inv, inv_sqrt_two_div_eq, mul_comm, ← legendreOrthonormal_apply]

/-- Orthonormality of `PaperLib.Polynomial.legendreHilbertBasis` in $L^2([-1, 1])$. -/
theorem orthonormal_legendreHilbertBasis : Orthonormal ℝ legendreHilbertBasis :=
  legendreHilbertBasis.orthonormal

/-- Density of the linear span of `PaperLib.Polynomial.legendreHilbertBasis` in $L^2([-1, 1])$. -/
theorem dense_span_legendreHilbertBasis :
    (Submodule.span ℝ (Set.range legendreHilbertBasis)).topologicalClosure = ⊤ :=
  legendreHilbertBasis.dense_span

/-- Exact integral formula for the $L^2([-1, 1])$ inner product with `legendreHilbertBasis m`. -/
theorem inner_legendreHilbertBasis_eq
    (f : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) (m : ℕ) :
    @inner ℝ _ _ f (legendreHilbertBasis m) =
      ∫ t in Set.Icc (-1 : ℝ) 1, f t * legendreOrthonormal m t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_legendreHilbertBasis m] with t ht
  rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Completeness of `legendreOrthonormal`: any $f \in L^2([-1, 1])$ orthogonal to every
$\hat{p}_m$ vanishes almost everywhere on `[-1, 1]`. -/
theorem ae_eq_zero_of_forall_integral_legendreOrthonormal_mul_eq_zero {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (horth : ∀ m : ℕ, ∫ t in Set.Icc (-1 : ℝ) 1, f t * legendreOrthonormal m t = 0) :
    f =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)] 0 := by
  set fLp : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) := hf.toLp f
  have hinner : ∀ m : ℕ, @inner ℝ _ _ (legendreHilbertBasis m) fLp = 0 := fun m ↦ by
    rw [real_inner_comm, inner_legendreHilbertBasis_eq]
    rw [← horth m]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht]
  have hfLp_zero : fLp = 0 := by
    apply legendreHilbertBasis.repr.injective
    ext m
    rw [legendreHilbertBasis.repr_apply_apply, hinner m, map_zero, lp.coeFn_zero, Pi.zero_apply]
  refine hf.coeFn_toLp.symm.trans ?_
  change (fLp : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)] 0
  rw [hfLp_zero]
  exact Lp.coeFn_zero ℝ 2 _

/-- Completeness of `Polynomial.legendre`: any $f \in L^2([-1, 1])$ orthogonal to every
classical Legendre polynomial $P_m$ vanishes almost everywhere on `[-1, 1]`. -/
theorem ae_eq_zero_of_forall_integral_legendre_mul_eq_zero {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (horth : ∀ m : ℕ, ∫ t in Set.Icc (-1 : ℝ) 1, f t * (legendre m).eval t = 0) :
    f =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)] 0 := by
  refine ae_eq_zero_of_forall_integral_legendreOrthonormal_mul_eq_zero hf fun m ↦ ?_
  rw [show (fun t : ℝ ↦ f t * legendreOrthonormal m t) =
      fun t ↦ Real.sqrt ((2 * (m : ℝ) + 1) / 2) * (f t * (legendre m).eval t) by
      ext t; rw [legendreOrthonormal_apply]; ring,
    integral_const_mul, horth m, mul_zero]

/-- Parseval `HasSum` identity in $L^2([-1, 1])$ with respect to `legendreOrthonormal`. -/
theorem hasSum_sq_integral_legendreOrthonormal_mul
    (f : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    HasSum (fun m : ℕ ↦ (∫ t in Set.Icc (-1 : ℝ) 1, f t * legendreOrthonormal m t) ^ 2)
      (‖f‖ ^ 2) := by
  have h := legendreHilbertBasis.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun m ↦ ?_
  have hm : @inner ℝ _ _ (legendreHilbertBasis m) f =
      ∫ t in Set.Icc (-1 : ℝ) 1, f t * legendreOrthonormal m t := by
    rw [real_inner_comm, inner_legendreHilbertBasis_eq]
  rw [inner_legendreHilbertBasis_eq, hm, sq]

/-- Parseval's identity in $L^2([-1, 1])$ for `PaperLib.Polynomial.legendreOrthonormal`:
`‖f‖^2 = ∑' m, (∫ t in Set.Icc (-1) 1, f t * legendreOrthonormal m t)^2`. -/
theorem parseval_legendreOrthonormal
    (f : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    ‖f‖ ^ 2 = ∑' m : ℕ, (∫ t in Set.Icc (-1 : ℝ) 1, f t * legendreOrthonormal m t) ^ 2 :=
  (hasSum_sq_integral_legendreOrthonormal_mul f).tsum_eq.symm

/-- Parseval's identity in $L^2([-1, 1])$ for any `MemLp f 2` function on `[-1, 1]`. -/
theorem parseval_legendreOrthonormal_of_memLp {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    ∫ t in Set.Icc (-1 : ℝ) 1, (f t) ^ 2 =
      ∑' m : ℕ, (∫ t in Set.Icc (-1 : ℝ) 1, f t * legendreOrthonormal m t) ^ 2 := by
  have hnorm : ‖hf.toLp f‖ ^ 2 = ∫ t in Set.Icc (-1 : ℝ) 1, (f t) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.norm_toLp_sq
  rw [← hnorm, parseval_legendreOrthonormal (hf.toLp f)]
  refine tsum_congr fun m ↦ congrArg (· ^ 2) ?_
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

end HilbertBasis

-- ## Non-vacuity and sharpness witnesses

section Witnesses

-- Concrete degree-3 witness: `P_3(X) = (5 / 2) X^3 - (3 / 2) X`.
example : legendre 3 = C (5 / 2 : ℝ) * X ^ 3 - C (3 / 2 : ℝ) * X := by
  have h := realLegendre_add_two 1
  simp only [Nat.cast_one, legendre_one] at h
  rw [h, legendre_two]
  have h1 : C ((2 * (1 : ℝ) + 3) / (1 + 2)) * C (3 / 2 : ℝ) = C (5 / 2 : ℝ) := by
    rw [← C_mul]; norm_num
  have h2 : C ((2 * (1 : ℝ) + 3) / (1 + 2)) * C (1 / 2 : ℝ) +
      C (((1 : ℝ) + 1) / (1 + 2)) = C (3 / 2 : ℝ) := by
    rw [← C_mul, ← C_add]; norm_num
  linear_combination (X ^ 3) * h1 - X * h2

-- Concrete leading-coefficient witness at `m = 3`: `(legendre 3).leadingCoeff = 5 / 2`.
example : (legendre 3).leadingCoeff = 5 / 2 := by
  rw [leadingCoeff_realLegendre]
  norm_num [Nat.factorial]

-- Degree-0 evaluation and sharpness witness for `1 ≤ m` in
-- `PaperLib.Polynomial.integral_legendre_neg_one_one_eq_zero`: `∫ t in -1..1, P_0(t) = 2 ≠ 0`.
example :
    ∫ t in (-1 : ℝ)..1, (legendre 0).eval t = 2 ∧
      ∫ t in (-1 : ℝ)..1, (legendre 0).eval t ≠ 0 := by
  have hval : ∫ t in (-1 : ℝ)..1, (legendre 0).eval t = 2 := by
    simp only [legendre_zero, eval_one, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

-- Non-vacuity witness: the 0-th vector of `PaperLib.Polynomial.legendreHilbertBasis` has unit norm.
example : ‖legendreHilbertBasis 0‖ = 1 :=
  orthonormal_legendreHilbertBasis.1 0

end Witnesses

end PaperLib.Polynomial
