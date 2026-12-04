module

public import PaperLib.Combinatorics.Analytic.Pringsheim
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecificLimits.Catalan
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Boundary Convergence and Irrationality of Nonnegative Power Series

When a formal power series $f \in \mathbb{R}\llbracket X \rrbracket$ with nonnegative coefficients
has a finite positive radius of convergence $R > 0$, the Vivanti–Pringsheim theorem forces the
positive real boundary point $z = R$ to be an analytic singularity. For a rational power series
$P(X) / Q(X)$ written in lowest terms, every boundary singularity is a pole of $P / Q$ at which
$\lvert f(x) \rvert = \lvert P(x) / Q(x) \rvert \to \infty$ as $x \to R^-$. Consequently, if
$f(x)$ remains bounded above on $(0, R)$—in particular, if the series $\sum_{n \ge 0} a_n R^n$
converges at its positive boundary point $R$—then neither $f$ nor its complexification can be
rational.

This module develops that boundary-boundedness irrationality principle together with the exact
boundary evaluation and shifted Catalan sandwich theory needed for combinatorial enumeration:

1. **Exact Catalan boundary sum and quadratic evaluation**: elementary central-binomial lower bound
   $4^n \le (2n + 1)(n + 1) C_n$, exact telescoping partial-sum identity
   $\sum_{k=0}^n C_k (1 / 4)^k = 2 - (2n + 1) C_n (1 / 4)^n$, elementary self-contained proof that
   $(2n + 1) C_n (1 / 4)^n \to 0$ via the inductive bound $(4n + 6) a_n^2 \le 6$, boundary value
   $\sum_{n=0}^\infty C_n (1 / 4)^n = 2$, and closed-form evaluation
   $C(x) = (1 - \sqrt{1 - 4x}) / (2x)$ for $x \in (0, 1 / 4)$.
2. **Shifted Catalan sandwich theorem**: if $f \in \mathbb{R}\llbracket X \rrbracket$ has
   nonnegative coefficients, $a_n \le K C_n$ for all $n$, and $C_n \le a_{n + d}$ for some fixed
   shift $d \in \mathbb{N}$, then $\mathrm{rad}(f) = 1 / 4$, the complexification of $f$ has
   convergence radius $1 / 4$, and $\sum_{n \ge 0} a_n (1 / 4)^n$ converges with sum at most $2 K$.
3. **Vivanti–Pringsheim boundary irrationality and sharpness**: irrationality of $f$ and its
   complexification under boundedness on $(0, R)$, boundary summability at $R$, or Catalan
   sandwich bounds; irrationality of the Catalan generating series over $\mathbb{C}$, $\mathbb{R}$,
   $\mathbb{Q}$, and $\mathbb{Z}$; and sharpness witnesses showing that neither boundary boundedness
   ($\sum_{n \ge 0} X^n$) nor finiteness of the radius ($1 + X$) can be omitted.

## Main declarations

* `Nat.four_pow_le_mul_catalan`, `Nat.sum_range_catalan_mul_one_fourth_pow`: elementary Catalan
  lower bound and telescoping partial sum at $1 / 4$.
* `Real.tendsto_mul_catalan_mul_one_fourth_pow`, `Real.hasSum_catalan_mul_one_fourth_pow`,
  `Real.summable_catalan_mul_one_fourth_pow`, `Real.tsum_catalan_mul_one_fourth_pow`: exact
  boundary convergence $\sum_{n=0}^\infty C_n (1 / 4)^n = 2$.
* `PowerSeries.evalAt_catalanSeries_one_fourth_real`,
  `PowerSeries.evalAt_catalanSeries_nat_one_fourth_real`,
  `PowerSeries.evalSeries_catalanSeries_one_fourth_complex`,
  `PowerSeries.evalAt_catalanSeries_real_eq_div_sqrt`,
  `PowerSeries.evalAt_catalanSeries_nat_eq_div_sqrt`: boundary and open-interval evaluations of
  `PowerSeries.catalanSeries`.
* `PowerSeries.summable_coeff_mul_one_fourth_pow_of_le_mul_catalan`,
  `PowerSeries.evalAt_one_fourth_le_two_mul_of_coeff_le_mul_catalan`,
  `PowerSeries.one_fourth_le_radius_of_coeff_le_mul_catalan`,
  `PowerSeries.radius_le_one_fourth_of_catalan_le_coeff_add`,
  `PowerSeries.radius_eq_one_fourth_of_catalan_sandwich`,
  `PowerSeries.radius_eq_ofReal_one_fourth_of_catalan_sandwich`,
  `PowerSeries.radius_map_complex_eq_one_fourth_of_catalan_sandwich`,
  `PowerSeries.hasConvergenceRadius_map_complex_of_catalan_sandwich`,
  `PowerSeries.radius_catalanSeries_real`, `PowerSeries.radius_catalanSeries_real_eq_ofReal`,
  `PowerSeries.radius_catalanSeries_complex`, `PowerSeries.hasConvergenceRadius_catalanSeries`:
  shifted Catalan sandwich radius and boundary-summability API.
* `PowerSeries.not_isRational_map_complex_of_hasNonnegCoeffs_of_bddAbove_Ioo`,
  `PowerSeries.not_isRational_of_hasNonnegCoeffs_of_bddAbove_Ioo`,
  `PowerSeries.evalAt_le_evalAt_of_hasNonnegCoeffs_of_summable`,
  `PowerSeries.not_isRational_map_complex_of_hasNonnegCoeffs_of_summable_radius`,
  `PowerSeries.not_isRational_of_hasNonnegCoeffs_of_summable_radius`,
  `PowerSeries.not_isRational_of_catalan_sandwich_complex`,
  `PowerSeries.not_isRational_of_catalan_sandwich_real`: Vivanti–Pringsheim boundary irrationality.
* `PowerSeries.not_isRational_catalanSeries_complex`,
  `PowerSeries.not_isRational_catalanSeries_real`,
  `PowerSeries.not_isRational_catalanSeries_rat`,
  `PowerSeries.not_isRational_catalanSeries_int`,
  `PowerSeries.sharpness_bddAbove_mk_one`,
  `PowerSeries.sharpness_finite_radius_one_add_X`: Catalan irrationality and sharpness witnesses.
-/

public section

open scoped NNReal ENNReal Polynomial Topology

/-! ### Elementary Catalan Bounds and Telescoping Partial Sums at `1 / 4` -/

namespace Nat

/-- Elementary polynomial-times-Catalan lower bound:
`4 ^ n ≤ (2 * n + 1) * (n + 1) * catalan n` for every `n : ℕ`. -/
theorem four_pow_le_mul_catalan (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * (n + 1) * catalan n := by
  calc
    4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    _ = ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k := (Nat.sum_range_choose (2 * n)).symm
    _ ≤ ∑ _k ∈ Finset.range (2 * n + 1), n.centralBinom :=
      Finset.sum_le_sum fun k _ ↦ Nat.choose_le_centralBinom k n
    _ = (2 * n + 1) * n.centralBinom := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = (2 * n + 1) * (n + 1) * catalan n := by
      rw [← _root_.succ_mul_catalan_eq_centralBinom, mul_assoc]

/-- Exact telescoping partial-sum identity for the Catalan generating series at `1 / 4`:
`∑ k ∈ Finset.range (n + 1), C_k * (1 / 4) ^ k = 2 - (2 * n + 1) * C_n * (1 / 4) ^ n`. -/
theorem sum_range_catalan_mul_one_fourth_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (catalan k : ℝ) * (1 / 4 : ℝ) ^ k =
      2 - (2 * (n : ℝ) + 1) * (catalan n : ℝ) * (1 / 4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [catalan_zero]
  | succ n ih =>
    have hrec : ((n : ℝ) + 2) * (catalan (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by
      exact_mod_cast Nat.add_two_mul_catalan_succ n
    have hstep : (2 * (n : ℝ) + 4) * (catalan (n + 1) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) =
        (2 * (n : ℝ) + 1) * (catalan n : ℝ) * (1 / 4 : ℝ) ^ n := by
      calc
        (2 * (n : ℝ) + 4) * (catalan (n + 1) : ℝ) * (1 / 4 : ℝ) ^ (n + 1)
          = 2 * (((n : ℝ) + 2) * (catalan (n + 1) : ℝ)) *
              ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) := by ring
        _ = 2 * (2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ)) *
              ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) := by rw [hrec]
        _ = (2 * (n : ℝ) + 1) * (catalan n : ℝ) * (1 / 4 : ℝ) ^ n := by ring
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    linarith [hstep]

end Nat

/-! ### Exact Catalan Boundary Convergence at `1 / 4` -/

namespace Real

private lemma mul_sq_catalan_one_fourth_le_six (n : ℕ) :
    (4 * (n : ℝ) + 6) * ((2 * (n : ℝ) + 1) * (catalan n : ℝ) * (1 / 4 : ℝ) ^ n) ^ 2 ≤ 6 := by
  induction n with
  | zero => norm_num [catalan_zero]
  | succ n ih =>
    set a : ℝ := (2 * (n : ℝ) + 1) * (catalan n : ℝ) * (1 / 4 : ℝ) ^ n
    set b : ℝ := (2 * ((n + 1 : ℕ) : ℝ) + 1) * (catalan (n + 1) : ℝ) * (1 / 4 : ℝ) ^ (n + 1)
    have hrec : ((n : ℝ) + 2) * (catalan (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by
      exact_mod_cast Nat.add_two_mul_catalan_succ n
    have hab : (2 * (n : ℝ) + 4) * b = (2 * (n : ℝ) + 3) * a := by
      simp only [a, b, Nat.cast_add, Nat.cast_one]
      calc
        (2 * (n : ℝ) + 4) * ((2 * ((n : ℝ) + 1) + 1) * (catalan (n + 1) : ℝ) *
            (1 / 4 : ℝ) ^ (n + 1))
          = (2 * (n : ℝ) + 3) * (2 * (((n : ℝ) + 2) * (catalan (n + 1) : ℝ)) *
              ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n)) := by rw [pow_succ']; ring
        _ = (2 * (n : ℝ) + 3) * (2 * (2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ)) *
              ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n)) := by rw [hrec]
        _ = (2 * (n : ℝ) + 3) * ((2 * (n : ℝ) + 1) * (catalan n : ℝ) * (1 / 4 : ℝ) ^ n) := by
          ring
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpoly : (4 * (n : ℝ) + 10) * (2 * (n : ℝ) + 3) ^ 2 ≤
        (4 * (n : ℝ) + 6) * (2 * (n : ℝ) + 4) ^ 2 := by nlinarith
    have hsq_pos : 0 < (2 * (n : ℝ) + 4) ^ 2 := by positivity
    have hmul_le : (2 * (n : ℝ) + 4) ^ 2 * ((4 * ((n + 1 : ℕ) : ℝ) + 6) * b ^ 2) ≤
        (2 * (n : ℝ) + 4) ^ 2 * 6 := by
      calc
        (2 * (n : ℝ) + 4) ^ 2 * ((4 * ((n + 1 : ℕ) : ℝ) + 6) * b ^ 2)
          = (4 * (n : ℝ) + 10) * ((2 * (n : ℝ) + 4) * b) ^ 2 := by push_cast; ring
        _ = (4 * (n : ℝ) + 10) * (2 * (n : ℝ) + 3) ^ 2 * a ^ 2 := by rw [hab]; ring
        _ ≤ (4 * (n : ℝ) + 6) * (2 * (n : ℝ) + 4) ^ 2 * a ^ 2 :=
          mul_le_mul_of_nonneg_right hpoly (sq_nonneg a)
        _ = (2 * (n : ℝ) + 4) ^ 2 * ((4 * (n : ℝ) + 6) * a ^ 2) := by ring
        _ ≤ (2 * (n : ℝ) + 4) ^ 2 * 6 := mul_le_mul_of_nonneg_left ih hsq_pos.le
    exact le_of_mul_le_mul_left hmul_le hsq_pos

/-- The boundary remainder `(2 * n + 1) * C_n * (1 / 4) ^ n` of the Catalan partial sums tends to
`0` as `n → ∞`. -/
theorem tendsto_mul_catalan_mul_one_fourth_pow :
    Filter.Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * (catalan n : ℝ) * (1 / 4 : ℝ) ^ n)
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε ^ 2)
  refine ⟨N, fun n hn ↦ ?_⟩
  set a : ℝ := (2 * (n : ℝ) + 1) * (catalan n : ℝ) * (1 / 4 : ℝ) ^ n
  have ha_nonneg : 0 ≤ a := by positivity
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have h6_lt : 6 < (4 * (n : ℝ) + 6) * ε ^ 2 := by
    have h6N : 6 < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ hε2_pos).mp hN
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h4n_pos : 0 < 4 * (n : ℝ) + 6 := by positivity
  have hsq_lt : a ^ 2 < ε ^ 2 := by
    have h1 : (4 * (n : ℝ) + 6) * a ^ 2 < (4 * (n : ℝ) + 6) * ε ^ 2 :=
      (mul_sq_catalan_one_fourth_le_six n).trans_lt h6_lt
    exact lt_of_mul_lt_mul_left h1 h4n_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ha_nonneg]
  nlinarith

/-- At the critical radius `1 / 4`, the Catalan series `∑ C_n * (1 / 4) ^ n` has sum `2`. -/
theorem hasSum_catalan_mul_one_fourth_pow :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * (1 / 4 : ℝ) ^ n) 2 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity),
    ← Filter.tendsto_add_atTop_iff_nat 1]
  simp only [Nat.sum_range_catalan_mul_one_fourth_pow]
  simpa using tendsto_const_nhds.sub tendsto_mul_catalan_mul_one_fourth_pow

/-- The Catalan series `n ↦ C_n * (1 / 4) ^ n` is summable at the boundary radius `1 / 4`. -/
theorem summable_catalan_mul_one_fourth_pow :
    Summable (fun n : ℕ ↦ (catalan n : ℝ) * (1 / 4 : ℝ) ^ n) :=
  hasSum_catalan_mul_one_fourth_pow.summable

/-- The infinite sum `∑' n, C_n * (1 / 4) ^ n` equals `2`. -/
theorem tsum_catalan_mul_one_fourth_pow :
    (∑' n : ℕ, (catalan n : ℝ) * (1 / 4 : ℝ) ^ n) = 2 :=
  hasSum_catalan_mul_one_fourth_pow.tsum_eq

end Real

/-! ### Catalan Series Boundary Evaluation, Closed Form, and Shifted Sandwich Radius -/

namespace PowerSeries

/-- Evaluating the real Catalan generating series `catalanSeries.map (Nat.castRingHom ℝ)` at its
critical point `1 / 4` yields `2`. -/
theorem evalAt_catalanSeries_one_fourth_real :
    (catalanSeries.map (Nat.castRingHom ℝ)).evalAt (1 / 4 : ℝ) = 2 := by
  rw [evalAt_def]
  simpa using Real.tsum_catalan_mul_one_fourth_pow

/-- Evaluating `PowerSeries.catalanSeries : ℕ⟦X⟧` directly at `1 / 4 : ℝ` yields `2`. -/
theorem evalAt_catalanSeries_nat_one_fourth_real :
    catalanSeries.evalAt (1 / 4 : ℝ) = 2 := by
  rw [evalAt_def]
  simpa [nsmul_eq_mul] using Real.tsum_catalan_mul_one_fourth_pow

/-- Evaluating the complex Catalan generating series `catalanSeries.map (Nat.castRingHom ℂ)` at
`1 / 4 : ℂ` via `PowerSeries.evalSeries` yields `2`. -/
theorem evalSeries_catalanSeries_one_fourth_complex :
    (catalanSeries.map (Nat.castRingHom ℂ)).evalSeries (1 / 4 : ℂ) = 2 := by
  rw [evalSeries_def]
  have hterm : (fun n : ℕ ↦ coeff n (catalanSeries.map (Nat.castRingHom ℂ)) * (1 / 4 : ℂ) ^ n) =
      fun n : ℕ ↦ (((catalan n : ℝ) * (1 / 4 : ℝ) ^ n : ℝ) : ℂ) := by
    ext n
    simp
  rw [hterm, ← Complex.ofReal_tsum, Real.tsum_catalan_mul_one_fourth_pow]
  norm_num

/-- Closed-form quadratic evaluation of the real Catalan generating series on `(0, 1 / 4)`:
`(catalanSeries.map (Nat.castRingHom ℝ)).evalAt x = (1 - √(1 - 4 * x)) / (2 * x)`. -/
theorem evalAt_catalanSeries_real_eq_div_sqrt {x : ℝ} (hx0 : 0 < x) (hx : x < 1 / 4) :
    (catalanSeries.map (Nat.castRingHom ℝ)).evalAt x = (1 - Real.sqrt (1 - 4 * x)) / (2 * x) := by
  have hnorm : ‖x‖ < 4⁻¹ := by
    rw [Real.norm_of_nonneg hx0.le]
    linarith
  set c : ℝ := ∑' n : ℕ, (catalan n : ℝ) * x ^ n
  have heval : (catalanSeries.map (Nat.castRingHom ℝ)).evalAt x = c := by
    rw [evalAt_def]
    simp [c]
  have hq : c ^ 2 * x + 1 = c := TauCeti.tsum_catalan_mul_pow_sq_mul_add_one hnorm
  have hsum_x : Summable (fun n : ℕ ↦ (catalan n : ℝ) * x ^ n) :=
    (TauCeti.summable_norm_catalan_mul_pow hnorm).of_norm
  have hc_le : c ≤ 2 :=
    hasSum_le (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx.le n)
      (Nat.cast_nonneg _)) hsum_x.hasSum Real.hasSum_catalan_mul_one_fourth_pow
  have hpos : 0 ≤ 1 - 2 * x * c := by nlinarith
  have hsq : (1 - 2 * x * c) ^ 2 = 1 - 4 * x := by
    calc
      (1 - 2 * x * c) ^ 2 = 1 - 4 * x * (c - c ^ 2 * x) := by ring
      _ = 1 - 4 * x := by rw [show c - c ^ 2 * x = 1 by linarith [hq]]; ring
  have hsqrt : Real.sqrt (1 - 4 * x) = 1 - 2 * x * c := by
    rw [← hsq, Real.sqrt_sq hpos]
  rw [heval, eq_div_iff (by positivity : 2 * x ≠ 0)]
  linarith [hsqrt]

/-- Closed-form quadratic evaluation of `PowerSeries.catalanSeries : ℕ⟦X⟧` on `(0, 1 / 4)`. -/
theorem evalAt_catalanSeries_nat_eq_div_sqrt {x : ℝ} (hx0 : 0 < x) (hx : x < 1 / 4) :
    catalanSeries.evalAt x = (1 - Real.sqrt (1 - 4 * x)) / (2 * x) := by
  rw [← evalAt_catalanSeries_real_eq_div_sqrt hx0 hx, evalAt_def, evalAt_def]
  simp [nsmul_eq_mul]

section CatalanSandwich

private lemma ennreal_ofReal_one_fourth : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma nnreal_coe_one_fourth : ((1 / 4 : ℝ≥0) : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    ennreal_ofReal_one_fourth]

private lemma not_summable_catalan_mul_pow_of_one_fourth_lt {s : ℝ} (hs : 1 / 4 < s) :
    ¬ Summable (fun n : ℕ ↦ (catalan n : ℝ) * s ^ n) := by
  intro hsum
  have hs0 : 0 < s := by linarith
  have h4s : 0 < 4 * s - 1 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (4 * s - 1))
  have hN' : 2 < (N : ℝ) * (4 * s - 1) := (div_lt_iff₀ h4s).mp hN
  set u : ℕ → ℝ := fun n ↦ (catalan n : ℝ) * s ^ n
  have hmono : ∀ k : ℕ, u N ≤ u (k + N) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      set m : ℕ := k + N
      have hmN : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_add_left N k)
      have hrec : ((m : ℝ) + 2) * (catalan (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * (catalan m : ℝ) := by
        exact_mod_cast Nat.add_two_mul_catalan_succ m
      have hrel : ((m : ℝ) + 2) * u (m + 1) = (4 * (m : ℝ) + 2) * s * u m := by
        simp only [u]
        calc
          ((m : ℝ) + 2) * ((catalan (m + 1) : ℝ) * s ^ (m + 1))
            = (((m : ℝ) + 2) * (catalan (m + 1) : ℝ)) * (s * s ^ m) := by ring
          _ = (2 * (2 * (m : ℝ) + 1) * (catalan m : ℝ)) * (s * s ^ m) := by rw [hrec]
          _ = (4 * (m : ℝ) + 2) * s * ((catalan m : ℝ) * s ^ m) := by ring
      have hum_nonneg : 0 ≤ u m := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs0.le m)
      have hcoeff_ge : (m : ℝ) + 2 ≤ (4 * (m : ℝ) + 2) * s := by nlinarith
      have hmul_le : ((m : ℝ) + 2) * u m ≤ ((m : ℝ) + 2) * u (m + 1) := by
        rw [hrel]
        exact mul_le_mul_of_nonneg_right hcoeff_ge hum_nonneg
      have hsucc : k + 1 + N = m + 1 := by omega
      rw [hsucc]
      exact le_of_mul_le_mul_left hmul_le (by positivity : (0 : ℝ) < (m : ℝ) + 2)
  have htend : Filter.Tendsto (fun k : ℕ ↦ u (k + N)) Filter.atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero.comp (Filter.tendsto_add_atTop_nat N)
  have huN_le : u N ≤ 0 := ge_of_tendsto' htend hmono
  have hcat_pos : 0 < catalan N := by
    have h4 : 0 < 4 ^ N := by positivity
    have hle := Nat.four_pow_le_mul_catalan N
    exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hle
  have huN_pos : 0 < u N := mul_pos (Nat.cast_pos.mpr hcat_pos) (pow_pos hs0 N)
  exact huN_pos.not_ge huN_le

/-- If `f : ℝ⟦X⟧` has nonnegative coefficients bounded by `K * C_n`, then `f` is summable at the
critical Catalan point `1 / 4`. -/
theorem summable_coeff_mul_one_fourth_pow_of_le_mul_catalan {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {K : ℝ} (hK : ∀ n : ℕ, coeff n f ≤ K * (catalan n : ℝ)) :
    Summable (fun n : ℕ ↦ coeff n f * (1 / 4 : ℝ) ^ n) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (coeff_nonneg f n) (by positivity))
    (fun n ↦ ?_) (Real.summable_catalan_mul_one_fourth_pow.mul_left K)
  calc
    coeff n f * (1 / 4 : ℝ) ^ n ≤ (K * (catalan n : ℝ)) * (1 / 4 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (hK n) (by positivity)
    _ = K * ((catalan n : ℝ) * (1 / 4 : ℝ) ^ n) := mul_assoc _ _ _

/-- If `f : ℝ⟦X⟧` has nonnegative coefficients bounded by `K * C_n`, then
`f.evalAt (1 / 4) ≤ 2 * K`. -/
theorem evalAt_one_fourth_le_two_mul_of_coeff_le_mul_catalan {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {K : ℝ} (hK : ∀ n : ℕ, coeff n f ≤ K * (catalan n : ℝ)) :
    f.evalAt (1 / 4 : ℝ) ≤ 2 * K := by
  have hs := summable_coeff_mul_one_fourth_pow_of_le_mul_catalan hK
  have hval : f.evalAt (1 / 4 : ℝ) = ∑' n : ℕ, coeff n f * (1 / 4 : ℝ) ^ n := by
    rw [evalAt_def]
    simp
  rw [hval, mul_comm (2 : ℝ) K]
  exact hasSum_le (fun n ↦ by
      calc
        coeff n f * (1 / 4 : ℝ) ^ n ≤ (K * (catalan n : ℝ)) * (1 / 4 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (hK n) (by positivity)
        _ = K * ((catalan n : ℝ) * (1 / 4 : ℝ) ^ n) := mul_assoc _ _ _)
    hs.hasSum (Real.hasSum_catalan_mul_one_fourth_pow.mul_left K)

/-- If `f : ℝ⟦X⟧` has nonnegative coefficients bounded by `K * C_n`, then `1 / 4 ≤ f.radius`. -/
theorem one_fourth_le_radius_of_coeff_le_mul_catalan {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {K : ℝ} (hK : ∀ n : ℕ, coeff n f ≤ K * (catalan n : ℝ)) :
    (1 / 4 : ℝ≥0∞) ≤ f.radius := by
  have hK0 : 0 ≤ K := by
    have h0 := (coeff_nonneg f 0).trans (hK 0)
    simpa [catalan_zero] using h0
  rw [← nnreal_coe_one_fourth]
  refine le_radius_of_bound K fun n ↦ ?_
  rw [Real.norm_of_nonneg (coeff_nonneg f n), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hcat4 : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast Nat.catalan_le_four_pow n
  calc
    coeff n f * (1 / 4 : ℝ) ^ n ≤ (K * (catalan n : ℝ)) * (1 / 4 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (hK n) (by positivity)
    _ ≤ (K * (4 : ℝ) ^ n) * (1 / 4 : ℝ) ^ n := by gcongr
    _ = K * ((4 : ℝ) * (1 / 4 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = K := by norm_num

/-- If `f : ℝ⟦X⟧` has nonnegative coefficients dominating a shifted Catalan sequence
`C_n ≤ coeff (n + d) f`, then `f.radius ≤ 1 / 4`. -/
theorem radius_le_one_fourth_of_catalan_le_coeff_add {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {d : ℕ} (hd : ∀ n : ℕ, (catalan n : ℝ) ≤ coeff (n + d) f) :
    f.radius ≤ 1 / 4 := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨r, h4r, hrf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hr_pos : (0 : ℝ) < r := by
    have hr0 : (0 : ℝ≥0∞) < r := (by norm_num : (0 : ℝ≥0∞) < 1 / 4).trans h4r
    exact_mod_cast hr0
  have hr_gt : (1 / 4 : ℝ) < (r : ℝ) := by
    rw [← ennreal_ofReal_one_fourth, ← ENNReal.ofReal_coe_nnreal] at h4r
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp h4r
  obtain ⟨s, h4s, hsr⟩ := exists_between hr_gt
  have hs0 : 0 < s := by linarith
  have hrestr : f.IsRestricted (r : ℝ) := isRestricted_of_lt_radius (by simpa using hrf)
  have habs : |s| < |(r : ℝ)| := by
    rw [abs_of_pos hs0, abs_of_pos (hs0.trans hsr)]
    exact hsr
  have hsum_f : Summable (fun m : ℕ ↦ ‖coeff m f‖ * s ^ m) :=
    hrestr.summable_norm_coeff_mul_pow habs
  have hsum_shift : Summable (fun n : ℕ ↦ ‖coeff (n + d) f‖ * s ^ n) := by
    have hs_pow : s ^ d ≠ 0 := pow_ne_zero d hs0.ne'
    refine (((summable_nat_add_iff d).mpr hsum_f).mul_right (s ^ d)⁻¹).congr fun n ↦ ?_
    rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hs_pow, mul_one]
  refine not_summable_catalan_mul_pow_of_one_fourth_lt h4s ?_
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs0.le n))
    (fun n ↦ ?_) hsum_shift
  rw [Real.norm_of_nonneg (coeff_nonneg f (n + d))]
  exact mul_le_mul_of_nonneg_right (hd n) (pow_nonneg hs0.le n)

/-- **Shifted Catalan sandwich radius theorem** (`ℝ≥0∞` literal form): if `f : ℝ⟦X⟧` has
nonnegative coefficients, is bounded above by a constant multiple of the Catalan numbers, and
dominates the Catalan numbers up to an index shift `d`, then `f.radius = 1 / 4`. -/
theorem radius_eq_one_fourth_of_catalan_sandwich {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    (h_ub : ∃ K : ℝ, ∀ n : ℕ, coeff n f ≤ K * (catalan n : ℝ))
    (h_lb : ∃ d : ℕ, ∀ n : ℕ, (catalan n : ℝ) ≤ coeff (n + d) f) :
    f.radius = 1 / 4 := by
  obtain ⟨K, hK⟩ := h_ub
  obtain ⟨d, hd⟩ := h_lb
  exact le_antisymm (radius_le_one_fourth_of_catalan_le_coeff_add hd)
    (one_fourth_le_radius_of_coeff_le_mul_catalan hK)

/-- **Shifted Catalan sandwich radius theorem** (`ENNReal.ofReal` form): under the Catalan sandwich
hypotheses, `f.radius = ENNReal.ofReal (1 / 4)`. -/
theorem radius_eq_ofReal_one_fourth_of_catalan_sandwich {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    (h_ub : ∃ K : ℝ, ∀ n : ℕ, coeff n f ≤ K * (catalan n : ℝ))
    (h_lb : ∃ d : ℕ, ∀ n : ℕ, (catalan n : ℝ) ≤ coeff (n + d) f) :
    f.radius = ENNReal.ofReal (1 / 4) := by
  rw [ennreal_ofReal_one_fourth]
  exact radius_eq_one_fourth_of_catalan_sandwich h_ub h_lb

/-- Under the Catalan sandwich hypotheses on `f : ℝ⟦X⟧`, the complexification
`f.map (algebraMap ℝ ℂ)` has radius `1 / 4`. -/
theorem radius_map_complex_eq_one_fourth_of_catalan_sandwich {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    (h_ub : ∃ K : ℝ, ∀ n : ℕ, coeff n f ≤ K * (catalan n : ℝ))
    (h_lb : ∃ d : ℕ, ∀ n : ℕ, (catalan n : ℝ) ≤ coeff (n + d) f) :
    (f.map (algebraMap ℝ ℂ)).radius = 1 / 4 := by
  rw [radius_map (algebraMap ℝ ℂ) Complex.norm_real]
  exact radius_eq_one_fourth_of_catalan_sandwich h_ub h_lb

/-- Under the Catalan sandwich hypotheses on `f : ℝ⟦X⟧`, the complexification
`f.map (algebraMap ℝ ℂ)` has convergence radius `1 / 4`. -/
theorem hasConvergenceRadius_map_complex_of_catalan_sandwich {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    (h_ub : ∃ K : ℝ, ∀ n : ℕ, coeff n f ≤ K * (catalan n : ℝ))
    (h_lb : ∃ d : ℕ, ∀ n : ℕ, (catalan n : ℝ) ≤ coeff (n + d) f) :
    (f.map (algebraMap ℝ ℂ)).HasConvergenceRadius (1 / 4) := by
  rw [hasConvergenceRadius_iff_radius_eq]
  refine ⟨by norm_num, ?_⟩
  rw [radius_map (algebraMap ℝ ℂ) Complex.norm_real]
  exact radius_eq_ofReal_one_fourth_of_catalan_sandwich h_ub h_lb

private lemma catalanSeries_map_real_map_complex :
    (catalanSeries.map (Nat.castRingHom ℝ)).map (algebraMap ℝ ℂ) =
      catalanSeries.map (Nat.castRingHom ℂ) := by
  ext n
  simp

/-- The real Catalan generating series has convergence radius `1 / 4`. -/
theorem radius_catalanSeries_real :
    (catalanSeries.map (Nat.castRingHom ℝ)).radius = 1 / 4 :=
  radius_eq_one_fourth_of_catalan_sandwich
    ⟨1, fun n ↦ by simp⟩ ⟨0, fun n ↦ by simp⟩

/-- The real Catalan generating series has convergence radius `ENNReal.ofReal (1 / 4)`. -/
theorem radius_catalanSeries_real_eq_ofReal :
    (catalanSeries.map (Nat.castRingHom ℝ)).radius = ENNReal.ofReal (1 / 4) := by
  rw [ennreal_ofReal_one_fourth]
  exact radius_catalanSeries_real

/-- The complex Catalan generating series has convergence radius `1 / 4` in `ℝ≥0∞`. -/
theorem radius_catalanSeries_complex :
    (catalanSeries.map (Nat.castRingHom ℂ)).radius = 1 / 4 := by
  rw [← catalanSeries_map_real_map_complex]
  exact radius_map_complex_eq_one_fourth_of_catalan_sandwich
    ⟨1, fun n ↦ by simp⟩ ⟨0, fun n ↦ by simp⟩

/-- The complex Catalan generating series satisfies `HasConvergenceRadius · (1 / 4)`. -/
theorem hasConvergenceRadius_catalanSeries :
    (catalanSeries.map (Nat.castRingHom ℂ)).HasConvergenceRadius (1 / 4) := by
  rw [← catalanSeries_map_real_map_complex]
  exact hasConvergenceRadius_map_complex_of_catalan_sandwich
    ⟨1, fun n ↦ by simp⟩ ⟨0, fun n ↦ by simp⟩

end CatalanSandwich

/-! ### Vivanti–Pringsheim Boundary-Boundedness and Boundary-Summability Irrationality -/

section BoundaryIrrationality

/-- **Vivanti–Pringsheim boundary-boundedness irrationality theorem** (complexified form): if
`f : ℝ⟦X⟧` has nonnegative coefficients, finite positive radius of convergence
`f.radius = ENNReal.ofReal R` (`0 < R`), and `f.evalAt` is bounded above on `(0, R)`, then its
complexification `f.map (algebraMap ℝ ℂ)` is not rational. -/
theorem not_isRational_map_complex_of_hasNonnegCoeffs_of_bddAbove_Ioo
    {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {R : ℝ} (hR : 0 < R) (hrad : f.radius = ENNReal.ofReal R)
    (hbdd : ∃ M : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) R, f.evalAt x ≤ M) :
    ¬ (f.map (algebraMap ℝ ℂ)).IsRational := by
  classical
  set fc : ℂ⟦X⟧ := f.map (algebraMap ℝ ℂ)
  have hfc_rad : fc.HasConvergenceRadius R := by
    rw [hasConvergenceRadius_iff_radius_eq]
    exact ⟨hR, by rw [radius_map (algebraMap ℝ ℂ) Complex.norm_real, hrad]⟩
  have hf_disc : f.OnOpenDisc R := onOpenDisc_map_ofReal_iff.mp hfc_rad.onOpenDisc
  intro hrat
  obtain ⟨P₀, Q₀, hQ₀, hmul₀⟩ := isRational_def.mp hrat
  set d : ℂ[X] := EuclideanDomain.gcd P₀ Q₀
  obtain ⟨P, hP⟩ : d ∣ P₀ := EuclideanDomain.gcd_dvd_left P₀ Q₀
  obtain ⟨Q, hQ⟩ : d ∣ Q₀ := EuclideanDomain.gcd_dvd_right P₀ Q₀
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, zero_mul] at hQ
    exact hQ₀ hQ
  have hbezout : P * EuclideanDomain.gcdA P₀ Q₀ + Q * EuclideanDomain.gcdB P₀ Q₀ = 1 := by
    apply mul_left_cancel₀ hd_ne
    calc
      d * (P * EuclideanDomain.gcdA P₀ Q₀ + Q * EuclideanDomain.gcdB P₀ Q₀)
        = (d * P) * EuclideanDomain.gcdA P₀ Q₀ + (d * Q) * EuclideanDomain.gcdB P₀ Q₀ := by ring
      _ = P₀ * EuclideanDomain.gcdA P₀ Q₀ + Q₀ * EuclideanDomain.gcdB P₀ Q₀ := by rw [← hP, ← hQ]
      _ = d * 1 := by rw [mul_one, ← EuclideanDomain.gcd_eq_gcd_ab P₀ Q₀]
  have hd_ps_ne : (d : ℂ⟦X⟧) ≠ 0 := fun hd0 ↦
    hd_ne (Polynomial.coe_injective ℂ (by simpa using hd0))
  have hmul : (Q : ℂ⟦X⟧) * fc = (P : ℂ⟦X⟧) := by
    apply mul_left_cancel₀ hd_ps_ne
    calc
      (d : ℂ⟦X⟧) * ((Q : ℂ⟦X⟧) * fc) = ((d * Q : ℂ[X]) : ℂ⟦X⟧) * fc := by
        rw [Polynomial.coe_mul, mul_assoc]
      _ = (Q₀ : ℂ⟦X⟧) * fc := by rw [← hQ]
      _ = (P₀ : ℂ⟦X⟧) := hmul₀
      _ = (d : ℂ⟦X⟧) * (P : ℂ⟦X⟧) := by rw [hP, Polynomial.coe_mul]
  have hrel_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) R,
      Q.eval (x : ℂ) * ((f.evalAt x : ℝ) : ℂ) = P.eval (x : ℂ) := by
    intro x hx
    have hx_norm : ‖(x : ℂ)‖ < R := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      exact hx.2
    have heq := hfc_rad.evalSeries_eq_of_poly_mul hmul hx_norm
    rwa [evalSeries_eq_evalAt, evalAt_map_algebraMap, evalAt_complex_ofReal] at heq
  have hQ_ne_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) R, Q.eval (x : ℂ) ≠ 0 := by
    intro x hx hQx
    have hPx : P.eval (x : ℂ) = 0 := by
      have h := hrel_Ioo x hx
      rw [hQx, zero_mul] at h
      exact h.symm
    have h1 := congrArg (Polynomial.eval (x : ℂ)) hbezout
    simp [hPx, hQx] at h1
  have hQR : Q.eval (R : ℂ) = 0 := by
    by_contra hQR_ne
    have hp_an : AnalyticAt ℂ (fun z ↦ P.eval z) (R : ℂ) :=
      AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P (R : ℂ) trivial
    have hq_an : AnalyticAt ℂ (fun z ↦ Q.eval z) (R : ℂ) :=
      AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q (R : ℂ) trivial
    refine not_exists_analyticAt_radius_of_hasNonnegCoeffs hR hrad
      ⟨fun z ↦ P.eval z / Q.eval z, hp_an.div hq_an hQR_ne, fun x hx ↦ ?_⟩
    exact (div_eq_iff (hQ_ne_Ioo x hx)).mpr (by rw [mul_comm]; exact (hrel_Ioo x hx).symm)
  obtain ⟨M, hM⟩ := hbdd
  set B : ℝ := max M 0
  have hB0 : 0 ≤ B := le_max_right M 0
  have hIoo_mem : Set.Ioo (0 : ℝ) R ∈ 𝓝[<] R :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hR)) self_mem_nhdsWithin
  have hev_bound : ∀ᶠ x : ℝ in 𝓝[<] R, ‖P.eval (x : ℂ)‖ ≤ ‖Q.eval (x : ℂ)‖ * B := by
    filter_upwards [hIoo_mem] with x hx
    have hf0 : 0 ≤ f.evalAt x := evalAt_nonneg hf_disc hx.1.le hx.2
    have hfB : f.evalAt x ≤ B := (hM x hx).trans (le_max_left M 0)
    rw [← hrel_Ioo x hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hf0]
    exact mul_le_mul_of_nonneg_left hfB (norm_nonneg _)
  have htend_P : Filter.Tendsto (fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) (𝓝[<] R) (𝓝 ‖P.eval (R : ℂ)‖) := by
    have hcont : Continuous (fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) :=
      continuous_norm.comp (P.continuous.comp Complex.continuous_ofReal)
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend_Q : Filter.Tendsto (fun x : ℝ ↦ ‖Q.eval (x : ℂ)‖ * B) (𝓝[<] R) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ ‖Q.eval (x : ℂ)‖ * B) :=
      (continuous_norm.comp (Q.continuous.comp Complex.continuous_ofReal)).mul continuous_const
    have hlim := hcont.continuousAt (x := R)
    simpa [hQR] using hlim.tendsto.mono_left nhdsWithin_le_nhds
  have hPR_le : ‖P.eval (R : ℂ)‖ ≤ 0 := le_of_tendsto_of_tendsto htend_P htend_Q hev_bound
  have hPR : P.eval (R : ℂ) = 0 := norm_le_zero_iff.mp hPR_le
  have h1 := congrArg (Polynomial.eval (R : ℂ)) hbezout
  simp [hPR, hQR] at h1

/-- **Vivanti–Pringsheim boundary-boundedness irrationality theorem** (real form): if `f : ℝ⟦X⟧`
has nonnegative coefficients, finite positive radius of convergence `f.radius = ENNReal.ofReal R`
(`0 < R`), and `f.evalAt` is bounded above on `(0, R)`, then `f` is not rational over `ℝ`. -/
theorem not_isRational_of_hasNonnegCoeffs_of_bddAbove_Ioo
    {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {R : ℝ} (hR : 0 < R) (hrad : f.radius = ENNReal.ofReal R)
    (hbdd : ∃ M : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) R, f.evalAt x ≤ M) :
    ¬ f.IsRational := fun hf ↦
  not_isRational_map_complex_of_hasNonnegCoeffs_of_bddAbove_Ioo hR hrad hbdd
    (hf.map (algebraMap ℝ ℂ))

/-- If `f : ℝ⟦X⟧` has nonnegative coefficients, lies on the open disc of radius `R`, and is
summable at the boundary point `R`, then `f.evalAt x ≤ f.evalAt R` for every `0 ≤ x < R`. -/
theorem evalAt_le_evalAt_of_hasNonnegCoeffs_of_summable
    {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {R : ℝ} (hf : f.OnOpenDisc R)
    (hsum : Summable fun n : ℕ ↦ coeff n f * R ^ n) {x : ℝ} (hx0 : 0 ≤ x) (hxR : x < R) :
    f.evalAt x ≤ f.evalAt R := by
  have hx_norm : ‖x‖ < R := by rwa [Real.norm_of_nonneg hx0]
  have hsum_R : HasSum (fun n : ℕ ↦ coeff n f • R ^ n) (f.evalAt R) := by
    rw [evalAt_def]
    simpa [smul_eq_mul] using hsum.hasSum
  exact hasSum_le (fun n ↦ smul_le_smul_of_nonneg_left (pow_le_pow_left₀ hx0 hxR.le n)
    (coeff_nonneg f n)) (hf.hasSum_evalAt hx_norm) hsum_R

/-- **Vivanti–Pringsheim boundary-convergence irrationality theorem** (complexified form): if
`f : ℝ⟦X⟧` has nonnegative coefficients, finite positive convergence radius
`f.radius = ENNReal.ofReal R` (`0 < R`), and converges at `R` (`Summable (n ↦ coeff n f * R ^ n)`),
then `f.map (algebraMap ℝ ℂ)` is not rational. -/
theorem not_isRational_map_complex_of_hasNonnegCoeffs_of_summable_radius
    {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {R : ℝ} (hR : 0 < R) (hrad : f.radius = ENNReal.ofReal R)
    (hsum : Summable fun n : ℕ ↦ coeff n f * R ^ n) :
    ¬ (f.map (algebraMap ℝ ℂ)).IsRational := by
  have hfc_rad : (f.map (algebraMap ℝ ℂ)).HasConvergenceRadius R := by
    rw [hasConvergenceRadius_iff_radius_eq]
    exact ⟨hR, by rw [radius_map (algebraMap ℝ ℂ) Complex.norm_real, hrad]⟩
  have hf_disc : f.OnOpenDisc R := onOpenDisc_map_ofReal_iff.mp hfc_rad.onOpenDisc
  exact not_isRational_map_complex_of_hasNonnegCoeffs_of_bddAbove_Ioo hR hrad
    ⟨f.evalAt R, fun x hx ↦ evalAt_le_evalAt_of_hasNonnegCoeffs_of_summable hf_disc hsum
      hx.1.le hx.2⟩

/-- **Vivanti–Pringsheim boundary-convergence irrationality theorem** (real form): if `f : ℝ⟦X⟧`
has nonnegative coefficients, finite positive convergence radius `f.radius = ENNReal.ofReal R`
(`0 < R`), and converges at `R`, then `f` is not rational over `ℝ`. -/
theorem not_isRational_of_hasNonnegCoeffs_of_summable_radius
    {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {R : ℝ} (hR : 0 < R) (hrad : f.radius = ENNReal.ofReal R)
    (hsum : Summable fun n : ℕ ↦ coeff n f * R ^ n) :
    ¬ f.IsRational := fun hf ↦
  not_isRational_map_complex_of_hasNonnegCoeffs_of_summable_radius hR hrad hsum
    (hf.map (algebraMap ℝ ℂ))

/-- **Catalan-sandwich irrationality theorem** (complexified form): any `f : ℝ⟦X⟧` with nonnegative
coefficients sandwiched between a shifted Catalan lower bound and a scalar Catalan upper bound has
irrational complexification `f.map (algebraMap ℝ ℂ)`. -/
theorem not_isRational_of_catalan_sandwich_complex {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    (h_ub : ∃ K : ℝ, ∀ n : ℕ, coeff n f ≤ K * (catalan n : ℝ))
    (h_lb : ∃ d : ℕ, ∀ n : ℕ, (catalan n : ℝ) ≤ coeff (n + d) f) :
    ¬ (f.map (algebraMap ℝ ℂ)).IsRational := by
  have hrad := radius_eq_ofReal_one_fourth_of_catalan_sandwich h_ub h_lb
  obtain ⟨K, hK⟩ := h_ub
  exact not_isRational_map_complex_of_hasNonnegCoeffs_of_summable_radius (by norm_num) hrad
    (summable_coeff_mul_one_fourth_pow_of_le_mul_catalan hK)

/-- **Catalan-sandwich irrationality theorem** (real form): any `f : ℝ⟦X⟧` with nonnegative
coefficients sandwiched between a shifted Catalan lower bound and a scalar Catalan upper bound is
not rational over `ℝ`. -/
theorem not_isRational_of_catalan_sandwich_real {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    (h_ub : ∃ K : ℝ, ∀ n : ℕ, coeff n f ≤ K * (catalan n : ℝ))
    (h_lb : ∃ d : ℕ, ∀ n : ℕ, (catalan n : ℝ) ≤ coeff (n + d) f) :
    ¬ f.IsRational := fun hf ↦
  not_isRational_of_catalan_sandwich_complex h_ub h_lb (hf.map (algebraMap ℝ ℂ))

/-! ### Irrationality of the Catalan Series and Hypothesis-Sharpness Witnesses -/

/-- The complex Catalan generating series `catalanSeries.map (Nat.castRingHom ℂ)` is not
rational. -/
theorem not_isRational_catalanSeries_complex :
    ¬ (catalanSeries.map (Nat.castRingHom ℂ)).IsRational := by
  rw [← catalanSeries_map_real_map_complex]
  exact not_isRational_of_catalan_sandwich_complex
    ⟨1, fun n ↦ by simp⟩ ⟨0, fun n ↦ by simp⟩

/-- The real Catalan generating series `catalanSeries.map (Nat.castRingHom ℝ)` is not rational. -/
theorem not_isRational_catalanSeries_real :
    ¬ (catalanSeries.map (Nat.castRingHom ℝ)).IsRational :=
  not_isRational_of_catalan_sandwich_real ⟨1, fun n ↦ by simp⟩ ⟨0, fun n ↦ by simp⟩

/-- The rational Catalan generating series `catalanSeries.map (Nat.castRingHom ℚ)` is not
rational. -/
theorem not_isRational_catalanSeries_rat :
    ¬ (catalanSeries.map (Nat.castRingHom ℚ)).IsRational := by
  intro hrat
  have hmap : (catalanSeries.map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ) =
      catalanSeries.map (Nat.castRingHom ℝ) := by
    ext n
    simp
  exact not_isRational_catalanSeries_real (hmap ▸ hrat.map (algebraMap ℚ ℝ))

/-- The integer Catalan generating series `catalanSeries.map (Nat.castRingHom ℤ)` is not
rational. -/
theorem not_isRational_catalanSeries_int :
    ¬ (catalanSeries.map (Nat.castRingHom ℤ)).IsRational := by
  intro hrat
  have hmap : (catalanSeries.map (Nat.castRingHom ℤ)).map (Int.castRingHom ℝ) =
      catalanSeries.map (Nat.castRingHom ℝ) := by
    ext n
    simp
  exact not_isRational_catalanSeries_real
    (hmap ▸ hrat.map_of_injective Int.cast_injective)

/-- **Hypothesis-sharpness witness 1** (dropping boundary boundedness): the geometric series
`mk 1 : ℝ⟦X⟧` has nonnegative coefficients and finite positive convergence radius `1`, fails to be
bounded above on `(0, 1)`, and *is* rational. -/
theorem sharpness_bddAbove_mk_one :
    HasNonnegCoeffs (mk 1 : ℝ⟦X⟧) ∧
      (mk 1 : ℝ⟦X⟧).radius = ENNReal.ofReal 1 ∧
      (¬ ∃ M : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, (mk 1 : ℝ⟦X⟧).evalAt x ≤ M) ∧
      (mk 1 : ℝ⟦X⟧).IsRational := by
  have hpow : (mk 1 : ℝ⟦X⟧) = mk fun n : ℕ ↦ (1 : ℝ) ^ n := by ext n; simp
  refine ⟨hasNonnegCoeffs_mk_iff.mpr fun _ ↦ zero_le_one, ?_, ?_, ?_⟩
  · rw [hpow, radius_mk_pow (1 : ℝ)]
    simp
  · rintro ⟨M, hM⟩
    set D : ℝ := max M 0 + 2
    have hD_gt_one : 1 < D := by
      have h0 : 0 ≤ max M 0 := le_max_right M 0
      linarith
    have hD_pos : 0 < D := zero_lt_one.trans hD_gt_one
    set x : ℝ := 1 - D⁻¹
    have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hD_gt_one), sub_lt_self 1 (inv_pos.mpr hD_pos)⟩
    have heval : (mk 1 : ℝ⟦X⟧).evalAt x = D := by
      rw [evalAt_def]
      have hterm : (fun n : ℕ ↦ coeff n (mk 1 : ℝ⟦X⟧) • x ^ n) = fun n : ℕ ↦ x ^ n := by
        ext n
        simp
      rw [hterm, (hasSum_geometric_of_lt_one hx_mem.1.le hx_mem.2).tsum_eq]
      simp [x, inv_inv]
    have hle := hM x hx_mem
    rw [heval] at hle
    have hM_le : M ≤ max M 0 := le_max_left M 0
    linarith [hle, hM_le]
  · rw [hpow]
    exact isRational_mk_pow (1 : ℝ)

/-- **Hypothesis-sharpness witness 2** (dropping finiteness of the radius): the polynomial series
`1 + X : ℝ⟦X⟧` has nonnegative coefficients and is summable at `1`, has infinite convergence
radius `⊤`, and *is* rational. -/
theorem sharpness_finite_radius_one_add_X :
    HasNonnegCoeffs (1 + X : ℝ⟦X⟧) ∧
      (Summable fun n : ℕ ↦ coeff n (1 + X : ℝ⟦X⟧) * (1 : ℝ) ^ n) ∧
      (1 + X : ℝ⟦X⟧).radius = ⊤ ∧
      (1 + X : ℝ⟦X⟧).IsRational := by
  refine ⟨inferInstance, ?_, ?_, isRational_one.add isRational_X⟩
  · refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [map_add, coeff_one, coeff_X, ite_eq_right hn.1, ite_eq_right hn.2, add_zero, zero_mul]
  · have hcoe : (1 + X : ℝ⟦X⟧) = ((1 + Polynomial.X : ℝ[X]) : ℝ⟦X⟧) := by simp
    rw [hcoe, radius_coe]

end BoundaryIrrationality

end PowerSeries
