/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Analysis.Complex.BlochBMOA

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Localized Lacunary Bloch Series Outside $\mathrm{BMOA}(\mathbb{H})$

This module proves uniform upper-half-plane bounds and $L^2([0, 1])$ Parseval orthogonality for
general lacunary exponential sums of base $q > 1$, and constructs a one-parameter family
`PaperLib.Complex.lacunaryBlochSeries` ($\varepsilon \ge 0$) of holomorphic functions on the upper
half-plane $\mathbb{H} = \{z \in \mathbb{C} : 0 < \mathrm{Im}\,z\}$ extending continuously to
$\overline{\mathbb{H}}$ with small Bloch norm $\le \varepsilon$, logarithmic boundary-strip growth,
and divergent Carleson tent energy (hence outside $\mathrm{BMOA}(\mathbb{H})$ whenever
$\varepsilon > 0$), formalized under standard Lean axioms.

## Main definitions

* `PaperLib.Complex.lacunaryBlochSeries`: scale-parameterized localized lacunary Bloch series
  $\Phi_\varepsilon$ on $\overline{\mathbb{H}}$.
* `PaperLib.Complex.lacunaryBlochSeriesDeriv`: formal termwise derivative $\Phi_\varepsilon'$ on
  $\overline{\mathbb{H}}$.

## Main results

* `PaperLib.Complex.lacunary_weighted_exp_sum_le`,
  `PaperLib.Complex.lacunary_mul_exp_sum_le`,
  `PaperLib.Complex.lacunary_exp_sum_le_log`: uniform and logarithmic bounds for base-$q$ ($q > 1$)
  lacunary exponential sums.
* `PaperLib.Complex.setLIntegral_Icc_unit_norm_sq_expSum`,
  `PaperLib.Complex.setLIntegral_Icc_unit_norm_sq_lacunarySum`: $L^2([0, 1])$ Parseval identities
  for distinct-frequency exponential sums and base-$q$ ($q > 1$) lacunary sums.
* `PaperLib.Complex.continuousOn_lacunaryBlochSeries`,
  `PaperLib.Complex.continuousOn_lacunaryBlochSeriesDeriv`,
  `PaperLib.Complex.hasDerivAt_lacunaryBlochSeries`: closed-half-plane continuity and
  open-half-plane holomorphicity of $\Phi_\varepsilon$.
* `PaperLib.Complex.im_mul_norm_lacunaryBlochSeriesDeriv_le`: uniform Bloch seminorm bound
  $(\mathrm{Im}\,z)\,\|\Phi_\varepsilon'(z)\| \le \varepsilon$ on $\overline{\mathbb{H}}$.
* `PaperLib.Complex.norm_lacunaryBlochSeries_le_of_im_ge_one`,
  `PaperLib.Complex.norm_lacunaryBlochSeries_le_log_strip`,
  `PaperLib.Complex.norm_exp_lacunaryBlochSeries_le_rpow`: upper-half-plane decay and boundary
  strip estimates.
* `PaperLib.Complex.isBlochUHP_lacunaryBlochSeries`,
  `PaperLib.Complex.not_isBMOAUHP_lacunaryBlochSeries`: membership of $\Phi_\varepsilon$ in
  $\mathcal{B}(\mathbb{H}) \setminus \mathrm{BMOA}(\mathbb{H})$ for $\varepsilon > 0$.

## References

* J. M. Anderson, J. Clunie, and Ch. Pommerenke, *On Bloch functions and normal functions*,
  Journal für die reine und angewandte Mathematik (1974), `doi:10.1515/crll.1974.270.12`.
* Jochen Becker, *Löwnersche Differentialgleichung und quasikonform fortsetzbare schlichte
  Funktionen*, Journal für die reine und angewandte Mathematik (1972),
  `doi:10.1515/crll.1972.255.23`.
* John B. Garnett, *Bounded Analytic Functions*, Springer, New York (2007),
  `doi:10.1007/0-387-49763-3`.
* W. K. Hayman and Ch. Pommerenke, *On Analytic Functions of Bounded Mean Oscillation*, Bulletin of
  the London Mathematical Society (1978), `doi:10.1112/blms/10.2.219`.
* Ch. Pommerenke, *On univalent functions, Bloch functions and VMOA*, Mathematische Annalen (1978),
  `doi:10.1007/bf01351365`.
* Christian Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, Berlin (1992),
  `doi:10.1007/978-3-662-02770-7`.
-/

public section
noncomputable section

open _root_.Complex Filter Finset Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Interval NNReal Real

namespace PaperLib.Complex

/-! ### 1. General Lacunary Exponential Sum Bounds and $L^2([0, 1])$ Orthogonality -/

private lemma exp_neg_le_inv {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 1 / t := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ ht (by linarith [Real.add_one_le_exp t])

private lemma exp_neg_le_two_div_sq {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 2 / t ^ 2 := by
  have h1 : t ^ 2 / 2 ≤ Real.exp t := by
    have h2 := Real.sum_le_exp_of_nonneg ht.le 3
    simp [Finset.sum_range_succ, Nat.factorial] at h2; linarith
  rw [Real.exp_neg, div_eq_mul_inv]
  simpa [div_eq_mul_inv, mul_comm] using inv_anti₀ (by positivity) h1

private lemma sum_Icc_pow_le {q : ℝ} (hq : 1 < q) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, q ^ k ≤ (q / (q - 1)) * q ^ m := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  induction m with
  | zero => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, pow_zero, mul_one]; positivity
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
    linarith [(by field_simp [hq1.ne']; ring :
      (q / (q - 1)) * q ^ m + q ^ m * q = (q / (q - 1)) * (q ^ m * q))]

private lemma sum_Icc_inv_pow_tail {q : ℝ} (hq : 1 < q) (m N : ℕ) :
    ∑ k ∈ Finset.Icc (m + 1) N, (q ^ k)⁻¹ ≤ (q ^ m)⁻¹ / (q - 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hge : ∀ r : ℕ, ∑ k ∈ Finset.Icc (m + 1) (m + r), (q ^ k)⁻¹ =
      ((q ^ m)⁻¹ - (q ^ (m + r))⁻¹) / (q - 1) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
      field_simp [hq0.ne', hq1.ne', pow_ne_zero (m + r) hq0.ne']; ring
  by_cases h : m ≤ N
  · rw [show N = m + (N - m) by omega, hge (N - m), ← show N = m + (N - m) by omega]
    exact div_le_div_of_nonneg_right (by linarith [(by positivity : (0 : ℝ) ≤ (q ^ N)⁻¹)]) hq1.le
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

private lemma sum_Icc_split (m N : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, f k =
      (∑ k ∈ Finset.Icc 1 (min m N), f k) + ∑ k ∈ Finset.Icc (m + 1) N, f k := by
  by_cases hmN : m ≤ N
  · rw [min_eq_left hmN, ← Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
    congr 1; ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  · rw [min_eq_right (by omega), Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ N),
      Finset.sum_empty, add_zero]

/-- Weighted lacunary exponential sum bound for arbitrary lacunary base `q > 1`:
`∑ k ∈ Icc 1 N, (2π q^k y) exp(-2π q^k y) ≤ 3 q / (q - 1)` for `y > 0`. -/
theorem lacunary_weighted_exp_sum_le {q : ℝ} (hq : 1 < q) (N : ℕ) {y : ℝ} (hy : 0 < y) :
    ∑ k ∈ Finset.Icc 1 N, (2 * Real.pi * q ^ k * y) * Real.exp (-(2 * Real.pi * q ^ k * y)) ≤
      3 * q / (q - 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  set α : ℝ := 2 * Real.pi * y; have hα : 0 < α := by positivity
  have htail_bound : ∀ a : ℕ, ∑ k ∈ Finset.Icc (a + 1) N,
      (2 * Real.pi * q ^ k * y) * Real.exp (-(2 * Real.pi * q ^ k * y)) ≤
        2 / (q ^ a * α * (q - 1)) := fun a ↦ by
    calc _ ≤ ∑ k ∈ Finset.Icc (a + 1) N, (2 / α) * (q ^ k)⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          set t : ℝ := 2 * Real.pi * q ^ k * y; have ht : 0 < t := by positivity
          calc t * Real.exp (-t) ≤ t * (2 / t ^ 2) :=
                mul_le_mul_of_nonneg_left (exp_neg_le_two_div_sq ht) ht.le
            _ = (2 / α) * (q ^ k)⁻¹ := by
                rw [show t = α * q ^ k by dsimp [t, α]; ring]; field_simp
      _ = (2 / α) * ∑ k ∈ Finset.Icc (a + 1) N, (q ^ k)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / α) * ((q ^ a)⁻¹ / (q - 1)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_pow_tail hq a N) (by positivity)
      _ = 2 / (q ^ a * α * (q - 1)) := by
          rw [div_mul_div_comm, ← div_eq_mul_inv (2 : ℝ) (q ^ a), div_div]; dsimp [α]; ring
  by_cases hlarge : 1 / q ≤ α
  · have h0 := htail_bound 0; rw [zero_add, pow_zero, one_mul, ← div_div] at h0
    have hdiv : 2 / α ≤ 2 * q :=
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlarge).trans_eq (by field_simp)
    exact h0.trans ((div_le_div_of_nonneg_right (by linarith) hq1.le))
  · push Not at hlarge
    have hex : ∃ m : ℕ, 1 ≤ q ^ m * α := by
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / α) hq
      exact ⟨m, by rw [div_lt_iff₀ hα] at hm; linarith⟩
    classical
    set m₁ : ℕ := Nat.find hex
    have hm₁_spec : 1 ≤ q ^ m₁ * α := Nat.find_spec hex
    have hm₁_pos : 1 ≤ m₁ := by
      by_contra h; rw [show m₁ = 0 by omega, pow_zero, one_mul] at hm₁_spec
      exact absurd hm₁_spec (not_le.mpr (hlarge.trans ((div_lt_one hq0).mpr hq)))
    set m : ℕ := m₁ - 1
    have hm_ge : 1 / q ≤ q ^ m * α := by
      rw [show m₁ = m + 1 by omega, pow_succ] at hm₁_spec; rw [div_le_iff₀ hq0]; linarith
    have hm_lt : q ^ m * α < 1 := by simpa [not_le] using Nat.find_min hex (by omega : m < m₁)
    rw [sum_Icc_split m N]
    have hhead : ∑ k ∈ Finset.Icc 1 (min m N),
        (2 * Real.pi * q ^ k * y) * Real.exp (-(2 * Real.pi * q ^ k * y)) ≤ q / (q - 1) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 m, α * q ^ k := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (min_le_left m N))
              fun _ _ _ ↦ by positivity).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            have hexp1 : Real.exp (-(2 * Real.pi * q ^ k * y)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith [(by positivity : 0 < 2 * Real.pi * q ^ k * y)])
            exact (mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans_eq (by dsimp [α]; ring)
        _ = α * ∑ k ∈ Finset.Icc 1 m, q ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ α * ((q / (q - 1)) * q ^ m) := mul_le_mul_of_nonneg_left (sum_Icc_pow_le hq m) hα.le
        _ ≤ (q / (q - 1)) * 1 := by
            rw [← mul_assoc, mul_comm α, mul_assoc, mul_comm α]
            exact mul_le_mul_of_nonneg_left hm_lt.le (by positivity)
        _ = q / (q - 1) := mul_one _
    have htail : ∑ k ∈ Finset.Icc (m + 1) N,
        (2 * Real.pi * q ^ k * y) * Real.exp (-(2 * Real.pi * q ^ k * y)) ≤ 2 * q / (q - 1) := by
      have hdiv : 2 / (q ^ m * α) ≤ 2 * q :=
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hm_ge).trans_eq (by field_simp)
      refine (htail_bound m).trans ?_
      rw [← div_div]; exact div_le_div_of_nonneg_right hdiv hq1.le
    exact (add_le_add hhead htail).trans_eq (by ring)

/-- Uniform lacunary exponential sum bound for arbitrary lacunary base `q > 1`:
`y * ∑ k ∈ Icc 1 N, exp(-2π q^k y) ≤ 3 / (2π (q - 1))` for `y > 0`. -/
theorem lacunary_mul_exp_sum_le {q : ℝ} (hq : 1 < q) (N : ℕ) {y : ℝ} (hy : 0 < y) :
    y * ∑ k ∈ Finset.Icc 1 N, Real.exp (-(2 * Real.pi * q ^ k * y)) ≤
      3 / (2 * Real.pi * (q - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.Icc 1 N, y * Real.exp (-(2 * Real.pi * q ^ k * y))
      ≤ ∑ k ∈ Finset.Icc 1 N, (1 / (2 * Real.pi * q)) *
          ((2 * Real.pi * q ^ k * y) * Real.exp (-(2 * Real.pi * q ^ k * y))) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hy_le : y ≤ (1 / (2 * Real.pi * q)) * (2 * Real.pi * q ^ k * y) := by
          have hpow : q ≤ q ^ k :=
            (pow_one q).symm.trans_le (pow_le_pow_right₀ hq.le (Finset.mem_Icc.mp hk).1)
          calc y = (1 / (2 * Real.pi * q)) * (2 * Real.pi * q * y) := by
                field_simp [Real.pi_ne_zero, hq0.ne']
            _ ≤ (1 / (2 * Real.pi * q)) * (2 * Real.pi * q ^ k * y) := by gcongr
        exact (mul_le_mul_of_nonneg_right hy_le (Real.exp_pos _).le).trans_eq (by ring)
    _ = (1 / (2 * Real.pi * q)) * ∑ k ∈ Finset.Icc 1 N,
          (2 * Real.pi * q ^ k * y) * Real.exp (-(2 * Real.pi * q ^ k * y)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (2 * Real.pi * q)) * (3 * q / (q - 1)) :=
        mul_le_mul_of_nonneg_left (lacunary_weighted_exp_sum_le hq N hy) (by positivity)
    _ = 3 / (2 * Real.pi * (q - 1)) := by field_simp [Real.pi_ne_zero, hq0.ne']

/-- Logarithmic lacunary exponential sum bound for arbitrary lacunary base `q > 1` and `y > 0`. -/
theorem lacunary_exp_sum_le_log {q : ℝ} (hq : 1 < q) (N : ℕ) {y : ℝ} (hy : 0 < y) :
    ∑ k ∈ Finset.Icc 1 N, Real.exp (-(2 * Real.pi * q ^ k * y)) ≤
      Real.log (max 1 (1 / y)) / Real.log q + q / (2 * Real.pi * (q - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  by_cases hy1 : 1 ≤ y
  · have hsum : ∑ k ∈ Finset.Icc 1 N, Real.exp (-(2 * Real.pi * q ^ k * y)) ≤
        q / (2 * Real.pi * (q - 1)) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 / (2 * Real.pi)) * (q ^ k)⁻¹ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hden : 2 * Real.pi * q ^ k ≤ 2 * Real.pi * q ^ k * y := by
              nlinarith [(by positivity : 0 < 2 * Real.pi * q ^ k)]
            exact (exp_neg_le_inv (by positivity)).trans ((div_le_div_of_nonneg_left zero_le_one
              (by positivity) hden).trans_eq (by rw [div_eq_mul_inv, mul_inv]; ring))
        _ = (1 / (2 * Real.pi)) * ∑ k ∈ Finset.Icc 1 N, (q ^ k)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (2 * Real.pi)) * ((q ^ 0)⁻¹ / (q - 1)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_pow_tail hq 0 N) (by positivity)
        _ ≤ q / (2 * Real.pi * (q - 1)) := by
            rw [pow_zero, inv_one, div_mul_div_comm, one_mul]
            exact div_le_div_of_nonneg_right hq.le (by positivity)
    linarith [div_nonneg (Real.log_nonneg (le_max_left 1 (1 / y))) hlogq.le]
  · push Not at hy1; rw [max_eq_right ((one_le_div hy).mpr hy1.le)]
    classical
    have hex : ∃ r : ℕ, q⁻¹ ^ r < y := exists_pow_lt_of_lt_one hy (inv_lt_one_of_one_lt₀ hq)
    set r₀ := Nat.find hex; have hr₀_spec : q⁻¹ ^ r₀ < y := Nat.find_spec hex
    have hr₀_pos : 1 ≤ r₀ := by
      by_contra h; rw [show r₀ = 0 by omega, pow_zero] at hr₀_spec; linarith
    set m := r₀ - 1
    have hm_le : y ≤ q⁻¹ ^ m := not_lt.mp (Nat.find_min hex (by omega : m < r₀))
    have hqm_le : q ^ m ≤ 1 / y := by
      rw [inv_pow] at hm_le; exact (one_div_le_one_div_of_le hy hm_le).trans_eq' (by field_simp)
    have hm_log : (m : ℝ) ≤ Real.log (1 / y) / Real.log q := by
      rw [le_div_iff₀ hlogq, ← Real.log_pow]; exact Real.log_le_log (by positivity) hqm_le
    rw [sum_Icc_split m N]
    have hhead : ∑ k ∈ Finset.Icc 1 (min m N), Real.exp (-(2 * Real.pi * q ^ k * y)) ≤
        Real.log (1 / y) / Real.log q := by
      calc _ ≤ ∑ _k ∈ Finset.Icc 1 (min m N), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦
            Real.exp_le_one_iff.mpr (by linarith [(by positivity : 0 < 2 * Real.pi * q ^ k * y)])
        _ ≤ m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]; norm_cast; omega
        _ ≤ Real.log (1 / y) / Real.log q := hm_log
    have htail : ∑ k ∈ Finset.Icc (m + 1) N, Real.exp (-(2 * Real.pi * q ^ k * y)) ≤
        q / (2 * Real.pi * (q - 1)) := by
      have hy_gt : q⁻¹ ^ (m + 1) < y := by rwa [show m + 1 = r₀ by omega]
      calc _ ≤ ∑ k ∈ Finset.Icc (m + 1) N, 1 / (2 * Real.pi * q ^ k * y) :=
            Finset.sum_le_sum fun k _ ↦ exp_neg_le_inv (by positivity)
        _ = (1 / (2 * Real.pi * y)) * ∑ k ∈ Finset.Icc (m + 1) N, (q ^ k)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
        _ ≤ (1 / (2 * Real.pi * y)) * ((q ^ m)⁻¹ / (q - 1)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_pow_tail hq m N) (by positivity)
        _ = (q / (2 * Real.pi * (q - 1))) * (q⁻¹ ^ (m + 1) / y) := by
            rw [inv_pow, pow_succ]; field_simp [hy.ne', hq0.ne', hq1.ne']
        _ ≤ q / (2 * Real.pi * (q - 1)) :=
            (mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hy_gt.le hy.le) (by positivity)).trans_eq
              (mul_one _)
    linarith

private lemma integral_exp_int_mul_unit {m : ℤ} (hm : m ≠ 0) :
    ∫ u : ℝ in (0 : ℝ)..1, exp (2 * Real.pi * I * (m : ℂ) * (u : ℂ)) = 0 := by
  set c : ℂ := 2 * Real.pi * I * (m : ℂ)
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero) (by exact_mod_cast hm)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ exp (c * (t : ℂ)) / c) (exp (c * (u : ℂ))) u := fun u _ ↦
    (((hasDerivAt_exp (c * (u : ℂ))).comp u
      (by simpa using (ofRealCLM.hasDerivAt (x := u)).const_mul c)).div_const c).congr_deriv
      (by rw [mul_comm, mul_div_cancel_left₀ _ hc_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_exp.comp (continuous_const.mul continuous_ofReal)).intervalIntegrable 0 1),
    sub_eq_zero]
  congr 1; simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, exp_zero]
  rw [show c = (m : ℂ) * (2 * Real.pi * I) by dsimp [c]; ring, exp_int_mul_two_pi_mul_I]

/-- $L^2([0, 1])$ Parseval identity for finite exponential sums with distinct integer
frequencies. -/
theorem setLIntegral_Icc_unit_norm_sq_expSum {ι : Type*} (S : Finset ι)
    (freq : ι → ℤ) (hfreq : Set.InjOn freq S) (a : ι → ℂ) :
    ∫⁻ u in Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal
        (‖∑ k ∈ S, a k * exp (2 * Real.pi * I * (freq k : ℂ) * (u : ℂ))‖ ^ 2) =
      ENNReal.ofReal (∑ k ∈ S, ‖a k‖ ^ 2) := by
  set e : ι → ℝ → ℂ := fun k u ↦ exp (2 * Real.pi * I * (freq k : ℂ) * (u : ℂ))
  rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
  have hcont : Continuous (fun u : ℝ ↦ ‖∑ k ∈ S, a k * e k u‖ ^ 2) := by dsimp [e]; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.intervalIntegrable 0 1).1
    (ae_of_all _ fun _ ↦ sq_nonneg _), ← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  have hre : ∀ u : ℝ, ((‖∑ k ∈ S, a k * e k u‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ S, ∑ j ∈ S, a k * conj (a j) * (e k u * conj (e j u)) := fun u ↦ by
    rw [← normSq_eq_norm_sq, normSq_eq_conj_mul_self, map_sum, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
  have hprod : ∀ k j : ι, ∀ u : ℝ, e k u * conj (e j u) =
      exp (2 * Real.pi * I * ((freq k - freq j : ℤ) : ℂ) * (u : ℂ)) := fun k j u ↦ by
    dsimp [e]; rw [← exp_conj, ← exp_add]; congr 1
    simp only [map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast]; push_cast; ring
  have hterm : ∀ k ∈ S, ∀ j ∈ S,
      ∫ u in (0 : ℝ)..1, a k * conj (a j) * (e k u * conj (e j u)) =
        if freq k = freq j then ((‖a k‖ ^ 2 : ℝ) : ℂ) else 0 := fun k hk j hj ↦ by
    rw [intervalIntegral.integral_const_mul]
    by_cases hkj : freq k = freq j
    · simp only [hkj, ↓reduceIte]; have hk_eq : k = j := hfreq hk hj hkj; subst hk_eq
      simp_rw [show ∀ u : ℝ, e k u * conj (e k u) = 1 from fun u ↦ by rw [hprod]; simp]
      rw [intervalIntegral.integral_const, sub_zero, one_smul, mul_one,
        ← normSq_eq_norm_sq, normSq_eq_conj_mul_self]; ring
    · simp only [hkj, ↓reduceIte]; simp_rw [hprod]
      rw [integral_exp_int_mul_unit (sub_ne_zero.mpr hkj), mul_zero]
  have hint : ∀ k ∈ S, ∀ j ∈ S, IntervalIntegrable
      (fun u : ℝ ↦ a k * conj (a j) * (e k u * conj (e j u))) volume 0 1 := fun k _ j _ ↦
    (continuous_const.mul (by
      simp_rw [hprod]
      exact continuous_exp.comp (continuous_const.mul continuous_ofReal))).intervalIntegrable 0 1
  apply ofReal_injective; rw [← intervalIntegral.integral_ofReal]; simp_rw [hre]
  rw [intervalIntegral.integral_finsetSum (fun k hk ↦ by
    convert IntervalIntegrable.sum S fun j hj ↦ hint k hk j hj using 1
    ext u; simp [Finset.sum_apply])]
  trans ∑ k ∈ S, ∑ j ∈ S, ∫ u in (0 : ℝ)..1, a k * conj (a j) * (e k u * conj (e j u))
  · exact Finset.sum_congr rfl fun k hk ↦
      intervalIntegral.integral_finsetSum fun j hj ↦ hint k hk j hj
  · trans ∑ k ∈ S, ((‖a k‖ ^ 2 : ℝ) : ℂ)
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.sum_congr rfl fun j hj ↦ hterm k hk j hj, Finset.sum_eq_single k
        (fun j hj hne ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (hfreq hj hk heq.symm) hne)
        (fun hnot ↦ absurd hk hnot)]
      simp only [↓reduceIte]
    · push_cast; rfl

/-- $L^2([0, 1])$ Parseval identity for finite base-$q$ ($q > 1$) lacunary exponential sums. -/
theorem setLIntegral_Icc_unit_norm_sq_lacunarySum (n : ℕ) {q : ℕ} (hq : 1 < q) (a : ℕ → ℂ) :
    ∫⁻ u in Set.Icc (0 : ℝ) 1, ENNReal.ofReal
        (‖∑ k ∈ Finset.Icc 1 n, a k * exp (2 * Real.pi * I * ((q : ℝ) ^ k : ℂ) * (u : ℂ))‖ ^ 2) =
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 n, ‖a k‖ ^ 2) := by
  let freq : ℕ → ℤ := fun k ↦ (q : ℤ) ^ k
  simp_rw [show ∀ k : ℕ, ((q : ℝ) ^ k : ℂ) = (freq k : ℂ) from fun k ↦ by
    dsimp [freq]; push_cast; rfl]
  exact setLIntegral_Icc_unit_norm_sq_expSum (Finset.Icc 1 n) freq
    ((pow_right_strictMono₀ (by exact_mod_cast hq : (1 : ℤ) < q)).injective.injOn) a

/-! ### 2. Scale-Parameterized Localized Lacunary Bloch Series -/

private def lacunaryCenter (n : ℕ) : ℝ := (2 * n : ℝ)

private def lacunaryScale (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ n

private def quarticEnvelope (w : ℂ) : ℂ := (w + I) ^ (-(4 : ℤ))

private def lacunaryBlock (n : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, exp (2 * Real.pi * I * ((4 : ℝ) ^ k : ℂ) * w)

private def lacunaryBlockDeriv (n : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n,
    (2 * Real.pi * I * ((4 : ℝ) ^ k : ℂ)) * exp (2 * Real.pi * I * ((4 : ℝ) ^ k : ℂ) * w)

private def lacunaryBlochTerm (ε : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  if 1 ≤ n then
    ((ε / 10 : ℝ) : ℂ) * quarticEnvelope ((z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)) *
      lacunaryBlock n ((z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ))
  else 0

private def lacunaryBlochTermDeriv (ε : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  if 1 ≤ n then
    let w := (z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)
    ((ε / 10 : ℝ) : ℂ) * (1 / (lacunaryScale n : ℂ)) *
      ((-4 * (w + I) ^ (-(5 : ℤ))) * lacunaryBlock n w +
        quarticEnvelope w * lacunaryBlockDeriv n w)
  else 0

/-- Explicit holomorphic function $\Phi_\varepsilon \in \mathcal{B}(\mathbb{H}) \setminus
\mathrm{BMOA}(\mathbb{H})$ ($\varepsilon > 0$) satisfying the uniform Bloch seminorm bound
$(\mathrm{Im}\,z)\,\|\Phi_\varepsilon'(z)\| \le \varepsilon$ on $\overline{\mathbb{H}}$. -/
def lacunaryBlochSeries (ε : ℝ) (z : ℂ) : ℂ := ∑' n : ℕ, lacunaryBlochTerm ε n z

/-- Termwise complex derivative $\Phi_\varepsilon'$ of `lacunaryBlochSeries` on
$\overline{\mathbb{H}}$. -/
def lacunaryBlochSeriesDeriv (ε : ℝ) (z : ℂ) : ℂ := ∑' n : ℕ, lacunaryBlochTermDeriv ε n z

private lemma lacunaryScale_pos (n : ℕ) : 0 < lacunaryScale n := by
  dsimp [lacunaryScale]; positivity

private lemma lacunaryScale_le_one (n : ℕ) : lacunaryScale n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma lacunaryScale_pow_four (n : ℕ) : lacunaryScale n ^ 4 = (1 / 256 : ℝ) ^ n := by
  rw [lacunaryScale, ← pow_mul, mul_comm, pow_mul]; norm_num

private lemma norm_exp_lacunary (k : ℕ) (w : ℂ) :
    ‖exp (2 * Real.pi * I * ((4 : ℝ) ^ k : ℂ) * w)‖ =
      Real.exp (-(2 * Real.pi * (4 : ℝ) ^ k * w.im)) := by
  rw [norm_exp]; congr 1
  rw [← show ((2 * Real.pi * (4 : ℝ) ^ k : ℝ) : ℂ) * (I * w) =
    2 * (Real.pi : ℂ) * I * ((4 : ℝ) ^ k : ℂ) * w by push_cast; ring,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_mul_re]; ring

private lemma norm_sq_add_I (w : ℂ) : ‖w + I‖ ^ 2 = w.re ^ 2 + (w.im + 1) ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring

private lemma one_le_norm_add_I {w : ℂ} (hw : 0 ≤ w.im) : 1 ≤ ‖w + I‖ := by
  nlinarith [norm_nonneg (w + I), sq_nonneg w.re, norm_sq_add_I w]

private lemma add_I_ne_zero_of_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) : w + I ≠ 0 := by
  intro h; have := congr_arg _root_.Complex.im h; simp at this; linarith

private lemma norm_quarticEnvelope_eq {w : ℂ} : ‖quarticEnvelope w‖ = 1 / ‖w + I‖ ^ 4 := by
  rw [quarticEnvelope, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, norm_inv,
    norm_pow, one_div]

private lemma norm_quarticEnvelope_le_one {w : ℂ} (hw : 0 ≤ w.im) : ‖quarticEnvelope w‖ ≤ 1 :=
  norm_quarticEnvelope_eq ▸
    div_le_one_of_le₀ (one_le_pow₀ (one_le_norm_add_I hw)) (by positivity)

private lemma norm_quarticEnvelope_sq_ge_of_unit_box {w : ℂ} (hre0 : 0 ≤ w.re) (hre1 : w.re ≤ 1)
    (him0 : 0 ≤ w.im) (him1 : w.im ≤ 1) : (1 / 625 : ℝ) ≤ ‖quarticEnvelope w‖ ^ 2 := by
  rw [norm_quarticEnvelope_eq, div_pow, one_pow, ← pow_mul, show (4 : ℕ) * 2 = 2 * 4 by rfl,
    pow_mul, norm_sq_add_I]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    ((pow_le_pow_left₀ (by positivity) (by nlinarith : w.re ^ 2 + (w.im + 1) ^ 2 ≤ 5) 4).trans_eq
      (by norm_num))

private lemma norm_neg_four_mul_add_I_zpow_neg_five_le {w : ℂ} (hw : 0 ≤ w.im) :
    ‖-4 * (w + I) ^ (-(5 : ℤ))‖ ≤ 4 := by
  rw [norm_mul, show ‖(-4 : ℂ)‖ = 4 by norm_num, zpow_neg, show (5 : ℤ) = (5 : ℕ) from rfl,
    zpow_natCast, norm_inv, norm_pow]
  exact mul_le_of_le_one_right (by norm_num)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_norm_add_I hw)))

private lemma norm_quarticEnvelope_le_pow_of_inv_le {w : ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hw : 1 / ℓ ≤ ‖w + I‖) : ‖quarticEnvelope w‖ ≤ ℓ ^ 4 :=
  (norm_quarticEnvelope_eq ▸ div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) hw 4)).trans_eq (by field_simp [hℓ.ne'])

private lemma norm_quarticEnvelope_le_inv_sq {w : ℂ} (hw : 0 ≤ w.im) :
    ‖quarticEnvelope w‖ ≤ 1 / (w.re ^ 2 + 1) ^ 2 := by
  rw [norm_quarticEnvelope_eq]
  exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_left₀ (by positivity)
    (by rw [norm_sq_add_I]; nlinarith : w.re ^ 2 + 1 ≤ ‖w + I‖ ^ 2) 2).trans_eq (by ring))

private lemma hasDerivAt_quarticEnvelope {w : ℂ} (hw : 0 ≤ w.im) :
    HasDerivAt quarticEnvelope (-4 * (w + I) ^ (-(5 : ℤ))) w := by
  change HasDerivAt ((fun x : ℂ ↦ x ^ (-4 : ℤ)) ∘ (fun y : ℂ ↦ id y + I))
    (-4 * (w + I) ^ (-(5 : ℤ))) w
  refine ((hasDerivAt_zpow (-4 : ℤ) (w + I) (Or.inl (add_I_ne_zero_of_im_nonneg hw))).comp w
    ((hasDerivAt_id w).add_const I)).congr_deriv ?_
  push_cast; norm_num

private lemma hasDerivAt_lacunaryBlock (n : ℕ) (w : ℂ) :
    HasDerivAt (lacunaryBlock n) (lacunaryBlockDeriv n w) w :=
  HasDerivAt.fun_sum fun k _ ↦
    ((hasDerivAt_exp (2 * Real.pi * I * ((4 : ℝ) ^ k : ℂ) * w)).comp w
      (by simpa using (hasDerivAt_id w).const_mul (2 * Real.pi * I * ((4 : ℝ) ^ k : ℂ)))
      ).congr_deriv (mul_comm _ _)

private lemma norm_lacunaryBlock_le_nat (n : ℕ) {w : ℂ} (hw : 0 ≤ w.im) :
    ‖lacunaryBlock n w‖ ≤ n :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ by
    rw [norm_exp_lacunary, Real.exp_le_one_iff]
    linarith [(by positivity : 0 ≤ 2 * Real.pi * (4 : ℝ) ^ k * w.im)] :
      ∑ k ∈ Finset.Icc 1 n, ‖exp (2 * Real.pi * I * ((4 : ℝ) ^ k : ℂ) * w)‖ ≤
        ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)).trans_eq (by simp))

private lemma norm_lacunaryBlockDeriv_le_four_pow (n : ℕ) {w : ℂ} (hw : 0 ≤ w.im) :
    ‖lacunaryBlockDeriv n w‖ ≤ 9 * (4 : ℝ) ^ n := by
  have h1 : ‖lacunaryBlockDeriv n w‖ ≤ 2 * Real.pi * ∑ k ∈ Finset.Icc 1 n, (4 : ℝ) ^ k := by
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, show ‖2 * (Real.pi : ℂ) * I * ((4 : ℝ) ^ k : ℂ)‖ = 2 * Real.pi * (4 : ℝ) ^ k by
      simp [abs_of_pos Real.pi_pos], norm_exp_lacunary]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have h2 := sum_Icc_pow_le (by norm_num : (1 : ℝ) < 4) n; norm_num at h2
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans
    (by nlinarith [Real.pi_lt_d2, (by positivity : (0 : ℝ) < (4 : ℝ) ^ n)]))

private lemma im_mul_norm_lacunaryBlock_le (n : ℕ) {w : ℂ} (hw : 0 ≤ w.im) :
    w.im * ‖lacunaryBlock n w‖ ≤ 1 := by
  rcases eq_or_lt_of_le hw with h0 | hpos
  · simp [← h0]
  · exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ norm_exp_lacunary k w)) hw).trans
      ((lacunary_mul_exp_sum_le (by norm_num : (1 : ℝ) < 4) n hpos).trans
        (div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)))

private lemma im_mul_norm_lacunaryBlockDeriv_le (n : ℕ) {w : ℂ} (hw : 0 ≤ w.im) :
    w.im * ‖lacunaryBlockDeriv n w‖ ≤ 4 := by
  rcases eq_or_lt_of_le hw with h0 | hpos
  · simp [← h0]
  · have h1 : w.im * ‖lacunaryBlockDeriv n w‖ ≤ ∑ k ∈ Finset.Icc 1 n,
        (2 * Real.pi * (4 : ℝ) ^ k * w.im) * Real.exp (-(2 * Real.pi * (4 : ℝ) ^ k * w.im)) := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans ?_
      rw [Finset.mul_sum]; refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [norm_mul, norm_exp_lacunary]; simp [abs_of_pos Real.pi_pos]; ring
    have h2 := lacunary_weighted_exp_sum_le (by norm_num : (1 : ℝ) < 4) n hpos; norm_num at h2
    exact h1.trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using h2)

/-! ### 3. Closed-Half-Plane Smoothness, Holomorphicity, and Small Bloch Norm -/

private lemma rescaled_im_nonneg (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ ((z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)).im := by
  simp [div_ofReal_im, div_nonneg hz (lacunaryScale_pos n).le]

private lemma rescaled_im_eq (n : ℕ) (z : ℂ) :
    ((z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)).im = z.im / lacunaryScale n := by
  simp [div_ofReal_im]

private lemma rescaled_re_eq (n : ℕ) (z : ℂ) :
    ((z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)).re =
      (z.re - lacunaryCenter n) / lacunaryScale n := by
  simp [div_ofReal_re]

private lemma inv_scale_le_norm_add_I_of_far {n : ℕ} {z : ℂ}
    (hfar : 1 ≤ |z.re - lacunaryCenter n|) :
    1 / lacunaryScale n ≤ ‖(z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ) + I‖ := by
  set w := (z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)
  have hℓ : 0 < lacunaryScale n := lacunaryScale_pos n
  have hwre : 1 / lacunaryScale n ≤ |w.re| := by
    rw [rescaled_re_eq, abs_div, abs_of_pos hℓ]; exact div_le_div_of_nonneg_right hfar hℓ.le
  have habs : |w.re| ≤ ‖w + I‖ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (w + I))]
    exact Real.sqrt_le_sqrt (by rw [norm_sq_add_I]; nlinarith)
  exact hwre.trans habs

private lemma hasDerivAt_lacunaryBlochTerm (ε : ℝ) (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) :
    HasDerivAt (lacunaryBlochTerm ε n) (lacunaryBlochTermDeriv ε n z) z := by
  by_cases hn : 1 ≤ n
  · set φ : ℂ → ℂ := fun u ↦ (u - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)
    have hφ : HasDerivAt φ (1 / (lacunaryScale n : ℂ)) z := by
      simpa using
        ((hasDerivAt_id z).sub_const (lacunaryCenter n : ℂ)).div_const (lacunaryScale n : ℂ)
    convert (((hasDerivAt_quarticEnvelope (rescaled_im_nonneg n hz)).mul
      (hasDerivAt_lacunaryBlock n (φ z))).const_mul ((ε / 10 : ℝ) : ℂ)).comp z hφ using 1
    · ext u; simp [lacunaryBlochTerm, hn, φ, mul_assoc]
    · simp [lacunaryBlochTermDeriv, hn, φ]; ring
  · convert hasDerivAt_const z (0 : ℂ) using 1 <;> [ext u; skip] <;>
      simp [lacunaryBlochTerm, lacunaryBlochTermDeriv, hn]

private lemma norm_lacunaryBlochTerm_le_global (ε : ℝ) (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖lacunaryBlochTerm ε n z‖ ≤ (|ε| / 10) * (n : ℝ) := by
  by_cases hn : 1 ≤ n
  · simp only [lacunaryBlochTerm, hn, ↓reduceIte, norm_mul, norm_real, Real.norm_eq_abs]
    have hw := rescaled_im_nonneg n hz; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (norm_quarticEnvelope_le_one hw) (by positivity))
      (norm_lacunaryBlock_le_nat n hw) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · simp only [lacunaryBlochTerm, hn, ↓reduceIte, norm_zero]; positivity

private lemma norm_lacunaryBlochTerm_le_far (ε : ℝ) {n : ℕ} {z : ℂ} (hz : 0 ≤ z.im)
    (hfar : 1 ≤ |z.re - lacunaryCenter n|) :
    ‖lacunaryBlochTerm ε n z‖ ≤ (|ε| / 10) * (n : ℝ) * (1 / 4 : ℝ) ^ (4 * n) := by
  by_cases hn : 1 ≤ n
  · simp only [lacunaryBlochTerm, hn, ↓reduceIte, norm_mul, norm_real, Real.norm_eq_abs]
    have hE := norm_quarticEnvelope_le_pow_of_inv_le (lacunaryScale_pos n)
      (inv_scale_le_norm_add_I_of_far hfar)
    have hL := norm_lacunaryBlock_le_nat n (rescaled_im_nonneg n hz)
    have hsc : (lacunaryScale n) ^ 4 = (1 / 4 : ℝ) ^ (4 * n) := by
      rw [lacunaryScale, ← pow_mul, mul_comm]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    exact ((mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) hL
      (norm_nonneg _) (by positivity)).trans_eq (by rw [hsc]; ring))
  · simp only [lacunaryBlochTerm, hn, ↓reduceIte, norm_zero]; positivity

private lemma norm_lacunaryBlochTermDeriv_le_global (ε : ℝ) (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖lacunaryBlochTermDeriv ε n z‖ ≤
      (|ε| / 10) * (4 * (n : ℝ) + 9 * (4 : ℝ) ^ n) * (4 : ℝ) ^ n := by
  by_cases hn : 1 ≤ n
  · simp only [lacunaryBlochTermDeriv, hn, ↓reduceIte]
    set w := (z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)
    have hw : 0 ≤ w.im := rescaled_im_nonneg n hz
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 10), norm_div, norm_one, norm_real, Real.norm_eq_abs,
      abs_of_pos (lacunaryScale_pos n), (show 1 / lacunaryScale n = (4 : ℝ) ^ n by
        rw [lacunaryScale, one_div_pow, one_div_one_div])]
    have htri := (norm_add_le ((-4 * (w + I) ^ (-(5 : ℤ))) * lacunaryBlock n w)
      (quarticEnvelope w * lacunaryBlockDeriv n w)).trans_eq
      (by rw [norm_mul ((-4 : ℂ) * _), norm_mul (quarticEnvelope w)])
    have hsum_le : ‖(-4 * (w + I) ^ (-(5 : ℤ))) * lacunaryBlock n w +
        quarticEnvelope w * lacunaryBlockDeriv n w‖ ≤ 4 * (n : ℝ) + 9 * (4 : ℝ) ^ n :=
      htri.trans ((add_le_add
        (mul_le_mul (norm_neg_four_mul_add_I_zpow_neg_five_le hw)
          (norm_lacunaryBlock_le_nat n hw) (norm_nonneg _) (by norm_num))
        (mul_le_mul (norm_quarticEnvelope_le_one hw)
          (norm_lacunaryBlockDeriv_le_four_pow n hw) (norm_nonneg _) zero_le_one)).trans_eq
        (by ring))
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  · simp only [lacunaryBlochTermDeriv, hn, ↓reduceIte, norm_zero]; positivity

private lemma norm_lacunaryBlochTermDeriv_le_far_closedUHP (ε : ℝ) {n : ℕ} {z : ℂ}
    (hz : 0 ≤ z.im) (hfar : 1 ≤ |z.re - lacunaryCenter n|) :
    ‖lacunaryBlochTermDeriv ε n z‖ ≤ (|ε| / 10) * 13 * (1 / 16 : ℝ) ^ n := by
  by_cases hn : 1 ≤ n
  · simp only [lacunaryBlochTermDeriv, hn, ↓reduceIte]
    set w := (z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)
    have hw : 0 ≤ w.im := rescaled_im_nonneg n hz
    have hℓ : 0 < lacunaryScale n := lacunaryScale_pos n
    have hnorm_w := inv_scale_le_norm_add_I_of_far hfar
    have hE5 : ‖-4 * (w + I) ^ (-(5 : ℤ))‖ ≤ 4 * (lacunaryScale n) ^ 5 := by
      rw [norm_mul, show ‖(-4 : ℂ)‖ = 4 by norm_num, zpow_neg,
        show (5 : ℤ) = (5 : ℕ) from rfl, zpow_natCast, norm_inv, norm_pow, ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) hnorm_w 5)).trans_eq (by field_simp [hℓ.ne'])
    have hn_le_pow : (n : ℝ) * lacunaryScale n ≤ 1 := by
      rw [lacunaryScale, one_div_pow]
      exact (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le)
        (by positivity)).trans_eq (mul_one_div_cancel (by positivity))
    have h4_mul_ℓ : (4 : ℝ) ^ n * lacunaryScale n = 1 := by
      rw [lacunaryScale, one_div_pow, mul_one_div_cancel (by positivity)]
    have htri := (norm_add_le ((-4 * (w + I) ^ (-(5 : ℤ))) * lacunaryBlock n w)
      (quarticEnvelope w * lacunaryBlockDeriv n w)).trans_eq
      (by rw [norm_mul ((-4 : ℂ) * _), norm_mul (quarticEnvelope w)])
    have hsum_le : ‖(-4 * (w + I) ^ (-(5 : ℤ))) * lacunaryBlock n w +
        quarticEnvelope w * lacunaryBlockDeriv n w‖ ≤ 13 * (lacunaryScale n) ^ 3 :=
      (htri.trans (add_le_add
        (mul_le_mul hE5 (norm_lacunaryBlock_le_nat n hw) (norm_nonneg _) (by positivity))
        (mul_le_mul (norm_quarticEnvelope_le_pow_of_inv_le hℓ hnorm_w)
          (norm_lacunaryBlockDeriv_le_four_pow n hw) (norm_nonneg _) (by positivity)))).trans
        ((by ring : 4 * (lacunaryScale n) ^ 5 * (n : ℝ) +
          (lacunaryScale n) ^ 4 * (9 * (4 : ℝ) ^ n) =
          4 * (lacunaryScale n) ^ 3 * (lacunaryScale n * ((n : ℝ) * lacunaryScale n)) +
            9 * (lacunaryScale n) ^ 3 * ((4 : ℝ) ^ n * lacunaryScale n)).le.trans (by
          rw [h4_mul_ℓ]
          exact (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul (lacunaryScale_le_one n)
            hn_le_pow (by positivity) zero_le_one) (by positivity)) le_rfl).trans_eq (by ring)))
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 10), norm_div, norm_one, norm_real, Real.norm_eq_abs,
      abs_of_pos hℓ]
    have hsc2 : (lacunaryScale n) ^ 2 = (1 / 16 : ℝ) ^ n := by
      rw [lacunaryScale, ← pow_mul, mul_comm, pow_mul]; norm_num
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (by rw [← hsc2]; field_simp [hℓ.ne'])
  · simp only [lacunaryBlochTermDeriv, hn, ↓reduceIte, norm_zero]; positivity

private lemma one_le_abs_sub_lacunaryCenter_of_le {x M : ℝ} {n : ℕ} (hx : x ≤ M)
    (hle : ¬ lacunaryCenter n ≤ M + 2) : 1 ≤ |x - lacunaryCenter n| := by
  have hgt : M + 2 < lacunaryCenter n := not_le.mp hle
  rw [abs_sub_comm]; exact (by linarith : 1 ≤ lacunaryCenter n - x).trans (le_abs_self _)

private lemma mem_nhdsWithin_strip (z₀ : ℂ) :
    {z : ℂ | 0 ≤ z.im ∧ |z.re - z₀.re| < 1} ∈ 𝓝[{z : ℂ | 0 ≤ z.im}] z₀ :=
  mem_nhdsWithin.mpr ⟨{z : ℂ | |z.re - z₀.re| < 1},
    isOpen_lt (continuous_abs.comp (continuous_re.sub continuous_const)) continuous_const,
    by simp, fun _ hz ↦ ⟨hz.2, hz.1⟩⟩

private lemma eventually_gt_lacunaryCenter (R : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ¬ lacunaryCenter n ≤ R + 2 := by
  filter_upwards [Filter.eventually_gt_atTop (Nat.ceil ((R + 2) / 2) + 1)] with n hn
  have h2 : (Nat.ceil ((R + 2) / 2) : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hn
  exact not_le.mpr (by dsimp [lacunaryCenter]; linarith [Nat.le_ceil ((R + 2) / 2)])

private lemma summable_lacunaryBlochTerm_bound (ε R : ℝ) :
    Summable fun n : ℕ ↦ if lacunaryCenter n ≤ R + 2 then (|ε| / 10) * (n : ℝ)
      else (|ε| / 10) * (n : ℝ) * (1 / 4 : ℝ) ^ (4 * n) := by
  refine (((summable_pow_mul_geometric_of_norm_lt_one 1
    (by norm_num : ‖(1 / 256 : ℝ)‖ < 1)).mul_left (|ε| / 10)).congr
    (g := fun n : ℕ ↦ (|ε| / 10) * (n : ℝ) * (1 / 256 : ℝ) ^ n)
    fun n ↦ by simp; ring).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_lacunaryCenter R] with n hnle
  simp only [hnle, ↓reduceIte, pow_mul, show (1 / 4 : ℝ) ^ 4 = 1 / 256 by norm_num]
  exact (Real.norm_of_nonneg (by positivity)).le

private lemma summable_lacunaryBlochTermDeriv_bound (ε R : ℝ) :
    Summable fun n : ℕ ↦ if lacunaryCenter n ≤ R + 2 then
      (|ε| / 10) * (4 * (n : ℝ) + 9 * (4 : ℝ) ^ n) * (4 : ℝ) ^ n
    else (|ε| / 10) * 13 * (1 / 16 : ℝ) ^ n := by
  refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) < 1)).mul_left
    ((|ε| / 10) * 13)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_lacunaryCenter R] with n hnle
  simp only [hnle, ↓reduceIte]; exact (Real.norm_of_nonneg (by positivity)).le

/-- `lacunaryBlochSeries ε` is continuous on the closed upper half-plane
$\{z : \mathbb{C} \mid 0 \le z.\mathrm{im}\}$. -/
theorem continuousOn_lacunaryBlochSeries (ε : ℝ) :
    ContinuousOn (lacunaryBlochSeries ε) {z : ℂ | 0 ≤ z.im} := by
  intro z₀ hz₀
  set R : ℝ := |z₀.re| + 1
  let S : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ |z.re - z₀.re| < 1}
  have hcontS : ContinuousOn (lacunaryBlochSeries ε) S := by
    refine continuousOn_tsum
      (fun n z hz ↦ (hasDerivAt_lacunaryBlochTerm ε n hz.1).continuousAt.continuousWithinAt)
      (summable_lacunaryBlochTerm_bound ε R) fun n z hz ↦ ?_
    by_cases hle : lacunaryCenter n ≤ R + 2
    · simp only [hle, ↓reduceIte]; exact norm_lacunaryBlochTerm_le_global ε n hz.1
    · simp only [hle, ↓reduceIte]
      exact norm_lacunaryBlochTerm_le_far ε hz.1 (one_le_abs_sub_lacunaryCenter_of_le
        (by linarith [(abs_lt.mp hz.2).2, le_abs_self z₀.re]) hle)
  exact (hcontS z₀ ⟨hz₀, by simp⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_strip z₀)

/-- `lacunaryBlochSeriesDeriv ε` is continuous on the closed upper half-plane
$\{z : \mathbb{C} \mid 0 \le z.\mathrm{im}\}$. -/
theorem continuousOn_lacunaryBlochSeriesDeriv (ε : ℝ) :
    ContinuousOn (lacunaryBlochSeriesDeriv ε) {z : ℂ | 0 ≤ z.im} := by
  intro z₀ hz₀
  set R : ℝ := |z₀.re| + 1; let S : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ |z.re - z₀.re| < 1}
  have hcont_term : ∀ n : ℕ, ContinuousOn (lacunaryBlochTermDeriv ε n) S := fun n ↦ by
    by_cases hn : 1 ≤ n
    · have hw_c : ContinuousOn
          (fun z : ℂ ↦ (z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)) S := by fun_prop
      have hne : ∀ z ∈ S, (z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ) + I ≠ 0 :=
        fun z hz ↦ add_I_ne_zero_of_im_nonneg (rescaled_im_nonneg n hz.1)
      have hL_c : Continuous fun z : ℂ ↦
          lacunaryBlock n ((z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)) := by
        unfold lacunaryBlock; fun_prop
      have hLd_c : Continuous fun z : ℂ ↦
          lacunaryBlockDeriv n ((z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)) := by
        unfold lacunaryBlockDeriv; fun_prop
      exact ContinuousOn.congr ((continuousOn_const (c := ((ε / 10 : ℝ) : ℂ) *
          (1 / (lacunaryScale n : ℂ)))).mul
        (((continuousOn_const (c := (-4 : ℂ)).mul
            ((hw_c.add (continuousOn_const (c := I))).zpow₀ (-5)
              fun z hz ↦ Or.inl (hne z hz))).mul hL_c.continuousOn).add
          (((hw_c.add (continuousOn_const (c := I))).zpow₀ (-4)
            fun z hz ↦ Or.inl (hne z hz)).mul hLd_c.continuousOn)))
        fun z _ ↦ by simp [lacunaryBlochTermDeriv, hn, quarticEnvelope, mul_assoc]
    · exact (continuousOn_const (c := (0 : ℂ))).congr fun z _ ↦ by
        simp [lacunaryBlochTermDeriv, hn]
  have hcontS : ContinuousOn (lacunaryBlochSeriesDeriv ε) S := by
    refine continuousOn_tsum hcont_term (summable_lacunaryBlochTermDeriv_bound ε R) fun n z hz ↦ ?_
    by_cases hle : lacunaryCenter n ≤ R + 2
    · simp only [hle, ↓reduceIte]; exact norm_lacunaryBlochTermDeriv_le_global ε n hz.1
    · simp only [hle, ↓reduceIte]
      exact norm_lacunaryBlochTermDeriv_le_far_closedUHP ε hz.1 (one_le_abs_sub_lacunaryCenter_of_le
        (by linarith [(abs_lt.mp hz.2).2, le_abs_self z₀.re]) hle)
  exact (hcontS z₀ ⟨hz₀, by simp⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_strip z₀)

private lemma summable_lacunaryBlochTerm_at (ε : ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    Summable fun n : ℕ ↦ ‖lacunaryBlochTerm ε n z‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_lacunaryBlochTerm_bound ε |z.re|)
  by_cases hle : lacunaryCenter n ≤ |z.re| + 2
  · simp only [hle, ↓reduceIte]; exact norm_lacunaryBlochTerm_le_global ε n hz
  · simp only [hle, ↓reduceIte]
    exact norm_lacunaryBlochTerm_le_far ε hz
      (one_le_abs_sub_lacunaryCenter_of_le (le_abs_self _) hle)

private lemma summable_lacunaryBlochTermDeriv_at (ε : ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    Summable fun n : ℕ ↦ ‖lacunaryBlochTermDeriv ε n z‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_lacunaryBlochTermDeriv_bound ε |z.re|)
  by_cases hle : lacunaryCenter n ≤ |z.re| + 2
  · simp only [hle, ↓reduceIte]; exact norm_lacunaryBlochTermDeriv_le_global ε n hz
  · simp only [hle, ↓reduceIte]
    exact norm_lacunaryBlochTermDeriv_le_far_closedUHP ε hz
      (one_le_abs_sub_lacunaryCenter_of_le (le_abs_self _) hle)

/-- Complex derivative of `lacunaryBlochSeries ε` on the open upper half-plane. -/
theorem hasDerivAt_lacunaryBlochSeries (ε : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (lacunaryBlochSeries ε) (lacunaryBlochSeriesDeriv ε z) z := by
  set y₀ : ℝ := z.im / 2; have hy₀ : 0 < y₀ := half_pos hz
  set R : ℝ := |z.re| + z.im + 1; let U : Set ℂ := Metric.ball z y₀
  have hU_im : ∀ w ∈ U, 0 ≤ w.im ∧ |w.re| ≤ R := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have him := abs_le.mp ((by simp : |w.im - z.im| = |(w - z).im|).trans_le
      ((abs_im_le_norm (w - z)).trans hw.le))
    have hre := abs_le.mp ((by simp : |w.re - z.re| = |(w - z).re|).trans_le
      ((abs_re_le_norm (w - z)).trans hw.le))
    refine ⟨by dsimp [y₀] at him; linarith [him.1], ?_⟩
    have htri : |w.re| ≤ |z.re| + |w.re - z.re| :=
      by simpa only [add_sub_cancel] using abs_add_le z.re (w.re - z.re)
    have hre_abs : |w.re - z.re| ≤ y₀ := abs_le.mpr hre
    dsimp [R, y₀] at htri hre_abs ⊢; linarith
  have hbound : ∀ n : ℕ, ∀ w ∈ U, ‖lacunaryBlochTermDeriv ε n w‖ ≤
      (if lacunaryCenter n ≤ R + 2 then (|ε| / 10) * (4 * (n : ℝ) + 9 * (4 : ℝ) ^ n) * (4 : ℝ) ^ n
       else (|ε| / 10) * 13 * (1 / 16 : ℝ) ^ n) := fun n w hw ↦ by
    obtain ⟨hw_im, hw_re⟩ := hU_im w hw
    by_cases hle : lacunaryCenter n ≤ R + 2
    · simp only [hle, ↓reduceIte]; exact norm_lacunaryBlochTermDeriv_le_global ε n hw_im
    · simp only [hle, ↓reduceIte]
      exact norm_lacunaryBlochTermDeriv_le_far_closedUHP ε hw_im
        (one_le_abs_sub_lacunaryCenter_of_le (abs_le.mp hw_re).2 hle)
  exact hasDerivAt_tsum_of_isPreconnected (summable_lacunaryBlochTermDeriv_bound ε R)
    Metric.isOpen_ball (convex_ball z y₀).isPreconnected
    (fun n w hw ↦ hasDerivAt_lacunaryBlochTerm ε n (hU_im w hw).1)
    hbound (Metric.mem_ball_self hy₀) (summable_lacunaryBlochTerm_at ε hz.le).of_norm
    (Metric.mem_ball_self hy₀)

private lemma im_mul_norm_lacunaryBlochTermDeriv_le {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) {z : ℂ}
    (hz : 0 ≤ z.im) :
    z.im * ‖lacunaryBlochTermDeriv ε n z‖ ≤ if 1 ≤ n then
        (8 * ε / 10) * (1 / (((z.re - lacunaryCenter n) / lacunaryScale n) ^ 2 + 1) ^ 2)
      else 0 := by
  by_cases hn : 1 ≤ n
  · simp only [lacunaryBlochTermDeriv, hn, ↓reduceIte]
    set w := (z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)
    have hℓ : 0 < lacunaryScale n := lacunaryScale_pos n
    have hw : 0 ≤ w.im := rescaled_im_nonneg n hz
    have him_eq : z.im * ‖((ε / 10 : ℝ) : ℂ) * (1 / (lacunaryScale n : ℂ)) *
        ((-4 * (w + I) ^ (-(5 : ℤ))) * lacunaryBlock n w +
          quarticEnvelope w * lacunaryBlockDeriv n w)‖ =
        (ε / 10) * (w.im * ‖(-4 * (w + I) ^ (-(5 : ℤ))) * lacunaryBlock n w +
          quarticEnvelope w * lacunaryBlockDeriv n w‖) := by
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        norm_div, norm_one, norm_real, Real.norm_eq_abs, abs_of_pos hℓ, rescaled_im_eq]
      field_simp [hℓ.ne']
    rw [him_eq, ← rescaled_re_eq]
    have hE5 : ‖-4 * (w + I) ^ (-(5 : ℤ))‖ ≤ 4 / (w.re ^ 2 + 1) ^ 2 := by
      rw [norm_mul, show ‖(-4 : ℂ)‖ = 4 by norm_num, zpow_neg,
        show (5 : ℤ) = (5 : ℕ) from rfl, zpow_natCast, norm_inv, norm_pow, ← div_eq_mul_inv]
      have hsq : w.re ^ 2 + 1 ≤ ‖w + I‖ ^ 2 := by rw [norm_sq_add_I]; nlinarith
      have h5 : (w.re ^ 2 + 1) ^ 2 ≤ ‖w + I‖ ^ 5 :=
        (mul_one _).symm.trans_le ((mul_le_mul (pow_le_pow_left₀ (by positivity) hsq 2)
          (one_le_norm_add_I hw) zero_le_one (by positivity)).trans_eq (by ring))
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h5
    have hadd := (norm_add_le ((-4 * (w + I) ^ (-(5 : ℤ))) * lacunaryBlock n w)
      (quarticEnvelope w * lacunaryBlockDeriv n w)).trans_eq
      (by rw [norm_mul ((-4 : ℂ) * _), norm_mul (quarticEnvelope w)])
    have htri : w.im * ‖(-4 * (w + I) ^ (-(5 : ℤ))) * lacunaryBlock n w +
          quarticEnvelope w * lacunaryBlockDeriv n w‖ ≤ 8 / (w.re ^ 2 + 1) ^ 2 :=
      (mul_le_mul_of_nonneg_left hadd hw).trans ((by ring :
        w.im * (‖-4 * (w + I) ^ (-(5 : ℤ))‖ * ‖lacunaryBlock n w‖ +
          ‖quarticEnvelope w‖ * ‖lacunaryBlockDeriv n w‖) =
        ‖-4 * (w + I) ^ (-(5 : ℤ))‖ * (w.im * ‖lacunaryBlock n w‖) +
          ‖quarticEnvelope w‖ * (w.im * ‖lacunaryBlockDeriv n w‖)).le.trans ((add_le_add
        (mul_le_mul hE5 (im_mul_norm_lacunaryBlock_le n hw) (by positivity) (by positivity))
        (mul_le_mul (norm_quarticEnvelope_le_inv_sq hw) (im_mul_norm_lacunaryBlockDeriv_le n hw)
          (by positivity) (by positivity))).trans_eq (by ring)))
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)
  · simp [lacunaryBlochTermDeriv, hn]

private lemma subsingleton_near_lacunaryCenter (x : ℝ) :
    {n : ℕ | 1 ≤ n ∧ |x - lacunaryCenter n| < 1}.Subsingleton := fun m hm k hk ↦ by
  have hdiff : |lacunaryCenter m - lacunaryCenter k| < 2 := by
    rw [show lacunaryCenter m - lacunaryCenter k = (x - lacunaryCenter k) - (x - lacunaryCenter m)
      by ring]
    exact (abs_sub _ _).trans_lt (by linarith [hk.2, hm.2])
  dsimp [lacunaryCenter] at hdiff
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)] at hdiff
  have hlt := abs_lt.mp (by linarith : |(m : ℝ) - (k : ℝ)| < 1)
  have hm_le : m < k + 1 := by exact_mod_cast (by linarith [hlt.2] : (m : ℝ) < k + 1)
  have hk_le : k < m + 1 := by exact_mod_cast (by linarith [hlt.1] : (k : ℝ) < m + 1)
  omega

private lemma summable_tsum_subsingleton_ite {P : ℕ → Prop} [DecidablePred P]
    (hsub : {n : ℕ | P n}.Subsingleton) {c : ℝ} (hc : 0 ≤ c) :
    Summable (fun n ↦ if P n then c else 0) ∧ (∑' n, if P n then c else 0) ≤ c := by
  by_cases hne : ∃ n₀, P n₀
  · obtain ⟨n₀, hn₀⟩ := hne
    have heq : (fun n ↦ if P n then c else 0) = fun n ↦ if n = n₀ then c else 0 := by
      ext n; by_cases h1 : P n <;> by_cases h2 : n = n₀
      · subst h2; simp [h1]
      · exact absurd (hsub h1 hn₀) h2
      · exact absurd (h2 ▸ hn₀) h1
      · simp [h1, h2]
    rw [heq]; exact ⟨(hasSum_ite_eq n₀ c).summable, by rw [tsum_ite_eq]⟩
  · simp [not_exists.mp hne, hc]

private lemma summable_tsum_geom_tail_one {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ if 1 ≤ n then c * r ^ n else 0) ∧
      (∑' n : ℕ, if 1 ≤ n then c * r ^ n else 0) = c * r / (1 - r) := by
  have hs : Summable fun n : ℕ ↦ if 1 ≤ n then c * r ^ n else 0 :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left c).of_nonneg_of_le
      (fun n ↦ by split_ifs <;> positivity) (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
  refine ⟨hs, ?_⟩; rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  rw [show (if (1 : ℕ) ≤ 0 then c * r ^ 0 else 0) = 0 by simp, zero_add]
  have hshift : (fun k : ℕ ↦ if 1 ≤ k + 1 then c * r ^ (k + 1) else 0) =
      fun k : ℕ ↦ (c * r) * r ^ k := by ext k; simp [pow_succ]; ring
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring

/-- Uniform small Bloch norm bound `z.im * ‖lacunaryBlochSeriesDeriv ε z‖ ≤ ε` on
$\overline{\mathbb{H}}$ for every scale `ε ≥ 0`. -/
theorem im_mul_norm_lacunaryBlochSeriesDeriv_le {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : 0 ≤ z.im) :
    z.im * ‖lacunaryBlochSeriesDeriv ε z‖ ≤ ε := by
  rcases eq_or_lt_of_le hz with hz0 | _
  · rw [← hz0, zero_mul]; exact hε
  · have hs_norm := summable_lacunaryBlochTermDeriv_at ε hz
    have hnorm : z.im * ‖lacunaryBlochSeriesDeriv ε z‖ ≤
        ∑' n : ℕ, z.im * ‖lacunaryBlochTermDeriv ε n z‖ := by
      unfold lacunaryBlochSeriesDeriv
      exact (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs_norm) hz).trans_eq
        tsum_mul_left.symm
    refine hnorm.trans ?_
    let Near : ℕ → Prop := fun n ↦ 1 ≤ n ∧ |z.re - lacunaryCenter n| < 1; classical
    obtain ⟨hs_near, hsum_near⟩ := summable_tsum_subsingleton_ite
      (subsingleton_near_lacunaryCenter z.re) (by positivity : 0 ≤ 8 * ε / 10)
    obtain ⟨hs_far, hval_far⟩ := summable_tsum_geom_tail_one
      (c := 8 * ε / 10) (r := (1 / 256 : ℝ)) (by positivity) (by norm_num) (by norm_num)
    let g_far : ℕ → ℝ := fun n ↦ if 1 ≤ n then (8 * ε / 10) * (1 / 256 : ℝ) ^ n else 0
    have hterm_le : ∀ n : ℕ, z.im * ‖lacunaryBlochTermDeriv ε n z‖ ≤
        (if Near n then 8 * ε / 10 else 0) + g_far n := fun n ↦ by
      dsimp [g_far]; have him := im_mul_norm_lacunaryBlochTermDeriv_le hε n hz
      by_cases hn1 : 1 ≤ n
      · simp only [hn1, ↓reduceIte] at him ⊢
        by_cases hnear : |z.re - lacunaryCenter n| < 1
        · simp only [show Near n from ⟨hn1, hnear⟩, ↓reduceIte]
          have h1 : 1 / (((z.re - lacunaryCenter n) / lacunaryScale n) ^ 2 + 1) ^ 2 ≤ 1 :=
            div_le_one_of_le₀
              (by nlinarith [sq_nonneg ((z.re - lacunaryCenter n) / lacunaryScale n)])
              (by positivity)
          linarith [him.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)),
            (by positivity : 0 ≤ (8 * ε / 10) * (1 / 256 : ℝ) ^ n)]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnear, zero_add]
          have hℓ : 0 < lacunaryScale n := lacunaryScale_pos n
          have h1 := pow_le_pow_left₀ (by positivity) (by
            rw [abs_div, abs_of_pos hℓ]; exact div_le_div_of_nonneg_right (not_lt.mp hnear) hℓ.le :
              1 / lacunaryScale n ≤ |(z.re - lacunaryCenter n) / lacunaryScale n|) 2
          rw [sq_abs] at h1
          have hden : 1 / (lacunaryScale n) ^ 4 ≤
              (((z.re - lacunaryCenter n) / lacunaryScale n) ^ 2 + 1) ^ 2 :=
            (by ring : 1 / (lacunaryScale n) ^ 4 = ((1 / lacunaryScale n) ^ 2) ^ 2).symm ▸
              pow_le_pow_left₀ (by positivity) (by linarith) 2
          exact him.trans (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left zero_le_one
            (by positivity) hden).trans_eq (by rw [one_div_one_div, lacunaryScale_pow_four]))
            (by positivity))
      · simp only [lacunaryBlochTermDeriv, hn1, ↓reduceIte, norm_zero, mul_zero]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hn1, zero_add]
    have hsum_far : ∑' n, g_far n ≤ 2 * ε / 10 := by
      dsimp [g_far]; rw [hval_far]; ring_nf; linarith
    exact ((hs_norm.mul_left z.im).tsum_le_tsum hterm_le (hs_near.add hs_far)).trans
      ((hs_near.tsum_add hs_far).symm ▸ (add_le_add hsum_near hsum_far).trans_eq (by ring))

/-! ### 4. Upper-Half-Plane Decay and Boundary Strip Bounds -/

/-- Uniform upper-half-plane decay `‖lacunaryBlochSeries ε z‖ ≤ ε / 10` for `1 ≤ z.im`. -/
theorem norm_lacunaryBlochSeries_le_of_im_ge_one {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : 1 ≤ z.im) :
    ‖lacunaryBlochSeries ε z‖ ≤ ε / 10 := by
  have hs := summable_lacunaryBlochTerm_at ε (by linarith); unfold lacunaryBlochSeries
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  obtain ⟨hg_sum, hg_val⟩ := summable_tsum_geom_tail_one
    (c := ε / 10) (r := (1 / 256 : ℝ)) (by positivity) (by norm_num) (by norm_num)
  let g : ℕ → ℝ := fun n ↦ if 1 ≤ n then (ε / 10) * (1 / 256 : ℝ) ^ n else 0
  have hterm : ∀ n : ℕ, ‖lacunaryBlochTerm ε n z‖ ≤ g n := fun n ↦ by
    dsimp [g]; by_cases hn : 1 ≤ n
    · simp only [hn, lacunaryBlochTerm, ↓reduceIte, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ ε / 10)]
      set w := (z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)
      have hℓ : 0 < lacunaryScale n := lacunaryScale_pos n
      have hw_im : 1 / lacunaryScale n ≤ w.im := by
        rw [rescaled_im_eq]; exact div_le_div_of_nonneg_right hz hℓ.le
      have hnorm_w : 1 / lacunaryScale n ≤ ‖w + I‖ := by
        have hsq : (w.im + 1) ^ 2 ≤ ‖w + I‖ ^ 2 := by rw [norm_sq_add_I]; nlinarith [sq_nonneg w.re]
        linarith [(by nlinarith [norm_nonneg (w + I)] : w.im + 1 ≤ ‖w + I‖)]
      have hE := norm_quarticEnvelope_le_pow_of_inv_le hℓ hnorm_w
      have hL : ‖lacunaryBlock n w‖ ≤ 1 := by
        have h1 := im_mul_norm_lacunaryBlock_le n (lt_of_lt_of_le (by positivity) hw_im).le
        have h1_im : 1 ≤ w.im := ((one_le_div hℓ).mpr (lacunaryScale_le_one n)).trans hw_im
        nlinarith [norm_nonneg (lacunaryBlock n w)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) hL
        (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_one, lacunaryScale_pow_four])
    · simp [lacunaryBlochTerm, hn]
  exact (hs.tsum_le_tsum hterm hg_sum).trans
    (by dsimp [g]; rw [hg_val, show (ε / 10) * (1 / 256 : ℝ) / (1 - 1 / 256) = ε / 2550 by ring]
        linarith)

/-- Logarithmic strip bound `‖lacunaryBlochSeries ε z‖ ≤ (ε / 5) * log (1 / z.im) + ε / 5`
for `0 < z.im ≤ 1`. -/
theorem norm_lacunaryBlochSeries_le_log_strip {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz0 : 0 < z.im)
    (hz1 : z.im ≤ 1) :
    ‖lacunaryBlochSeries ε z‖ ≤ (ε / 5) * Real.log (1 / z.im) + ε / 5 := by
  have hs := summable_lacunaryBlochTerm_at ε hz0.le; unfold lacunaryBlochSeries
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  let Near : ℕ → Prop := fun n ↦ 1 ≤ n ∧ |z.re - lacunaryCenter n| < 1; classical
  have hlog_nn : 0 ≤ Real.log (1 / z.im) := Real.log_nonneg ((one_le_div hz0).mpr hz1)
  obtain ⟨hs_near, hsum_near⟩ := summable_tsum_subsingleton_ite
    (subsingleton_near_lacunaryCenter z.re)
    (by positivity : 0 ≤ (ε / 5) * Real.log (1 / z.im) + ε / 10)
  let g_far : ℕ → ℝ := fun n ↦ if 1 ≤ n then (ε / 10) * (n : ℝ) * (1 / 256 : ℝ) ^ n else 0
  have hterm : ∀ n : ℕ, ‖lacunaryBlochTerm ε n z‖ ≤
      (if Near n then (ε / 5) * Real.log (1 / z.im) + ε / 10 else 0) + g_far n := fun n ↦ by
    dsimp [g_far]; by_cases hn1 : 1 ≤ n
    · simp only [hn1, ↓reduceIte]
      by_cases hnear : |z.re - lacunaryCenter n| < 1
      · have hnN : Near n := ⟨hn1, hnear⟩; simp only [hnN, ↓reduceIte]
        have hnn_far : 0 ≤ (ε / 10) * (n : ℝ) * (1 / 256 : ℝ) ^ n := by positivity
        by_cases hcase : (2 : ℝ) ^ n ≤ 1 / z.im
        · have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hlog_pow : (n : ℝ) * Real.log 2 ≤ Real.log (1 / z.im) := by
            rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hcase
          have hn_le : (n : ℝ) ≤ 2 * Real.log (1 / z.im) := by nlinarith
          have hglob := norm_lacunaryBlochTerm_le_global ε n hz0.le
          rw [abs_of_nonneg hε] at hglob
          have h1 : (ε / 10) * (n : ℝ) ≤ (ε / 5) * Real.log (1 / z.im) := by
            nlinarith [mul_le_mul_of_nonneg_left hn_le (by positivity : 0 ≤ ε / 10)]
          linarith
        · push Not at hcase
          simp only [lacunaryBlochTerm, hn1, ↓reduceIte, norm_mul, norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : 0 ≤ ε / 10)]
          set w := (z - (lacunaryCenter n : ℂ)) / (lacunaryScale n : ℂ)
          have hw_pos : 0 < w.im := by rw [rescaled_im_eq]; exact div_pos hz0 (lacunaryScale_pos n)
          have hL : ‖lacunaryBlock n w‖ ≤ Real.log (1 / z.im) + 1 := by
            unfold lacunaryBlock
            have hsum_q := ((norm_sum_le _ _).trans_eq
              (Finset.sum_congr rfl fun k _ ↦ norm_exp_lacunary k w)).trans
              (lacunary_exp_sum_le_log (by norm_num : (1 : ℝ) < 4) n hw_pos)
            have hlog4 : 1 ≤ Real.log 4 := by
              rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
              linarith [Real.log_two_gt_d9]
            have hw_im_le : 1 / w.im ≤ 1 / z.im := by
              rw [rescaled_im_eq, one_div_div]
              exact div_le_div_of_nonneg_right (lacunaryScale_le_one n) hz0.le
            have hlog_div : Real.log (max 1 (1 / w.im)) / Real.log 4 ≤ Real.log (1 / z.im) :=
              (div_le_self (Real.log_nonneg (le_max_left _ _)) hlog4).trans
                (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
                  (max_le ((one_le_div hz0).mpr hz1) hw_im_le))
            exact hsum_q.trans (add_le_add hlog_div
              (div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)))
          have hterm1 : (ε / 10) * ‖quarticEnvelope w‖ * ‖lacunaryBlock n w‖ ≤
              (ε / 10) * (Real.log (1 / z.im) + 1) :=
            (mul_le_mul (mul_le_mul_of_nonneg_left (norm_quarticEnvelope_le_one hw_pos.le)
              (by positivity)) hL (norm_nonneg _) (by positivity)).trans_eq (by ring)
          linarith [hterm1, hnn_far, (by positivity : 0 ≤ (ε / 10) * Real.log (1 / z.im))]
      · have hnN : ¬ Near n := fun h ↦ hnear h.2
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnN h)), zero_add]
        have h := norm_lacunaryBlochTerm_le_far ε hz0.le (not_lt.mp hnear)
        rwa [abs_of_nonneg hε, pow_mul, show (1 / 4 : ℝ) ^ 4 = 1 / 256 by norm_num] at h
    · have hnN : ¬ Near n := fun h ↦ hn1 h.1
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnN h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hn1 h)), zero_add]
      simp [lacunaryBlochTerm, hn1]
  have hs_far : Summable g_far :=
    (((summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1 / 256 : ℝ)‖ < 1)).mul_left (ε / 10)).congr
      (g := fun n : ℕ ↦ (ε / 10) * (n : ℝ) * (1 / 256 : ℝ) ^ n)
      fun n ↦ by simp; ring).of_nonneg_of_le
      (fun n ↦ by dsimp [g_far]; split_ifs <;> positivity)
      (fun n ↦ by dsimp [g_far]; split_ifs <;> [exact le_rfl; positivity])
  have hsum_far : ∑' n, g_far n ≤ ε / 10 := by
    obtain ⟨hs_128, hval_128⟩ := summable_tsum_geom_tail_one
      (c := ε / 10) (r := (1 / 128 : ℝ)) (by positivity) (by norm_num) (by norm_num)
    refine (hs_far.tsum_le_tsum (fun n ↦ ?_) hs_128).trans (by rw [hval_128]; ring_nf; linarith)
    dsimp [g_far]; by_cases hn1 : 1 ≤ n
    · simp only [hn1, ↓reduceIte]
      have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn2 (by positivity))
        (by positivity)).trans_eq (by rw [mul_assoc, ← mul_pow]; norm_num)
    · simp [hn1]
  exact (hs.tsum_le_tsum hterm (hs_near.add hs_far)).trans
    ((hs_near.tsum_add hs_far).symm ▸ (add_le_add hsum_near hsum_far).trans_eq (by ring))

/-- Integrable power bound `‖exp (lacunaryBlochSeries ε (x + t * I))‖ ≤ exp (ε / 5) * t ^ (-ε / 5)`
for `0 < t ≤ 1`. -/
theorem norm_exp_lacunaryBlochSeries_le_rpow {ε : ℝ} (hε : 0 ≤ ε) {x t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    ‖exp (lacunaryBlochSeries ε ((x : ℂ) + (t : ℂ) * I))‖ ≤
      Real.exp (ε / 5) * t ^ (-(ε / 5)) := by
  set z : ℂ := (x : ℂ) + (t : ℂ) * I; have hz_im : z.im = t := by simp [z]
  have hlog := norm_lacunaryBlochSeries_le_log_strip hε (hz_im ▸ ht0) (hz_im ▸ ht1)
  rw [hz_im] at hlog; rw [norm_exp]
  have hre : (lacunaryBlochSeries ε z).re ≤ (ε / 5) * Real.log (1 / t) + ε / 5 :=
    (le_abs_self _).trans ((abs_re_le_norm _).trans hlog)
  refine (Real.exp_le_exp.mpr hre).trans_eq ?_
  rw [Real.exp_add, mul_comm (Real.exp _), Real.rpow_def_of_pos ht0]
  congr 2; rw [show 1 / t = t⁻¹ from one_div t, Real.log_inv]; ring

/-! ### 5. Bloch Membership and Failure of $\mathrm{BMOA}(\mathbb{H})$ -/

/-- `lacunaryBlochSeries ε` belongs to the upper half-plane Bloch space $\mathcal{B}(\mathbb{H})$
for every `ε ≥ 0`. -/
theorem isBlochUHP_lacunaryBlochSeries {ε : ℝ} (hε : 0 ≤ ε) :
    _root_.Complex.IsBlochUHP (lacunaryBlochSeries ε) := by
  refine ⟨fun z hz ↦ (hasDerivAt_lacunaryBlochSeries ε hz).differentiableAt.differentiableWithinAt,
    ⟨ε, fun z hz ↦ ?_⟩⟩
  rw [(hasDerivAt_lacunaryBlochSeries ε hz).deriv]
  exact im_mul_norm_lacunaryBlochSeriesDeriv_le hε hz.le

private lemma setLIntegral_comp_affine_pos {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (s : Set ℝ) (hs : MeasurableSet s) {c ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫⁻ x in s, f ((x - c) / ℓ) =
      ENNReal.ofReal ℓ * ∫⁻ u in (fun u : ℝ ↦ c + ℓ * u) ⁻¹' s, f u := by
  let g : ℝ → ℝ := fun u ↦ c + ℓ * u; let g_inv : ℝ → ℝ := fun x ↦ (x - c) / ℓ
  have hmap : Measure.map g volume = ENNReal.ofReal ℓ⁻¹ • (volume : Measure ℝ) := by
    rw [show g = (fun y : ℝ ↦ c + y) ∘ (fun u : ℝ ↦ ℓ • u) by ext u; simp [g, smul_eq_mul],
      ← Measure.map_map (by fun_prop : Measurable fun y : ℝ ↦ c + y)
        (by fun_prop : Measurable fun u : ℝ ↦ ℓ • u),
      Measure.map_addHaar_smul volume hℓ.ne', Module.finrank_self, pow_one,
      abs_of_pos (inv_pos.mpr hℓ), Measure.map_smul, (measurePreserving_add_left volume c).map_eq]
    fun_prop
  have hstep : ∫⁻ u in g ⁻¹' s, f u = ENNReal.ofReal ℓ⁻¹ * ∫⁻ x in s, f ((x - c) / ℓ) :=
    calc ∫⁻ u in g ⁻¹' s, f u = ∫⁻ u in g ⁻¹' s, (f ∘ g_inv) (g u) :=
          setLIntegral_congr_fun ((by dsimp [g]; fun_prop : Measurable g) hs)
            fun u _ ↦ by simp [g, g_inv]; field_simp [hℓ.ne']
      _ = ∫⁻ x in s, (f ∘ g_inv) x ∂Measure.map g volume := by
          rw [← setLIntegral_map hs (hf.comp (by dsimp [g_inv]; fun_prop)) (by dsimp [g]; fun_prop)]
      _ = ENNReal.ofReal ℓ⁻¹ * ∫⁻ x in s, f ((x - c) / ℓ) := by
          rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]; rfl
  rw [hstep, ← mul_assoc, ← ENNReal.ofReal_mul hℓ.le, mul_inv_cancel₀ hℓ.ne',
    ENNReal.ofReal_one, one_mul]

private lemma preimage_unit_Icc {c ℓ : ℝ} (hℓ : 0 < ℓ) :
    (fun u : ℝ ↦ c + ℓ * u) ⁻¹' Set.Icc c (c + ℓ) = Set.Icc (0 : ℝ) 1 := by
  ext u; simp only [Set.mem_preimage, Set.mem_Icc]
  exact ⟨fun _ ↦ ⟨by nlinarith, le_of_mul_le_mul_left (by linarith) hℓ⟩,
    fun _ ↦ by constructor <;> nlinarith⟩

private lemma preimage_unit_Ioc {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (fun v : ℝ ↦ (0 : ℝ) + ℓ * v) ⁻¹' Set.Ioc 0 ℓ = Set.Ioc (0 : ℝ) 1 := by
  ext v; simp only [Set.mem_preimage, Set.mem_Ioc, zero_add]
  exact ⟨fun _ ↦ ⟨by nlinarith, le_of_mul_le_mul_left (by linarith) hℓ⟩,
    fun _ ↦ by constructor <;> nlinarith⟩

private lemma rescaled_coord_eq (x y c ℓ : ℝ) :
    ((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ) =
      ((((x - c) / ℓ : ℝ) : ℂ) + ((y / ℓ : ℝ) : ℂ) * I) := by
  apply _root_.Complex.ext <;> simp [div_ofReal_re, div_ofReal_im]

private lemma exp_lacunary_split (k : ℕ) (u v : ℝ) :
    exp (2 * Real.pi * I * ((4 : ℝ) ^ k : ℂ) * ((u : ℂ) + (v : ℂ) * I)) =
      exp (-(2 * Real.pi * ((4 : ℝ) ^ k : ℂ) * (v : ℂ))) *
        exp (2 * Real.pi * I * ((4 : ℝ) ^ k : ℂ) * (u : ℂ)) := by
  rw [← exp_add]; congr 1
  have hI2 : (I : ℂ) * I = -1 := I_mul_I; push_cast
  linear_combination (2 * (Real.pi : ℂ) * (4 : ℂ) ^ k * (v : ℂ)) * hI2

private lemma norm_exp_neg_two_pi_four_sq (k : ℕ) (v : ℝ) :
    ‖exp (-(2 * Real.pi * ((4 : ℝ) ^ k : ℂ) * (v : ℂ)))‖ ^ 2 =
      Real.exp (-(4 * Real.pi * (4 : ℝ) ^ k * v)) := by
  rw [norm_exp, show (-(2 * Real.pi * ((4 : ℝ) ^ k : ℂ) * (v : ℂ))).re =
      -(2 * Real.pi * (4 : ℝ) ^ k * v) from by
    rw [show -(2 * Real.pi * ((4 : ℝ) ^ k : ℂ) * (v : ℂ)) =
      ((-(2 * Real.pi * (4 : ℝ) ^ k * v) : ℝ) : ℂ) by push_cast; ring, ofReal_re],
    ← Real.exp_nat_mul]; ring_nf

private lemma setLIntegral_Icc_rescaled_lacunary (c ℓ : ℝ) (hℓ : 0 < ℓ) (n : ℕ) (v : ℝ)
    (a : ℕ → ℂ) (F : ℂ → ℂ) (hF_cont : Continuous fun u : ℝ ↦ F ((u : ℂ) + (v : ℂ) * I))
    (hsplit : ∀ u : ℝ, F ((u : ℂ) + (v : ℂ) * I) =
      ∑ k ∈ Finset.Icc 1 n, a k * exp (2 * Real.pi * I * ((4 : ℝ) ^ k : ℂ) * (u : ℂ))) :
    ∫⁻ x in Set.Icc c (c + ℓ),
      ENNReal.ofReal (‖F ((((x - c) / ℓ : ℝ) : ℂ) + (v : ℂ) * I)‖ ^ 2) =
      ENNReal.ofReal ℓ * ENNReal.ofReal (∑ k ∈ Finset.Icc 1 n, ‖a k‖ ^ 2) := by
  have hf_meas : Measurable fun u : ℝ ↦ ENNReal.ofReal (‖F ((u : ℂ) + (v : ℂ) * I)‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (hF_cont.norm.pow 2).measurable
  rw [setLIntegral_comp_affine_pos hf_meas (Set.Icc c (c + ℓ)) measurableSet_Icc (c := c) hℓ,
    preimage_unit_Icc hℓ]; simp_rw [hsplit]
  congr 1; simpa using setLIntegral_Icc_unit_norm_sq_lacunarySum n (by norm_num : 1 < 4) a

private lemma setLIntegral_Ioc_mul_exp_neg_eq {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    ∫⁻ v in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (v * Real.exp (-(c * v))) =
      ENNReal.ofReal ((1 - (c * R + 1) * Real.exp (-(c * R))) / c ^ 2) := by
  have hc_cont : Continuous fun v : ℝ ↦ v * Real.exp (-(c * v)) :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  rw [← ofReal_integral_eq_lintegral_ofReal (hc_cont.intervalIntegrable 0 R).1
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun v hv ↦
      mul_nonneg hv.1.le (Real.exp_pos _).le)), ← intervalIntegral.integral_of_le hR]
  congr 1; set F : ℝ → ℝ := fun v ↦ -((c * v + 1) * Real.exp (-(c * v))) / c ^ 2
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F (v * Real.exp (-(c * v))) v := fun v _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t + 1) c v := by
      simpa using ((hasDerivAt_id v).const_mul c).add_const (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(c * t))) (-c * Real.exp (-(c * v))) v :=
      ((hasDerivAt_id v).const_mul c).neg.exp.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
    exact ((h1.mul h2).neg.div_const (c ^ 2)).congr_deriv (by field_simp [hc.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc_cont.intervalIntegrable _ _)]
  dsimp [F]; simp only [mul_zero, zero_add, neg_zero, Real.exp_zero, one_mul]; ring

private lemma unit_tent_exp_sum_ge (n : ℕ) :
    ENNReal.ofReal ((n : ℝ) / 8) ≤ ∫⁻ v in Set.Ioc (0 : ℝ) 1,
      ∑ k ∈ Finset.Icc 1 n, ENNReal.ofReal (4 * Real.pi ^ 2 * ((4 : ℝ) ^ k) ^ 2) *
        ENNReal.ofReal (v * Real.exp (-(4 * Real.pi * (4 : ℝ) ^ k * v))) := by
  rw [lintegral_finsetSum _ fun k _ ↦ by fun_prop]
  have hterm : ∀ k ∈ Finset.Icc 1 n, ENNReal.ofReal (1 / 8 : ℝ) ≤
      ∫⁻ v in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (4 * Real.pi ^ 2 * ((4 : ℝ) ^ k) ^ 2) *
        ENNReal.ofReal (v * Real.exp (-(4 * Real.pi * (4 : ℝ) ^ k * v))) := fun k hk ↦ by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_Ioc_mul_exp_neg_eq (by positivity) zero_le_one, mul_one,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_; set t : ℝ := 4 * Real.pi * (4 : ℝ) ^ k
    have h4k : (4 : ℝ) ≤ (4 : ℝ) ^ k :=
      (pow_one 4).symm.le.trans (pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hk).1)
    have ht_ge : 12 ≤ t := by dsimp [t]; nlinarith [Real.pi_gt_three]
    have hexp_ge : 2 * (t + 1) ≤ Real.exp t := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum; nlinarith
    have hrem : (t + 1) * Real.exp (-t) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos t) (by norm_num)]; linarith
    exact (by dsimp [t]; field_simp [Real.pi_ne_zero]; ring :
      (1 / 8 : ℝ) = (4 * Real.pi ^ 2 * ((4 : ℝ) ^ k) ^ 2) * ((1 / 2 : ℝ) / t ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg t))
        (by positivity))
  refine (Finset.sum_le_sum hterm).trans' ?_
  rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

private lemma main_tent_ge {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ENNReal.ofReal ((((ε / 10) ^ 2 * (n : ℝ)) / 5000) * lacunaryScale n) ≤
      ∫⁻ y in Set.Ioc 0 (lacunaryScale n),
        ∫⁻ x in Set.Icc (lacunaryCenter n) (lacunaryCenter n + lacunaryScale n),
          ENNReal.ofReal (‖((ε / 10 : ℝ) : ℂ) * (1 / (lacunaryScale n : ℂ)) *
            quarticEnvelope (((x : ℂ) + (y : ℂ) * I - (lacunaryCenter n : ℂ)) /
              (lacunaryScale n : ℂ)) *
            lacunaryBlockDeriv n (((x : ℂ) + (y : ℂ) * I - (lacunaryCenter n : ℂ)) /
              (lacunaryScale n : ℂ))‖ ^ 2 * y) := by
  set s : ℝ := ε / 10; have hs_pos : 0 < s := by positivity
  set c : ℝ := lacunaryCenter n; set ℓ : ℝ := lacunaryScale n
  have hℓ : 0 < ℓ := lacunaryScale_pos n
  let phi (v : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 n,
    (4 * Real.pi ^ 2 * ((4 : ℝ) ^ k) ^ 2) * (v * Real.exp (-(4 * Real.pi * (4 : ℝ) ^ k * v)))
  have hinner : ∀ y ∈ Set.Ioc 0 ℓ, ENNReal.ofReal ((s ^ 2 / 625 : ℝ) * phi (y / ℓ)) ≤
      ∫⁻ x in Set.Icc c (c + ℓ), ENNReal.ofReal (‖(s : ℂ) * (1 / (ℓ : ℂ)) *
        quarticEnvelope (((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ)) *
        lacunaryBlockDeriv n (((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ))‖ ^ 2 * y) :=
    fun y hy ↦ by
      have hy0 : 0 < y := hy.1; set v : ℝ := y / ℓ
      have hv0 : 0 < v := div_pos hy0 hℓ; have hv1 : v ≤ 1 := div_le_one_of_le₀ hy.2 hℓ.le
      have hpw : ∀ x ∈ Set.Icc c (c + ℓ), ENNReal.ofReal ((s ^ 2 / 625 : ℝ) * (y / ℓ ^ 2)) *
            ENNReal.ofReal (‖lacunaryBlockDeriv n ((((x - c) / ℓ : ℝ) : ℂ) + (v : ℂ) * I)‖ ^ 2) ≤
          ENNReal.ofReal (‖(s : ℂ) * (1 / (ℓ : ℂ)) *
            quarticEnvelope (((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ)) *
            lacunaryBlockDeriv n (((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ))‖ ^ 2 * y) :=
        fun x hx ↦ by
          set w : ℂ := (((x - c) / ℓ : ℝ) : ℂ) + (v : ℂ) * I
          have hEnv_ge := norm_quarticEnvelope_sq_ge_of_unit_box (w := w)
            (by simpa [w] using div_nonneg (sub_nonneg.mpr hx.1) hℓ.le)
            (by simpa [w] using div_le_one_of_le₀ (by linarith [hx.2]) hℓ.le)
            (by simp [w, hv0.le]) (by simp [w, hv1])
          rw [← ENNReal.ofReal_mul (by positivity), rescaled_coord_eq]
          change _ ≤ ENNReal.ofReal (‖(s : ℂ) * (1 / (ℓ : ℂ)) *
            quarticEnvelope w * lacunaryBlockDeriv n w‖ ^ 2 * y)
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
            norm_div, norm_one, norm_real, Real.norm_eq_abs, abs_of_pos hℓ]
          calc (s ^ 2 / 625 : ℝ) * (y / ℓ ^ 2) * ‖lacunaryBlockDeriv n w‖ ^ 2
              = (s ^ 2 * (1 / ℓ) ^ 2 * (1 / 625 : ℝ) * ‖lacunaryBlockDeriv n w‖ ^ 2) * y := by
                ring
            _ ≤ (s * (1 / ℓ) * ‖quarticEnvelope w‖ * ‖lacunaryBlockDeriv n w‖) ^ 2 * y := by
                have hm : (s ^ 2 * (1 / ℓ) ^ 2 * (1 / 625 : ℝ) * ‖lacunaryBlockDeriv n w‖ ^ 2) *
                      y ≤ (s ^ 2 * (1 / ℓ) ^ 2 * ‖quarticEnvelope w‖ ^ 2 *
                        ‖lacunaryBlockDeriv n w‖ ^ 2) * y := by gcongr
                exact hm.trans_eq (by ring)
      refine (setLIntegral_mono' measurableSet_Icc hpw).trans' ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      let a : ℕ → ℂ := fun k ↦
        (2 * Real.pi * I * ((4 : ℝ) ^ k : ℂ)) * exp (-(2 * Real.pi * ((4 : ℝ) ^ k : ℂ) * (v : ℂ)))
      rw [setLIntegral_Icc_rescaled_lacunary c ℓ hℓ n v a (lacunaryBlockDeriv n)
        (by unfold lacunaryBlockDeriv; fun_prop)
        (fun u ↦ Finset.sum_congr rfl fun k _ ↦ by rw [exp_lacunary_split k u v]; dsimp [a]; ring)]
      have ha_sq : ∀ k : ℕ, ‖a k‖ ^ 2 =
          (4 * Real.pi ^ 2 * ((4 : ℝ) ^ k) ^ 2) * Real.exp (-(4 * Real.pi * (4 : ℝ) ^ k * v)) :=
        fun k ↦ by
          have h1 := norm_exp_neg_two_pi_four_sq k v
          simp only [ofReal_ofNat] at h1
          dsimp [a]; rw [norm_mul, mul_pow, h1]; simp [abs_of_pos Real.pi_pos]; ring
      simp_rw [ha_sq]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      dsimp [phi, v]; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hℓ.ne']
  refine (setLIntegral_mono' measurableSet_Ioc hinner).trans' ?_
  have hcov := setLIntegral_comp_affine_pos
    (f := fun v : ℝ ↦ ENNReal.ofReal ((s ^ 2 / 625 : ℝ) * phi v))
    (by dsimp [phi]; fun_prop) (Set.Ioc 0 ℓ) measurableSet_Ioc (c := 0) hℓ
  rw [preimage_unit_Ioc hℓ] at hcov
  have hsum_eq : ∀ v ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((s ^ 2 / 625 : ℝ) * phi v) =
      ENNReal.ofReal (s ^ 2 / 625 : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        ENNReal.ofReal (4 * Real.pi ^ 2 * ((4 : ℝ) ^ k) ^ 2) *
          ENNReal.ofReal (v * Real.exp (-(4 * Real.pi * (4 : ℝ) ^ k * v))) := fun v hv ↦ by
    dsimp [phi]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (by positivity) (mul_nonneg hv.1.le (Real.exp_pos _).le)]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_mul (by positivity))
  have hunit_ge : ENNReal.ofReal (s ^ 2 * (n : ℝ) / 5000) ≤
      ∫⁻ v in Set.Ioc 0 1, ENNReal.ofReal ((s ^ 2 / 625 : ℝ) * phi v) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc hsum_eq,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      show ENNReal.ofReal (s ^ 2 * (n : ℝ) / 5000) = ENNReal.ofReal (s ^ 2 / 625 : ℝ) *
        ENNReal.ofReal ((n : ℝ) / 8) by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring]
    exact mul_le_mul_right (unit_tent_exp_sum_ge n) _
  rw [show (∫⁻ y in Set.Ioc 0 ℓ, ENNReal.ofReal ((s ^ 2 / 625 : ℝ) * phi (y / ℓ))) =
      ENNReal.ofReal ℓ * ∫⁻ v in Set.Ioc 0 1, ENNReal.ofReal ((s ^ 2 / 625 : ℝ) * phi v) by
    simpa only [sub_zero] using hcov,
    mul_comm ((s ^ 2 * (n : ℝ)) / 5000) ℓ, ENNReal.ofReal_mul hℓ.le]
  exact mul_le_mul_right hunit_ge _

private lemma envDeriv_tent_le {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    ∫⁻ y in Set.Ioc 0 (lacunaryScale n),
      ∫⁻ x in Set.Icc (lacunaryCenter n) (lacunaryCenter n + lacunaryScale n),
        ENNReal.ofReal (‖((ε / 10 : ℝ) : ℂ) * (1 / (lacunaryScale n : ℂ)) *
          (-4 * (((x : ℂ) + (y : ℂ) * I - (lacunaryCenter n : ℂ)) /
            (lacunaryScale n : ℂ) + I) ^ (-(5 : ℤ))) *
          lacunaryBlock n (((x : ℂ) + (y : ℂ) * I - (lacunaryCenter n : ℂ)) /
            (lacunaryScale n : ℂ))‖ ^ 2 * y) ≤
      ENNReal.ofReal (16 * (ε / 10) ^ 2 * lacunaryScale n) := by
  set s : ℝ := ε / 10; set c : ℝ := lacunaryCenter n; set ℓ : ℝ := lacunaryScale n
  have hℓ : 0 < ℓ := lacunaryScale_pos n
  have hinner : ∀ y ∈ Set.Ioc 0 ℓ, ∫⁻ x in Set.Icc c (c + ℓ),
      ENNReal.ofReal (‖(s : ℂ) * (1 / (ℓ : ℂ)) *
        (-4 * (((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ) + I) ^ (-(5 : ℤ))) *
        lacunaryBlock n (((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ))‖ ^ 2 * y) ≤
      ENNReal.ofReal (16 * s ^ 2) := fun y hy ↦ by
    have hy0 : 0 < y := hy.1; set v : ℝ := y / ℓ; have hv0 : 0 < v := div_pos hy0 hℓ
    have hpw : ∀ x ∈ Set.Icc c (c + ℓ), ENNReal.ofReal (‖(s : ℂ) * (1 / (ℓ : ℂ)) *
          (-4 * (((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ) + I) ^ (-(5 : ℤ))) *
          lacunaryBlock n (((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ))‖ ^ 2 * y) ≤
        ENNReal.ofReal (16 * s ^ 2 * (y / ℓ ^ 2)) *
          ENNReal.ofReal (‖lacunaryBlock n ((((x - c) / ℓ : ℝ) : ℂ) + (v : ℂ) * I)‖ ^ 2) :=
      fun x _ ↦ by
        set w : ℂ := (((x - c) / ℓ : ℝ) : ℂ) + (v : ℂ) * I
        have hE5_sq : ‖-4 * (w + I) ^ (-(5 : ℤ))‖ ^ 2 ≤ 16 := (pow_le_pow_left₀ (norm_nonneg _)
          (norm_neg_four_mul_add_I_zpow_neg_five_le (w := w) (by dsimp [w]; simp [hv0.le])) 2
          ).trans_eq (by norm_num)
        rw [rescaled_coord_eq, ← ENNReal.ofReal_mul (by positivity)]
        change ENNReal.ofReal (‖(s : ℂ) * (1 / (ℓ : ℂ)) * (-4 * (w + I) ^ (-(5 : ℤ))) *
          lacunaryBlock n w‖ ^ 2 * y) ≤ _
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), norm_div, norm_one, norm_real, Real.norm_eq_abs,
          abs_of_pos hℓ]
        have hm : s ^ 2 * (y / ℓ ^ 2) * ‖-4 * (w + I) ^ (-(5 : ℤ))‖ ^ 2 *
            ‖lacunaryBlock n w‖ ^ 2 ≤ s ^ 2 * (y / ℓ ^ 2) * 16 * ‖lacunaryBlock n w‖ ^ 2 := by
          gcongr
        exact (hm.trans' (by ring_nf; rfl)).trans_eq (by ring)
    refine (setLIntegral_mono' measurableSet_Icc hpw).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    let a : ℕ → ℂ := fun k ↦ exp (-(2 * Real.pi * ((4 : ℝ) ^ k : ℂ) * (v : ℂ)))
    rw [setLIntegral_Icc_rescaled_lacunary c ℓ hℓ n v a (lacunaryBlock n)
      (by unfold lacunaryBlock; fun_prop)
      (fun u ↦ Finset.sum_congr rfl fun k _ ↦ exp_lacunary_split k u v)]
    have ha_sq : ∀ k : ℕ, ‖a k‖ ^ 2 = Real.exp (-(4 * Real.pi * (4 : ℝ) ^ k * v)) :=
      fun k ↦ by dsimp [a]; simpa using norm_exp_neg_two_pi_four_sq k v
    simp_rw [ha_sq]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show 16 * s ^ 2 * (y / ℓ ^ 2) * ℓ = 16 * s ^ 2 * v by dsimp [v]; field_simp [hℓ.ne'],
      mul_assoc]
    have hmul1 : v * ∑ k ∈ Finset.Icc 1 n, Real.exp (-(4 * Real.pi * (4 : ℝ) ^ k * v)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr
        (by linarith [(by positivity : 0 < Real.pi * (4 : ℝ) ^ k * v)])) hv0.le).trans
        ((lacunary_mul_exp_sum_le (by norm_num : (1 : ℝ) < 4) n hv0).trans
          (div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)))
    nlinarith [(by positivity : 0 ≤ 16 * s ^ 2)]
  refine (setLIntegral_mono' measurableSet_Ioc hinner).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]

private lemma one_le_abs_sub_lacunaryCenter_of_mem_Icc {n m : ℕ} (hmn : m ≠ n) {x : ℝ}
    (hx : x ∈ Set.Icc (lacunaryCenter n) (lacunaryCenter n + lacunaryScale n)) :
    1 ≤ |x - lacunaryCenter m| := by
  have h1R : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
    simpa [Nat.cast_natAbs] using (by exact_mod_cast (by omega : 1 ≤ Int.natAbs ((n : ℤ) - m)) :
      (1 : ℝ) ≤ ((Int.natAbs ((n : ℤ) - m) : ℕ) : ℝ))
  have hcm : 2 ≤ |lacunaryCenter n - lacunaryCenter m| := by
    dsimp [lacunaryCenter]; rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]; linarith
  have hxc : |x - lacunaryCenter n| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2, lacunaryScale_le_one n]
  have htri := (abs_sub (x - lacunaryCenter m) (x - lacunaryCenter n)).trans_eq (add_comm _ _)
  rw [show (x - lacunaryCenter m) - (x - lacunaryCenter n) =
    lacunaryCenter n - lacunaryCenter m by ring] at htri; linarith

private lemma norm_sq_sub_add_le {A B₁ B₂ C : ℂ} (h : C = A + B₁ + B₂) :
    ‖A‖ ^ 2 ≤ 2 * ‖C‖ ^ 2 + 4 * ‖B₁‖ ^ 2 + 4 * ‖B₂‖ ^ 2 := by
  have hA : ‖A‖ ≤ ‖C‖ + ‖B₁‖ + ‖B₂‖ := by
    rw [show A = C - (B₁ + B₂) by rw [h]; ring]
    exact ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans_eq (by ring)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hA 2,
    sq_nonneg (‖C‖ - (‖B₁‖ + ‖B₂‖)), sq_nonneg (‖B₁‖ - ‖B₂‖)]

private lemma two_mul_ofReal_add_four_mul_ofReal {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : 2 * ENNReal.ofReal a + 4 * ENNReal.ofReal b + ENNReal.ofReal c =
      ENNReal.ofReal (2 * a + 4 * b + c) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hc]

private lemma setLIntegral_tent_add_const_le {c ℓ K : ℝ} (hℓ : 0 ≤ ℓ) (hK : 0 ≤ K)
    {F A B : ℝ → ℝ → ℝ≥0∞} (hA : Measurable fun p : ℝ × ℝ ↦ A p.1 p.2)
    (hB : Measurable fun p : ℝ × ℝ ↦ B p.1 p.2)
    (hpw : ∀ y ∈ Set.Ioc 0 ℓ, ∀ x ∈ Set.Icc c (c + ℓ),
      F x y ≤ 2 * A x y + 4 * B x y + ENNReal.ofReal K) :
    (∫⁻ y in Set.Ioc 0 ℓ, ∫⁻ x in Set.Icc c (c + ℓ), F x y) ≤
      2 * (∫⁻ y in Set.Ioc 0 ℓ, ∫⁻ x in Set.Icc c (c + ℓ), A x y) +
      4 * (∫⁻ y in Set.Ioc 0 ℓ, ∫⁻ x in Set.Icc c (c + ℓ), B x y) +
      ENNReal.ofReal (K * ℓ ^ 2) := by
  have hinner : ∀ y ∈ Set.Ioc 0 ℓ, ∫⁻ x in Set.Icc c (c + ℓ), F x y ≤
      2 * (∫⁻ x in Set.Icc c (c + ℓ), A x y) +
      4 * (∫⁻ x in Set.Icc c (c + ℓ), B x y) + ENNReal.ofReal (K * ℓ) := fun y hy ↦ by
    refine (setLIntegral_mono' measurableSet_Icc (hpw y hy)).trans_eq ?_
    have hm1 : Measurable fun x ↦ 2 * A x y :=
      (hA.comp (measurable_id.prodMk measurable_const)).const_mul 2
    have hm2 : Measurable fun x ↦ 4 * B x y :=
      (hB.comp (measurable_id.prodMk measurable_const)).const_mul 4
    rw [lintegral_add_left (f := fun x ↦ 2 * A x y + 4 * B x y) (hm1.add hm2),
      lintegral_add_left hm1, lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ (by norm_num), setLIntegral_const, Real.volume_Icc,
      add_sub_cancel_left, ← ENNReal.ofReal_mul hK]
  refine (setLIntegral_mono' measurableSet_Ioc hinner).trans_eq ?_
  have hi1 : Measurable fun y ↦ 2 * ∫⁻ x in Set.Icc c (c + ℓ), A x y :=
    (hA.lintegral_prod_left' (μ := volume.restrict (Set.Icc c (c + ℓ)))).const_mul 2
  have hi2 : Measurable fun y ↦ 4 * ∫⁻ x in Set.Icc c (c + ℓ), B x y :=
    (hB.lintegral_prod_left' (μ := volume.restrict (Set.Icc c (c + ℓ)))).const_mul 4
  rw [lintegral_add_left (f := fun y ↦ (2 * ∫⁻ x in Set.Icc c (c + ℓ), A x y) +
      4 * ∫⁻ x in Set.Icc c (c + ℓ), B x y) (hi1.add hi2), lintegral_add_left hi1,
    lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num),
    setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (mul_nonneg hK hℓ)]
  congr 2; ring

/-- `lacunaryBlochSeries ε` does **not** belong to $\mathrm{BMOA}(\mathbb{H})$ for any `ε > 0`. -/
theorem not_isBMOAUHP_lacunaryBlochSeries {ε : ℝ} (hε : 0 < ε) :
    ¬ _root_.Complex.IsBMOAUHP (lacunaryBlochSeries ε) := by
  rw [_root_.Complex.isBMOAUHP_iff]; rintro ⟨_, C, hC, hcar⟩
  set s : ℝ := ε / 10; have hs_pos : 0 < s := by positivity
  set n : ℕ := max 2 (Nat.ceil (5000 * (2 * C + 848 * s ^ 2 + 1) / s ^ 2))
  have hn1 : 1 ≤ n := le_trans (by norm_num) (le_max_left _ _)
  set c : ℝ := lacunaryCenter n; set ℓ : ℝ := lacunaryScale n
  have hℓ : 0 < ℓ := lacunaryScale_pos n; have hℓ1 : ℓ ≤ 1 := lacunaryScale_le_one n
  have hcar_n := hcar c (c + ℓ) (by linarith)
  rw [_root_.Complex.carlesonEnergyUHP_eq_setLIntegral_prod, add_sub_cancel_left] at hcar_n
  let carF (x y : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (‖deriv (lacunaryBlochSeries ε) ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * y)
  let mainF (x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (‖(s : ℂ) * (1 / (ℓ : ℂ)) *
    quarticEnvelope (((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ)) *
    lacunaryBlockDeriv n (((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ))‖ ^ 2 * y)
  let envF (x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (‖(s : ℂ) * (1 / (ℓ : ℂ)) *
    (-4 * (((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ) + I) ^ (-(5 : ℤ))) *
    lacunaryBlock n (((x : ℂ) + (y : ℂ) * I - (c : ℂ)) / (ℓ : ℂ))‖ ^ 2 * y)
  have hpw : ∀ y ∈ Set.Ioc 0 ℓ, ∀ x ∈ Set.Icc c (c + ℓ),
      mainF x y ≤ 2 * carF x y + 4 * envF x y + ENNReal.ofReal (784 * s ^ 2) := fun y hy x hx ↦ by
    have hy0 : 0 < y := hy.1; set z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hz : 0 < z.im := by simp [z, hy0]
    set w : ℂ := (z - (c : ℂ)) / (ℓ : ℂ)
    set A : ℂ := (s : ℂ) * (1 / (ℓ : ℂ)) * quarticEnvelope w * lacunaryBlockDeriv n w
    set B₁ : ℂ := (s : ℂ) * (1 / (ℓ : ℂ)) * (-4 * (w + I) ^ (-(5 : ℤ))) * lacunaryBlock n w
    classical
    set B₂ : ℂ := ∑' m : ℕ, if m = n then 0 else lacunaryBlochTermDeriv ε m z
    have hd_eq : deriv (lacunaryBlochSeries ε) z = A + B₁ + B₂ := by
      rw [(hasDerivAt_lacunaryBlochSeries ε hz).deriv, lacunaryBlochSeriesDeriv]
      have hs_off : Summable fun m : ℕ ↦
          if m = n then (0 : ℂ) else lacunaryBlochTermDeriv ε m z :=
        (summable_lacunaryBlochTermDeriv_at ε hz.le).of_norm_bounded fun m ↦ by
          split_ifs <;> [simp; exact le_rfl]
      rw [show (fun m : ℕ ↦ lacunaryBlochTermDeriv ε m z) = fun m : ℕ ↦
          (if m = n then lacunaryBlochTermDeriv ε n z else 0) +
            (if m = n then 0 else lacunaryBlochTermDeriv ε m z) by
          ext m; split_ifs with hm <;> simp [hm],
        (hasSum_ite_eq n _).summable.tsum_add hs_off, tsum_ite_eq,
        show lacunaryBlochTermDeriv ε n z = A + B₁ by
          simp only [lacunaryBlochTermDeriv, hn1, ↓reduceIte]; dsimp [A, B₁, w, c, ℓ, s]; ring,
        add_assoc]
    have hB₂_norm : ‖B₂‖ ≤ 14 * s := by
      have hs_off : Summable fun m : ℕ ↦
          ‖if m = n then (0 : ℂ) else lacunaryBlochTermDeriv ε m z‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun m ↦ by split_ifs <;> [simp; exact le_rfl])
          (summable_lacunaryBlochTermDeriv_at ε hz.le)
      have hle_m : ∀ m : ℕ, ‖if m = n then (0 : ℂ) else lacunaryBlochTermDeriv ε m z‖ ≤
          13 * s * (1 / 16 : ℝ) ^ m := fun m ↦ by
        by_cases hmn : m = n
        · simp only [hmn, ↓reduceIte, norm_zero]; positivity
        · simp only [hmn, ↓reduceIte]
          have hf := norm_lacunaryBlochTermDeriv_le_far_closedUHP ε hz.le
            (by simpa [z] using one_le_abs_sub_lacunaryCenter_of_mem_Icc hmn hx)
          rw [abs_of_nonneg hε.le] at hf; exact hf.trans_eq (by dsimp [s]; ring)
      refine (norm_tsum_le_tsum_norm hs_off).trans ((hs_off.tsum_le_tsum hle_m
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).trans ?_)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; nlinarith
    dsimp [mainF, carF, envF]
    rw [two_mul_ofReal_add_four_mul_ofReal (by positivity) (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      change ‖A‖ ^ 2 * y ≤
        2 * (‖deriv (lacunaryBlochSeries ε) z‖ ^ 2 * y) + 4 * (‖B₁‖ ^ 2 * y) + 784 * s ^ 2
      nlinarith [hy0, norm_sq_sub_add_le hd_eq, hy.2.trans hℓ1,
        pow_le_pow_left₀ (norm_nonneg _) hB₂_norm 2])
  have hmeas_car : Measurable fun p : ℝ × ℝ ↦ carF p.1 p.2 := ENNReal.measurable_ofReal.comp
    ((((measurable_deriv _).comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      (p.1 : ℂ) + (p.2 : ℂ) * I)).norm.pow_const 2).mul measurable_snd)
  have hmeas_env : Measurable fun p : ℝ × ℝ ↦ envF p.1 p.2 :=
    ENNReal.measurable_ofReal.comp ((((measurable_const.mul (measurable_const.mul (by
      simp_rw [zpow_neg, show (5 : ℤ) = (5 : ℕ) from rfl, zpow_natCast]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        (((p.1 : ℂ) + (p.2 : ℂ) * I - (c : ℂ)) / (ℓ : ℂ) + I) ^ 5).measurable.inv))).mul
      (by unfold lacunaryBlock; fun_prop : Continuous fun p : ℝ × ℝ ↦
        lacunaryBlock n (((p.1 : ℂ) + (p.2 : ℂ) * I - (c : ℂ)) /
          (ℓ : ℂ))).measurable).norm.pow_const 2).mul measurable_snd)
  have hcomb : ENNReal.ofReal (((s ^ 2 * (n : ℝ)) / 5000) * ℓ) ≤
      ENNReal.ofReal ((2 * C + 848 * s ^ 2) * ℓ) :=
    (main_tent_ge hε n).trans (((setLIntegral_tent_add_const_le hℓ.le (by positivity)
      hmeas_car hmeas_env hpw).trans (add_le_add (add_le_add
      (mul_le_mul_right hcar_n 2) (mul_le_mul_right (envDeriv_tent_le hε.le n) 4))
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by nlinarith : ℓ ^ 2 ≤ ℓ)
        (by positivity))))).trans_eq
      (by
        rw [two_mul_ofReal_add_four_mul_ofReal (mul_nonneg hC hℓ.le)
          (by positivity) (by positivity)]
        dsimp [s, ℓ]; congr 1; ring))
  have hmul : 5000 * (2 * C + 848 * s ^ 2 + 1) ≤ s ^ 2 * (n : ℝ) := by
    rw [mul_comm (s ^ 2) (n : ℝ), ← div_le_iff₀ (by positivity : 0 < s ^ 2)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  nlinarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb,
    mul_lt_mul_of_pos_right (by linarith : 2 * C + 848 * s ^ 2 < s ^ 2 * (n : ℝ) / 5000) hℓ]

end PaperLib.Complex
