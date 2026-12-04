module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Polynomial

/-!
# Mehler--Heine Asymptotics for Legendre Polynomials and Extreme-Zero Bessel Limits

Establishes the classical Mehler--Heine local edge asymptotics for Legendre polynomials
`Polynomial.legendre` (`Polynomial.jacobiPoly ℝ 0 0`) near the right endpoint `1`, deduces
Szegő's Bessel-$J_0$ limit for the extreme Legendre zeros `Polynomial.jacobiLargestZero 0 0 n`
and `Polynomial.jacobiSmallestZero 0 0 n` (together with the half-degree shifted scaling), and
provides concrete degree-two and first-Bessel-zero evaluations and sharpness bounds (G. Szegő,
*Orthogonal Polynomials*, 4th ed., American Mathematical Society, 1975, Section 6.3 and
Theorems 8.1.1--8.1.2):

1. **Jacobi--Legendre identification**: `Polynomial.jacobiPoly ℝ 0 0 n = Polynomial.legendre n`
   for all `n : ℕ`, transferring the canonical ascending root enumeration `jacobiZero 0 0 n` and
   extreme zeros `jacobiLargestZero 0 0 n`, `jacobiSmallestZero 0 0 n` directly to `legendre n`.
2. **Mehler--Heine asymptotics on compact sets**: uniform convergence on every compact `K : Set ℝ`
   (and pointwise convergence on `ℝ`) for both the algebraic endpoint scaling
   `P_n(1 - z^2 / (2 n^2)) → J_0(z)` (`tendstoUniformlyOn_legendre_mehlerHeine`,
   `tendsto_legendre_mehlerHeine`) and the classical angular scaling `P_n(cos(z / n)) → J_0(z)`
   (`tendstoUniformlyOn_legendre_cos_div`, `tendsto_legendre_cos_div`).
3. **Extreme-zero Bessel-$J_0$ asymptotics**: convergence
   `2 * n^2 * (1 - jacobiLargestZero 0 0 n) → j_{0, 1}^2` and
   `2 * n^2 * (1 + jacobiSmallestZero 0 0 n) → j_{0, 1}^2` where `j_{0, 1} = Real.besselJZero 1`,
   together with the half-degree shifted limit
   `m^2 * ((1 - jacobiLargestZero 0 0 ((m - 1) / 2 + 1)) / 2) → j_{0, 1}^2`.
4. **Base-case evaluations and sharpness bounds**: exact degree-two evaluations
   `jacobiLargestZero 0 0 2 = 1 / √3` and `jacobiSmallestZero 0 0 2 = -(1 / √3)`, explicit
   enclosure `2 < Real.besselJZero 1 ∧ Real.besselJZero 1 < 3`, strict finite-degree discrepancy
   at `n = 2`, and sharpness of the factor `2` in `1 - z^2 / (2 n^2)`.

## Main declarations

* `Polynomial.jacobiPoly_zero_zero_eq_legendre`, `Polynomial.eval_legendre_jacobiZero`,
  `Polynomial.eval_legendre_jacobiLargestZero`,
  `Polynomial.mem_roots_legendre_iff_exists_jacobiZero`.
* `Polynomial.tendstoUniformlyOn_legendre_mehlerHeine`, `Polynomial.tendsto_legendre_mehlerHeine`,
  `Polynomial.tendstoUniformlyOn_legendre_cos_div`, `Polynomial.tendsto_legendre_cos_div`.
* `Polynomial.tendsto_two_mul_sq_mul_one_sub_jacobiLargestZero_legendre`,
  `Polynomial.tendsto_two_mul_sq_mul_one_add_jacobiSmallestZero_legendre`,
  `Polynomial.tendsto_sq_mul_half_one_sub_jacobiLargestZero_legendre`.
* `Polynomial.jacobiLargestZero_legendre_two`, `Polynomial.jacobiSmallestZero_legendre_two`,
  `Polynomial.besselJZero_one_bounds`,
  `Polynomial.two_mul_sq_one_sub_jacobiLargestZero_two_lt_besselJZero_one_sq`,
  `Polynomial.not_tendsto_legendre_unhalved_mehlerHeine`.
-/

public section

noncomputable section

open Finset Filter Set
open scoped Nat Topology

namespace Polynomial

/-! ### Section 1: Identification of `jacobiPoly ℝ 0 0` with `legendre` -/

private lemma legendre_eval_eq_sum_one_sub_div_two (n : ℕ) (t : ℝ) :
    (legendre n).eval t =
      ∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * ((n + k).choose n : ℝ) * ((1 - t) / 2) ^ k := by
  rw [legendre_eval, aeval_eq_sum_range, natDegree_shiftedLegendre]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def, eq_intCast, coeff_shiftedLegendre]
  push_cast
  ring

/-- The classical Jacobi polynomial `jacobiPoly ℝ 0 0 n` of parameters `α = β = 0` coincides with
the degree-`n` Legendre polynomial `Polynomial.legendre n`. -/
theorem jacobiPoly_zero_zero_eq_legendre (n : ℕ) :
    jacobiPoly ℝ 0 0 n = legendre n := by
  apply Polynomial.funext
  intro t
  rw [jacobiPoly_eq_sum_sub_one, eval_finsetSum, legendre_eval_eq_sum_one_sub_div_two]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hch1 : Ring.choose ((0 : ℝ) + n) (n - k) = (n.choose k : ℝ) := by
    rw [zero_add, Ring.choose_natCast, Nat.choose_symm hkn]
  have hch2 : Ring.choose ((n : ℝ) + 0 + 0 + k) k = ((n + k).choose n : ℝ) := by
    rw [add_zero, add_zero, ← Nat.cast_add, Ring.choose_natCast, Nat.choose_symm_add]
  have hpow : (2⁻¹ * (t - 1)) ^ k = (-1 : ℝ) ^ k * ((1 - t) / 2) ^ k := by
    rw [show 2⁻¹ * (t - 1) = (-1 : ℝ) * ((1 - t) / 2) by ring, mul_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one, hch1, hch2, hpow]
  ring

/-- Every `jacobiZero 0 0 n k` is a root of `Polynomial.legendre n`. -/
theorem eval_legendre_jacobiZero (n : ℕ) (k : Fin n) :
    (legendre n).eval (jacobiZero 0 0 n k) = 0 := by
  rw [← jacobiPoly_zero_zero_eq_legendre]
  exact eval_jacobiZero neg_one_lt_zero neg_one_lt_zero n k

/-- For `0 < n`, `jacobiLargestZero 0 0 n` is a root of `Polynomial.legendre n`. -/
theorem eval_legendre_jacobiLargestZero {n : ℕ} (hn : 0 < n) :
    (legendre n).eval (jacobiLargestZero 0 0 n) = 0 := by
  rw [← jacobiPoly_zero_zero_eq_legendre]
  exact eval_jacobiLargestZero neg_one_lt_zero neg_one_lt_zero hn

/-- Real roots of `Polynomial.legendre n` are exhausted by `jacobiZero 0 0 n`. -/
theorem mem_roots_legendre_iff_exists_jacobiZero {n : ℕ} {x : ℝ} :
    x ∈ (legendre n).roots ↔ ∃ k : Fin n, jacobiZero 0 0 n k = x := by
  rw [← jacobiPoly_zero_zero_eq_legendre]
  exact mem_roots_jacobiPoly_iff_exists_jacobiZero neg_one_lt_zero neg_one_lt_zero

/-! ### Section 2: Mehler--Heine Asymptotics on Compact Subsets of `ℝ` -/

private def mehlerCoeff (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((n + k).choose n : ℝ) / (n : ℝ) ^ (2 * k)

private lemma mehlerCoeff_nonneg (n k : ℕ) : 0 ≤ mehlerCoeff n k := by
  unfold mehlerCoeff
  positivity

private lemma mehlerCoeff_le {n k : ℕ} (hkn : k ≤ n) :
    mehlerCoeff n k ≤ (2 : ℝ) ^ k / ((k ! : ℝ) * (k ! : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : k = 0 := Nat.le_zero.mp hkn
    simp [mehlerCoeff]
  have h1 : k ! * n.choose k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have h2 : k ! * (n + k).choose n ≤ (2 * n) ^ k := by
    rw [Nat.choose_symm_add, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow (n + k) k).trans (Nat.pow_le_pow_left (by omega) k)
  have hmul_nat : (k ! * n.choose k) * (k ! * (n + k).choose n) ≤ n ^ k * (2 * n) ^ k :=
    Nat.mul_le_mul h1 h2
  have hmul : ((k ! : ℝ) * (k ! : ℝ)) * ((n.choose k : ℝ) * ((n + k).choose n : ℝ)) ≤
      (2 : ℝ) ^ k * (n : ℝ) ^ (2 * k) := by
    have hcast : (((k ! * n.choose k) * (k ! * (n + k).choose n) : ℕ) : ℝ) ≤
        ((n ^ k * (2 * n) ^ k : ℕ) : ℝ) := by exact_mod_cast hmul_nat
    push_cast at hcast
    calc ((k ! : ℝ) * (k ! : ℝ)) * ((n.choose k : ℝ) * ((n + k).choose n : ℝ))
        ≤ (n : ℝ) ^ k * (2 * (n : ℝ)) ^ k := by linarith
      _ = (2 : ℝ) ^ k * (n : ℝ) ^ (2 * k) := by rw [mul_pow, pow_mul]; ring
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) * (k ! : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (2 * k) := by positivity
  rw [mehlerCoeff, div_le_div_iff₀ hn_pos hfac_pos]
  linarith

private lemma tendsto_finset_range_prod_one {f : ℕ → ℕ → ℝ}
    (hf : ∀ j, Tendsto (f j) atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun n ↦ ∏ j ∈ Finset.range k, f j n) atTop (𝓝 1) := by
  induction k with
  | zero => simp [Finset.range_zero]
  | succ m ih =>
    simp only [Finset.prod_range_succ]
    simpa using ih.mul (hf m)

private lemma tendsto_mehlerCoeff (k : ℕ) :
    Tendsto (fun n : ℕ ↦ mehlerCoeff n k) atTop (𝓝 (((k ! : ℝ) * (k ! : ℝ))⁻¹)) := by
  let p₁ : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (n : ℝ))
  let p₂ : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range k, (1 + ((k - j : ℕ) : ℝ) / (n : ℝ))
  have hp₁ : Tendsto p₁ atTop (𝓝 1) :=
    tendsto_finset_range_prod_one (fun j ↦ by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (j : ℝ))).div_atTop tendsto_natCast_atTop_atTop)) k
  have hp₂ : Tendsto p₂ atTop (𝓝 1) :=
    tendsto_finset_range_prod_one (fun j ↦ by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := ((k - j : ℕ) : ℝ))).div_atTop tendsto_natCast_atTop_atTop)) k
  have hlim : Tendsto (fun n ↦ ((k ! : ℝ) * (k ! : ℝ))⁻¹ * (p₁ n * p₂ n))
      atTop (𝓝 (((k ! : ℝ) * (k ! : ℝ))⁻¹)) := by
    simpa using tendsto_const_nhds.mul (hp₁.mul hp₂)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hkn : k ≤ n := (le_max_left k 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right k 1).trans hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hprod₁ : p₁ n * (n : ℝ) ^ k = (k ! : ℝ) * (n.choose k : ℝ) := by
    have hconst : ((n : ℝ) ^ k) = ∏ _j ∈ range k, (n : ℝ) := by simp
    rw [hconst, ← prod_mul_distrib]
    have hcongr : ∏ j ∈ range k, ((1 - (j : ℝ) / (n : ℝ)) * (n : ℝ)) =
        ((∏ j ∈ range k, (n - j) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine prod_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := (mem_range.mp hj).le.trans hkn
      rw [Nat.cast_sub hjn]
      field_simp [hn_ne]
    rw [hcongr, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rfl
  have hprod₂ : p₂ n * (n : ℝ) ^ k = (k ! : ℝ) * ((n + k).choose n : ℝ) := by
    have hconst : ((n : ℝ) ^ k) = ∏ _j ∈ range k, (n : ℝ) := by simp
    rw [hconst, ← prod_mul_distrib]
    have hcongr : ∏ j ∈ range k, ((1 + ((k - j : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ)) =
        ((∏ j ∈ range k, (n + k - j) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine prod_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := (mem_range.mp hj).le
      have hsub : n + k - j = n + (k - j) := by omega
      rw [hsub, Nat.cast_add]
      field_simp [hn_ne]
    rw [hcongr, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_symm_add]
    push_cast
    rfl
  have hmul : (p₁ n * p₂ n) * (n : ℝ) ^ (2 * k) =
      ((k ! : ℝ) * (k ! : ℝ)) * ((n.choose k : ℝ) * ((n + k).choose n : ℝ)) := by
    calc (p₁ n * p₂ n) * (n : ℝ) ^ (2 * k)
        = (p₁ n * (n : ℝ) ^ k) * (p₂ n * (n : ℝ) ^ k) := by rw [pow_mul]; ring
      _ = ((k ! : ℝ) * (k ! : ℝ)) * ((n.choose k : ℝ) * ((n + k).choose n : ℝ)) := by
          rw [hprod₁, hprod₂]; ring
  rw [mehlerCoeff]
  have hn2k_ne : (n : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hn_ne
  field_simp [hfac_ne, hn2k_ne]
  linarith

private lemma summable_two_mul_pow_div_sq_factorial {M : ℝ} (hM : 0 ≤ M) :
    Summable (fun k : ℕ ↦ (2 * M) ^ k / ((k ! : ℝ) * (k ! : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (Real.summable_pow_div_factorial (2 * M))
  have h1 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast k.factorial_pos
  have hfac : (k ! : ℝ) ≤ (k ! : ℝ) * (k ! : ℝ) := le_mul_of_one_le_right (by positivity) h1
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

private lemma tendstoUniformlyOn_pow_of_bdd {K : Set ℝ} {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ z ∈ K, |v z| ≤ M) (hu : TendstoUniformlyOn u v atTop K) (k : ℕ) :
    TendstoUniformlyOn (fun n z ↦ u n z ^ k) (fun z ↦ v z ^ k) atTop K := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
      Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε
  | succ k ih =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := (Metric.tendstoUniformlyOn_iff.mp hu) 1 zero_lt_one
    have hC1 : 0 < M + 1 := by linarith
    have hC2 : 0 < M ^ k + 1 := by positivity
    have h2 := (Metric.tendstoUniformlyOn_iff.mp ih) (ε / (2 * (M + 1))) (by positivity)
    have h3 := (Metric.tendstoUniformlyOn_iff.mp hu) (ε / (2 * (M ^ k + 1))) (by positivity)
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3 z hz
    have hvz : |v z| ≤ M := hv z hz
    have huz : |u n z| ≤ M + 1 := by
      have hd : |v z - u n z| < 1 := by simpa [Real.dist_eq] using hn1 z hz
      linarith [abs_sub_abs_le_abs_sub (u n z) (v z), abs_sub_comm (v z) (u n z)]
    have hvk : |v z ^ k| ≤ M ^ k := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hvz k
    have hd_ih : |u n z ^ k - v z ^ k| < ε / (2 * (M + 1)) := by
      simpa [Real.dist_eq, abs_sub_comm] using hn2 z hz
    have hd_u : |u n z - v z| < ε / (2 * (M ^ k + 1)) := by
      simpa [Real.dist_eq, abs_sub_comm] using hn3 z hz
    rw [Real.dist_eq, abs_sub_comm]
    calc |u n z ^ (k + 1) - v z ^ (k + 1)|
        = |u n z * (u n z ^ k - v z ^ k) + (u n z - v z) * v z ^ k| := by congr 1; ring
      _ ≤ |u n z * (u n z ^ k - v z ^ k)| + |(u n z - v z) * v z ^ k| := abs_add_le _ _
      _ = |u n z| * |u n z ^ k - v z ^ k| + |u n z - v z| * |v z ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ (M + 1) * |u n z ^ k - v z ^ k| + |u n z - v z| * (M ^ k + 1) := by
          gcongr
          linarith
      _ < (M + 1) * (ε / (2 * (M + 1))) + (ε / (2 * (M ^ k + 1))) * (M ^ k + 1) := by
          have hlt1 : (M + 1) * |u n z ^ k - v z ^ k| < (M + 1) * (ε / (2 * (M + 1))) :=
            mul_lt_mul_of_pos_left hd_ih hC1
          have hlt2 : |u n z - v z| * (M ^ k + 1) < (ε / (2 * (M ^ k + 1))) * (M ^ k + 1) :=
            mul_lt_mul_of_pos_right hd_u hC2
          linarith
      _ = ε := by
          field_simp [hC1.ne', hC2.ne']
          ring

private lemma tendstoUniformlyOn_mehlerTerm {K : Set ℝ} {u : ℕ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ z ∈ K, |z ^ 2 / 4| ≤ M)
    (hu : TendstoUniformlyOn u (fun z ↦ z ^ 2 / 4) atTop K) (k : ℕ) :
    TendstoUniformlyOn
      (fun n z ↦ (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k)
      (fun z ↦ (-1 : ℝ) ^ k * ((k ! : ℝ) * (k ! : ℝ))⁻¹ * (z ^ 2 / 4) ^ k) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hpow := tendstoUniformlyOn_pow_of_bdd hM hv hu k
  have h1 := (Metric.tendstoUniformlyOn_iff.mp hpow) 1 zero_lt_one
  have hC1 : 0 < ((k ! : ℝ) * (k ! : ℝ))⁻¹ := by positivity
  have hC2 : 0 < M ^ k + 1 := by positivity
  have h2 := (Metric.tendstoUniformlyOn_iff.mp hpow)
    (ε / (2 * ((k ! : ℝ) * (k ! : ℝ))⁻¹)) (by positivity)
  have h3 := (Metric.tendsto_atTop.mp (tendsto_mehlerCoeff k))
    (ε / (2 * (M ^ k + 1))) (by positivity)
  rcases h3 with ⟨N₃, hN₃⟩
  filter_upwards [h1, h2, eventually_ge_atTop N₃] with n hn1 hn2 hn3 z hz
  have hvzk : |(z ^ 2 / 4) ^ k| ≤ M ^ k := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv z hz) k
  have huzk : |u n z ^ k| ≤ M ^ k + 1 := by
    have hd : |(z ^ 2 / 4) ^ k - u n z ^ k| < 1 := by simpa [Real.dist_eq] using hn1 z hz
    linarith [abs_sub_abs_le_abs_sub (u n z ^ k) ((z ^ 2 / 4) ^ k),
      abs_sub_comm ((z ^ 2 / 4) ^ k) (u n z ^ k)]
  have hd_pow : |u n z ^ k - (z ^ 2 / 4) ^ k| < ε / (2 * ((k ! : ℝ) * (k ! : ℝ))⁻¹) := by
    simpa [Real.dist_eq, abs_sub_comm] using hn2 z hz
  have hd_c : |mehlerCoeff n k - ((k ! : ℝ) * (k ! : ℝ))⁻¹| < ε / (2 * (M ^ k + 1)) := by
    simpa [Real.dist_eq] using hN₃ n hn3
  rw [Real.dist_eq, abs_sub_comm]
  have hsign : |(-1 : ℝ) ^ k| = 1 := by simp
  calc |(-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k -
          (-1 : ℝ) ^ k * ((k ! : ℝ) * (k ! : ℝ))⁻¹ * (z ^ 2 / 4) ^ k|
      = |(-1 : ℝ) ^ k| * |(mehlerCoeff n k - ((k ! : ℝ) * (k ! : ℝ))⁻¹) * u n z ^ k +
          ((k ! : ℝ) * (k ! : ℝ))⁻¹ * (u n z ^ k - (z ^ 2 / 4) ^ k)| := by
        rw [← abs_mul]; congr 2; ring
    _ ≤ |mehlerCoeff n k - ((k ! : ℝ) * (k ! : ℝ))⁻¹| * |u n z ^ k| +
          ((k ! : ℝ) * (k ! : ℝ))⁻¹ * |u n z ^ k - (z ^ 2 / 4) ^ k| := by
        rw [hsign, one_mul]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hC1]
    _ ≤ |mehlerCoeff n k - ((k ! : ℝ) * (k ! : ℝ))⁻¹| * (M ^ k + 1) +
          ((k ! : ℝ) * (k ! : ℝ))⁻¹ * |u n z ^ k - (z ^ 2 / 4) ^ k| := by gcongr
    _ < (ε / (2 * (M ^ k + 1))) * (M ^ k + 1) +
          ((k ! : ℝ) * (k ! : ℝ))⁻¹ * (ε / (2 * ((k ! : ℝ) * (k ! : ℝ))⁻¹)) := by
        have hlt1 := mul_lt_mul_of_pos_right hd_c hC2
        have hlt2 := mul_lt_mul_of_pos_left hd_pow hC1
        linarith
    _ = ε := by
        field_simp [hC1.ne', hC2.ne']
        ring

private lemma tendstoUniformlyOn_finset_sum_mehlerTerm {K : Set ℝ} {u : ℕ → ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ z ∈ K, |z ^ 2 / 4| ≤ M)
    (hu : TendstoUniformlyOn u (fun z ↦ z ^ 2 / 4) atTop K) (m : ℕ) :
    TendstoUniformlyOn
      (fun n z ↦ ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k)
      (fun z ↦ ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * ((k ! : ℝ) * (k ! : ℝ))⁻¹ * (z ^ 2 / 4) ^ k)
      atTop K := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
      Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := (Metric.tendstoUniformlyOn_iff.mp ih) (ε / 2) (half_pos hε)
    have h2 := (Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_mehlerTerm hM hv hu m))
      (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with n hn1 hn2 z hz
    have hd1 : |(∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * ((k ! : ℝ) * (k ! : ℝ))⁻¹ * (z ^ 2 / 4) ^ k) -
        ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k| < ε / 2 := by
      simpa [Real.dist_eq] using hn1 z hz
    have hd2 : |(-1 : ℝ) ^ m * ((m ! : ℝ) * (m ! : ℝ))⁻¹ * (z ^ 2 / 4) ^ m -
        (-1 : ℝ) ^ m * mehlerCoeff n m * u n z ^ m| < ε / 2 := by
      simpa [Real.dist_eq] using hn2 z hz
    rw [Real.dist_eq]
    calc |(∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * ((k ! : ℝ) * (k ! : ℝ))⁻¹ * (z ^ 2 / 4) ^ k +
            (-1 : ℝ) ^ m * ((m ! : ℝ) * (m ! : ℝ))⁻¹ * (z ^ 2 / 4) ^ m) -
          (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k +
            (-1 : ℝ) ^ m * mehlerCoeff n m * u n z ^ m)|
        = |((∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * ((k ! : ℝ) * (k ! : ℝ))⁻¹ * (z ^ 2 / 4) ^ k) -
              ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k) +
            ((-1 : ℝ) ^ m * ((m ! : ℝ) * (m ! : ℝ))⁻¹ * (z ^ 2 / 4) ^ m -
              (-1 : ℝ) ^ m * mehlerCoeff n m * u n z ^ m)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
      _ = ε := add_halves ε

private lemma besselJ_zero_hasSum_sq_div_four (z : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * ((k ! : ℝ) * (k ! : ℝ))⁻¹ * (z ^ 2 / 4) ^ k)
      (Real.besselJ 0 z) := by
  have h : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (z / 2) ^ (2 * j) / ((j ! : ℝ) * ((0 + j)! : ℝ)))
      (Real.besselJ 0 z) := by
    simpa using Real.hasSum_besselJ_natCast 0 z
  refine h.congr_fun fun k ↦ ?_
  simp only [zero_add]
  rw [pow_mul]
  ring

private lemma tendstoUniformlyOn_legendre_of_scaled_arg {K : Set ℝ} (hK : IsCompact K)
    {x : ℕ → ℝ → ℝ}
    (hx : TendstoUniformlyOn (fun (n : ℕ) (z : ℝ) ↦ (n : ℝ) ^ 2 * ((1 - x n z) / 2))
      (fun z ↦ z ^ 2 / 4) atTop K) :
    TendstoUniformlyOn (fun (n : ℕ) (z : ℝ) ↦ (legendre n).eval (x n z))
      (Real.besselJ 0) atTop K := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hK_bound : ∀ z ∈ K, |z| ≤ R := fun z hz ↦ by
    have hmem := hR₀ hz
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left R₀ 0)
  set M : ℝ := R ^ 2 / 4 + 1 with hM_def
  have hM_nonneg : 0 ≤ M := by rw [hM_def]; positivity
  let u : ℕ → ℝ → ℝ := fun n z ↦ (n : ℝ) ^ 2 * ((1 - x n z) / 2)
  have hv : ∀ z ∈ K, |z ^ 2 / 4| ≤ M := fun z hz ↦ by
    rw [abs_of_nonneg (by positivity)]
    have hsq : z ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hR_nonneg]; exact hK_bound z hz)
    linarith [hM_def]
  let g : ℕ → ℝ := fun k ↦ (2 * M) ^ k / ((k ! : ℝ) * (k ! : ℝ))
  have hg_sum : Summable g := summable_two_mul_pow_div_sq_factorial hM_nonneg
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦ by dsimp only [g]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail_lim : Tendsto (fun m : ℕ ↦ (∑' k, g k) - ∑ k ∈ Finset.range m, g k) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, g k)).sub hg_sum.hasSum.tendsto_sum_nat
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 3) (by positivity)
  have htail_bound : ∑' j, g (j + m) < ε / 3 := by
    have hm0 := hm m le_rfl
    rw [← hg_sum.sum_add_tsum_nat_add m, add_sub_cancel_left, Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun j ↦ hg_nonneg (j + m))] at hm0
    exact hm0
  have hu1 := (Metric.tendstoUniformlyOn_iff.mp hx) 1 zero_lt_one
  have hpref := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_finset_sum_mehlerTerm hM_nonneg hv hx m)) (ε / 3) (by positivity)
  filter_upwards [hu1, hpref, eventually_ge_atTop (max m 1)] with n hn1 hnpref hnm z hz
  have hmn : m ≤ n := (le_max_left m 1).trans hnm
  have hn1_ge : 1 ≤ n := (le_max_right m 1).trans hnm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have huz : |u n z| ≤ M := by
    have hd : |z ^ 2 / 4 - u n z| < 1 := by simpa [Real.dist_eq] using hn1 z hz
    have hvz : |z ^ 2 / 4| ≤ R ^ 2 / 4 := by
      rw [abs_of_nonneg (by positivity)]
      have hsq : z ^ 2 ≤ R ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hR_nonneg]; exact hK_bound z hz)
      linarith
    linarith [hM_def, abs_sub_abs_le_abs_sub (u n z) (z ^ 2 / 4),
      abs_sub_comm (z ^ 2 / 4) (u n z)]
  have heval : (legendre n).eval (x n z) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k := by
    rw [legendre_eval_eq_sum_one_sub_div_two]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [mehlerCoeff, u]
    rw [mul_pow, ← pow_mul]
    have hn2k : (n : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hn_ne
    field_simp [hn2k]
  let b : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * ((k ! : ℝ) * (k ! : ℝ))⁻¹ * (z ^ 2 / 4) ^ k
  have hb_hasSum : HasSum b (Real.besselJ 0 z) := besselJ_zero_hasSum_sq_div_four z
  have hb_le : ∀ k, |b k| ≤ g k := fun k ↦ by
    dsimp only [b, g]
    rw [abs_mul, abs_mul, show |(-1 : ℝ) ^ k| = 1 by simp, one_mul,
      abs_of_pos (by positivity : 0 < ((k ! : ℝ) * (k ! : ℝ))⁻¹), abs_pow]
    have hzk : |z ^ 2 / 4| ^ k ≤ (2 * M) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) ((hv z hz).trans (by linarith [hM_def])) k
    exact (mul_le_mul_of_nonneg_left hzk (by positivity)).trans_eq (by ring)
  have hb_sum : Summable b :=
    Summable.of_norm_bounded hg_sum fun k ↦ by simpa [Real.norm_eq_abs] using hb_le k
  have hb_split : Real.besselJ 0 z = (∑ k ∈ Finset.range m, b k) + ∑' j, b (j + m) := by
    rw [← hb_hasSum.tsum_eq, ← hb_sum.sum_add_tsum_nat_add m]
  have hb_tail : |∑' j, b (j + m)| ≤ ∑' j, g (j + m) := by
    have hgm : Summable (fun j ↦ g (j + m)) := hg_sum.comp_injective (add_left_injective m)
    have hdom_m : ∀ j, ‖b (j + m)‖ ≤ g (j + m) := fun j ↦ by
      rw [Real.norm_eq_abs]; exact hb_le (j + m)
    have hbm : Summable (fun j ↦ b (j + m)) := Summable.of_norm_bounded hgm hdom_m
    have h1 := norm_tsum_le_tsum_norm hbm.norm
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (Summable.tsum_le_tsum hdom_m hbm.norm hgm)
  have ha_split : (legendre n).eval (x n z) =
      (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k) +
        ∑ k ∈ Finset.Ico m (n + 1), (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k := by
    rw [heval, ← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ n + 1)]
  have ha_tail : |∑ k ∈ Finset.Ico m (n + 1), (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k| ≤
      ∑' j, g (j + m) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Finset.Ico m (n + 1),
        |(-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k| ≤ g k := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
      rw [abs_mul, abs_mul, show |(-1 : ℝ) ^ k| = 1 by simp, one_mul,
        abs_of_nonneg (mehlerCoeff_nonneg n k), abs_pow]
      calc mehlerCoeff n k * |u n z| ^ k
          ≤ ((2 : ℝ) ^ k / ((k ! : ℝ) * (k ! : ℝ))) * M ^ k :=
            mul_le_mul (mehlerCoeff_le hkn) (pow_le_pow_left₀ (abs_nonneg _) huz k)
              (by positivity) (by positivity)
        _ = g k := by dsimp only [g]; rw [mul_pow]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_Ico_eq_sum_range]
    have hshift : ∀ j, g (m + j) = g (j + m) := fun j ↦ by rw [add_comm]
    simp_rw [hshift]
    exact (hg_sum.comp_injective (add_left_injective m)).sum_le_tsum (Finset.range (n + 1 - m))
      fun j _ ↦ hg_nonneg (j + m)
  have hd_pref : |(∑ k ∈ Finset.range m, b k) -
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k| < ε / 3 := by
    simpa [Real.dist_eq, b] using hnpref z hz
  rw [Real.dist_eq, hb_split, ha_split]
  calc |((∑ k ∈ Finset.range m, b k) + ∑' j, b (j + m)) -
          ((∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k) +
            ∑ k ∈ Finset.Ico m (n + 1), (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k)|
      = |((∑ k ∈ Finset.range m, b k) -
            ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k) +
          ((∑' j, b (j + m)) -
            ∑ k ∈ Finset.Ico m (n + 1), (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k)| := by
          congr 1; ring
    _ ≤ |(∑ k ∈ Finset.range m, b k) -
          ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k| +
        (|∑' j, b (j + m)| +
          |∑ k ∈ Finset.Ico m (n + 1), (-1 : ℝ) ^ k * mehlerCoeff n k * u n z ^ k|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- **Mehler--Heine uniform asymptotic formula (algebraic scaling)**: for every compact set
`K : Set ℝ`, `P_n(1 - z^2 / (2 n^2))` converges uniformly on `K` to `Real.besselJ 0 z` as
`n → ∞`. -/
theorem tendstoUniformlyOn_legendre_mehlerHeine {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n : ℕ ↦ fun z : ℝ ↦ (legendre n).eval (1 - z ^ 2 / (2 * (n : ℝ) ^ 2)))
      (Real.besselJ 0) atTop K := by
  refine tendstoUniformlyOn_legendre_of_scaled_arg hK ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1] with n hn z _
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (n : ℝ) ^ 2 * ((1 - (1 - z ^ 2 / (2 * (n : ℝ) ^ 2))) / 2) = z ^ 2 / 4 := by
    field_simp [hn_ne]
    ring
  rw [heq, dist_self]
  exact hε

/-- **Mehler--Heine pointwise asymptotic formula (algebraic scaling)**: for every `z : ℝ`,
`P_n(1 - z^2 / (2 n^2)) → Real.besselJ 0 z` as `n → ∞`. -/
theorem tendsto_legendre_mehlerHeine (z : ℝ) :
    Tendsto (fun n : ℕ ↦ (legendre n).eval (1 - z ^ 2 / (2 * (n : ℝ) ^ 2)))
      atTop (𝓝 (Real.besselJ 0 z)) :=
  (tendstoUniformlyOn_legendre_mehlerHeine isCompact_singleton).tendsto_at (mem_singleton z)

/-- **Mehler--Heine uniform asymptotic formula (cosine scaling)**: for every compact set
`K : Set ℝ`, `P_n(cos(z / n))` converges uniformly on `K` to `Real.besselJ 0 z` as `n → ∞`. -/
theorem tendstoUniformlyOn_legendre_cos_div {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n : ℕ ↦ fun z : ℝ ↦ (legendre n).eval (Real.cos (z / (n : ℝ))))
      (Real.besselJ 0) atTop K := by
  refine tendstoUniformlyOn_legendre_of_scaled_arg hK ?_
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ R ^ 4 / (48 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ 48 * (n : ℝ) ^ 2) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop hsq
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn z hz
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzR : |z| ≤ R := by
    have hmem := hR₀ hz
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left R₀ 0)
  let t : ℝ := z / (2 * (n : ℝ))
  have hcos : (1 - Real.cos (z / (n : ℝ))) / 2 = Real.sin t ^ 2 := by
    have harg : z / (n : ℝ) = 2 * t := by dsimp only [t]; ring
    have hcs := Real.sin_sq_add_cos_sq t
    rw [harg, Real.cos_two_mul]
    linarith
  have hsin_diff : |Real.sin t ^ 2 - t ^ 2| ≤ t ^ 4 / 3 := by
    have h1 := Real.abs_sub_sin_le t
    have h2 : |Real.sin t + t| ≤ 2 * |t| := by
      linarith [abs_add_le (Real.sin t) t, Real.abs_sin_le_abs (x := t)]
    calc |Real.sin t ^ 2 - t ^ 2|
        = |t - Real.sin t| * |Real.sin t + t| := by
            rw [abs_sub_comm, ← abs_mul]; congr 1; ring
      _ ≤ (|t| ^ 3 / 6) * (2 * |t|) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = |t| ^ 4 / 3 := by ring
      _ = t ^ 4 / 3 := by
          have hev : Even 4 := by decide
          rw [hev.pow_abs]
  have hdiff : |(n : ℝ) ^ 2 * ((1 - Real.cos (z / (n : ℝ))) / 2) - z ^ 2 / 4| ≤
      R ^ 4 / (48 * (n : ℝ) ^ 2) := by
    rw [hcos, show z ^ 2 / 4 = (n : ℝ) ^ 2 * t ^ 2 by dsimp only [t]; field_simp [hn_ne]; ring,
      ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2)]
    calc (n : ℝ) ^ 2 * |Real.sin t ^ 2 - t ^ 2|
        ≤ (n : ℝ) ^ 2 * (t ^ 4 / 3) :=
          mul_le_mul_of_nonneg_left hsin_diff (by positivity)
      _ = z ^ 4 / (48 * (n : ℝ) ^ 2) := by dsimp only [t]; field_simp [hn_ne]; ring
      _ ≤ R ^ 4 / (48 * (n : ℝ) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hev : Even 4 := by decide
          rw [← hev.pow_abs (a := z)]
          exact pow_le_pow_left₀ (abs_nonneg _) hzR 4
  have hN_lt : R ^ 4 / (48 * (n : ℝ) ^ 2) < ε := by
    have h := hN n ((le_max_left N 1).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  rw [Real.dist_eq, abs_sub_comm]
  exact hdiff.trans_lt hN_lt

/-- **Mehler--Heine pointwise asymptotic formula (cosine scaling)**: for every `z : ℝ`,
`P_n(cos(z / n)) → Real.besselJ 0 z` as `n → ∞`. -/
theorem tendsto_legendre_cos_div (z : ℝ) :
    Tendsto (fun n : ℕ ↦ (legendre n).eval (Real.cos (z / (n : ℝ))))
      atTop (𝓝 (Real.besselJ 0 z)) :=
  (tendstoUniformlyOn_legendre_cos_div isCompact_singleton).tendsto_at (mem_singleton z)

/-! ### Section 3: Extreme-Zero Bessel-$J_0$ Asymptotics -/

private lemma besselJ_zero_pos_of_mem_Ico {z : ℝ} (hz : z ∈ Set.Ico 0 (Real.besselJZero 1)) :
    0 < Real.besselJ 0 z := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
  · simp
  by_contra! hle
  have hcont : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hz_pos.le hcont.continuousOn
    ⟨hle, by simp⟩
  have hw_pos : 0 < w := lt_of_le_of_ne hw.1 fun h ↦ by simp [← h] at hw0
  obtain ⟨k, hk1, rfl⟩ := (Real.besselJ_zero_eq_zero_iff_exists_besselJZero hw_pos).mp hw0
  have hle_k : Real.besselJZero 1 ≤ Real.besselJZero k :=
    Real.strictMono_besselJZero.monotone hk1
  linarith [hw.2, hz.2]

private lemma exists_besselJ_zero_neg_of_gt_besselJZero_one {R : ℝ}
    (hR : Real.besselJZero 1 < R) :
    ∃ z ∈ Set.Ioo (Real.besselJZero 1) R, Real.besselJ 0 z < 0 := by
  set j₁ := Real.besselJZero 1
  have hj₁_pos : 0 < j₁ := Real.besselJZero_pos le_rfl
  have hj₁_zero : Real.besselJ 0 j₁ = 0 := Real.besselJ_besselJZero le_rfl
  have han : AnalyticAt ℝ (Real.besselJ 0) j₁ := by
    simpa using Real.analyticAt_besselJ_natCast 0 j₁
  have hderiv_at : HasDerivAt (Real.besselJ 0) (deriv (Real.besselJ 0) j₁) j₁ :=
    han.differentiableAt.hasDerivAt
  have hd_ne : deriv (Real.besselJ 0) j₁ ≠ 0 :=
    Real.deriv_besselJ_zero_ne_zero_of_eq_zero hj₁_pos hj₁_zero
  have hd_le : deriv (Real.besselJ 0) j₁ ≤ 0 := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv_at).mono_left
      (nhdsWithin_mono j₁ (show Set.Ioo 0 j₁ ⊆ {j₁}ᶜ from fun x hx ↦ hx.2.ne))
    have hnonpos : ∀ᶠ x in 𝓝[Set.Ioo 0 j₁] j₁, slope (Real.besselJ 0) j₁ x ≤ 0 := by
      refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
      rw [slope_def_field, hj₁_zero, sub_zero]
      have hfx : 0 < Real.besselJ 0 x := besselJ_zero_pos_of_mem_Ico ⟨hx.1.le, hx.2⟩
      exact div_nonpos_of_nonneg_of_nonpos hfx.le (sub_nonpos.mpr hx.2.le)
    have hbot : (𝓝[Set.Ioo 0 j₁] j₁).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.mp ?_
      rw [closure_Ioo hj₁_pos.ne]
      exact ⟨hj₁_pos.le, le_rfl⟩
    exact le_of_tendsto hslope hnonpos
  have hd_neg : deriv (Real.besselJ 0) j₁ < 0 := lt_of_le_of_ne hd_le hd_ne
  have hslope_right := (hasDerivAt_iff_tendsto_slope.mp hderiv_at).mono_left
    (nhdsWithin_mono j₁ (show Set.Ioo j₁ R ⊆ {j₁}ᶜ from fun x hx ↦ hx.1.ne'))
  have hev_neg : ∀ᶠ x in 𝓝[Set.Ioo j₁ R] j₁, slope (Real.besselJ 0) j₁ x < 0 :=
    hslope_right.eventually (gt_mem_nhds hd_neg)
  have hbot_right : (𝓝[Set.Ioo j₁ R] j₁).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_Ioo hR.ne]
    exact ⟨le_rfl, hR.le⟩
  obtain ⟨z, hz_mem, hz_slope⟩ := (hev_neg.and self_mem_nhdsWithin).exists
  refine ⟨z, hz_slope, ?_⟩
  rw [slope_def_field, hj₁_zero, sub_zero, div_lt_iff₀ (sub_pos.mpr hz_slope.1)] at hz_mem
  linarith

/-- **Szegő's extreme-zero Bessel-$J_0$ asymptotic**: the largest zero `jacobiLargestZero 0 0 n` of
the degree-`n` Legendre polynomial satisfies
`2 * n^2 * (1 - jacobiLargestZero 0 0 n) → (Real.besselJZero 1)^2` as `n → ∞`. -/
theorem tendsto_two_mul_sq_mul_one_sub_jacobiLargestZero_legendre :
    Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ 2 * (1 - jacobiLargestZero 0 0 n))
      atTop (𝓝 ((Real.besselJZero 1) ^ 2)) := by
  set j₁ := Real.besselJZero 1
  have hj₁_pos : 0 < j₁ := Real.besselJZero_pos le_rfl
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · let b' : ℝ := max b (j₁ ^ 2 / 2)
    have hb'_pos : 0 < b' := lt_of_lt_of_le (by positivity) (le_max_right b (j₁ ^ 2 / 2))
    have hb'_lt : b' < j₁ ^ 2 := max_lt hb (by linarith [sq_pos_of_pos hj₁_pos])
    let r : ℝ := √b'
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg b'
    have hr_sq : r ^ 2 = b' := Real.sq_sqrt hb'_pos.le
    have hr_lt : r < j₁ := by
      nlinarith [Real.sqrt_nonneg b']
    have hcont_full : Continuous (Real.besselJ 0) := by
      simpa using Real.continuous_besselJ_natCast 0
    have hcont : ContinuousOn (Real.besselJ 0) (Set.Icc 0 r) := hcont_full.continuousOn
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hr_nonneg) hcont
    let c : ℝ := Real.besselJ 0 z₀
    have hc_pos : 0 < c := besselJ_zero_pos_of_mem_Ico ⟨hz₀_mem.1, hz₀_mem.2.trans_lt hr_lt⟩
    have hunif := (Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_legendre_mehlerHeine (K := Set.Icc 0 r) isCompact_Icc))
      (c / 2) (half_pos hc_pos)
    filter_upwards [hunif, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : 0 < n := hn1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    set xn := jacobiLargestZero 0 0 n
    have hxn_mem : xn ∈ Set.Ioo (-1 : ℝ) 1 :=
      jacobiLargestZero_mem_Ioo neg_one_lt_zero neg_one_lt_zero hn_pos
    have hxn_root : (legendre n).eval xn = 0 := eval_legendre_jacobiLargestZero hn_pos
    have hgt : b' < 2 * (n : ℝ) ^ 2 * (1 - xn) := by
      by_contra! hle
      have harg_nn : 0 ≤ 2 * (n : ℝ) ^ 2 * (1 - xn) := by
        have : 0 < 1 - xn := sub_pos.mpr hxn_mem.2
        positivity
      let z : ℝ := √(2 * (n : ℝ) ^ 2 * (1 - xn))
      have hz_mem : z ∈ Set.Icc 0 r := ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hle⟩
      have hz_sq : z ^ 2 = 2 * (n : ℝ) ^ 2 * (1 - xn) := Real.sq_sqrt harg_nn
      have harg_eq : 1 - z ^ 2 / (2 * (n : ℝ) ^ 2) = xn := by
        rw [hz_sq]
        field_simp [hn_ne]
        ring
      have hd : |Real.besselJ 0 z - (legendre n).eval xn| < c / 2 := by
        simpa [Real.dist_eq, harg_eq] using hn z hz_mem
      have hcz : c ≤ Real.besselJ 0 z := hz₀_min hz_mem
      rw [hxn_root, sub_zero, abs_of_pos (hc_pos.trans_le hcz)] at hd
      linarith
    exact (le_max_left b (j₁ ^ 2 / 2)).trans_lt hgt
  · have hb_pos : 0 < b := (sq_pos_of_pos hj₁_pos).trans hb
    let R : ℝ := √b
    have hR_sq : R ^ 2 = b := Real.sq_sqrt hb_pos.le
    have hR_gt : j₁ < R := by
      have : √(j₁ ^ 2) < √b := Real.sqrt_lt_sqrt (sq_nonneg j₁) hb
      rwa [Real.sqrt_sq hj₁_pos.le] at this
    obtain ⟨zPos, hzPos_mem, hzPos_neg⟩ := exists_besselJ_zero_neg_of_gt_besselJZero_one hR_gt
    have hzPos_pos : 0 < zPos := hj₁_pos.trans hzPos_mem.1
    have hev_neg : ∀ᶠ n : ℕ in atTop,
        (legendre n).eval (1 - zPos ^ 2 / (2 * (n : ℝ) ^ 2)) < 0 :=
      (tendsto_legendre_mehlerHeine zPos).eventually (gt_mem_nhds hzPos_neg)
    filter_upwards [hev_neg, eventually_ge_atTop 1] with n hn_neg hn1
    have hn_pos : 0 < n := hn1
    have hn2_pos : 0 < 2 * (n : ℝ) ^ 2 := by positivity
    let tn : ℝ := 1 - zPos ^ 2 / (2 * (n : ℝ) ^ 2)
    have htn_le_one : tn ≤ 1 := sub_le_self 1 (by positivity)
    obtain ⟨y, hy_mem, hy_root⟩ := intermediate_value_Icc (f := fun x ↦ (legendre n).eval x)
      htn_le_one (legendre n).continuousOn ⟨hn_neg.le, by rw [legendre_eval_one]; exact zero_le_one⟩
    have hy_in_roots : y ∈ (legendre n).roots :=
      (mem_roots (legendre_ne_zero n)).mpr hy_root
    obtain ⟨k, rfl⟩ := mem_roots_legendre_iff_exists_jacobiZero.mp hy_in_roots
    have hk_le : jacobiZero 0 0 n k ≤ jacobiLargestZero 0 0 n :=
      jacobiZero_le_jacobiLargestZero neg_one_lt_zero neg_one_lt_zero k
    have htn_le_xn : tn ≤ jacobiLargestZero 0 0 n := hy_mem.1.trans hk_le
    have hle_z : 2 * (n : ℝ) ^ 2 * (1 - jacobiLargestZero 0 0 n) ≤ zPos ^ 2 := by
      have hsub : 1 - jacobiLargestZero 0 0 n ≤ zPos ^ 2 / (2 * (n : ℝ) ^ 2) := by
        dsimp only [tn] at htn_le_xn
        linarith
      calc 2 * (n : ℝ) ^ 2 * (1 - jacobiLargestZero 0 0 n)
          ≤ 2 * (n : ℝ) ^ 2 * (zPos ^ 2 / (2 * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsub hn2_pos.le
        _ = zPos ^ 2 := mul_div_cancel₀ _ hn2_pos.ne'
    have hz_lt_b : zPos ^ 2 < b := by
      rw [← hR_sq]
      exact sq_lt_sq.mpr (by
        rw [abs_of_pos hzPos_pos, abs_of_pos (hj₁_pos.trans hR_gt)]
        exact hzPos_mem.2)
    exact hle_z.trans_lt hz_lt_b

/-- Reflection corollary for the smallest Legendre zero:
`2 * n^2 * (1 + jacobiSmallestZero 0 0 n) → (Real.besselJZero 1)^2` as `n → ∞`. -/
theorem tendsto_two_mul_sq_mul_one_add_jacobiSmallestZero_legendre :
    Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ 2 * (1 + jacobiSmallestZero 0 0 n))
      atTop (𝓝 ((Real.besselJZero 1) ^ 2)) := by
  have heq : (fun n : ℕ ↦ 2 * (n : ℝ) ^ 2 * (1 + jacobiSmallestZero 0 0 n)) =
      fun n : ℕ ↦ 2 * (n : ℝ) ^ 2 * (1 - jacobiLargestZero 0 0 n) := by
    ext n
    rw [one_add_jacobiSmallestZero_eq_one_sub_jacobiLargestZero neg_one_lt_zero neg_one_lt_zero]
  rw [heq]
  exact tendsto_two_mul_sq_mul_one_sub_jacobiLargestZero_legendre

/-- Half-degree shifted Bessel-$J_0$ limit for the largest Legendre zero:
`m^2 * ((1 - jacobiLargestZero 0 0 ((m - 1) / 2 + 1)) / 2) → (Real.besselJZero 1)^2` as
`m → ∞`. -/
theorem tendsto_sq_mul_half_one_sub_jacobiLargestZero_legendre :
    Tendsto
      (fun m : ℕ ↦ (m : ℝ) ^ 2 * ((1 - jacobiLargestZero 0 0 ((m - 1) / 2 + 1)) / 2))
      atTop (𝓝 ((Real.besselJZero 1) ^ 2)) := by
  let d : ℕ → ℕ := fun m ↦ (m - 1) / 2 + 1
  have hd_atTop : Tendsto d atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N + 1, fun m hm ↦ by dsimp only [d]; omega⟩
  have hsubseq : Tendsto (fun m : ℕ ↦ 2 * (d m : ℝ) ^ 2 * (1 - jacobiLargestZero 0 0 (d m)))
      atTop (𝓝 ((Real.besselJZero 1) ^ 2)) :=
    tendsto_two_mul_sq_mul_one_sub_jacobiLargestZero_legendre.comp hd_atTop
  have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / (2 * (d m : ℝ))) atTop (𝓝 1) := by
    have hlow : Tendsto (fun m : ℕ ↦ 1 - 1 / (2 * (d m : ℝ))) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 * (d m : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.const_mul_atTop zero_lt_two
            (tendsto_natCast_atTop_atTop.comp hd_atTop))
      simpa using tendsto_const_nhds.sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hpos : 0 < 2 * (d m : ℝ) := by dsimp only [d]; positivity
      have hnat : 2 * d m ≤ m + 1 := by dsimp only [d]; omega
      have hreal : 2 * (d m : ℝ) - 1 ≤ (m : ℝ) := by
        have hc : ((2 * d m : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hc
        linarith
      rw [one_sub_div hpos.ne']
      exact div_le_div_of_nonneg_right hreal hpos.le
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hpos : 0 < 2 * (d m : ℝ) := by dsimp only [d]; positivity
      have hnat : m ≤ 2 * d m := by dsimp only [d]; omega
      have hreal : (m : ℝ) ≤ 2 * (d m : ℝ) := by exact_mod_cast hnat
      exact (div_le_one hpos).mpr hreal
  have hprod : Tendsto (fun m : ℕ ↦ ((m : ℝ) / (2 * (d m : ℝ))) ^ 2 *
      (2 * (d m : ℝ) ^ 2 * (1 - jacobiLargestZero 0 0 (d m))))
      atTop (𝓝 ((Real.besselJZero 1) ^ 2)) := by
    simpa using (hratio.pow 2).mul hsubseq
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  have hd_ne : (d m : ℝ) ≠ 0 := by dsimp only [d]; positivity
  field_simp [hd_ne]
  ring

/-! ### Section 4: Base-Case Evaluations and Sharpness Bounds -/

/-- Explicit evaluation of the largest zero of the degree-two Legendre polynomial:
`jacobiLargestZero 0 0 2 = 1 / √3`. -/
theorem jacobiLargestZero_legendre_two :
    jacobiLargestZero 0 0 2 = 1 / √3 := by
  set x := jacobiLargestZero 0 0 2
  have hroot := eval_legendre_jacobiLargestZero (by omega : 0 < 2)
  rw [legendre_two] at hroot
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hroot
  have hsq : x ^ 2 = (1 / √3) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hnonneg : 0 ≤ x := by
    have hsym := jacobiSmallestZero_eq_neg_jacobiLargestZero
      (α := 0) (β := 0) neg_one_lt_zero neg_one_lt_zero 2
    have hle := jacobiSmallestZero_le_jacobiZero
      (α := 0) (β := 0) neg_one_lt_zero neg_one_lt_zero (n := 2) ⟨1, by omega⟩
    have hmax : jacobiZero 0 0 2 ⟨1, by omega⟩ = x := by
      simp [x, jacobiLargestZero_def]
    linarith
  exact (sq_eq_sq₀ hnonneg (by positivity)).mp hsq

/-- Explicit evaluation of the smallest zero of the degree-two Legendre polynomial:
`jacobiSmallestZero 0 0 2 = -(1 / √3)`. -/
theorem jacobiSmallestZero_legendre_two :
    jacobiSmallestZero 0 0 2 = -(1 / √3) := by
  rw [jacobiSmallestZero_eq_neg_jacobiLargestZero neg_one_lt_zero neg_one_lt_zero,
    jacobiLargestZero_legendre_two]

private lemma factorial_add_four_ge (j : ℕ) : 24 * 4 ^ j ≤ (j + 4)! := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j + 1 + 4 = (j + 4) + 1 by omega, Nat.factorial_succ, pow_succ]
    calc 24 * (4 ^ j * 4) = 4 * (24 * 4 ^ j) := by ring
      _ ≤ (j + 4 + 1) * (j + 4)! := Nat.mul_le_mul (by omega) ih

private lemma besselJ_zero_pos_on_Icc_two {x : ℝ} (hx : x ∈ Set.Icc 0 2) :
    0 < Real.besselJ 0 x := by
  let u : ℝ := (x / 2) ^ 2
  have hu0 : 0 ≤ u := sq_nonneg (x / 2)
  have hu1 : u ≤ 1 := by
    dsimp only [u]
    have h1 : x / 2 ≤ 1 := by linarith [hx.2]
    have h0 : 0 ≤ x / 2 := by linarith [hx.1]
    nlinarith
  let b : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * ((k ! : ℝ) * (k ! : ℝ))⁻¹ * u ^ k
  have hb_has : HasSum b (Real.besselJ 0 x) := by
    refine (besselJ_zero_hasSum_sq_div_four x).congr_fun fun k ↦ ?_
    dsimp only [b, u]
    ring
  have hb_sum : Summable b := hb_has.summable
  have hsplit : Real.besselJ 0 x = (∑ k ∈ Finset.range 4, b k) + ∑' j, b (j + 4) := by
    rw [← hb_has.tsum_eq, ← hb_sum.sum_add_tsum_nat_add 4]
  have hpref : 2 / 9 ≤ ∑ k ∈ Finset.range 4, b k := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, b]
    norm_num [Nat.factorial]
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (1 - u / 2) ^ 2 :=
      (sq_le_sq₀ (by norm_num) (by linarith)).mpr (by linarith)
    have hcube : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
    nlinarith
  have hdom : ∀ j : ℕ, ‖b (j + 4)‖ ≤ (1 / 576 : ℝ) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    rw [Real.norm_eq_abs]
    dsimp only [b]
    rw [abs_mul, abs_mul, show |(-1 : ℝ) ^ (j + 4)| = 1 by simp, one_mul,
      abs_of_pos (by positivity), abs_of_nonneg (pow_nonneg hu0 _)]
    have hpow : u ^ (j + 4) ≤ 1 := pow_le_one₀ hu0 hu1
    have hfac_nat := factorial_add_four_ge j
    have hfac : 24 * (4 : ℝ) ^ j ≤ ((j + 4)! : ℝ) := by exact_mod_cast hfac_nat
    have hfac_sq : 576 * (2 : ℝ) ^ j ≤ ((j + 4)! : ℝ) * ((j + 4)! : ℝ) := by
      have h2le4 : (2 : ℝ) ^ j ≤ (4 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have h16 : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ j * (4 : ℝ) ^ j :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      nlinarith
    calc (((j + 4)! : ℝ) * ((j + 4)! : ℝ))⁻¹ * u ^ (j + 4)
        ≤ (((j + 4)! : ℝ) * ((j + 4)! : ℝ))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (576 * (2 : ℝ) ^ j)⁻¹ := by
          rw [mul_one]
          exact inv_anti₀ (by positivity) hfac_sq
      _ = (1 / 576 : ℝ) * (1 / 2 : ℝ) ^ j := by rw [mul_inv, ← inv_pow]; ring
  have hgeom : Summable (fun j : ℕ ↦ (1 / 576 : ℝ) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_two).mul_left (1 / 576 : ℝ)
  have hb4_sum : Summable (fun j : ℕ ↦ b (j + 4)) := Summable.of_norm_bounded hgeom hdom
  have htail : |∑' j, b (j + 4)| ≤ 1 / 288 := by
    have h1 := norm_tsum_le_tsum_norm hb4_sum.norm
    have h2 := Summable.tsum_le_tsum hdom hb4_sum.norm hgeom
    rw [Real.norm_eq_abs] at h1
    calc |∑' j, b (j + 4)|
        ≤ ∑' j : ℕ, (1 / 576 : ℝ) * (1 / 2 : ℝ) ^ j := h1.trans h2
      _ = (1 / 576 : ℝ) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
      _ = 1 / 288 := by rw [tsum_geometric_two]; norm_num
  have htail_low : -(1 / 288 : ℝ) ≤ ∑' j, b (j + 4) := (abs_le.mp htail).1
  rw [hsplit]
  linarith [hpref, htail_low]

private lemma besselJ_zero_three_neg : Real.besselJ 0 3 < 0 := by
  let b : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * ((k ! : ℝ) * (k ! : ℝ))⁻¹ * (9 / 4 : ℝ) ^ k
  have hb_has : HasSum b (Real.besselJ 0 3) := by
    refine (besselJ_zero_hasSum_sq_div_four 3).congr_fun fun k ↦ ?_
    dsimp only [b]
    norm_num
  have hb_sum : Summable b := hb_has.summable
  have hsplit : Real.besselJ 0 3 = (∑ k ∈ Finset.range 4, b k) + ∑' j, b (j + 4) := by
    rw [← hb_has.tsum_eq, ← hb_sum.sum_add_tsum_nat_add 4]
  have hpref : ∑ k ∈ Finset.range 4, b k = -77 / 256 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, b]
    norm_num [Nat.factorial]
  have hdom : ∀ j : ℕ, ‖b (j + 4)‖ ≤ (1 / 20 : ℝ) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    rw [Real.norm_eq_abs]
    dsimp only [b]
    rw [abs_mul, abs_mul, show |(-1 : ℝ) ^ (j + 4)| = 1 by simp, one_mul,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hfac_nat := factorial_add_four_ge j
    have hfac : 24 * (4 : ℝ) ^ j ≤ ((j + 4)! : ℝ) := by exact_mod_cast hfac_nat
    have hfac_sq : 576 * (16 : ℝ) ^ j ≤ ((j + 4)! : ℝ) * ((j + 4)! : ℝ) := by
      have hsq : (24 * (4 : ℝ) ^ j) * (24 * (4 : ℝ) ^ j) ≤ ((j + 4)! : ℝ) * ((j + 4)! : ℝ) :=
        mul_le_mul hfac hfac (by positivity) (by positivity)
      calc 576 * (16 : ℝ) ^ j
          = (24 * (4 : ℝ) ^ j) * (24 * (4 : ℝ) ^ j) := by
            rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_pow]; ring
        _ ≤ ((j + 4)! : ℝ) * ((j + 4)! : ℝ) := hsq
    calc (((j + 4)! : ℝ) * ((j + 4)! : ℝ))⁻¹ * (9 / 4 : ℝ) ^ (j + 4)
        ≤ (576 * (16 : ℝ) ^ j)⁻¹ * ((9 / 4 : ℝ) ^ 4 * (9 / 4 : ℝ) ^ j) := by
          rw [pow_add, mul_comm ((9 / 4 : ℝ) ^ j) ((9 / 4 : ℝ) ^ 4)]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hfac_sq) (by positivity)
      _ = ((9 / 4 : ℝ) ^ 4 / 576) * (9 / 64 : ℝ) ^ j := by
          rw [mul_inv, ← inv_pow, show (16 : ℝ)⁻¹ = 1 / 16 by norm_num,
            show (9 / 64 : ℝ) = (1 / 16) * (9 / 4) by norm_num, mul_pow]
          ring
      _ ≤ (1 / 20 : ℝ) * (1 / 2 : ℝ) ^ j :=
          mul_le_mul (by norm_num)
            (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by positivity) (by norm_num)
  have hgeom : Summable (fun j : ℕ ↦ (1 / 20 : ℝ) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_two).mul_left (1 / 20 : ℝ)
  have hb4_sum : Summable (fun j : ℕ ↦ b (j + 4)) := Summable.of_norm_bounded hgeom hdom
  have htail : |∑' j, b (j + 4)| ≤ 1 / 10 := by
    have h1 := norm_tsum_le_tsum_norm hb4_sum.norm
    have h2 := Summable.tsum_le_tsum hdom hb4_sum.norm hgeom
    rw [Real.norm_eq_abs] at h1
    calc |∑' j, b (j + 4)|
        ≤ ∑' j : ℕ, (1 / 20 : ℝ) * (1 / 2 : ℝ) ^ j := h1.trans h2
      _ = (1 / 20 : ℝ) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
      _ = 1 / 10 := by rw [tsum_geometric_two]; norm_num
  have htail_up : ∑' j, b (j + 4) ≤ 1 / 10 := (abs_le.mp htail).2
  rw [hsplit, hpref]
  linarith [htail_up]

/-- Explicit enclosure `2 < Real.besselJZero 1 < 3` of the first positive zero of `J_0`. -/
theorem besselJZero_one_bounds :
    2 < Real.besselJZero 1 ∧ Real.besselJZero 1 < 3 := by
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hj_pos : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
    have hpos := besselJ_zero_pos_on_Icc_two ⟨hj_pos.le, hle⟩
    rw [Real.besselJ_besselJZero le_rfl] at hpos
    exact lt_irrefl 0 hpos
  · have h2 : 0 < Real.besselJ 0 2 := besselJ_zero_pos_on_Icc_two ⟨by norm_num, le_rfl⟩
    have h3 : Real.besselJ 0 3 < 0 := besselJ_zero_three_neg
    have hcont : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3)
      hcont.continuousOn ⟨h3.le, h2.le⟩
    have hx_lt : x < 3 := lt_of_le_of_ne hx.2 fun h ↦ by subst h; linarith
    obtain ⟨k, hk1, rfl⟩ :=
      (Real.besselJ_zero_eq_zero_iff_exists_besselJZero (by linarith [hx.1])).mp hx0
    exact (Real.strictMono_besselJZero.monotone hk1).trans_lt hx_lt

/-- Finite-degree strict comparison at `n = 2`: the rescaled degree-two extreme zero
`2 * 2^2 * (1 - jacobiLargestZero 0 0 2)` is strictly smaller than the asymptotic limit
`(Real.besselJZero 1)^2`. -/
theorem two_mul_sq_one_sub_jacobiLargestZero_two_lt_besselJZero_one_sq :
    2 * (2 : ℝ) ^ 2 * (1 - jacobiLargestZero 0 0 2) < (Real.besselJZero 1) ^ 2 := by
  rw [jacobiLargestZero_legendre_two]
  have hsqrt : √3 < 2 := by
    have hlt : √(3 : ℝ) < √(4 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hinv : (1 / 2 : ℝ) < 1 / √3 :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) hsqrt
  have hj : 4 < (Real.besselJZero 1) ^ 2 := by
    have h2 := besselJZero_one_bounds.1
    nlinarith
  linarith

/-- Sharpness of the denominator factor `2` in `P_n(1 - z^2 / (2 n^2)) → J_0(z)`: omitting the
factor `2` fails to converge to `Real.besselJ 0 z`. -/
theorem not_tendsto_legendre_unhalved_mehlerHeine :
    ∃ z > 0, ¬ Tendsto (fun n : ℕ ↦ (legendre n).eval (1 - z ^ 2 / (n : ℝ) ^ 2))
      atTop (𝓝 (Real.besselJ 0 z)) := by
  let z : ℝ := Real.besselJZero 1 / √2
  have hj_pos : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
  have hz_pos : 0 < z := div_pos hj_pos (Real.sqrt_pos.mpr zero_lt_two)
  have hsqrt : 1 < √2 := by
    have : √(1 : ℝ) < √2 := Real.sqrt_lt_sqrt zero_le_one one_lt_two
    simpa using this
  have hz_lt : z < Real.besselJZero 1 := div_lt_self hj_pos hsqrt
  refine ⟨z, hz_pos, fun hbad ↦ ?_⟩
  have hlim0 : Tendsto (fun n : ℕ ↦ (legendre n).eval (1 - z ^ 2 / (n : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have hmh := tendsto_legendre_mehlerHeine (Real.besselJZero 1)
    rw [Real.besselJ_besselJZero le_rfl] at hmh
    refine hmh.congr fun n ↦ ?_
    congr 2
    dsimp only [z]
    rw [div_pow, Real.sq_sqrt zero_le_two]
    ring
  have heq : Real.besselJ 0 z = 0 := tendsto_nhds_unique hbad hlim0
  exact (besselJ_zero_pos_of_mem_Ico ⟨hz_pos.le, hz_lt⟩).ne' heq

end Polynomial

end
