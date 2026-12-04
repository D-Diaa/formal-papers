module

public import PaperLib.NumberTheory.LSeries.PrimeZeta.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Weighted Prime-Counting Power Sums and Prime-Zeta Asymptotics

This module establishes unconditional (`Lean` with standard Lean axioms) tail bounds, series
identities, and asymptotic expansions for weighted prime-counting power sums
$$S_w^{(k)}(n) := \sum_{2 \le a \le n} w(a)\,\pi(\lfloor n / a^k \rfloor), \qquad
  S_{w,<}^{(k)}(n) := \sum_{2 \le a \le n} w(a)\,\pi(\lfloor (n - 1) / a^k \rfloor)$$
for integers $k \ge 2$ and bounded nonnegative weights $w : \mathbb{N} \to \mathbb{R}_{\ge 0}$,
with leading coefficient given by the convergent Dirichlet-type weight series
$$C_w^{(k)} := \sum_{a = 2}^{\infty} \frac{w(a)}{a^k}$$.

## Main definitions

- `PaperLib.Nat.weightedPowSeries`: the weighted reciprocal-power series
  $C_w^{(k)} := \sum_{a \ge 2} w(a) / a^k$.
- `PaperLib.Nat.weightedPrimeCountingPowSum`: inclusive weighted prime-counting power sum
  $S_w^{(k)}(n) := \sum_{2 \le a \le n} w(a)\,\pi(\lfloor n / a^k \rfloor)$.
- `PaperLib.Nat.weightedPrimeCountingPowSumLt`: strict-threshold weighted prime-counting power
  sum $S_{w,<}^{(k)}(n) := \sum_{2 \le a \le n} w(a)\,\pi(\lfloor (n - 1) / a^k \rfloor)$.

## Main results

- `PaperLib.Nat.tsum_ite_inv_nat_pow_le`: summability and explicit telescoping tail bound
  `∑' a, (if M ≤ a then ((a : ℝ) ^ k)⁻¹ else 0) ≤ 2 / M` for `2 ≤ k` and `2 ≤ M`.
- `PaperLib.Nat.summable_log_div_nat_pow`: summability of `Real.log a / (a : ℝ) ^ k` for
  `2 ≤ k`.
- `PaperLib.Real.riemannZeta_natCast_sub_one_eq_tsum`: tail identity for
  `(riemannZeta k).re - 1`.
- `PaperLib.Nat.weightedPowSeries_def`, `PaperLib.Nat.weightedPowSeries_const_zero`,
  `PaperLib.Nat.weightedPowSeries_nonneg`, `PaperLib.Nat.summable_weightedPowSeries`,
  `PaperLib.Nat.weightedPowSeries_one_eq_riemannZeta_sub_one`,
  `PaperLib.Nat.weightedPowSeries_prime_eq_primeZeta`: API, convergence, and specializations of
  the weighted reciprocal-power series to `w ≡ 1` and the prime indicator `w = 1_Prime`.
- `PaperLib.Nat.weightedPrimeCountingPowSum_def`, `PaperLib.Nat.weightedPrimeCountingPowSum_zero`,
  `PaperLib.Nat.weightedPrimeCountingPowSum_one`,
  `PaperLib.Nat.weightedPrimeCountingPowSum_const_zero`,
  `PaperLib.Nat.weightedPrimeCountingPowSum_prime_eq_sum_primesLE`: API for the inclusive
  weighted prime-counting power sum.
- `PaperLib.Nat.weightedPrimeCountingPowSumLt_def`,
  `PaperLib.Nat.weightedPrimeCountingPowSumLt_zero`,
  `PaperLib.Nat.weightedPrimeCountingPowSumLt_one`,
  `PaperLib.Nat.weightedPrimeCountingPowSumLt_two`,
  `PaperLib.Nat.weightedPrimeCountingPowSumLt_const_zero`,
  `PaperLib.Nat.weightedPrimeCountingPowSumLt_prime_eq_sum_primesLE`: API for the strict-threshold
  weighted prime-counting power sum.
- `PaperLib.Nat.weightedPrimeCountingPowSum_sub_weightedPrimeCountingPowSumLt_bounds`: sharp step
  bound `0 ≤ S_w^{(k)}(n) - S_{w,<}^{(k)}(n) ≤ M` via uniqueness of `n = p * a ^ k` modulo `k`.
- `PaperLib.Nat.weightedPrimeCountingPowSum_sub_isBigO`,
  `PaperLib.Nat.weightedPrimeCountingPowSumLt_sub_isBigO`,
  `PaperLib.Nat.tendsto_weightedPrimeCountingPowSum_div`,
  `PaperLib.Nat.tendsto_weightedPrimeCountingPowSumLt_div`: general `O(n / (log n)^2)` asymptotics
  and normalized limit theorems for `2 ≤ k`.
- `PaperLib.Nat.weightedPrimeCountingPowSum_one_sub_isBigO`,
  `PaperLib.Nat.weightedPrimeCountingPowSumLt_one_sub_isBigO`,
  `PaperLib.Nat.weightedPrimeCountingPowSum_prime_sub_isBigO`,
  `PaperLib.Nat.weightedPrimeCountingPowSumLt_prime_sub_isBigO`,
  `PaperLib.Nat.sum_primesLE_primeCounting_div_pow_sub_isBigO`,
  `PaperLib.Nat.sum_primesLE_primeCounting_sub_one_div_pow_sub_isBigO`: explicit witnesses at
  `w ≡ 1` and `w = 1_Prime`.
- `PaperLib.Nat.not_summable_weightedPowSeries_one_one`, `PaperLib.Nat.weightedPowSeries_one_one`,
  `PaperLib.Nat.not_summable_weightedPowSeries_prime_one`,
  `PaperLib.Nat.weightedPowSeries_prime_one`,
  `PaperLib.Nat.tendsto_weightedPrimeCountingPowSum_prime_one_div_atTop`,
  `PaperLib.Nat.not_weightedPrimeCountingPowSum_prime_one_sub_isBigO`: sharpness witnesses at
  `k = 1`.

## References

- C.-E. Fröberg, *On the prime zeta function*, BIT **8** (1968), 187–202,
  doi:10.1007/bf01933420.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press, 2006, doi:10.1017/cbo9780511618314.
- S. J. Patterson, *An Introduction to the Theory of the Riemann Zeta-Function*, Cambridge
  University Press, 1988, doi:10.1017/cbo9780511623707.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  doi:10.1007/978-1-4757-5579-4.
-/

public section

open scoped Topology

namespace PaperLib.Nat

/-- Summability and explicit telescoping tail bound `≤ 2 / M` for `∑_{a ≥ M} a ^ (-k)` when
`2 ≤ k` and `2 ≤ M`. -/
theorem tsum_ite_inv_nat_pow_le {k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) :
    Summable (fun a : ℕ ↦ if M ≤ a then ((a : ℝ) ^ k)⁻¹ else 0) ∧
      ∑' a : ℕ, (if M ≤ a then ((a : ℝ) ^ k)⁻¹ else 0) ≤ 2 / (M : ℝ) := by
  let f : ℕ → ℝ := fun a ↦ if M ≤ a then ((a : ℝ) ^ k)⁻¹ else 0
  have hf_nn : 0 ≤ f := fun a ↦ by dsimp only [f]; split_ifs <;> positivity
  have hbound : ∀ u : Finset ℕ, ∑ a ∈ u, f a ≤ 2 / (M : ℝ) := by
    intro u
    set N : ℕ := max (u.sup id) M
    have hM1_ne : M - 1 ≠ 0 := by omega
    have hM1_le : M - 1 ≤ N := by omega
    have hsub : u.filter (M ≤ ·) ⊆ Finset.Ioc (M - 1) N := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_Ioc]
      refine ⟨by omega, le_trans ?_ (le_max_left _ _)⟩
      exact Finset.le_sup (f := id) ha.1
    have hsum_eq : ∑ a ∈ u, f a = ∑ a ∈ u.filter (M ≤ ·), ((a : ℝ) ^ k)⁻¹ := by
      rw [Finset.sum_filter]
    have hle_sq :
        ∑ a ∈ u.filter (M ≤ ·), ((a : ℝ) ^ k)⁻¹ ≤
          ∑ a ∈ Finset.Ioc (M - 1) N, ((a : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity) |>.trans' ?_
      refine Finset.sum_le_sum fun a ha ↦ ?_
      rw [Finset.mem_filter] at ha
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      have ha2 : (a : ℝ) ^ 2 ≤ (a : ℝ) ^ k := pow_le_pow_right₀ ha1 hk
      exact inv_anti₀ (by positivity) ha2
    have htele :
        ∑ a ∈ Finset.Ioc (M - 1) N, ((a : ℝ) ^ 2)⁻¹ ≤ ((M - 1 : ℕ) : ℝ)⁻¹ - (N : ℝ)⁻¹ :=
      sum_Ioc_inv_sq_le_sub hM1_ne hM1_le
    have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
    have hM_le : (M : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * (M - 1))
    have hM_inv : ((M - 1 : ℕ) : ℝ)⁻¹ ≤ 2 / (M : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hM1_pos]
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      calc (1 : ℝ) = (M : ℝ) / (M : ℝ) := (div_self hM_pos.ne').symm
        _ ≤ (2 * ((M - 1 : ℕ) : ℝ)) / (M : ℝ) := by gcongr
        _ = (2 / (M : ℝ)) * ((M - 1 : ℕ) : ℝ) := by ring
    calc ∑ a ∈ u, f a
        = ∑ a ∈ u.filter (M ≤ ·), ((a : ℝ) ^ k)⁻¹ := hsum_eq
      _ ≤ ∑ a ∈ Finset.Ioc (M - 1) N, ((a : ℝ) ^ 2)⁻¹ := hle_sq
      _ ≤ ((M - 1 : ℕ) : ℝ)⁻¹ - (N : ℝ)⁻¹ := htele
      _ ≤ ((M - 1 : ℕ) : ℝ)⁻¹ := sub_le_self _ (by positivity)
      _ ≤ 2 / (M : ℝ) := hM_inv
  exact ⟨summable_of_sum_le hf_nn hbound, _root_.Real.tsum_le_of_sum_le hf_nn hbound⟩

/-- For every integer `k ≥ 2`, the series `∑' a : ℕ, Real.log a / (a : ℝ) ^ k` is summable. -/
theorem summable_log_div_nat_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun a : ℕ ↦ _root_.Real.log (a : ℝ) / (a : ℝ) ^ k) := by
  have hdom : Summable (fun a : ℕ ↦ (2 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (_root_.Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).mul_left 2
  refine hdom.of_nonneg_of_le (fun a ↦ ?_) (fun a ↦ ?_)
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast _root_.Nat.pos_of_ne_zero ha
      exact div_nonneg (_root_.Real.log_nonneg ha1) (by positivity)
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have ha_pos : (0 : ℝ) < (a : ℝ) := _root_.Nat.cast_pos.mpr (_root_.Nat.pos_of_ne_zero ha)
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast _root_.Nat.pos_of_ne_zero ha
      have hlog : _root_.Real.log (a : ℝ) ≤ 2 * _root_.Real.sqrt (a : ℝ) := by
        have hsq : _root_.Real.log (_root_.Real.sqrt (a : ℝ)) = _root_.Real.log (a : ℝ) / 2 :=
          _root_.Real.log_sqrt ha_pos.le
        have hle : _root_.Real.log (_root_.Real.sqrt (a : ℝ)) ≤ _root_.Real.sqrt (a : ℝ) :=
          _root_.Real.log_le_self (_root_.Real.sqrt_nonneg _)
        linarith
      have hpow : (a : ℝ) ^ (2 : ℝ) ≤ (a : ℝ) ^ k := by
        rw [_root_.Real.rpow_two]
        exact pow_le_pow_right₀ ha1 hk
      calc _root_.Real.log (a : ℝ) / (a : ℝ) ^ k
          ≤ (2 * _root_.Real.sqrt (a : ℝ)) / (a : ℝ) ^ (2 : ℝ) := by
            exact div_le_div₀ (by positivity) hlog (by positivity) hpow
        _ = 2 * ((a : ℝ) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (-(2 : ℝ))) := by
            rw [_root_.Real.sqrt_eq_rpow, _root_.Real.rpow_neg ha_pos.le, div_eq_mul_inv]
            ring
        _ = 2 * (a : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← _root_.Real.rpow_add ha_pos]
            norm_num

end PaperLib.Nat

namespace PaperLib.Real

/-- For every integer `k ≥ 2`, `(riemannZeta (k : ℂ)).re - 1` equals the tail series over `a ≥ 2`
of `((a : ℝ) ^ k)⁻¹`. -/
theorem riemannZeta_natCast_sub_one_eq_tsum {k : ℕ} (hk : 2 ≤ k) :
    (riemannZeta (k : ℂ)).re - 1 = ∑' a : ℕ, if 2 ≤ a then ((a : ℝ) ^ k)⁻¹ else 0 := by
  have hk1 : 1 < k := by omega
  have _hsum_all : Summable (fun a : ℕ ↦ ((a : ℝ) ^ k)⁻¹) :=
    _root_.Real.summable_nat_pow_inv.mpr (by exact_mod_cast hk1)
  have hζ : riemannZeta (k : ℂ) = ((∑' a : ℕ, ((a : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one hk1, _root_.Complex.ofReal_tsum]
    refine tsum_congr fun a ↦ ?_
    simp [one_div]
  have hre : (riemannZeta (k : ℂ)).re = ∑' a : ℕ, ((a : ℝ) ^ k)⁻¹ := by
    rw [hζ, _root_.Complex.ofReal_re]
  let g : ℕ → ℝ := fun a ↦ if 2 ≤ a then ((a : ℝ) ^ k)⁻¹ else 0
  let u : ℕ → ℝ := fun a ↦ if a = 1 then 1 else 0
  have hg_sum : Summable g := (PaperLib.Nat.tsum_ite_inv_nat_pow_le hk le_rfl).1
  have hu_sum : Summable u := ⟨1, hasSum_ite_eq (1 : ℕ) (1 : ℝ)⟩
  have hadd : (fun a : ℕ ↦ ((a : ℝ) ^ k)⁻¹) = fun a : ℕ ↦ g a + u a := by
    ext a
    rcases eq_or_ne a 0 with rfl | ha0
    · have hk0 : k ≠ 0 := by omega
      simp [g, u, hk0]
    · rcases eq_or_ne a 1 with rfl | ha1
      · simp [g, u]
      · have ha2 : 2 ≤ a := by omega
        simp [g, u, ha1, ha2]
  have hsplit : ∑' a : ℕ, ((a : ℝ) ^ k)⁻¹ = (∑' a : ℕ, g a) + 1 := by
    rw [hadd, hg_sum.tsum_add hu_sum, tsum_ite_eq]
  rw [hre, hsplit]
  ring

end PaperLib.Real

namespace PaperLib.Nat

/-- Weighted reciprocal-power series `∑_{a ≥ 2} w a / (a : ℝ) ^ k`. -/
noncomputable def weightedPowSeries (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' a : ℕ, if 2 ≤ a then w a / (a : ℝ) ^ k else 0

/-- Definitional unfolding for `PaperLib.Nat.weightedPowSeries`. -/
theorem weightedPowSeries_def (w : ℕ → ℝ) (k : ℕ) :
    weightedPowSeries w k = ∑' a : ℕ, if 2 ≤ a then w a / (a : ℝ) ^ k else 0 :=
  by rfl

/-- `PaperLib.Nat.weightedPowSeries` vanishes for the identically zero weight. -/
@[simp, grind =]
theorem weightedPowSeries_const_zero (k : ℕ) :
    weightedPowSeries (fun _ ↦ 0) k = 0 := by
  rw [weightedPowSeries_def]
  simp

/-- `PaperLib.Nat.weightedPowSeries` is nonnegative whenever `w` is nonnegative. -/
theorem weightedPowSeries_nonneg {w : ℕ → ℝ} (hw0 : ∀ a, 0 ≤ w a) (k : ℕ) :
    0 ≤ weightedPowSeries w k := by
  rw [weightedPowSeries_def]
  exact tsum_nonneg fun a ↦ by split_ifs <;> positivity [hw0 a]

/-- If `k ≥ 2` and `w : ℕ → ℝ` is nonnegative and bounded above, then the terms of
`PaperLib.Nat.weightedPowSeries w k` are summable. -/
theorem summable_weightedPowSeries {k : ℕ} (hk : 2 ≤ k) {w : ℕ → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hwM : ∃ M : ℝ, ∀ a, w a ≤ M) :
    Summable (fun a : ℕ ↦ if 2 ≤ a then w a / (a : ℝ) ^ k else 0) := by
  obtain ⟨M, hwM⟩ := hwM
  have _hM0 : 0 ≤ M := (hw0 0).trans (hwM 0)
  have hbase : Summable (fun a : ℕ ↦ M * (if 2 ≤ a then ((a : ℝ) ^ k)⁻¹ else 0)) :=
    (tsum_ite_inv_nat_pow_le hk le_rfl).1.mul_left M
  refine hbase.of_nonneg_of_le (fun a ↦ by split_ifs <;> positivity [hw0 a]) (fun a ↦ ?_)
  split_ifs with ha
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hwM a) (by positivity)
  · simp

/-- For `k ≥ 2`, `PaperLib.Nat.weightedPowSeries (fun _ ↦ 1) k` equals
`(riemannZeta (k : ℂ)).re - 1`. -/
theorem weightedPowSeries_one_eq_riemannZeta_sub_one {k : ℕ} (hk : 2 ≤ k) :
    weightedPowSeries (fun _ ↦ 1) k = (riemannZeta (k : ℂ)).re - 1 := by
  rw [weightedPowSeries_def, PaperLib.Real.riemannZeta_natCast_sub_one_eq_tsum hk]
  simp only [one_div]

/-- For `k ≥ 2`, `PaperLib.Nat.weightedPowSeries (fun a ↦ if a.Prime then 1 else 0) k` equals
`PaperLib.Real.primeZeta k`. -/
theorem weightedPowSeries_prime_eq_primeZeta {k : ℕ} (hk : 2 ≤ k) :
    weightedPowSeries (fun a ↦ if a.Prime then 1 else 0) k = PaperLib.Real.primeZeta k := by
  rw [weightedPowSeries_def, PaperLib.Real.primeZeta_natCast_eq_tsum_ite (by omega : 1 ≤ k)]
  refine tsum_congr fun a ↦ ?_
  by_cases hp : a.Prime
  · simp [hp, hp.two_le]
  · simp [hp]

/-- Weighted prime-counting power sum `∑_{2 ≤ a ≤ n} w a * Nat.primeCounting (n / a ^ k)`. -/
noncomputable def weightedPrimeCountingPowSum (w : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 2 n, w a * (_root_.Nat.primeCounting (n / a ^ k) : ℝ)

/-- Definitional unfolding for `PaperLib.Nat.weightedPrimeCountingPowSum`. -/
theorem weightedPrimeCountingPowSum_def (w : ℕ → ℝ) (k n : ℕ) :
    weightedPrimeCountingPowSum w k n =
      ∑ a ∈ Finset.Icc 2 n, w a * (_root_.Nat.primeCounting (n / a ^ k) : ℝ) :=
  by rfl

/-- At `n = 0`, `PaperLib.Nat.weightedPrimeCountingPowSum w k 0 = 0`. -/
@[simp, grind =]
theorem weightedPrimeCountingPowSum_zero (w : ℕ → ℝ) (k : ℕ) :
    weightedPrimeCountingPowSum w k 0 = 0 := by
  rw [weightedPrimeCountingPowSum_def]
  simp

/-- At `n = 1`, `PaperLib.Nat.weightedPrimeCountingPowSum w k 1 = 0`. -/
@[simp, grind =]
theorem weightedPrimeCountingPowSum_one (w : ℕ → ℝ) (k : ℕ) :
    weightedPrimeCountingPowSum w k 1 = 0 := by
  rw [weightedPrimeCountingPowSum_def]
  simp

/-- `PaperLib.Nat.weightedPrimeCountingPowSum` vanishes for the identically zero weight. -/
@[simp, grind =]
theorem weightedPrimeCountingPowSum_const_zero (k n : ℕ) :
    weightedPrimeCountingPowSum (fun _ ↦ 0) k n = 0 := by
  rw [weightedPrimeCountingPowSum_def]
  simp

/-- For the prime indicator weight, `PaperLib.Nat.weightedPrimeCountingPowSum` equals the sum over
`p ∈ n.primesLE` of `Nat.primeCounting (n / p ^ k)`. -/
theorem weightedPrimeCountingPowSum_prime_eq_sum_primesLE (k n : ℕ) :
    weightedPrimeCountingPowSum (fun a ↦ if a.Prime then 1 else 0) k n =
      ∑ p ∈ n.primesLE, (_root_.Nat.primeCounting (n / p ^ k) : ℝ) := by
  rw [weightedPrimeCountingPowSum_def, _root_.Nat.primesLE_eq_filter_Icc_two, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

/-- Strict-threshold weighted prime-counting power sum
`∑_{2 ≤ a ≤ n} w a * Nat.primeCounting ((n - 1) / a ^ k)`. -/
noncomputable def weightedPrimeCountingPowSumLt (w : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 2 n, w a * (_root_.Nat.primeCounting ((n - 1) / a ^ k) : ℝ)

/-- Definitional unfolding for `PaperLib.Nat.weightedPrimeCountingPowSumLt`. -/
theorem weightedPrimeCountingPowSumLt_def (w : ℕ → ℝ) (k n : ℕ) :
    weightedPrimeCountingPowSumLt w k n =
      ∑ a ∈ Finset.Icc 2 n, w a * (_root_.Nat.primeCounting ((n - 1) / a ^ k) : ℝ) :=
  by rfl

/-- At `n = 0`, `PaperLib.Nat.weightedPrimeCountingPowSumLt w k 0 = 0`. -/
@[simp, grind =]
theorem weightedPrimeCountingPowSumLt_zero (w : ℕ → ℝ) (k : ℕ) :
    weightedPrimeCountingPowSumLt w k 0 = 0 := by
  rw [weightedPrimeCountingPowSumLt_def]
  simp

/-- At `n = 1`, `PaperLib.Nat.weightedPrimeCountingPowSumLt w k 1 = 0`. -/
@[simp, grind =]
theorem weightedPrimeCountingPowSumLt_one (w : ℕ → ℝ) (k : ℕ) :
    weightedPrimeCountingPowSumLt w k 1 = 0 := by
  rw [weightedPrimeCountingPowSumLt_def]
  simp

/-- At `n = 2`, `PaperLib.Nat.weightedPrimeCountingPowSumLt w k 2 = 0`. -/
@[simp, grind =]
theorem weightedPrimeCountingPowSumLt_two (w : ℕ → ℝ) (k : ℕ) :
    weightedPrimeCountingPowSumLt w k 2 = 0 := by
  rw [weightedPrimeCountingPowSumLt_def]
  simp [_root_.Nat.div_le_self]

/-- `PaperLib.Nat.weightedPrimeCountingPowSumLt` vanishes for the identically zero weight. -/
@[simp, grind =]
theorem weightedPrimeCountingPowSumLt_const_zero (k n : ℕ) :
    weightedPrimeCountingPowSumLt (fun _ ↦ 0) k n = 0 := by
  rw [weightedPrimeCountingPowSumLt_def]
  simp

/-- For the prime indicator weight, `PaperLib.Nat.weightedPrimeCountingPowSumLt` equals the sum over
`p ∈ n.primesLE` of `Nat.primeCounting ((n - 1) / p ^ k)`. -/
theorem weightedPrimeCountingPowSumLt_prime_eq_sum_primesLE (k n : ℕ) :
    weightedPrimeCountingPowSumLt (fun a ↦ if a.Prime then 1 else 0) k n =
      ∑ p ∈ n.primesLE, (_root_.Nat.primeCounting ((n - 1) / p ^ k) : ℝ) := by
  rw [weightedPrimeCountingPowSumLt_def, _root_.Nat.primesLE_eq_filter_Icc_two, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

private lemma primeCounting_le_self (m : ℕ) : m.primeCounting ≤ m := by
  rw [← _root_.Nat.primesLE_card_eq_primeCounting]
  have hsub : m.primesLE ⊆ Finset.Ioc 0 m := fun p hp ↦
    Finset.mem_Ioc.mpr ⟨(_root_.Nat.prime_of_mem_primesLE hp).pos, _root_.Nat.le_of_mem_primesLE hp⟩
  exact (Finset.card_le_card hsub).trans (by rw [_root_.Nat.card_Ioc, _root_.Nat.sub_zero])

private lemma primeCounting_div_sub_div_pred_eq {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    _root_.Nat.primeCounting (n / d) - _root_.Nat.primeCounting ((n - 1) / d) =
      if d ∣ n ∧ (n / d).Prime then 1 else 0 := by
  have hd_pos : 0 < d := by omega
  by_cases hdvd : d ∣ n
  · have hq : 1 ≤ n / d := _root_.Nat.div_pos (_root_.Nat.le_of_dvd hn hdvd) hd_pos
    have hsub : (n - 1) / d = n / d - 1 := by
      have hmul : n = d * (n / d - 1) + d := by
        calc n = d * (n / d) := (_root_.Nat.mul_div_cancel' hdvd).symm
          _ = d * ((n / d - 1) + 1) := by congr 1; omega
          _ = d * (n / d - 1) + d := by ring
      have hpred : n - 1 = d * (n / d - 1) + (d - 1) := by omega
      rw [hpred, _root_.Nat.mul_add_div hd_pos, _root_.Nat.div_eq_of_lt (show d -
        1 < d by omega), add_zero]
    rw [hsub]
    have hsucc : _root_.Nat.primeCounting (n / d) =
        _root_.Nat.primeCounting (n / d - 1) + if (n / d).Prime then 1 else 0 := by
      rw [_root_.Nat.primeCounting_eq_primeCounting'_succ, _root_.Nat.primeCounting_sub_one]
      exact _root_.Nat.count_succ _root_.Nat.Prime (n / d)
    simp only [hdvd, true_and]
    omega
  · have _hmod_pos : 0 < n % d := by
      rw [_root_.Nat.pos_iff_ne_zero]
      intro h0
      exact hdvd (_root_.Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : n % d < d := _root_.Nat.mod_lt n hd_pos
    have hpred : n - 1 = d * (n / d) + (n % d - 1) := by
      have hdm := _root_.Nat.div_add_mod n d
      omega
    have hdiv : (n - 1) / d = n / d := by
      rw [hpred, _root_.Nat.mul_add_div hd_pos, _root_.Nat.div_eq_of_lt (show n % d -
        1 < d by omega), add_zero]
    rw [hdiv, _root_.Nat.sub_self, ite_eq_right (fun h ↦ absurd h.1 hdvd)]

private lemma unique_pow_dvd_prime_quot {k n a₁ a₂ : ℕ} (hk : 2 ≤ k)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (h₁ : a₁ ^ k ∣ n) (hp₁ : (n / a₁ ^ k).Prime)
    (h₂ : a₂ ^ k ∣ n) (hp₂ : (n / a₂ ^ k).Prime) : a₁ = a₂ := by
  set p₁ : ℕ := n / a₁ ^ k
  set p₂ : ℕ := n / a₂ ^ k
  have hmul₁ : p₁ * a₁ ^ k = n := _root_.Nat.div_mul_cancel h₁
  have hmul₂ : p₂ * a₂ ^ k = n := _root_.Nat.div_mul_cancel h₂
  have hp_eq : p₁ = p₂ := by
    by_contra hne
    have hfac := congrArg (fun m : ℕ ↦ m.factorization p₁) (hmul₁.trans hmul₂.symm)
    rw [_root_.Nat.factorization_mul hp₁.ne_zero (pow_ne_zero k ha₁),
      _root_.Nat.factorization_mul hp₂.ne_zero (pow_ne_zero k ha₂),
      _root_.Nat.factorization_pow, _root_.Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      hp₁.factorization, hp₂.factorization, Finsupp.single_eq_same,
      Finsupp.single_apply, ite_eq_right (Ne.symm hne), zero_add,
      smul_eq_mul, smul_eq_mul] at hfac
    have hdvd1 : k ∣ 1 := by
      refine (_root_.Nat.dvd_add_left (dvd_mul_right k (a₁.factorization p₁))).mp ?_
      rw [hfac]
      exact dvd_mul_right k (a₂.factorization p₁)
    have hk1 : k = 1 := _root_.Nat.dvd_one.mp hdvd1
    omega
  have hpow_eq : a₁ ^ k = a₂ ^ k := by
    refine _root_.Nat.eq_of_mul_eq_mul_left hp₁.pos ?_
    rw [← hp_eq] at hmul₂
    exact hmul₁.trans hmul₂.symm
  exact _root_.Nat.pow_left_injective (by omega : k ≠ 0) hpow_eq

/-- For `2 ≤ k`, `0 ≤ w a ≤ M`, and any `n : ℕ`, the difference between the inclusive and strict
weighted prime-counting power sums satisfies `0 ≤ diff ≤ M`, because at most one `a ≥ 2` has
`n = p * a ^ k` with `p` prime. -/
theorem weightedPrimeCountingPowSum_sub_weightedPrimeCountingPowSumLt_bounds
    {k : ℕ} (hk : 2 ≤ k) {w : ℕ → ℝ} (hw0 : ∀ a, 0 ≤ w a) {M : ℝ} (hwM : ∀ a, w a ≤ M)
    (n : ℕ) :
    0 ≤ weightedPrimeCountingPowSum w k n - weightedPrimeCountingPowSumLt w k n ∧
      weightedPrimeCountingPowSum w k n - weightedPrimeCountingPowSumLt w k n ≤ M := by
  have hM0 : 0 ≤ M := (hw0 0).trans (hwM 0)
  rw [weightedPrimeCountingPowSum_def, weightedPrimeCountingPowSumLt_def, ← Finset.sum_sub_distrib]
  have hterm_eq :
      ∑ a ∈ Finset.Icc 2 n,
          (w a * (_root_.Nat.primeCounting (n / a ^ k) : ℝ) -
            w a * (_root_.Nat.primeCounting ((n - 1) / a ^ k) : ℝ)) =
        ∑ a ∈ Finset.Icc 2 n,
          w a * ((_root_.Nat.primeCounting (n / a ^ k) -
            _root_.Nat.primeCounting ((n - 1) / a ^ k) : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hle : _root_.Nat.primeCounting ((n - 1) / a ^ k) ≤ _root_.Nat.primeCounting (n / a ^ k) :=
      _root_.Nat.monotone_primeCounting (_root_.Nat.div_le_div_right (_root_.Nat.sub_le n 1))
    rw [_root_.Nat.cast_sub hle]
    ring
  rw [hterm_eq]
  refine ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw0 a) (_root_.Nat.cast_nonneg _), ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hM0]
  have hn1 : 1 ≤ n := _root_.Nat.pos_of_ne_zero hn0
  have hrew :
      ∑ a ∈ Finset.Icc 2 n,
          w a * ((_root_.Nat.primeCounting (n / a ^ k) -
            _root_.Nat.primeCounting ((n - 1) / a ^ k) : ℕ) : ℝ) =
        ∑ a ∈ Finset.Icc 2 n, w a * (if a ^ k ∣ n ∧ (n / a ^ k).Prime then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
    have hd1 : 1 ≤ a ^ k := _root_.Nat.one_le_pow k a (by omega)
    rw [primeCounting_div_sub_div_pred_eq hn1 hd1]
    split_ifs <;> simp
  rw [hrew]
  by_cases hex : ∃ a ∈ Finset.Icc 2 n, a ^ k ∣ n ∧ (n / a ^ k).Prime
  · obtain ⟨a₀, ha₀_mem, ha₀_dvd, ha₀_prime⟩ := hex
    have ha₀_ne : a₀ ≠ 0 := by have := (Finset.mem_Icc.mp ha₀_mem).1; omega
    have hsingle :
        ∑ a ∈ Finset.Icc 2 n, w a * (if a ^ k ∣ n ∧ (n / a ^ k).Prime then (1 : ℝ) else 0) =
          w a₀ := by
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀_dvd, ha₀_prime]
      · intro a ha hne
        have ha_ne : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
        have hnot : ¬ (a ^ k ∣ n ∧ (n / a ^ k).Prime) := by
          rintro ⟨hdvd, hprime⟩
          exact hne (unique_pow_dvd_prime_quot hk ha_ne ha₀_ne hdvd hprime ha₀_dvd ha₀_prime)
        simp [hnot]
      · intro hnot
        exact absurd ha₀_mem hnot
    rw [hsingle]
    exact hwM a₀
  · push Not at hex
    have hzero :
        ∑ a ∈ Finset.Icc 2 n, w a * (if a ^ k ∣ n ∧ (n / a ^ k).Prime then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hnot := hex a ha
      have : ¬ (a ^ k ∣ n ∧ (n / a ^ k).Prime) := fun h ↦ hnot h.1 h.2
      simp [this]
    rw [hzero]
    exact hM0

private lemma tendsto_log_pow_div_natCast (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ _root_.Real.log (n : ℝ) ^ m / (n : ℝ)) Filter.atTop (𝓝 0) := by
  have h0 :
      Filter.Tendsto (fun x : ℝ ↦ _root_.Real.log x ^ (m : ℝ) / x ^ (1 : ℝ)) Filter.atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (m : ℝ) zero_lt_one).tendsto_div_nhds_zero
  have h1 := h0.comp tendsto_natCast_atTop_atTop
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have _hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  simp only [Function.comp_apply, _root_.Real.rpow_natCast, _root_.Real.rpow_one]

private lemma tendsto_log_log_div_log :
    Filter.Tendsto (fun n : ℕ ↦ _root_.Real.log (_root_.Real.log (n : ℝ)) / _root_.Real.log (n : ℝ))
      Filter.atTop (𝓝 0) :=
  (_root_.Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
    (_root_.Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma weightedPowSeries_tail_eq_and_le {k B : ℕ} (hk : 2 ≤ k) (hB : 1 ≤ B)
    {w : ℕ → ℝ} (hw0 : ∀ a, 0 ≤ w a) {M : ℝ} (hwM : ∀ a, w a ≤ M) :
    weightedPowSeries w k - ∑ a ∈ Finset.Icc 2 B, w a / (a : ℝ) ^ k =
      ∑' a : ℕ, (if B + 1 ≤ a then w a / (a : ℝ) ^ k else 0) ∧
      |weightedPowSeries w k - ∑ a ∈ Finset.Icc 2 B, w a / (a : ℝ) ^ k| ≤
        M * (2 / ((B + 1 : ℕ) : ℝ)) := by
  let g : ℕ → ℝ := fun a ↦ if 2 ≤ a then w a / (a : ℝ) ^ k else 0
  let gHead : ℕ → ℝ := fun a ↦ if a ≤ B then g a else 0
  let gTail : ℕ → ℝ := fun a ↦ if B + 1 ≤ a then w a / (a : ℝ) ^ k else 0
  have hg_sum : Summable g := summable_weightedPowSeries hk hw0 ⟨M, hwM⟩
  have hgHead_sum : Summable gHead := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 0 B) fun a ha ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le] at ha
    have hnot : ¬ a ≤ B := by omega
    simp [gHead, hnot]
  have hgTail_sum : Summable gTail := by
    refine hg_sum.of_nonneg_of_le (fun a ↦ by dsimp only [gTail]; split_ifs <;> positivity [hw0 a])
      (fun a ↦ ?_)
    dsimp only [g, gTail]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · positivity [hw0 a]
    · exact le_rfl
  have hadd : g = fun a ↦ gHead a + gTail a := by
    ext a
    by_cases ha : a ≤ B
    · simp [g, gHead, gTail, ha]
    · have ha2 : 2 ≤ a := by omega
      simp [g, gHead, gTail, ha, ha2]
  have hhead_eq : ∑' a : ℕ, gHead a = ∑ a ∈ Finset.Icc 2 B, w a / (a : ℝ) ^ k := by
    rw [tsum_eq_sum (s := Finset.Icc 0 B)]
    · have hsub : Finset.Icc 2 B ⊆ Finset.Icc 0 B := Finset.Icc_subset_Icc (by omega) le_rfl
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_Icc] at ha
        simp [g, gHead, ha.1, ha.2]
      · intro a ha ha2
        rw [Finset.mem_Icc] at ha ha2
        have hlt2 : ¬ 2 ≤ a := by omega
        simp [g, gHead, hlt2]
    · intro a ha
      rw [Finset.mem_Icc, not_and_or, not_le] at ha
      have hnot : ¬ a ≤ B := by omega
      simp [gHead, hnot]
  have hdiff :
      weightedPowSeries w k - ∑ a ∈ Finset.Icc 2 B, w a / (a : ℝ) ^ k = ∑' a : ℕ, gTail a := by
    rw [weightedPowSeries_def]
    have hts : ∑' a : ℕ, g a = (∑' a : ℕ, gHead a) + (∑' a : ℕ, gTail a) := by
      rw [hadd]
      exact hgHead_sum.tsum_add hgTail_sum
    dsimp only [g] at hts
    rw [hts, hhead_eq]
    ring
  have htail_nn : 0 ≤ ∑' a : ℕ, gTail a :=
    tsum_nonneg fun a ↦ by dsimp only [gTail]; split_ifs <;> positivity [hw0 a]
  have htail_le : ∑' a : ℕ, gTail a ≤ M * (2 / ((B + 1 : ℕ) : ℝ)) := by
    have hle_inv := tsum_ite_inv_nat_pow_le hk (by omega : 2 ≤ B + 1)
    have hterm : ∀ a : ℕ, gTail a ≤ M * (if B + 1 ≤ a then ((a : ℝ) ^ k)⁻¹ else 0) := by
      intro a
      dsimp only [gTail]
      split_ifs
      · rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hwM a) (by positivity)
      · simp
    calc ∑' a : ℕ, gTail a
        ≤ ∑' a : ℕ, M * (if B + 1 ≤ a then ((a : ℝ) ^ k)⁻¹ else 0) :=
          hgTail_sum.tsum_le_tsum hterm (hle_inv.1.mul_left M)
      _ = M * ∑' a : ℕ, (if B + 1 ≤ a then ((a : ℝ) ^ k)⁻¹ else 0) := tsum_mul_left
      _ ≤ M * (2 / ((B + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hle_inv.2 ((hw0 0).trans (hwM 0))
  refine ⟨hdiff, ?_⟩
  rw [hdiff, abs_of_nonneg htail_nn]
  exact htail_le

private lemma weightedPrimeCountingPowSum_pointwise_bound {k : ℕ} (hk : 2 ≤ k)
    {w : ℕ → ℝ} (hw0 : ∀ a, 0 ≤ w a) {M C_pi : ℝ} (hwM : ∀ a, w a ≤ M) (hC_pi : 0 < C_pi)
    (hpi : ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - x / _root_.Real.log x)| ≤ C_pi * x / (_root_.Real.log x) ^ 2)
    {n : ℕ} (hn3 : 3 ≤ n)
    (hn_log2 : 2 ≤ _root_.Real.log (n : ℝ))
    (hn_pow : 2 * _root_.Real.log (n : ℝ) ^ (2 * k) ≤ (n : ℝ))
    (hn_loglog : 2 * (k : ℝ) * _root_.Real.log (_root_.Real.log (n : ℝ)) ≤
      _root_.Real.log (n : ℝ) / 2) :
    |weightedPrimeCountingPowSum w k n -
      weightedPowSeries w k * ((n : ℝ) / _root_.Real.log (n : ℝ))| ≤
      (4 * M + 4 * C_pi * weightedPowSeries w k +
          2 * (k : ℝ) * M * ∑' a : ℕ, _root_.Real.log (a : ℝ) / (a : ℝ) ^ k) *
        ((n : ℝ) / (_root_.Real.log (n : ℝ)) ^ 2) := by
  have hM0 : 0 ≤ M := (hw0 0).trans (hwM 0)
  have hlogn_pos : 0 < _root_.Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set B : ℕ := ⌊_root_.Real.log (n : ℝ) ^ 2⌋₊
  have hB_ge4 : 4 ≤ B := by
    rw [_root_.Nat.le_floor_iff (sq_nonneg _)]
    have : (4 : ℝ) ≤ _root_.Real.log (n : ℝ) ^ 2 := by nlinarith
    exact_mod_cast this
  have hB_le_sq : (B : ℝ) ≤ _root_.Real.log (n : ℝ) ^ 2 := _root_.Nat.floor_le (sq_nonneg _)
  have hsq_lt_B1 : _root_.Real.log (n : ℝ) ^ 2 < ((B + 1 : ℕ) : ℝ) := by
    rw [_root_.Nat.cast_add, _root_.Nat.cast_one]
    exact _root_.Nat.lt_floor_add_one _
  have hB_le_n : B ≤ n := by
    have hk2 : 2 ≤ 2 * k := by omega
    have hlog1 : 1 ≤ _root_.Real.log (n : ℝ) := by linarith
    have hpow_le : _root_.Real.log (n : ℝ) ^ 2 ≤ _root_.Real.log (n : ℝ) ^ (2 * k) :=
      pow_le_pow_right₀ hlog1 hk2
    have hB_real : (B : ℝ) ≤ (n : ℝ) := by
      calc (B : ℝ) ≤ _root_.Real.log (n : ℝ) ^ 2 := hB_le_sq
        _ ≤ _root_.Real.log (n : ℝ) ^ (2 * k) := hpow_le
        _ ≤ (n : ℝ) / 2 := by linarith
        _ ≤ (n : ℝ) := by linarith
    exact_mod_cast hB_real
  -- Split `weightedPrimeCountingPowSum w k n` at `B`.
  have hsplit :
      weightedPrimeCountingPowSum w k n =
        (∑ a ∈ Finset.Icc 2 B, w a * (_root_.Nat.primeCounting (n / a ^ k) : ℝ)) +
          ∑ a ∈ Finset.Icc (B + 1) n, w a * (_root_.Nat.primeCounting (n / a ^ k) : ℝ) := by
    rw [weightedPrimeCountingPowSum_def]
    simp only [← Finset.Ico_add_one_right_eq_Icc]
    exact (Finset.sum_Ico_consecutive _ (by omega : 2 ≤ B + 1) (by omega : B + 1 ≤ n + 1)).symm
  -- Algebraic decomposition of the difference into 4 error terms.
  set S_head : ℝ := ∑ a ∈ Finset.Icc 2 B, w a / (a : ℝ) ^ k
  have hhead_main :
      S_head * ((n : ℝ) / _root_.Real.log (n : ℝ)) =
        ∑ a ∈ Finset.Icc 2 B, w a * (((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log (n : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  let err1 : ℝ := ∑ a ∈ Finset.Icc (B + 1) n, w a * (_root_.Nat.primeCounting (n / a ^ k) : ℝ)
  let err2 : ℝ :=
    ∑ a ∈ Finset.Icc 2 B,
      w a * ((_root_.Nat.primeCounting (n / a ^ k) : ℝ) -
        ((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k))
  let err3 : ℝ :=
    ∑ a ∈ Finset.Icc 2 B,
      w a * (((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k) -
        ((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log (n : ℝ))
  let err4 : ℝ := (weightedPowSeries w k - S_head) * ((n : ℝ) / _root_.Real.log (n : ℝ))
  have hid :
      weightedPrimeCountingPowSum w k n -
        weightedPowSeries w k * ((n : ℝ) / _root_.Real.log (n : ℝ)) =
        err1 + err2 + err3 - err4 := by
    have hsum23 :
        err2 + err3 + S_head * ((n : ℝ) / _root_.Real.log (n : ℝ)) =
          ∑ a ∈ Finset.Icc 2 B, w a * (_root_.Nat.primeCounting (n / a ^ k) : ℝ) := by
      rw [hhead_main, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    dsimp only [err1, err2, err3, err4] at hsum23 ⊢
    linarith [hsplit, hsum23]
  -- Bound `|err1|`.
  have herr1 : |err1| ≤ 2 * M * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
    have herr1_nn : 0 ≤ err1 :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw0 a) (_root_.Nat.cast_nonneg _)
    have htail_inv := tsum_ite_inv_nat_pow_le hk (by omega : 2 ≤ B + 1)
    have herr1_le :
        err1 ≤ (M * (n : ℝ)) * ∑' a : ℕ, (if B + 1 ≤ a then ((a : ℝ) ^ k)⁻¹ else 0) := by
      calc err1
          ≤ ∑ a ∈ Finset.Icc (B + 1) n, (M * (n : ℝ)) * ((a : ℝ) ^ k)⁻¹ := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have _ha_pos : 0 < a := by have := (Finset.mem_Icc.mp ha).1; omega
            have hpi_le : ((_root_.Nat.primeCounting (n / a ^ k) : ℕ) : ℝ) ≤
              (n : ℝ) / (a : ℝ) ^ k := by
              have h1 : (_root_.Nat.primeCounting (n / a ^ k) : ℝ) ≤ ((n / a ^ k : ℕ) : ℝ) :=
                _root_.Nat.cast_le.mpr (primeCounting_le_self _)
              have h2 : ((n / (a ^ k) : ℕ) : ℝ) ≤ (n : ℝ) / ((a ^ k : ℕ) : ℝ) :=
                _root_.Nat.cast_div_le
              rw [_root_.Nat.cast_pow] at h2
              exact h1.trans h2
            calc w a * (_root_.Nat.primeCounting (n / a ^ k) : ℝ)
                ≤ M * (_root_.Nat.primeCounting (n / a ^ k) : ℝ) :=
                  mul_le_mul_of_nonneg_right (hwM a) (_root_.Nat.cast_nonneg _)
              _ ≤ M * ((n : ℝ) / (a : ℝ) ^ k) :=
                  mul_le_mul_of_nonneg_left hpi_le hM0
              _ = (M * (n : ℝ)) * ((a : ℝ) ^ k)⁻¹ := by ring
        _ = (M * (n : ℝ)) * ∑ a ∈ Finset.Icc (B + 1) n, ((a : ℝ) ^ k)⁻¹ := by
            rw [Finset.mul_sum]
        _ ≤ (M * (n : ℝ)) * ∑ a ∈ Finset.Icc (B + 1) n,
              (if B + 1 ≤ a then ((a : ℝ) ^ k)⁻¹ else 0) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha ↦ ?_) (by positivity)
            rw [ite_eq_left (Finset.mem_Icc.mp ha).1]
        _ ≤ (M * (n : ℝ)) * ∑' a : ℕ, (if B + 1 ≤ a then ((a : ℝ) ^ k)⁻¹ else 0) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact htail_inv.1.sum_le_tsum _ (fun _ _ ↦ by split_ifs <;> positivity)
    rw [abs_of_nonneg herr1_nn]
    calc err1
        ≤ (M * (n : ℝ)) * (2 / ((B + 1 : ℕ) : ℝ)) :=
          herr1_le.trans (mul_le_mul_of_nonneg_left htail_inv.2 (by positivity))
      _ ≤ (M * (n : ℝ)) * (2 / _root_.Real.log (n : ℝ) ^ 2) := by
          gcongr
      _ = 2 * M * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by ring
  -- Bound `|err4|`.
  have herr4 : |err4| ≤ 2 * M * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
    have htail4 := (weightedPowSeries_tail_eq_and_le hk (by omega : 1 ≤ B) hw0 hwM).2
    rw [abs_mul, abs_of_nonneg (div_nonneg hn_pos.le hlogn_pos.le)]
    calc |weightedPowSeries w k - S_head| * ((n : ℝ) / _root_.Real.log (n : ℝ))
        ≤ (M * (2 / ((B + 1 : ℕ) : ℝ))) * ((n : ℝ) / _root_.Real.log (n : ℝ)) := by
          gcongr
      _ ≤ (M * (2 / _root_.Real.log (n : ℝ) ^ 2)) * ((n : ℝ) / _root_.Real.log (n : ℝ)) := by
          gcongr
      _ = 2 * M * ((n : ℝ) / (_root_.Real.log (n : ℝ) ^ 2 * _root_.Real.log (n : ℝ))) := by ring
      _ ≤ 2 * M * ((n : ℝ) / (_root_.Real.log (n : ℝ) ^ 2 * 1)) := by
          gcongr; linarith
      _ = 2 * M * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by ring
  -- Common estimates for `a ∈ Finset.Icc 2 B`.
  have hhead_est : ∀ a ∈ Finset.Icc 2 B,
      2 ≤ (n : ℝ) / (a : ℝ) ^ k ∧
        _root_.Real.log (n : ℝ) / 2 ≤ _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k) := by
    intro a ha
    have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
    have haB : a ≤ B := (Finset.mem_Icc.mp ha).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha_le_sq : (a : ℝ) ≤ _root_.Real.log (n : ℝ) ^ 2 :=
      (_root_.Nat.cast_le.mpr haB).trans hB_le_sq
    have hak_le : (a : ℝ) ^ k ≤ _root_.Real.log (n : ℝ) ^ (2 * k) := by
      calc (a : ℝ) ^ k ≤ (_root_.Real.log (n : ℝ) ^ 2) ^ k :=
            pow_le_pow_left₀ ha_pos.le ha_le_sq k
        _ = _root_.Real.log (n : ℝ) ^ (2 * k) := by rw [← pow_mul]
    have hxa_ge2 : 2 ≤ (n : ℝ) / (a : ℝ) ^ k := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hlog_a : _root_.Real.log (a : ℝ) ≤ 2 * _root_.Real.log (_root_.Real.log (n : ℝ)) := by
      calc _root_.Real.log (a : ℝ) ≤ _root_.Real.log (_root_.Real.log (n : ℝ) ^ 2) :=
            _root_.Real.log_le_log ha_pos ha_le_sq
        _ = 2 * _root_.Real.log (_root_.Real.log (n : ℝ)) := by rw [_root_.Real.log_pow]; norm_num
    have hlog_xa :
        _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k) =
          _root_.Real.log (n : ℝ) - (k : ℝ) * _root_.Real.log (a : ℝ) := by
      rw [_root_.Real.log_div hn_pos.ne' (pow_ne_zero k ha_pos.ne'), _root_.Real.log_pow]
    refine ⟨hxa_ge2, ?_⟩
    rw [hlog_xa]
    have hk_log : (k : ℝ) * _root_.Real.log (a : ℝ) ≤
      2 * (k : ℝ) * _root_.Real.log (_root_.Real.log (n : ℝ)) := by
      nlinarith
    linarith
  -- Bound `|err2|`.
  have herr2 : |err2| ≤
    (4 * C_pi * weightedPowSeries w k) * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
    have hterm : ∀ a ∈ Finset.Icc 2 B,
        |w a * ((_root_.Nat.primeCounting (n / a ^ k) : ℝ) -
          ((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k))| ≤
          (4 * C_pi) * (w a / (a : ℝ) ^ k) * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
      intro a ha
      obtain ⟨hxa2, hlog_xa_ge⟩ := hhead_est a ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := by
        have := (Finset.mem_Icc.mp ha).1; exact_mod_cast (by omega : 0 < a)
      have hak_pos : 0 < a ^ k := pow_pos (by have := (Finset.mem_Icc.mp ha).1; omega) k
      have hfloor : ⌊(n : ℝ) / (a : ℝ) ^ k⌋₊ = n / a ^ k := by
        rw [_root_.Nat.floor_eq_iff (by positivity)]
        have hlo : ((n / a ^ k : ℕ) : ℝ) * ((a : ℝ) ^ k) ≤ (n : ℝ) := by
          exact_mod_cast _root_.Nat.div_mul_le_self n (a ^ k)
        have hhi : (n : ℝ) < (((n / a ^ k : ℕ) : ℝ) + 1) * ((a : ℝ) ^ k) := by
          have hlt : n < (n / a ^ k) * (a ^ k) + a ^ k := _root_.Nat.lt_div_mul_add hak_pos
          have hlt' : (n : ℝ) < ((n / a ^ k : ℕ) : ℝ) * ((a ^ k : ℕ) : ℝ) + ((a ^ k : ℕ) : ℝ) := by
            exact_mod_cast hlt
          rw [_root_.Nat.cast_pow] at hlt'
          linarith
        refine ⟨(le_div_iff₀ (by positivity)).mpr hlo, (div_lt_iff₀ (by positivity)).mpr ?_⟩
        exact hhi
      have hpi_a := hpi ((n : ℝ) / (a : ℝ) ^ k) hxa2
      rw [hfloor] at hpi_a
      have _hlog_xa_pos : 0 < _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k) := by linarith
      have hsq_ge : (_root_.Real.log (n : ℝ) / 2) ^ 2 ≤
        _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlog_xa_ge 2
      rw [abs_mul, abs_of_nonneg (hw0 a)]
      calc w a * |((_root_.Nat.primeCounting (n / a ^ k) : ℝ) -
              ((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k))|
          ≤ w a * (C_pi * ((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k) ^ 2) :=
            mul_le_mul_of_nonneg_left hpi_a (hw0 a)
        _ ≤ w a * (C_pi * ((n : ℝ) / (a : ℝ) ^ k) / (_root_.Real.log (n : ℝ) / 2) ^ 2) := by
            have hwa := hw0 a
            gcongr
        _ = (4 * C_pi) * (w a / (a : ℝ) ^ k) * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
            ring
    have hg_sum : Summable (fun a : ℕ ↦ if 2 ≤ a then w a / (a : ℝ) ^ k else 0) :=
      summable_weightedPowSeries hk hw0 ⟨M, hwM⟩
    have hhead_le_S : S_head ≤ weightedPowSeries w k := by
      calc S_head = ∑ a ∈ Finset.Icc 2 B, (if 2 ≤ a then w a / (a : ℝ) ^ k else 0) :=
            Finset.sum_congr rfl fun a ha ↦ (ite_eq_left (Finset.mem_Icc.mp ha).1).symm
        _ ≤ weightedPowSeries w k := by
            rw [weightedPowSeries_def]
            exact hg_sum.sum_le_tsum (Finset.Icc 2 B)
              (fun a _ ↦ by split_ifs <;> positivity [hw0 a])
    calc |err2|
        ≤ ∑ a ∈ Finset.Icc 2 B,
            |w a * ((_root_.Nat.primeCounting (n / a ^ k) : ℝ) -
              ((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.Icc 2 B,
            (4 * C_pi) * (w a / (a : ℝ) ^ k) * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (4 * C_pi) * S_head * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (4 * C_pi * weightedPowSeries w k) * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
          gcongr
  -- Bound `|err3|`.
  have herr3 :
      |err3| ≤
        (2 * (k : ℝ) * M * ∑' a : ℕ, _root_.Real.log (a : ℝ) / (a : ℝ) ^ k) *
          ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
    have hterm : ∀ a ∈ Finset.Icc 2 B,
        |w a * (((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k) -
          ((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log (n : ℝ))| ≤
          (2 * (k : ℝ) * M) * (_root_.Real.log (a : ℝ) / (a : ℝ) ^ k) *
            ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
      intro a ha
      obtain ⟨_, hlog_xa_ge⟩ := hhead_est a ha
      have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have _hlog_a_nn : 0 ≤ _root_.Real.log (a : ℝ) :=
        _root_.Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
      have hlog_xa_pos : 0 < _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k) := by linarith
      have hlog_xa :
          _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k) =
            _root_.Real.log (n : ℝ) - (k : ℝ) * _root_.Real.log (a : ℝ) := by
        rw [_root_.Real.log_div hn_pos.ne' (pow_ne_zero k ha_pos.ne'), _root_.Real.log_pow]
      have hdiff_eq :
          ((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k) -
            ((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log (n : ℝ) =
            ((n : ℝ) / (a : ℝ) ^ k) * ((k : ℝ) * _root_.Real.log (a : ℝ)) /
              (_root_.Real.log (n : ℝ) * _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k)) := by
        rw [hlog_xa]
        have hne1 : _root_.Real.log (n : ℝ) - (k : ℝ) * _root_.Real.log (a : ℝ) ≠ 0 := by
          rw [← hlog_xa]; exact hlog_xa_pos.ne'
        field_simp [hne1, hlogn_pos.ne']
        ring
      have hdiff_nn :
          0 ≤ ((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k) -
            ((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log (n : ℝ) := by
        rw [hdiff_eq]
        positivity
      rw [abs_mul, abs_of_nonneg (hw0 a), abs_of_nonneg hdiff_nn, hdiff_eq]
      calc w a * (((n : ℝ) / (a : ℝ) ^ k) * ((k : ℝ) * _root_.Real.log (a : ℝ)) /
              (_root_.Real.log (n : ℝ) * _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k)))
          ≤ M * (((n : ℝ) / (a : ℝ) ^ k) * ((k : ℝ) * _root_.Real.log (a : ℝ)) /
              (_root_.Real.log (n : ℝ) * (_root_.Real.log (n : ℝ) / 2))) := by
            gcongr
            exact hwM a
        _ = (2 * (k : ℝ) * M) * (_root_.Real.log (a : ℝ) / (a : ℝ) ^ k) *
              ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
            ring
    have hlog_sum := summable_log_div_nat_pow hk
    have hlog_le_tsum :
        (∑ a ∈ Finset.Icc 2 B, _root_.Real.log (a : ℝ) / (a : ℝ) ^ k) ≤
          ∑' a : ℕ, _root_.Real.log (a : ℝ) / (a : ℝ) ^ k :=
      hlog_sum.sum_le_tsum _ fun a _ ↦ by
        rcases eq_or_ne a 0 with rfl | ha0
        · simp
        · exact div_nonneg
            (_root_.Real.log_nonneg (by exact_mod_cast _root_.Nat.pos_of_ne_zero ha0))
            (by positivity)
    calc |err3|
        ≤ ∑ a ∈ Finset.Icc 2 B,
            |w a * (((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log ((n : ℝ) / (a : ℝ) ^ k) -
              ((n : ℝ) / (a : ℝ) ^ k) / _root_.Real.log (n : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.Icc 2 B,
            (2 * (k : ℝ) * M) * (_root_.Real.log (a : ℝ) / (a : ℝ) ^ k) *
              ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (2 * (k : ℝ) * M * ∑ a ∈ Finset.Icc 2 B, _root_.Real.log (a : ℝ) / (a : ℝ) ^ k) *
            ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      _ ≤ (2 * (k : ℝ) * M * ∑' a : ℕ, _root_.Real.log (a : ℝ) / (a : ℝ) ^ k) *
            ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
          gcongr
  rw [hid]
  have htri : |err1 + err2 + err3 - err4| ≤ |err1| + |err2| + |err3| + |err4| := by
    have h1 : |err1 + err2 + err3 - err4| ≤ |err1 + err2 + err3| + |err4| :=
      abs_sub (err1 + err2 + err3) err4
    have h2 : |err1 + err2 + err3| ≤ |err1 + err2| + |err3| :=
      abs_add_le (err1 + err2) err3
    have h3 : |err1 + err2| ≤ |err1| + |err2| :=
      abs_add_le err1 err2
    linarith
  calc |err1 + err2 + err3 - err4|
      ≤ |err1| + |err2| + |err3| + |err4| := htri
    _ ≤ 2 * M * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) +
          (4 * C_pi * weightedPowSeries w k) * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) +
          (2 * (k : ℝ) * M * ∑' a : ℕ, _root_.Real.log (a : ℝ) / (a : ℝ) ^ k) *
            ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) +
          2 * M * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
        linarith [herr1, herr2, herr3, herr4]
    _ = (4 * M + 4 * C_pi * weightedPowSeries w k +
            2 * (k : ℝ) * M * ∑' a : ℕ, _root_.Real.log (a : ℝ) / (a : ℝ) ^ k) *
          ((n : ℝ) / (_root_.Real.log (n : ℝ)) ^ 2) := by
        ring

/-- General asymptotic formula for weighted prime-counting power sums: for `k ≥ 2` and any
nonnegative bounded weight `w : ℕ → ℝ`, `weightedPrimeCountingPowSum w k n` equals
`weightedPowSeries w k * (n / Real.log n) + O(n / (Real.log n)^2)`. -/
theorem weightedPrimeCountingPowSum_sub_isBigO {k : ℕ} (hk : 2 ≤ k) {w : ℕ → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hwM : ∃ M : ℝ, ∀ a, w a ≤ M) :
    (fun n : ℕ ↦
      weightedPrimeCountingPowSum w k n - weightedPowSeries w k * ((n : ℝ) / _root_.Real.log n))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) / (_root_.Real.log n) ^ 2 := by
  obtain ⟨M, hwM⟩ := hwM
  obtain ⟨C_pi, hC_pi, hpi⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  set C : ℝ :=
    4 * M + 4 * C_pi * weightedPowSeries w k +
      2 * (k : ℝ) * M * ∑' a : ℕ, _root_.Real.log (a : ℝ) / (a : ℝ) ^ k
  refine Asymptotics.IsBigO.of_bound C ?_
  have hev_ge3 : ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ n := Filter.eventually_ge_atTop 3
  have hev_log2 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ _root_.Real.log (n : ℝ) :=
    (_root_.Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hev_pow : ∀ᶠ n : ℕ in Filter.atTop, 2 * _root_.Real.log (n : ℝ) ^ (2 * k) ≤ (n : ℝ) := by
    have hdiv :=
      (tendsto_log_pow_div_natCast (2 * k)).eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [hev_ge3, hdiv] with n hn3 hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 := (div_le_iff₀ hn_pos).mp hle
    linarith
  have hev_loglog :
      ∀ᶠ n : ℕ in Filter.atTop,
        2 * (k : ℝ) * _root_.Real.log (_root_.Real.log (n : ℝ)) ≤ _root_.Real.log (n : ℝ) / 2 := by
    have hpos_k : (0 : ℝ) < 4 * (k : ℝ) := by positivity
    have hdiv := tendsto_log_log_div_log.eventually_le_const (inv_pos.mpr hpos_k)
    filter_upwards [hev_log2, hdiv] with n hlog2 hle
    have hlogn_pos : 0 < _root_.Real.log (n : ℝ) := by linarith
    have h1 := (div_le_iff₀ hlogn_pos).mp hle
    have h2 : 4 * (k : ℝ) * _root_.Real.log (_root_.Real.log (n : ℝ)) ≤
      _root_.Real.log (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hpos_k.le
      have hcancel : 4 * (k : ℝ) * ((4 * (k : ℝ))⁻¹ * _root_.Real.log (n : ℝ)) =
        _root_.Real.log (n : ℝ) := by
        field_simp [hpos_k.ne']
      linarith
    linarith
  filter_upwards [hev_ge3, hev_log2, hev_pow, hev_loglog] with n hn3 hlog2 hpow hloglog
  have hnn_rhs : 0 ≤ (n : ℝ) / _root_.Real.log (n : ℝ) ^ 2 :=
    div_nonneg (_root_.Nat.cast_nonneg n) (sq_nonneg _)
  rw [_root_.Real.norm_eq_abs, _root_.Real.norm_eq_abs, abs_of_nonneg hnn_rhs]
  exact weightedPrimeCountingPowSum_pointwise_bound hk hw0 hwM hC_pi hpi hn3 hlog2 hpow hloglog

/-- General asymptotic formula for the strict-threshold weighted prime-counting power sum: for
`k ≥ 2` and any nonnegative bounded weight `w : ℕ → ℝ`, `weightedPrimeCountingPowSumLt w k n`
equals `weightedPowSeries w k * (n / Real.log n) + O(n / (Real.log n)^2)`. -/
theorem weightedPrimeCountingPowSumLt_sub_isBigO {k : ℕ} (hk : 2 ≤ k) {w : ℕ → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hwM : ∃ M : ℝ, ∀ a, w a ≤ M) :
    (fun n : ℕ ↦
      weightedPrimeCountingPowSumLt w k n - weightedPowSeries w k * ((n : ℝ) / _root_.Real.log n))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) / (_root_.Real.log n) ^ 2 := by
  obtain ⟨M, hwM⟩ := hwM
  have hdiff :
      (fun n : ℕ ↦ weightedPrimeCountingPowSum w k n - weightedPrimeCountingPowSumLt w k n)
        =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) / (_root_.Real.log n) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound M ?_
    have hdiv := (tendsto_log_pow_div_natCast 2).eventually_le_const (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [Filter.eventually_ge_atTop 3, hdiv] with n hn3 hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < _root_.Real.log (n : ℝ) :=
      _root_.Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_sq_le : _root_.Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) := by
      have h1 := (div_le_iff₀ hn_pos).mp hle
      linarith
    have hone_le : (1 : ℝ) ≤ (n : ℝ) / _root_.Real.log (n : ℝ) ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hlog_pos)]
      exact hlog_sq_le
    have hbds := weightedPrimeCountingPowSum_sub_weightedPrimeCountingPowSumLt_bounds hk hw0 hwM n
    rw [_root_.Real.norm_eq_abs, abs_of_nonneg hbds.1, _root_.Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hn_pos.le (sq_nonneg _))]
    have hM0 : 0 ≤ M := (hw0 0).trans (hwM 0)
    calc weightedPrimeCountingPowSum w k n - weightedPrimeCountingPowSumLt w k n
        ≤ M := hbds.2
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hone_le hM0
  have hmain := weightedPrimeCountingPowSum_sub_isBigO hk hw0 ⟨M, hwM⟩
  have hsub := hmain.sub hdiff
  refine hsub.congr_left fun n ↦ ?_
  ring

private lemma tendsto_div_n_div_log_of_sub_isBigO {f : ℕ → ℝ} {L : ℝ}
    (hf : (fun n : ℕ ↦ f n - L * ((n : ℝ) / _root_.Real.log n)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) / (_root_.Real.log n) ^ 2) :
    Filter.Tendsto (fun n : ℕ ↦ f n / ((n : ℝ) / _root_.Real.log n)) Filter.atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := hf.bound
  have hlim : Filter.Tendsto (fun n : ℕ ↦ |C| / _root_.Real.log (n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (_root_.Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsub_lim :
      Filter.Tendsto (fun n : ℕ ↦ f n / ((n : ℝ) / _root_.Real.log n) - L) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 2, hC] with n hn2 hbd
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < _root_.Real.log (n : ℝ) :=
      _root_.Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hq_pos : 0 < (n : ℝ) / _root_.Real.log (n : ℝ) := by positivity
    simp only [_root_.Real.norm_eq_abs] at hbd ⊢
    rw [abs_of_nonneg (div_nonneg hn_pos.le (sq_nonneg _))] at hbd
    have heq :
        f n / ((n : ℝ) / _root_.Real.log n) - L =
          (f n - L * ((n : ℝ) / _root_.Real.log n)) / ((n : ℝ) / _root_.Real.log n) := by
      field_simp [hq_pos.ne']
    rw [heq, abs_div, abs_of_pos hq_pos]
    calc |f n - L * ((n : ℝ) / _root_.Real.log n)| / ((n : ℝ) / _root_.Real.log n)
        ≤ (C * ((n : ℝ) / _root_.Real.log n ^ 2)) / ((n : ℝ) / _root_.Real.log n) := by gcongr
      _ ≤ (|C| * ((n : ℝ) / _root_.Real.log n ^ 2)) / ((n : ℝ) / _root_.Real.log n) := by
          gcongr; exact le_abs_self C
      _ = |C| / _root_.Real.log (n : ℝ) := by
          field_simp [hn_pos.ne', hlog_pos.ne']
  have hadd := hsub_lim.add_const L
  simpa using hadd

/-- For `k ≥ 2` and any nonnegative bounded weight `w : ℕ → ℝ`, the normalized weighted
prime-counting power sum `S_w^{(k)}(n) / (n / Real.log n)` converges to
`PaperLib.Nat.weightedPowSeries w k`.
-/
theorem tendsto_weightedPrimeCountingPowSum_div {k : ℕ} (hk : 2 ≤ k) {w : ℕ → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hwM : ∃ M : ℝ, ∀ a, w a ≤ M) :
    Filter.Tendsto (fun n : ℕ ↦ weightedPrimeCountingPowSum w k n / ((n : ℝ) / _root_.Real.log n))
      Filter.atTop (𝓝 (weightedPowSeries w k)) :=
  tendsto_div_n_div_log_of_sub_isBigO (weightedPrimeCountingPowSum_sub_isBigO hk hw0 hwM)

/-- For `k ≥ 2` and any nonnegative bounded weight `w : ℕ → ℝ`, the normalized strict-threshold
weighted prime-counting power sum `S_{w,<}^{(k)}(n) / (n / Real.log n)` converges to
`PaperLib.Nat.weightedPowSeries w k`. -/
theorem tendsto_weightedPrimeCountingPowSumLt_div {k : ℕ} (hk : 2 ≤ k) {w : ℕ → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hwM : ∃ M : ℝ, ∀ a, w a ≤ M) :
    Filter.Tendsto (fun n : ℕ ↦ weightedPrimeCountingPowSumLt w k n / ((n : ℝ) / _root_.Real.log n))
      Filter.atTop (𝓝 (weightedPowSeries w k)) :=
  tendsto_div_n_div_log_of_sub_isBigO (weightedPrimeCountingPowSumLt_sub_isBigO hk hw0 hwM)

/-- Specialization to the constant unit weight `w ≡ 1`:
`weightedPrimeCountingPowSum (fun _ ↦ 1) k n` equals
`((riemannZeta k).re - 1) * (n / log n) + O(n / (log n)^2)`. -/
theorem weightedPrimeCountingPowSum_one_sub_isBigO {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦
      weightedPrimeCountingPowSum (fun _ ↦ 1) k n -
        ((riemannZeta (k : ℂ)).re - 1) * ((n : ℝ) / _root_.Real.log n)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) / (_root_.Real.log n) ^ 2 := by
  simpa only [weightedPowSeries_one_eq_riemannZeta_sub_one hk] using
    weightedPrimeCountingPowSum_sub_isBigO hk (w := fun _ ↦ 1) (fun _ ↦ zero_le_one)
      ⟨1, fun _ ↦ le_rfl⟩

/-- Strict-threshold specialization to the constant unit weight `w ≡ 1`:
`weightedPrimeCountingPowSumLt (fun _ ↦ 1) k n` equals
`((riemannZeta k).re - 1) * (n / log n) + O(n / (log n)^2)`. -/
theorem weightedPrimeCountingPowSumLt_one_sub_isBigO {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦
      weightedPrimeCountingPowSumLt (fun _ ↦ 1) k n -
        ((riemannZeta (k : ℂ)).re - 1) * ((n : ℝ) / _root_.Real.log n)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) / (_root_.Real.log n) ^ 2 := by
  simpa only [weightedPowSeries_one_eq_riemannZeta_sub_one hk] using
    weightedPrimeCountingPowSumLt_sub_isBigO hk (w := fun _ ↦ 1) (fun _ ↦ zero_le_one)
      ⟨1, fun _ ↦ le_rfl⟩

/-- Specialization to the prime indicator weight `w = 1_Prime`:
`weightedPrimeCountingPowSum (1_Prime) k n =`
`PaperLib.Real.primeZeta k * (n / log n) + O(n / (log n)^2)`.
-/
theorem weightedPrimeCountingPowSum_prime_sub_isBigO {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦
      weightedPrimeCountingPowSum (fun a ↦ if a.Prime then 1 else 0) k n -
        PaperLib.Real.primeZeta k * ((n : ℝ) / _root_.Real.log n)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) / (_root_.Real.log n) ^ 2 := by
  simpa only [weightedPowSeries_prime_eq_primeZeta hk] using
    weightedPrimeCountingPowSum_sub_isBigO hk
      (w := fun a ↦ if a.Prime then 1 else 0)
      (fun a ↦ by split_ifs <;> norm_num)
      ⟨1, fun a ↦ by split_ifs <;> norm_num⟩

/-- Strict-threshold specialization to the prime indicator weight `w = 1_Prime`:
`weightedPrimeCountingPowSumLt (1_Prime) k n =`
`PaperLib.Real.primeZeta k * (n / log n) + O(n / (log n)^2)`.
-/
theorem weightedPrimeCountingPowSumLt_prime_sub_isBigO {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦
      weightedPrimeCountingPowSumLt (fun a ↦ if a.Prime then 1 else 0) k n -
        PaperLib.Real.primeZeta k * ((n : ℝ) / _root_.Real.log n)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) / (_root_.Real.log n) ^ 2 := by
  simpa only [weightedPowSeries_prime_eq_primeZeta hk] using
    weightedPrimeCountingPowSumLt_sub_isBigO hk
      (w := fun a ↦ if a.Prime then 1 else 0)
      (fun a ↦ by split_ifs <;> norm_num)
      ⟨1, fun a ↦ by split_ifs <;> norm_num⟩

/-- Prime-sum witness: for `k ≥ 2`,
`∑ p ≤ n, π(n / p ^ k) = PaperLib.Real.primeZeta k * (n / log n) + O(n / (log n)^2)`. -/
theorem sum_primesLE_primeCounting_div_pow_sub_isBigO {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦
      (∑ p ∈ n.primesLE, (_root_.Nat.primeCounting (n / p ^ k) : ℝ)) -
        PaperLib.Real.primeZeta k * ((n : ℝ) / _root_.Real.log n)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) / (_root_.Real.log n) ^ 2 := by
  simpa only [weightedPrimeCountingPowSum_prime_eq_sum_primesLE] using
    weightedPrimeCountingPowSum_prime_sub_isBigO hk

/-- Strict-threshold prime-sum witness: for `k ≥ 2`,
`∑ p ≤ n, π((n - 1) / p ^ k) = PaperLib.Real.primeZeta k * (n / log n) + O(n / (log n)^2)`. -/
theorem sum_primesLE_primeCounting_sub_one_div_pow_sub_isBigO {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦
      (∑ p ∈ n.primesLE, (_root_.Nat.primeCounting ((n - 1) / p ^ k) : ℝ)) -
        PaperLib.Real.primeZeta k * ((n : ℝ) / _root_.Real.log n)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) / (_root_.Real.log n) ^ 2 := by
  simpa only [weightedPrimeCountingPowSumLt_prime_eq_sum_primesLE] using
    weightedPrimeCountingPowSumLt_prime_sub_isBigO hk

/-- Sharpness witness at `k = 1` for unit weights: the series `∑_{a ≥ 2} 1 / a` is not
summable. -/
theorem not_summable_weightedPowSeries_one_one :
    ¬ Summable (fun a : ℕ ↦ if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 1 else 0) := by
  intro h
  have h1 : Summable (fun a : ℕ ↦ if a = 1 then (1 : ℝ) else 0) :=
    ⟨1, hasSum_ite_eq (1 : ℕ) (1 : ℝ)⟩
  have hsum : Summable (fun a : ℕ ↦ 1 / (a : ℝ)) := by
    refine (h.add h1).congr fun a ↦ ?_
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · rcases eq_or_ne a 1 with rfl | ha1
      · simp
      · have ha2 : 2 ≤ a := by omega
        simp [ha1, ha2]
  exact _root_.Real.not_summable_one_div_natCast hsum

/-- By the `tsum` convention for divergent series,
`PaperLib.Nat.weightedPowSeries (fun _ ↦ 1) 1 = 0`. -/
theorem weightedPowSeries_one_one :
    weightedPowSeries (fun _ ↦ 1) 1 = 0 := by
  rw [weightedPowSeries_def]
  exact tsum_eq_zero_of_not_summable not_summable_weightedPowSeries_one_one

/-- Sharpness witness at `k = 1` for prime indicator weights: the series `∑_{p} 1 / p` is not
summable. -/
theorem not_summable_weightedPowSeries_prime_one :
    ¬ Summable
        (fun a : ℕ ↦ if 2 ≤ a then (if a.Prime then (1 : ℝ) else 0) / (a : ℝ) ^ 1 else 0) := by
  intro h
  have heq :
      (fun a : ℕ ↦ if 2 ≤ a then (if a.Prime then (1 : ℝ) else 0) / (a : ℝ) ^ 1 else 0) =
        Set.indicator {p | p.Prime} (fun a : ℕ ↦ (1 : ℝ) / a) := by
    ext a
    by_cases hp : a.Prime
    · simp [hp, hp.two_le]
    · simp [hp]
  rw [heq] at h
  exact not_summable_one_div_on_primes h

/-- At `k = 1`, `PaperLib.Nat.weightedPowSeries (fun a ↦ if a.Prime then 1 else 0) 1 = 0`, matching
`PaperLib.Real.primeZeta 1 = 0`. -/
theorem weightedPowSeries_prime_one :
    weightedPowSeries (fun a ↦ if a.Prime then 1 else 0) 1 = 0 := by
  rw [weightedPowSeries_def]
  exact tsum_eq_zero_of_not_summable not_summable_weightedPowSeries_prime_one

private lemma tendsto_sum_primesLE_inv_atTop :
    Filter.Tendsto (fun N : ℕ ↦ ∑ p ∈ _root_.Nat.primesLE N,
      (p : ℝ)⁻¹) Filter.atTop Filter.atTop := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n ↦
    Set.indicator_nonneg (fun _ _ ↦ by positivity) n).mp not_summable_one_div_on_primes
  refine (h.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  simp [_root_.Nat.primesLE_eq_filter_range, Finset.sum_filter, Set.indicator_apply]

/-- Sharpness witness at `k = 1`: while `PaperLib.Real.primeZeta 1 = 0` and
`PaperLib.Nat.weightedPowSeries (1_Prime) 1 = 0`, the normalized prime-sum ratio
`∑_{p ≤ n} π(n / p) / (n / log n)` diverges to `+∞`. -/
theorem tendsto_weightedPrimeCountingPowSum_prime_one_div_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦
        weightedPrimeCountingPowSum (fun a ↦ if a.Prime then 1 else 0) 1 n /
          ((n : ℝ) / _root_.Real.log n))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hc_pos : 0 < _root_.Real.log 2 / 2 := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_sum_primesLE_inv_atTop.const_mul_atTop hc_pos).eventually_ge_atTop B)
  have hNB : B ≤ (_root_.Real.log 2 / 2) * ∑ p ∈ _root_.Nat.primesLE N, (p : ℝ)⁻¹ := hN N le_rfl
  refine ⟨max (4 * N) 4, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hn4N : 4 * N ≤ n := (le_max_left _ _).trans hn
  have _hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < _root_.Real.log (n : ℝ) :=
    _root_.Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hq_pos : 0 < (n : ℝ) / _root_.Real.log (n : ℝ) := by positivity
  have hsub : _root_.Nat.primesLE N ⊆ _root_.Nat.primesLE n :=
    _root_.Nat.primesLE_mono (by omega : N ≤ n)
  have hterm : ∀ p ∈ _root_.Nat.primesLE N,
      (_root_.Real.log 2 / 2) * (p : ℝ)⁻¹ * ((n : ℝ) / _root_.Real.log (n : ℝ)) ≤
        (_root_.Nat.primeCounting (n / p ^ 1) : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := _root_.Nat.prime_of_mem_primesLE hp
    have hpN : p ≤ N := _root_.Nat.le_of_mem_primesLE hp
    have hp4 : 4 ≤ n / p := (_root_.Nat.le_div_iff_mul_le hp_prime.pos).mpr (by nlinarith)
    have hpi_ge : ((n / p : ℕ) : ℝ) * _root_.Real.log 2 / _root_.Real.log ((n / p : ℕ) : ℝ) ≤
        (_root_.Nat.primeCounting (n / p) : ℝ) :=
      Chebyshev.pi_ge_of_four_le hp4
    have hdiv_ge : (n : ℝ) / (2 * (p : ℝ)) ≤ ((n / p : ℕ) : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := _root_.Nat.cast_pos.mpr hp_prime.pos
      rw [div_le_iff₀ (by positivity)]
      have hmod : n < (n / p) * p + p := _root_.Nat.lt_div_mul_add hp_prime.pos
      have hnat : n ≤ 2 * p * (n / p) := by
        calc n ≤ p * (n / p) + p := by nlinarith
          _ ≤ p * (n / p) + p * (n / p) := by nlinarith
          _ = 2 * p * (n / p) := by ring
      have hreal : (n : ℝ) ≤ 2 * (p : ℝ) * ((n / p : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hdiv_le_n : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast _root_.Nat.div_le_self n p
    have hdiv_pos : (1 : ℝ) < ((n / p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n / p)
    have hlog_div_pos : 0 < _root_.Real.log ((n / p : ℕ) : ℝ) := _root_.Real.log_pos hdiv_pos
    have hlog_div_le : _root_.Real.log ((n / p : ℕ) : ℝ) ≤ _root_.Real.log (n : ℝ) :=
      _root_.Real.log_le_log (by linarith) hdiv_le_n
    have _hlog2_nn : 0 ≤ _root_.Real.log 2 := (_root_.Real.log_pos one_lt_two).le
    calc (_root_.Real.log 2 / 2) * (p : ℝ)⁻¹ * ((n : ℝ) / _root_.Real.log (n : ℝ))
        = ((n : ℝ) / (2 * (p : ℝ))) * _root_.Real.log 2 / _root_.Real.log (n : ℝ) := by ring
      _ ≤ ((n / p : ℕ) : ℝ) * _root_.Real.log 2 / _root_.Real.log (n : ℝ) := by gcongr
      _ ≤ ((n / p : ℕ) : ℝ) * _root_.Real.log 2 / _root_.Real.log ((n / p : ℕ) : ℝ) := by gcongr
      _ ≤ (_root_.Nat.primeCounting (n / p) : ℝ) := hpi_ge
      _ = (_root_.Nat.primeCounting (n / p ^ 1) : ℝ) := by simp
  have hsum_ge :
      B * ((n : ℝ) / _root_.Real.log (n : ℝ)) ≤
        weightedPrimeCountingPowSum (fun a ↦ if a.Prime then 1 else 0) 1 n := by
    rw [weightedPrimeCountingPowSum_prime_eq_sum_primesLE]
    calc B * ((n : ℝ) / _root_.Real.log (n : ℝ))
        ≤ ((_root_.Real.log 2 / 2) * ∑ p ∈ _root_.Nat.primesLE N, (p : ℝ)⁻¹) *
            ((n : ℝ) / _root_.Real.log (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hNB hq_pos.le
      _ = ∑ p ∈ _root_.Nat.primesLE N,
            (_root_.Real.log 2 / 2) * (p : ℝ)⁻¹ * ((n : ℝ) / _root_.Real.log (n : ℝ)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ p ∈ _root_.Nat.primesLE N, (_root_.Nat.primeCounting (n / p ^ 1) : ℝ) :=
        Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ _root_.Nat.primesLE n, (_root_.Nat.primeCounting (n / p ^ 1) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ _root_.Nat.cast_nonneg _)
  exact (le_div_iff₀ hq_pos).mpr hsum_ge

/-- At `k = 1`, the asymptotic `S_{1_Prime}^{(1)}(n) = P(1) * (n / log n) + O(n / (log n)^2)`
fails. -/
theorem not_weightedPrimeCountingPowSum_prime_one_sub_isBigO :
    ¬ ((fun n : ℕ ↦
        weightedPrimeCountingPowSum (fun a ↦ if a.Prime then 1 else 0) 1 n -
          weightedPowSeries (fun a ↦ if a.Prime then 1 else 0) 1 * ((n : ℝ) / _root_.Real.log n))
        =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) / (_root_.Real.log n) ^ 2) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  have hC1 : ∀ᶠ n : ℕ in Filter.atTop,
      |C| + 1 ≤
        weightedPrimeCountingPowSum (fun a ↦ if a.Prime then 1 else 0) 1 n /
          ((n : ℝ) / _root_.Real.log n) :=
    tendsto_weightedPrimeCountingPowSum_prime_one_div_atTop.eventually_ge_atTop (|C| + 1)
  have hev_log1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ _root_.Real.log (n : ℝ) :=
    (_root_.Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨n, hn3, hlog_ge1, hbd, hgt⟩ :=
    ((Filter.eventually_ge_atTop 3).and (hev_log1.and (hC.and hC1))).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < _root_.Real.log (n : ℝ) := by linarith
  have hq_pos : 0 < (n : ℝ) / _root_.Real.log (n : ℝ) := by positivity
  have hnn_rhs : 0 ≤ (n : ℝ) / _root_.Real.log (n : ℝ) ^ 2 :=
    div_nonneg hn_pos.le (sq_nonneg _)
  rw [weightedPowSeries_prime_one, zero_mul, sub_zero, _root_.Real.norm_eq_abs,
    _root_.Real.norm_eq_abs,
    abs_of_nonneg hnn_rhs] at hbd
  have hsum_nn :
      0 ≤ weightedPrimeCountingPowSum (fun a ↦ if a.Prime then 1 else 0) 1 n := by
    rw [weightedPrimeCountingPowSum_prime_eq_sum_primesLE]
    exact Finset.sum_nonneg fun _ _ ↦ _root_.Nat.cast_nonneg _
  rw [abs_of_nonneg hsum_nn] at hbd
  have hsq_ge : (n : ℝ) / _root_.Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) / _root_.Real.log (n : ℝ) := by
    have hpow : _root_.Real.log (n : ℝ) ≤ _root_.Real.log (n : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left hn_pos.le hlog_pos hpow
  have hratio_le :
      weightedPrimeCountingPowSum (fun a ↦ if a.Prime then 1 else 0) 1 n /
          ((n : ℝ) / _root_.Real.log (n : ℝ)) ≤
        |C| := by
    rw [div_le_iff₀ hq_pos]
    calc weightedPrimeCountingPowSum (fun a ↦ if a.Prime then 1 else 0) 1 n
        ≤ C * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := hbd
      _ ≤ |C| * ((n : ℝ) / _root_.Real.log (n : ℝ) ^ 2) := by
          exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * ((n : ℝ) / _root_.Real.log (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hsq_ge (abs_nonneg C)
  linarith

end PaperLib.Nat
