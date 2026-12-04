module

public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPhi.ErrorSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Logarithmic Backward-Error Majorant $\tilde{h}_{m+2}$ and Admissible Thresholds $\theta_m(\tau)$

This module develops the formal logarithmic backward-error series coefficients, the Al-Mohy--Higham
nonnegative scalar majorant $\tilde{h}_{m+2}$, and admissible step-size thresholds $\theta_m(\tau)$:

1. **Formal logarithmic backward-error series $h_{m+2}(Z) = \log(1 + E_m(Z))$**: rational
   coefficients $c_{m,k} = \sum_{j=1}^k \frac{(-1)^{j-1}}{j} [Z^k](E_m(Z)^j)$, vanishing for
   $k < m + 2$, exact leading term $c_{m,m+2} = -((m + 2)!)^{-1}$, and coefficient comparison
   against $\widetilde{E}_m(Z) = \sum_{n=0}^\infty |d_{m,n}| Z^n$.
2. **Al-Mohy--Higham majorant $\tilde{h}_{m+2}$ and thresholds $\theta_m(\tau)$**: convergence
   domain $\mathcal{D}_m$, lower bound $r^{m+1}/(m + 2)! \le \tilde{h}_{m+2}(r)$, strict
   monotonicity on $\mathcal{D}_m$, continuity on $[0, R]$ for $R \in \mathcal{D}_m$, logarithmic
   domination $r \tilde{h}_{m+2}(r) \le -\log(1 - W_m(r))$ when $W_m(r) < 1$, partial-sum
   supremum thresholds $\theta_m(\tau)$, and verification that $W_m(\theta_m(2^{-53})) < 1$ for
   all $m \le 49$.

## Main definitions

- `PaperLib.NumericalAnalysis.phiLogCoeff`: rational coefficients $c_{m,k}$ of
  $\log(1 + E_m(Z))$.
- `PaperLib.NumericalAnalysis.absExpTaylorErrSeries`: formal power series
  $\widetilde{E}_m(Z) = \sum_{n=0}^\infty |d_{m,n}| Z^n$.
- `PaperLib.NumericalAnalysis.phiBackwardErrorMajorant`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorDomain`: Al-Mohy--Higham scalar backward-error
  majorant $\tilde{h}_{m+2}(r)$ and its convergence domain $\mathcal{D}_m$.
- `PaperLib.NumericalAnalysis.phiBackwardErrorThreshold`: admissible backward-error step
  threshold $\theta_m(\tau)$.

## Main results

- `PaperLib.NumericalAnalysis.phiLogCoeff_def`, `PaperLib.NumericalAnalysis.phiLogCoeff_zero`,
  `PaperLib.NumericalAnalysis.phiLogCoeff_eq_zero_of_lt`,
  `PaperLib.NumericalAnalysis.phiLogCoeff_succ_succ`,
  `PaperLib.NumericalAnalysis.absExpTaylorErrSeries_def`,
  `PaperLib.NumericalAnalysis.coeff_absExpTaylorErrSeries`,
  `PaperLib.NumericalAnalysis.abs_phiLogCoeff_le`,
  `PaperLib.NumericalAnalysis.abs_cast_phiLogCoeff_le`.
- `PaperLib.NumericalAnalysis.phiBackwardErrorMajorant_def`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorDomain_def`,
  `PaperLib.NumericalAnalysis.mem_phiBackwardErrorDomain_iff`,
  `PaperLib.NumericalAnalysis.zero_mem_phiBackwardErrorDomain`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorMajorant_zero`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorMajorant_nonneg`,
  `PaperLib.NumericalAnalysis.pow_div_factorial_le_phiBackwardErrorMajorant`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorMajorant_pos`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorDomain_downward_closed`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorMajorant_strictMonoOn`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorMajorant_monoOn`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorMajorant_continuousOn`,
  `PaperLib.NumericalAnalysis.mem_phiBackwardErrorDomain_of_expTaylorErrMajorant_lt_one`,
  `PaperLib.NumericalAnalysis.mul_phiBackwardErrorMajorant_le_neg_log`,
  `PaperLib.NumericalAnalysis.summable_and_phiBackwardErrorMajorant_le_iff`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorThreshold_def`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorThreshold_nonneg`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorThreshold_le_rpow`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorThreshold_mem_domain`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorMajorant_threshold_le`,
  `PaperLib.NumericalAnalysis.le_phiBackwardErrorThreshold_iff`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorThreshold_pos`,
  `PaperLib.NumericalAnalysis.expTaylorErrMajorant_le_pow_div_factorial_mul_exp`,
  `PaperLib.NumericalAnalysis.expTaylorErrMajorant_phiBackwardErrorThreshold_lt_one`.

## References

* A. H. Al-Mohy and N. J. Higham, *Computing the Action of the Matrix Exponential, with an
  Application to Exponential Integrators*, SIAM Journal on Scientific Computing **33** (2011),
  no. 2, 488–511, `doi:10.1137/100788860`.
* A. H. Al-Mohy and N. J. Higham, *A New Scaling and Squaring Algorithm for the Matrix
  Exponential*, SIAM Journal on Matrix Analysis and Applications **31** (2009), no. 3,
  970–989, `doi:10.1137/09074721x`.
-/

public section

open scoped ENNReal Matrix NNReal Topology

namespace PaperLib.NumericalAnalysis

/-! ### Formal Logarithmic Backward-Error Series $h_{m+2}(Z) = \log(1 + E_m(Z))$ -/

section FormalLogSeries

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [Semiring R] {f : PowerSeries R} {d : ℕ}
    (hf : ∀ i < d, PowerSeries.coeff i f = 0) :
    ∀ (j k : ℕ), k < j * d → PowerSeries.coeff k (f ^ j) = 0
  | 0, _, hk => by simp at hk
  | j + 1, k, hk => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    have hlt : p.1 < j * d ∨ p.2 < d := by
      rw [Nat.succ_mul] at hk
      omega
    rcases hlt with h1 | h2
    · rw [coeff_pow_eq_zero_of_lt hf j p.1 h1, zero_mul]
    · rw [hf p.2 h2, mul_zero]

private lemma coeff_expTaylorErrSeries_pow_eq_zero {m j k : ℕ} (hk : k < j * (m + 2)) :
    PowerSeries.coeff k (expTaylorErrSeries m ^ j) = 0 :=
  coeff_pow_eq_zero_of_lt (fun _i hi ↦ by
    rw [← expTaylorErrCoeff_def]
    exact expTaylorErrCoeff_eq_zero_of_le m (Nat.lt_succ_iff.mp hi)) j k hk

/-- $k$-th rational coefficient $c_{m,k}$ of the formal logarithmic backward-error series
$h_{m+2}(Z) = \log(1 + E_m(Z)) = \sum_{j=1}^\infty \frac{(-1)^{j-1}}{j} E_m(Z)^j$:
`0` at $k = 0$, and $\sum_{j=1}^k \frac{(-1)^{j-1}}{j} [Z^k](E_m(Z)^j)$ for $k \ge 1$. -/
noncomputable def phiLogCoeff (m k : ℕ) : ℚ :=
  if k = 0 then 0
  else ∑ j ∈ Finset.Icc 1 k,
    ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * PowerSeries.coeff k (expTaylorErrSeries m ^ j)

/-- Definitional unfolding of `phiLogCoeff`. -/
theorem phiLogCoeff_def (m k : ℕ) :
    phiLogCoeff m k =
      if k = 0 then 0
      else ∑ j ∈ Finset.Icc 1 k,
        ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * PowerSeries.coeff k (expTaylorErrSeries m ^ j) := by rfl

/-- Constant coefficient of `phiLogCoeff` is `0`. -/
@[simp, grind =]
theorem phiLogCoeff_zero (m : ℕ) : phiLogCoeff m 0 = 0 := by rfl

/-- All coefficients of order $k < m + 2$ in $\log(1 + E_m(Z))$ vanish identically. -/
theorem phiLogCoeff_eq_zero_of_lt (m : ℕ) {k : ℕ} (hk : k < m + 2) :
    phiLogCoeff m k = 0 := by
  rw [phiLogCoeff_def]
  split_ifs with hk0
  · rfl
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hlt : k < j * (m + 2) := lt_of_lt_of_le hk (Nat.le_mul_of_pos_left _ hj1)
    rw [coeff_expTaylorErrSeries_pow_eq_zero hlt, mul_zero]

/-- Exact leading coefficient $c_{m, m+2} = -((m + 2)!)^{-1}$ of $\log(1 + E_m(Z))$. -/
theorem phiLogCoeff_succ_succ (m : ℕ) :
    phiLogCoeff m (m + 2) = -(((m + 2).factorial : ℚ)⁻¹) := by
  rw [phiLogCoeff_def, ite_eq_right (fun h ↦ by omega)]
  have hmem : 1 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, one_mul, pow_one]
    rw [← expTaylorErrCoeff_def, expTaylorErrCoeff_of_ge m le_rfl]
    have hsub1 : m + 2 - m - 1 = 1 := by omega
    have hsub2 : m + 2 - m - 2 = 0 := by omega
    rw [hsub1, hsub2, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one,
      ← Nat.cast_mul, mul_comm ((m + 1).factorial) (m + 2), ← Nat.factorial_succ, neg_div,
      one_div]
  · intro j hj hj1
    have hj_ge : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hlt : m + 2 < j * (m + 2) := by nlinarith
    rw [coeff_expTaylorErrSeries_pow_eq_zero hlt, mul_zero]
  · intro hnot; exact absurd hmem hnot

/-- Formal power series $\widetilde{E}_m(Z) = \sum_{n=0}^\infty |d_{m,n}| Z^n$ of absolute
truncated-exponential error coefficients. -/
noncomputable def absExpTaylorErrSeries (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n : ℕ ↦ |expTaylorErrCoeff m n|

/-- Definitional unfolding of `absExpTaylorErrSeries`. -/
theorem absExpTaylorErrSeries_def (m : ℕ) :
    absExpTaylorErrSeries m = PowerSeries.mk fun n : ℕ ↦ |expTaylorErrCoeff m n| := by rfl

/-- $n$-th coefficient of `absExpTaylorErrSeries m`. -/
@[simp, grind =]
theorem coeff_absExpTaylorErrSeries (m n : ℕ) :
    PowerSeries.coeff n (absExpTaylorErrSeries m) = |expTaylorErrCoeff m n| := by
  rw [absExpTaylorErrSeries_def, PowerSeries.coeff_mk]

private lemma coeff_absExpTaylorErrSeries_pow_nonneg (m j n : ℕ) :
    0 ≤ PowerSeries.coeff n (absExpTaylorErrSeries m ^ j) := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_nonneg fun p _ ↦ mul_nonneg (ih p.1) ?_
    rw [coeff_absExpTaylorErrSeries]
    exact abs_nonneg _

private lemma abs_coeff_expTaylorErrSeries_pow_le (m j n : ℕ) :
    |PowerSeries.coeff n (expTaylorErrSeries m ^ j)| ≤
      PowerSeries.coeff n (absExpTaylorErrSeries m ^ j) := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul, coeff_absExpTaylorErrSeries, expTaylorErrCoeff_def]
    exact mul_le_mul (ih p.1) le_rfl (abs_nonneg _)
      (coeff_absExpTaylorErrSeries_pow_nonneg m j p.1)

private lemma coeff_absExpTaylorErrSeries_pow_eq_zero {m j k : ℕ} (hk : k < j * (m + 2)) :
    PowerSeries.coeff k (absExpTaylorErrSeries m ^ j) = 0 :=
  coeff_pow_eq_zero_of_lt (fun i hi ↦ by
    rw [coeff_absExpTaylorErrSeries, expTaylorErrCoeff_eq_zero_of_le m (Nat.lt_succ_iff.mp hi),
      abs_zero]) j k hk

/-- Rational coefficient majorization
$|c_{m,k}| \le \sum_{j=1}^k \frac{1}{j} [Z^k](\widetilde{E}_m(Z)^j)$. -/
theorem abs_phiLogCoeff_le (m k : ℕ) :
    |phiLogCoeff m k| ≤
      ∑ j ∈ Finset.Icc 1 k, (1 / (j : ℚ)) * PowerSeries.coeff k (absExpTaylorErrSeries m ^ j) := by
  rw [phiLogCoeff_def]
  split_ifs with hk0
  · subst hk0; simp
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_pos : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hj_pos]
    exact mul_le_mul_of_nonneg_left (abs_coeff_expTaylorErrSeries_pow_le m j k) (by positivity)

/-- Real-cast coefficient majorization for `phiLogCoeff`. -/
theorem abs_cast_phiLogCoeff_le (m k : ℕ) :
    |(phiLogCoeff m k : ℝ)| ≤
      ∑ j ∈ Finset.Icc 1 k,
        (1 / (j : ℝ)) * ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ j) : ℚ) : ℝ) := by
  have h := abs_phiLogCoeff_le m k
  have hcast : ((|phiLogCoeff m k| : ℚ) : ℝ) ≤
      ((∑ j ∈ Finset.Icc 1 k,
        (1 / (j : ℚ)) * PowerSeries.coeff k (absExpTaylorErrSeries m ^ j) : ℚ) : ℝ) :=
    Rat.cast_mono h
  simpa only [Rat.cast_abs, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast] using hcast

end FormalLogSeries

/-! ### Al-Mohy–Higham Majorant $\tilde{h}_{m+2}$ and Admissible Thresholds $\theta_m(\tau)$ -/

section MajorantAndThresholds

/-- Al-Mohy–Higham scalar backward-error majorant
$\tilde{h}_{m+2}(r) = \sum_{k=0}^\infty |c_{m, k+m+2}| r^{k+m+1}$. -/
noncomputable def phiBackwardErrorMajorant (m : ℕ) (r : ℝ) : ℝ :=
  ∑' k : ℕ, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * r ^ (k + (m + 1))

/-- Definitional unfolding of `phiBackwardErrorMajorant`. -/
theorem phiBackwardErrorMajorant_def (m : ℕ) (r : ℝ) :
    phiBackwardErrorMajorant m r =
      ∑' k : ℕ, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * r ^ (k + (m + 1)) := by rfl

/-- Nonnegative convergence domain $\mathcal{D}_m \subseteq [0, \infty)$ of
`phiBackwardErrorMajorant m`. -/
@[expose] def phiBackwardErrorDomain (m : ℕ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ Summable fun k : ℕ ↦
    |(phiLogCoeff m (k + (m + 2)) : ℝ)| * r ^ (k + (m + 1))}

/-- Definitional unfolding of `phiBackwardErrorDomain`. -/
theorem phiBackwardErrorDomain_def (m : ℕ) :
    phiBackwardErrorDomain m =
      {r : ℝ | 0 ≤ r ∧ Summable fun k : ℕ ↦
        |(phiLogCoeff m (k + (m + 2)) : ℝ)| * r ^ (k + (m + 1))} := rfl

/-- Membership characterization for `phiBackwardErrorDomain m`. -/
theorem mem_phiBackwardErrorDomain_iff (m : ℕ) (r : ℝ) :
    r ∈ phiBackwardErrorDomain m ↔
      0 ≤ r ∧ Summable fun k : ℕ ↦
        |(phiLogCoeff m (k + (m + 2)) : ℝ)| * r ^ (k + (m + 1)) := Iff.rfl

/-- Zero belongs to `phiBackwardErrorDomain m`. -/
theorem zero_mem_phiBackwardErrorDomain (m : ℕ) : (0 : ℝ) ∈ phiBackwardErrorDomain m := by
  refine ⟨le_rfl, ?_⟩
  have hzero :
      (fun k : ℕ ↦ |(phiLogCoeff m (k + (m + 2)) : ℝ)| * (0 : ℝ) ^ (k + (m + 1))) = 0 := by
    funext k
    simp [zero_pow (show k + (m + 1) ≠ 0 by omega)]
  rw [hzero]
  exact summable_zero

/-- At `r = 0`, `phiBackwardErrorMajorant m 0 = 0`. -/
@[simp, grind =]
theorem phiBackwardErrorMajorant_zero (m : ℕ) : phiBackwardErrorMajorant m 0 = 0 := by
  rw [phiBackwardErrorMajorant_def]
  have hzero :
      (fun k : ℕ ↦ |(phiLogCoeff m (k + (m + 2)) : ℝ)| * (0 : ℝ) ^ (k + (m + 1))) = 0 := by
    funext k
    simp [zero_pow (show k + (m + 1) ≠ 0 by omega)]
  rw [hzero]
  exact tsum_zero

/-- Nonnegativity of `phiBackwardErrorMajorant m r` for `0 ≤ r`. -/
theorem phiBackwardErrorMajorant_nonneg (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ phiBackwardErrorMajorant m r :=
  tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr _)

/-- Leading-term lower bound $r^{m+1}/(m + 2)! \le \tilde{h}_{m+2}(r)$ for $r \in \mathcal{D}_m$. -/
theorem pow_div_factorial_le_phiBackwardErrorMajorant (m : ℕ) {r : ℝ}
    (hr : r ∈ phiBackwardErrorDomain m) :
    r ^ (m + 1) / ((m + 2).factorial : ℝ) ≤ phiBackwardErrorMajorant m r := by
  have h0 : |(phiLogCoeff m (0 + (m + 2)) : ℝ)| * r ^ (0 + (m + 1)) =
      r ^ (m + 1) / ((m + 2).factorial : ℝ) := by
    rw [zero_add, zero_add, phiLogCoeff_succ_succ, Rat.cast_neg, Rat.cast_inv, Rat.cast_natCast,
      abs_neg, abs_of_pos (by positivity), inv_mul_eq_div]
  rw [← h0, phiBackwardErrorMajorant_def]
  exact hr.2.le_tsum 0 fun k _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr.1 _)

/-- Strict positivity of `phiBackwardErrorMajorant m r` for `r ∈ phiBackwardErrorDomain m`
with `0 < r`. -/
theorem phiBackwardErrorMajorant_pos (m : ℕ) {r : ℝ} (hr : r ∈ phiBackwardErrorDomain m)
    (hr0 : 0 < r) : 0 < phiBackwardErrorMajorant m r :=
  lt_of_lt_of_le (div_pos (pow_pos hr0 _) (by positivity))
    (pow_div_factorial_le_phiBackwardErrorMajorant m hr)

/-- Downward closure of `phiBackwardErrorDomain m` on `[0, ∞)`. -/
theorem phiBackwardErrorDomain_downward_closed (m : ℕ) {r R : ℝ}
    (hR : R ∈ phiBackwardErrorDomain m) (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    r ∈ phiBackwardErrorDomain m := by
  refine ⟨hr0, hR.2.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)) fun k ↦ ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrR _) (abs_nonneg _)

/-- Strict monotonicity of `phiBackwardErrorMajorant m` on `phiBackwardErrorDomain m`. -/
theorem phiBackwardErrorMajorant_strictMonoOn (m : ℕ) :
    StrictMonoOn (phiBackwardErrorMajorant m) (phiBackwardErrorDomain m) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  refine hr₁.2.tsum_lt_tsum (fun k ↦ ?_) (i := 0) ?_ hr₂.2
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.1 hr₁₂.le _) (abs_nonneg _)
  · simp only [zero_add, phiLogCoeff_succ_succ, Rat.cast_neg, Rat.cast_inv, Rat.cast_natCast,
      abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (((m + 2).factorial : ℝ))⁻¹)]
    exact mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hr₁₂ hr₁.1 (Nat.succ_ne_zero m)) (by positivity)

/-- Monotonicity of `phiBackwardErrorMajorant m` on `phiBackwardErrorDomain m`. -/
theorem phiBackwardErrorMajorant_monoOn (m : ℕ) :
    MonotoneOn (phiBackwardErrorMajorant m) (phiBackwardErrorDomain m) :=
  (phiBackwardErrorMajorant_strictMonoOn m).monotoneOn

/-- Continuity of `phiBackwardErrorMajorant m` on `[0, R]` for any
`R ∈ phiBackwardErrorDomain m`. -/
theorem phiBackwardErrorMajorant_continuousOn (m : ℕ) {R : ℝ} (hR : R ∈ phiBackwardErrorDomain m) :
    ContinuousOn (phiBackwardErrorMajorant m) (Set.Icc 0 R) := by
  refine continuousOn_tsum (u := fun k : ℕ ↦
    |(phiLogCoeff m (k + (m + 2)) : ℝ)| * R ^ (k + (m + 1))) (fun k ↦ ?_) hR.2 (fun k r hr ↦ ?_)
  · exact (continuous_const.mul (continuous_pow _)).continuousOn
  · rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_pow, abs_of_nonneg hr.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 _) (abs_nonneg _)

private lemma summable_coeff_absExpTaylorErrSeries_pow_mul (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∀ j : ℕ, 1 ≤ j →
      Summable (fun k : ℕ ↦ ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ j) : ℚ) : ℝ) * r ^ k) ∧
        ∑' k : ℕ, ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ j) : ℚ) : ℝ) * r ^ k =
          expTaylorErrMajorant m r ^ j
  | 0, hj => by omega
  | 1, _ => by
    have hshift :
        Summable (fun k : ℕ ↦
          ((PowerSeries.coeff (k + (m + 2)) (absExpTaylorErrSeries m ^ 1) : ℚ) : ℝ) *
            r ^ (k + (m + 2))) := by
      refine (summable_expTaylorErrMajorant m r).congr fun k ↦ ?_
      simp only [pow_one, coeff_absExpTaylorErrSeries, Rat.cast_abs]
    have hsum :
        Summable (fun k : ℕ ↦
          ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ 1) : ℚ) : ℝ) * r ^ k) :=
      (summable_nat_add_iff (G := ℝ) (m + 2)).mp hshift
    refine ⟨hsum, ?_⟩
    rw [← hsum.sum_add_tsum_nat_add (m + 2)]
    have hinit :
        ∑ i ∈ Finset.range (m + 2),
          ((PowerSeries.coeff i (absExpTaylorErrSeries m ^ 1) : ℚ) : ℝ) * r ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [pow_one, coeff_absExpTaylorErrSeries,
          expTaylorErrCoeff_eq_zero_of_le m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
          abs_zero, Rat.cast_zero, zero_mul]
    rw [hinit, zero_add, pow_one, expTaylorErrMajorant_def, pow_one]
    refine tsum_congr fun k ↦ ?_
    simp only [coeff_absExpTaylorErrSeries, Rat.cast_abs]
  | j + 2, _ => by
    obtain ⟨hu_sum, hu_eq⟩ := summable_coeff_absExpTaylorErrSeries_pow_mul m hr (j + 1) (by omega)
    obtain ⟨hv_sum, hv_eq⟩ := summable_coeff_absExpTaylorErrSeries_pow_mul m hr 1 le_rfl
    let u : ℕ → ℝ := fun k ↦
      ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ (j + 1)) : ℚ) : ℝ) * r ^ k
    let v : ℕ → ℝ := fun k ↦
      ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ 1) : ℚ) : ℝ) * r ^ k
    have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ mul_nonneg
      (Rat.cast_nonneg.mpr (coeff_absExpTaylorErrSeries_pow_nonneg m (j + 1) k)) (pow_nonneg hr k)
    have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ mul_nonneg
      (Rat.cast_nonneg.mpr (coeff_absExpTaylorErrSeries_pow_nonneg m 1 k)) (pow_nonneg hr k)
    have huv_prod : Summable fun p : ℕ × ℕ ↦ u p.1 * v p.2 :=
      Summable.mul_of_nonneg hu_sum hv_sum hu_nn hv_nn
    have hconv_eq :
        (fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k, u p.1 * v p.2) =
          fun k : ℕ ↦
            ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ (j + 2)) : ℚ) : ℝ) * r ^ k := by
      funext k
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ, PowerSeries.coeff_mul, Rat.cast_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      dsimp only [u, v]
      rw [pow_one, Rat.cast_mul, ← hp_eq, pow_add]
      ring
    have hconv_sum :
        Summable (fun k : ℕ ↦
          ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ (j + 2)) : ℚ) : ℝ) * r ^ k) := by
      rw [← hconv_eq]
      exact summable_sum_mul_antidiagonal_of_summable_mul huv_prod
    refine ⟨hconv_sum, ?_⟩
    rw [← hconv_eq, ← hu_sum.tsum_mul_tsum_eq_tsum_sum_antidiagonal hv_sum huv_prod,
      hu_eq, hv_eq, pow_one, ← pow_succ]

@[irreducible] private noncomputable def majorantProdTerm (m : ℕ) (r : ℝ) (p : ℕ × ℕ) : ℝ :=
  (1 / ((p.1 + 1 : ℕ) : ℝ)) *
    (((PowerSeries.coeff p.2 (absExpTaylorErrSeries m ^ (p.1 + 1)) : ℚ) : ℝ) * r ^ p.2)

private lemma majorantProdTerm_apply (m : ℕ) (r : ℝ) (j k : ℕ) :
    majorantProdTerm m r (j, k) =
      (1 / ((j + 1 : ℕ) : ℝ)) *
        (((PowerSeries.coeff k (absExpTaylorErrSeries m ^ (j + 1)) : ℚ) : ℝ) * r ^ k) := by
  unfold majorantProdTerm; rfl

private lemma hasSum_pow_div_succ_log {S : ℝ} (hS_nn : 0 ≤ S) (hS_lt : S < 1) :
    HasSum (fun j : ℕ ↦ (1 / ((j + 1 : ℕ) : ℝ)) * S ^ (j + 1)) (-Real.log (1 - S)) :=
  (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hS_nn])).congr_fun fun j ↦ by
    push_cast
    ring

private lemma summable_majorant_prod_aux (m : ℕ) {r S : ℝ} (hr : 0 ≤ r)
    (hS_eq : S = expTaylorErrMajorant m r) (hS_nn : 0 ≤ S) (hS_lt : S < 1) :
    Summable (majorantProdTerm m r) ∧
      ∑' p : ℕ × ℕ, majorantProdTerm m r p = -Real.log (1 - S) := by
  have hM_nn : ∀ p : ℕ × ℕ, 0 ≤ majorantProdTerm m r p := fun p ↦ by
    rw [majorantProdTerm_apply]
    exact mul_nonneg (by positivity)
      (mul_nonneg (Rat.cast_nonneg.mpr (coeff_absExpTaylorErrSeries_pow_nonneg m (p.1 + 1) p.2))
        (pow_nonneg hr p.2))
  have hrow_sum (j : ℕ) : Summable (fun k : ℕ ↦ majorantProdTerm m r (j, k)) := by
    rw [funext (majorantProdTerm_apply m r j)]
    exact ((summable_coeff_absExpTaylorErrSeries_pow_mul m hr (j + 1) (by omega)).1).mul_left _
  have hrow_tsum (j : ℕ) :
      ∑' k : ℕ, majorantProdTerm m r (j, k) = (1 / ((j + 1 : ℕ) : ℝ)) * S ^ (j + 1) := by
    rw [funext (majorantProdTerm_apply m r j), tsum_mul_left,
      (summable_coeff_absExpTaylorErrSeries_pow_mul m hr (j + 1) (by omega)).2, hS_eq]
  have hlog_shift := hasSum_pow_div_succ_log hS_nn hS_lt
  have hcol_sum : Summable fun j : ℕ ↦ ∑' k : ℕ, majorantProdTerm m r (j, k) := by
    rw [funext hrow_tsum]
    exact hlog_shift.summable
  have hprod_sum : Summable (majorantProdTerm m r) :=
    (summable_prod_of_nonneg (f := majorantProdTerm m r) hM_nn).mpr ⟨hrow_sum, hcol_sum⟩
  have htsum_eq : ∑' p : ℕ × ℕ, majorantProdTerm m r p = -Real.log (1 - S) := by
    rw [Summable.tsum_prod (f := majorantProdTerm m r) hprod_sum, tsum_congr hrow_tsum]
    exact hlog_shift.tsum_eq
  exact ⟨hprod_sum, htsum_eq⟩

private lemma summable_majorant_prod (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hmaj : expTaylorErrMajorant m r < 1) :
    Summable (majorantProdTerm m r) ∧
      ∑' p : ℕ × ℕ, majorantProdTerm m r p = -Real.log (1 - expTaylorErrMajorant m r) :=
  summable_majorant_prod_aux m hr rfl (expTaylorErrMajorant_nonneg m hr) hmaj

private lemma majorant_all_terms_summable_and_le {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hmaj : expTaylorErrMajorant m r < 1) :
    Summable (fun k : ℕ ↦ |(phiLogCoeff m k : ℝ)| * r ^ k) ∧
      ∑' k : ℕ, |(phiLogCoeff m k : ℝ)| * r ^ k ≤ -Real.log (1 - expTaylorErrMajorant m r) := by
  obtain ⟨hprod_sum, hprod_tsum⟩ := summable_majorant_prod m hr hmaj
  have hprod_symm : Summable fun p : ℕ × ℕ ↦ majorantProdTerm m r (p.2, p.1) :=
    Summable.prod_symm hprod_sum
  have hcol_sum : Summable fun k : ℕ ↦ ∑' j : ℕ, majorantProdTerm m r (j, k) :=
    (hprod_symm.hasSum.prod_fiberwise fun k ↦ (Summable.prod_factor hprod_symm k).hasSum).summable
  have hle_all (k : ℕ) :
      |(phiLogCoeff m k : ℝ)| * r ^ k ≤ ∑' j : ℕ, majorantProdTerm m r (j, k) := by
    have hsum_eq : ∑' j : ℕ, majorantProdTerm m r (j, k) =
        (∑ j ∈ Finset.Icc 1 k,
          (1 / (j : ℝ)) *
            ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ j) : ℚ) : ℝ)) * r ^ k := by
      have hzero_tail : ∀ j ∉ Finset.range k, majorantProdTerm m r (j, k) = 0 := by
        intro j hj
        have hjk : k ≤ j := Nat.not_lt.mp (Finset.mem_range.not.mp hj)
        have hlt : k < (j + 1) * (m + 2) := by nlinarith
        rw [majorantProdTerm_apply, coeff_absExpTaylorErrSeries_pow_eq_zero hlt,
          Rat.cast_zero, zero_mul, mul_zero]
      rw [tsum_eq_sum hzero_tail, Finset.sum_mul]
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦
          ⟨b - 1, Finset.mem_range.mpr (by
              obtain ⟨hb1, hbk⟩ := Finset.mem_Icc.mp hb
              exact Nat.lt_of_lt_of_le (Nat.sub_lt hb1 zero_lt_one) hbk),
            by obtain ⟨hb1, _⟩ := Finset.mem_Icc.mp hb; exact Nat.sub_add_cancel hb1⟩)
        (fun j _ ↦ by rw [majorantProdTerm_apply]; ring)
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right (abs_cast_phiLogCoeff_le m k) (pow_nonneg hr k)
  have hall_sum : Summable fun k : ℕ ↦ |(phiLogCoeff m k : ℝ)| * r ^ k :=
    hcol_sum.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr _)) hle_all
  refine ⟨hall_sum, ?_⟩
  calc ∑' k : ℕ, |(phiLogCoeff m k : ℝ)| * r ^ k
      ≤ ∑' k : ℕ, ∑' j : ℕ, majorantProdTerm m r (j, k) := hall_sum.tsum_le_tsum hle_all hcol_sum
    _ = ∑' p : ℕ × ℕ, majorantProdTerm m r (p.2, p.1) := (Summable.tsum_prod hprod_symm).symm
    _ = ∑' p : ℕ × ℕ, majorantProdTerm m r p :=
        (Equiv.prodComm ℕ ℕ).tsum_eq (majorantProdTerm m r)
    _ = -Real.log (1 - expTaylorErrMajorant m r) := hprod_tsum

/-- Whenever `0 ≤ r` and `expTaylorErrMajorant m r < 1`, `r` lies in `phiBackwardErrorDomain m`. -/
theorem mem_phiBackwardErrorDomain_of_expTaylorErrMajorant_lt_one {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hmaj : expTaylorErrMajorant m r < 1) : r ∈ phiBackwardErrorDomain m := by
  obtain ⟨hall_sum, _⟩ := majorant_all_terms_summable_and_le hr hmaj
  refine ⟨hr, ?_⟩
  have hshift := (summable_nat_add_iff (m + 2)).mpr hall_sum
  by_cases hr0 : r = 0
  · subst hr0
    have hzero :
        (fun k : ℕ ↦ |(phiLogCoeff m (k + (m + 2)) : ℝ)| * (0 : ℝ) ^ (k + (m + 1))) = 0 := by
      funext k
      simp [zero_pow (show k + (m + 1) ≠ 0 by omega)]
    rw [hzero]
    exact summable_zero
  · refine (hshift.mul_left r⁻¹).congr fun k ↦ ?_
    rw [show k + (m + 2) = (k + (m + 1)) + 1 by omega, pow_succ']
    field_simp

/-- **Logarithmic majorant domination**: whenever `0 ≤ r` and `expTaylorErrMajorant m r < 1`,
`r * phiBackwardErrorMajorant m r ≤ -Real.log (1 - expTaylorErrMajorant m r)`. -/
theorem mul_phiBackwardErrorMajorant_le_neg_log {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hmaj : expTaylorErrMajorant m r < 1) :
    r * phiBackwardErrorMajorant m r ≤ -Real.log (1 - expTaylorErrMajorant m r) := by
  obtain ⟨hall_sum, hle⟩ := majorant_all_terms_summable_and_le hr hmaj
  have hinit : ∑ i ∈ Finset.range (m + 2), |(phiLogCoeff m i : ℝ)| * r ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [phiLogCoeff_eq_zero_of_lt m (Finset.mem_range.mp hi), Rat.cast_zero, abs_zero, zero_mul]
  calc r * phiBackwardErrorMajorant m r
      = ∑' k : ℕ, r * (|(phiLogCoeff m (k + (m + 2)) : ℝ)| * r ^ (k + (m + 1))) := by
        rw [phiBackwardErrorMajorant_def, tsum_mul_left]
    _ = ∑' k : ℕ, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * r ^ (k + (m + 2)) := by
        refine tsum_congr fun k ↦ ?_
        rw [show k + (m + 2) = (k + (m + 1)) + 1 by omega, pow_succ']
        ring
    _ = ∑' k : ℕ, |(phiLogCoeff m k : ℝ)| * r ^ k := by
        rw [← hall_sum.sum_add_tsum_nat_add (m + 2), hinit, zero_add]
    _ ≤ -Real.log (1 - expTaylorErrMajorant m r) := hle

/-- Partial-sum characterization of membership in `phiBackwardErrorDomain m` together with
`phiBackwardErrorMajorant m θ ≤ τ`. -/
theorem summable_and_phiBackwardErrorMajorant_le_iff (m : ℕ) {θ τ : ℝ} (hθ : 0 ≤ θ) :
    (θ ∈ phiBackwardErrorDomain m ∧ phiBackwardErrorMajorant m θ ≤ τ) ↔
      ∀ N : ℕ,
        ∑ k ∈ Finset.range N, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1)) ≤ τ := by
  let f : ℕ → ℝ := fun k ↦ |(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1))
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hθ _)
  refine ⟨fun ⟨hdom, hle⟩ N ↦ (hdom.2.sum_le_tsum (Finset.range N) fun k _ ↦ hf_nn k).trans hle,
    fun hpart ↦ ?_⟩
  have hsum : Summable f := summable_of_sum_range_le hf_nn hpart
  refine ⟨⟨hθ, hsum⟩, ?_⟩
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart)

/-- Admissible backward-error threshold $\theta_m(\tau)$ defined as the supremum of all
$\theta \ge 0$ whose partial majorant sums stay bounded by $\tau$. -/
noncomputable def phiBackwardErrorThreshold (m : ℕ) (τ : ℝ) : ℝ :=
  sSup {θ : ℝ | 0 ≤ θ ∧ ∀ N : ℕ,
    ∑ k ∈ Finset.range N, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1)) ≤ τ}

/-- Definitional unfolding of `phiBackwardErrorThreshold`. -/
theorem phiBackwardErrorThreshold_def (m : ℕ) (τ : ℝ) :
    phiBackwardErrorThreshold m τ =
      sSup {θ : ℝ | 0 ≤ θ ∧ ∀ N : ℕ,
        ∑ k ∈ Finset.range N, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1)) ≤ τ} := by
  rfl

private lemma thresholdSet_nonempty (m : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (0 : ℝ) ∈ {θ : ℝ | 0 ≤ θ ∧ ∀ N : ℕ,
      ∑ k ∈ Finset.range N, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1)) ≤ τ} := by
  refine ⟨le_rfl, fun N ↦ ?_⟩
  have hzero :
      ∑ k ∈ Finset.range N, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * (0 : ℝ) ^ (k + (m + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [zero_pow (show k + (m + 1) ≠ 0 by omega)]
  rwa [hzero]

private lemma thresholdSet_upper_bound (m : ℕ) {τ θ : ℝ}
    (hθ : θ ∈ {θ : ℝ | 0 ≤ θ ∧ ∀ N : ℕ,
      ∑ k ∈ Finset.range N, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1)) ≤ τ}) :
    θ ≤ (((m + 2).factorial : ℝ) * τ) ^ ((m + 1 : ℝ)⁻¹) := by
  have h1 := hθ.2 1
  simp only [Finset.sum_range_one, zero_add, phiLogCoeff_succ_succ, Rat.cast_neg, Rat.cast_inv,
    Rat.cast_natCast, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (((m + 2).factorial : ℝ))⁻¹),
    inv_mul_eq_div] at h1
  have hpow : θ ^ (m + 1) ≤ ((m + 2).factorial : ℝ) * τ :=
    (div_le_iff₀' (by positivity)).mp h1
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  calc θ = (θ ^ ((m + 1 : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
        (Real.rpow_rpow_inv hθ.1 hm1_ne).symm
    _ = (θ ^ (m + 1)) ^ ((m + 1 : ℝ)⁻¹) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (((m + 2).factorial : ℝ) * τ) ^ ((m + 1 : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hθ.1 _) hpow (by positivity)

private lemma thresholdSet_bddAbove (m : ℕ) (τ : ℝ) :
    BddAbove {θ : ℝ | 0 ≤ θ ∧ ∀ N : ℕ,
      ∑ k ∈ Finset.range N, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1)) ≤ τ} :=
  ⟨(((m + 2).factorial : ℝ) * τ) ^ ((m + 1 : ℝ)⁻¹), fun _ hθ ↦ thresholdSet_upper_bound m hθ⟩

/-- Nonnegativity of `phiBackwardErrorThreshold m τ` for `0 ≤ τ`. -/
theorem phiBackwardErrorThreshold_nonneg (m : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ phiBackwardErrorThreshold m τ :=
  le_csSup (thresholdSet_bddAbove m τ) (thresholdSet_nonempty m hτ)

/-- Upper bound $\theta_m(\tau) \le ((m + 2)! \cdot \tau)^{1/(m + 1)}$ for $\tau \ge 0$. -/
theorem phiBackwardErrorThreshold_le_rpow (m : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    phiBackwardErrorThreshold m τ ≤ (((m + 2).factorial : ℝ) * τ) ^ ((m + 1 : ℝ)⁻¹) :=
  csSup_le ⟨0, thresholdSet_nonempty m hτ⟩ fun _ hθ ↦ thresholdSet_upper_bound m hθ

private lemma threshold_mem_thresholdSet (m : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    phiBackwardErrorThreshold m τ ∈ {θ : ℝ | 0 ≤ θ ∧ ∀ N : ℕ,
      ∑ k ∈ Finset.range N, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1)) ≤ τ} := by
  let S := {θ : ℝ | 0 ≤ θ ∧ ∀ N : ℕ,
    ∑ k ∈ Finset.range N, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1)) ≤ τ}
  have hne : S.Nonempty := ⟨0, thresholdSet_nonempty m hτ⟩
  have hbdd : BddAbove S := thresholdSet_bddAbove m τ
  refine ⟨phiBackwardErrorThreshold_nonneg m hτ, fun N ↦ ?_⟩
  obtain ⟨u, _, hu_lim, huS⟩ := exists_seq_tendsto_sSup hne hbdd
  have hcont : Continuous fun θ : ℝ ↦
      ∑ k ∈ Finset.range N, |(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1)) := by
    induction N with
    | zero => simp [continuous_const]
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (continuous_const.mul (continuous_pow _))
  exact le_of_tendsto (hcont.continuousAt.tendsto.comp hu_lim)
    (Filter.Eventually.of_forall fun n ↦ (huS n).2 N)

/-- For every `τ ≥ 0`, `phiBackwardErrorThreshold m τ` lies in `phiBackwardErrorDomain m`. -/
theorem phiBackwardErrorThreshold_mem_domain (m : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    phiBackwardErrorThreshold m τ ∈ phiBackwardErrorDomain m :=
  ((summable_and_phiBackwardErrorMajorant_le_iff m (phiBackwardErrorThreshold_nonneg m hτ)).mpr
    (threshold_mem_thresholdSet m hτ).2).1

/-- For every `τ ≥ 0`, `phiBackwardErrorMajorant m (phiBackwardErrorThreshold m τ) ≤ τ`. -/
theorem phiBackwardErrorMajorant_threshold_le (m : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    phiBackwardErrorMajorant m (phiBackwardErrorThreshold m τ) ≤ τ :=
  ((summable_and_phiBackwardErrorMajorant_le_iff m (phiBackwardErrorThreshold_nonneg m hτ)).mpr
    (threshold_mem_thresholdSet m hτ).2).2

/-- Threshold equivalence for `0 ≤ τ` and `0 ≤ θ`: `θ ≤ phiBackwardErrorThreshold m τ` iff
`θ ∈ phiBackwardErrorDomain m ∧ phiBackwardErrorMajorant m θ ≤ τ`. -/
theorem le_phiBackwardErrorThreshold_iff (m : ℕ) {τ θ : ℝ} (hτ : 0 ≤ τ) (hθ : 0 ≤ θ) :
    θ ≤ phiBackwardErrorThreshold m τ ↔
      θ ∈ phiBackwardErrorDomain m ∧ phiBackwardErrorMajorant m θ ≤ τ := by
  refine ⟨fun hle ↦ ?_, fun hdom ↦ ?_⟩
  · have hth_dom := phiBackwardErrorThreshold_mem_domain m hτ
    have hdom' := phiBackwardErrorDomain_downward_closed m hth_dom hθ hle
    exact ⟨hdom', (phiBackwardErrorMajorant_monoOn m hdom' hth_dom hle).trans
      (phiBackwardErrorMajorant_threshold_le m hτ)⟩
  · exact le_csSup (thresholdSet_bddAbove m τ)
      ⟨hθ, (summable_and_phiBackwardErrorMajorant_le_iff m hθ).mp hdom⟩

/-- Strict positivity of `phiBackwardErrorThreshold m τ` whenever `0 < τ`. -/
theorem phiBackwardErrorThreshold_pos (m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    0 < phiBackwardErrorThreshold m τ := by
  have hquarter_maj : expTaylorErrMajorant m (1 / 4 : ℝ) < 1 := by
    calc expTaylorErrMajorant m (1 / 4 : ℝ)
        ≤ (1 / 4 : ℝ) ^ (m + 2) * Real.exp (1 / 4 : ℝ) :=
          expTaylorErrMajorant_le_pow_mul_exp m (by norm_num)
      _ ≤ (1 / 4 : ℝ) ^ 2 * Real.exp 1 := by
          refine mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
            (Real.exp_le_exp.mpr (by norm_num)) (Real.exp_nonneg _) (by norm_num)
      _ < (1 / 4 : ℝ) ^ 2 * 3 :=
          mul_lt_mul_of_pos_left (Real.exp_one_lt_d9.trans (by norm_num)) (by norm_num)
      _ < 1 := by norm_num
  have hR_dom : (1 / 4 : ℝ) ∈ phiBackwardErrorDomain m :=
    mem_phiBackwardErrorDomain_of_expTaylorErrMajorant_lt_one (by norm_num) hquarter_maj
  have hcont : ContinuousWithinAt (phiBackwardErrorMajorant m) (Set.Icc (0 : ℝ) (1 / 4)) 0 :=
    (phiBackwardErrorMajorant_continuousOn m hR_dom) 0 ⟨le_rfl, by norm_num⟩
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont τ hτ
  let r : ℝ := min (1 / 4 : ℝ) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ_pos)
  have hr_le : r ≤ 1 / 4 := min_le_left _ _
  have hr_dist : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hr_val := hδ ⟨hr_pos.le, hr_le⟩ hr_dist
  rw [phiBackwardErrorMajorant_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg (phiBackwardErrorMajorant_nonneg m hr_pos.le)] at hr_val
  have hr_dom : r ∈ phiBackwardErrorDomain m :=
    phiBackwardErrorDomain_downward_closed m hR_dom hr_pos.le hr_le
  exact hr_pos.trans_le
    ((le_phiBackwardErrorThreshold_iff m hτ.le hr_pos.le).mpr ⟨hr_dom, hr_val.le⟩)

/-- Sharpened factorial upper bound $W_m(r) \le \frac{r^{m+2}}{(m + 2)!} e^r$ for $r \ge 0$. -/
theorem expTaylorErrMajorant_le_pow_div_factorial_mul_exp (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    expTaylorErrMajorant m r ≤ (r ^ (m + 2) / ((m + 2).factorial : ℝ)) * Real.exp r := by
  have hdom : Summable fun j : ℕ ↦
      (r ^ (m + 2) / ((m + 2).factorial : ℝ)) * (r ^ j / (j.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial r).mul_left _
  calc expTaylorErrMajorant m r
      ≤ ∑' j : ℕ, (r ^ (m + 2) / ((m + 2).factorial : ℝ)) * (r ^ j / (j.factorial : ℝ)) := by
        rw [expTaylorErrMajorant_def]
        refine (summable_expTaylorErrMajorant m r).tsum_le_tsum (fun j ↦ ?_) hdom
        rw [expTaylorErrCoeff_of_ge m (by omega)]
        have hsub : j + (m + 2) - m - 2 = j := by omega
        have hm2_pos : (0 : ℝ) < ((m + 2).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hj_pos : (0 : ℝ) < (j.factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_mul, Rat.cast_mul,
          Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast, hsub, abs_div, abs_pow, abs_neg,
          abs_one, one_pow, abs_of_pos (by positivity), pow_add, div_mul_div_comm,
          mul_comm (r ^ (m + 2)), one_div_mul_eq_div]
        refine div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
          (mul_pos hm2_pos hj_pos) ?_
        have hm2 : ((m + 2).factorial : ℝ) = ((m + 1).factorial : ℝ) * ((m + 2 : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
        have hjm2 : ((m + 2 : ℕ) : ℝ) ≤ ((j + (m + 2) : ℕ) : ℝ) := by
          exact_mod_cast (show m + 2 ≤ j + (m + 2) by omega)
        calc ((m + 2).factorial : ℝ) * (j.factorial : ℝ)
            = ((m + 1).factorial : ℝ) * (j.factorial : ℝ) * ((m + 2 : ℕ) : ℝ) := by
              rw [hm2]; ring
          _ ≤ ((m + 1).factorial : ℝ) * (j.factorial : ℝ) * ((j + (m + 2) : ℕ) : ℝ) := by
              gcongr
    _ = (r ^ (m + 2) / ((m + 2).factorial : ℝ)) * ∑' j : ℕ, r ^ j / (j.factorial : ℝ) :=
        tsum_mul_left
    _ = (r ^ (m + 2) / ((m + 2).factorial : ℝ)) * Real.exp r := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma factorial_succ_succ_le_two_pow_mul_eleven_pow :
    ∀ m ∈ Finset.range 50, Nat.factorial (m + 2) ≤ 2 ^ 53 * 11 ^ (m + 1) := by
  decide

/-- For all `m ≤ 49`, the IEEE double-precision threshold $\theta_m(2^{-53})$ satisfies
$W_m(\theta_m(2^{-53})) < 1$. -/
theorem expTaylorErrMajorant_phiBackwardErrorThreshold_lt_one {m : ℕ} (hm : m ≤ 49) :
    expTaylorErrMajorant m (phiBackwardErrorThreshold m ((2 : ℝ) ^ (-53 : ℤ))) < 1 := by
  let τ : ℝ := (2 : ℝ) ^ (-53 : ℤ)
  have hτ_pos : 0 < τ := by positivity
  let B : ℝ := (((m + 2).factorial : ℝ) * τ) ^ ((m + 1 : ℝ)⁻¹)
  have hB_nonneg : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hθ_nonneg : 0 ≤ phiBackwardErrorThreshold m τ :=
    phiBackwardErrorThreshold_nonneg m hτ_pos.le
  have hθ_le_B : phiBackwardErrorThreshold m τ ≤ B :=
    phiBackwardErrorThreshold_le_rpow m hτ_pos.le
  have hfac_nat : Nat.factorial (m + 2) ≤ 2 ^ 53 * 11 ^ (m + 1) :=
    factorial_succ_succ_le_two_pow_mul_eleven_pow m (Finset.mem_range.mpr (by omega))
  have hB_le_11 : B ≤ 11 := by
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac_real : ((m + 2).factorial : ℝ) ≤ (2 : ℝ) ^ 53 * (11 : ℝ) ^ (m + 1) := by
      exact_mod_cast hfac_nat
    have hmul_le : ((m + 2).factorial : ℝ) * τ ≤ (11 : ℝ) ^ (m + 1) := by
      calc ((m + 2).factorial : ℝ) * τ
          ≤ ((2 : ℝ) ^ 53 * (11 : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (-53 : ℤ) :=
            mul_le_mul_of_nonneg_right hfac_real hτ_pos.le
        _ = ((2 : ℝ) ^ 53 * (2 : ℝ) ^ (-53 : ℤ)) * (11 : ℝ) ^ (m + 1) := by ring
        _ = (11 : ℝ) ^ (m + 1) := by norm_num
    calc B = (((m + 2).factorial : ℝ) * τ) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by
          dsimp only [B]; push_cast; rfl
      _ ≤ ((11 : ℝ) ^ (m + 1)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hmul_le (by positivity)
      _ = ((11 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by rw [Real.rpow_natCast]
      _ = 11 := Real.rpow_rpow_inv (by norm_num) hm1_ne
  have hB_pow : B ^ (m + 2) / ((m + 2).factorial : ℝ) = τ * B := by
    have hBm1 : B ^ (m + 1) = ((m + 2).factorial : ℝ) * τ := by
      dsimp only [B]
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
        Real.rpow_inv_rpow (by positivity) (by positivity)]
    rw [pow_succ, hBm1]
    have hfac_ne : ((m + 2).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hexp_11 : Real.exp B ≤ (3 : ℝ) ^ 11 := by
    calc Real.exp B ≤ Real.exp 11 := Real.exp_le_exp.mpr hB_le_11
      _ = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 11 :=
          pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_one_lt_d9.trans (by norm_num)).le 11
  calc expTaylorErrMajorant m (phiBackwardErrorThreshold m τ)
      ≤ expTaylorErrMajorant m B := expTaylorErrMajorant_mono m hθ_nonneg hθ_le_B
    _ ≤ (B ^ (m + 2) / ((m + 2).factorial : ℝ)) * Real.exp B :=
        expTaylorErrMajorant_le_pow_div_factorial_mul_exp m hB_nonneg
    _ = τ * B * Real.exp B := by rw [hB_pow]
    _ ≤ τ * 11 * (3 : ℝ) ^ 11 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB_le_11 hτ_pos.le) hexp_11
          (Real.exp_nonneg _) (by positivity)
    _ < 1 := by dsimp only [τ]; norm_num

end MajorantAndThresholds

end PaperLib.NumericalAnalysis
