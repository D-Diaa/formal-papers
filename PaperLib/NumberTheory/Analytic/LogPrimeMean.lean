module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Geometric Mean of Prime Logarithms and Unconditional Abel-Summation Asymptotics

This module develops the product of prime logarithms $\prod_{p \le x} \log p$, the double-logarithm
sum $\sum_{p \le x} \log(\log p)$, and the geometric mean
$(\prod_{p \le x} \log p)^{1/\pi(\lfloor x \rfloor_+)}$ over primes $p \le x$, proves exact Abel
summation identities on $[2, x]$, and establishes unconditional (under standard Lean axioms)
asymptotics driven by the rational Prime Number Theorem
`Nat.tendsto_primeCounting_floor_div_div_log`.

## Main declarations

- `Real.prodLogPrimes`, `Real.sumLogLogPrimes`, `Real.geomMeanLogPrimes`: prime-logarithm product,
  double-logarithm sum, and geometric mean on $\mathbb{R}$.
- `Real.prodLogPrimes_pos`, `Real.log_prodLogPrimes_eq_sumLogLogPrimes`,
  `Real.geomMeanLogPrimes_pos`, `Real.geomMeanLogPrimes_eq_rpow_prodLogPrimes`,
  `Real.geomMeanLogPrimes_le_log`, `Real.sumLogLogPrimes_mono`, `Real.prodLogPrimes_mono`,
  `Real.geomMeanLogPrimes_mono`, `Real.log_two_le_geomMeanLogPrimes`: positivity, monotonicity,
  and elementary bounds.
- `Real.prodLogPrimes_two`, `Real.sumLogLogPrimes_two`, `Real.geomMeanLogPrimes_two`,
  `Real.prodLogPrimes_three`, `Real.sumLogLogPrimes_three`, `Real.geomMeanLogPrimes_three`:
  concrete small-value evaluations at $x = 2$ and $x = 3$.
- `Real.sumLogLogPrimes_eq_abel`, `Real.geomMeanLogPrimes_eq_log_mul_exp`,
  `Real.prodLogPrimes_eq_rpow_log_mul_exp`: exact Abel summation identities for $x \ge 2$.
- `Real.tendsto_integral_primeCounting_div_mul_log_div`,
  `Real.tendsto_log_mul_integral_primeCounting_div_mul_log_div_primeCounting`,
  `Real.tendsto_geomMeanLogPrimes_sub_log`, `Real.tendsto_geomMeanLogPrimes_div_log`,
  `Real.tendsto_geomMeanLogPrimes_div_log_sub_one`, `Real.tendsto_geomMeanLogPrimes_nat_sub_log`,
  `Real.tendsto_sumLogLogPrimes_div_mul_log_log`: unconditional PNT-driven asymptotics.
-/

open Filter Finset MeasureTheory
open scoped Topology

namespace Real

/-! ### Definitions, Basic API, Monotonicity, and Small-Value Evaluations -/

section DefinitionsAndBasicAPI

private lemma primesBelow_floor_succ_eq_empty_of_lt_two {x : ℝ} (hx : x < 2) :
    Nat.primesBelow (⌊x⌋₊ + 1) = ∅ := by
  have hfl : ⌊x⌋₊ < 2 := (Nat.floor_lt' two_ne_zero).mpr hx
  ext p
  simp only [Nat.mem_primesBelow, Finset.notMem_empty, iff_false, not_and]
  intro hlt hp
  have := hp.two_le
  omega

private lemma log_prime_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

private lemma one_lt_log_of_three_le {p : ℕ} (hp : 3 ≤ p) : 1 < Real.log (p : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith [Real.exp_one_lt_d9]

private lemma primeCounting_floor_pos {x : ℝ} (hx : 2 ≤ x) :
    (0 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have h2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hpi : 1 ≤ Nat.primeCounting ⌊x⌋₊ := by
    have hpi2 : Nat.primeCounting 2 = 1 := by decide
    exact hpi2 ▸ Nat.monotone_primeCounting h2
  exact_mod_cast (Nat.succ_le_iff.mp hpi)

/-- The product $\prod_{p \le x} \log p$ of natural logarithms of all primes
$p \le \lfloor x \rfloor_+$. -/
@[expose] public noncomputable def prodLogPrimes (x : ℝ) : ℝ :=
  ∏ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Real.log (p : ℝ)

/-- Definitional equality for `Real.prodLogPrimes`. -/
public theorem prodLogPrimes_def (x : ℝ) :
    prodLogPrimes x = ∏ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Real.log (p : ℝ) :=
  rfl

@[simp]
public theorem prodLogPrimes_natCast (n : ℕ) :
    prodLogPrimes (n : ℝ) = ∏ p ∈ Nat.primesBelow (n + 1), Real.log (p : ℝ) := by
  rw [prodLogPrimes_def, Nat.floor_natCast]

@[simp]
public theorem prodLogPrimes_of_lt_two {x : ℝ} (hx : x < 2) : prodLogPrimes x = 1 := by
  rw [prodLogPrimes_def, primesBelow_floor_succ_eq_empty_of_lt_two hx, Finset.prod_empty]

/-- For every real $x$, the prime-logarithm product `Real.prodLogPrimes x` is strictly positive. -/
public theorem prodLogPrimes_pos (x : ℝ) : 0 < prodLogPrimes x := by
  rw [prodLogPrimes_def]
  exact Finset.prod_pos fun p hp ↦ log_prime_pos (Nat.mem_primesBelow.mp hp).2

/-- The double-logarithm prime sum $\sum_{p \le x} \log(\log p)$ over all primes
$p \le \lfloor x \rfloor_+$. -/
@[expose] public noncomputable def sumLogLogPrimes (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Real.log (Real.log (p : ℝ))

/-- Definitional equality for `Real.sumLogLogPrimes`. -/
public theorem sumLogLogPrimes_def (x : ℝ) :
    sumLogLogPrimes x = ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Real.log (Real.log (p : ℝ)) :=
  rfl

@[simp]
public theorem sumLogLogPrimes_natCast (n : ℕ) :
    sumLogLogPrimes (n : ℝ) = ∑ p ∈ Nat.primesBelow (n + 1), Real.log (Real.log (p : ℝ)) := by
  rw [sumLogLogPrimes_def, Nat.floor_natCast]

@[simp]
public theorem sumLogLogPrimes_of_lt_two {x : ℝ} (hx : x < 2) : sumLogLogPrimes x = 0 := by
  rw [sumLogLogPrimes_def, primesBelow_floor_succ_eq_empty_of_lt_two hx, Finset.sum_empty]

/-- For every real $x$, $\log\bigl(\prod_{p \le x} \log p\bigr) = \sum_{p \le x} \log(\log p)$. -/
public theorem log_prodLogPrimes_eq_sumLogLogPrimes (x : ℝ) :
    Real.log (prodLogPrimes x) = sumLogLogPrimes x := by
  rw [prodLogPrimes_def, sumLogLogPrimes_def, Real.log_prod]
  intro p hp
  exact (log_prime_pos (Nat.mem_primesBelow.mp hp).2).ne'

/-- The geometric mean $\exp\bigl(\frac{1}{\pi(\lfloor x \rfloor_+)}
\sum_{p \le x} \log(\log p)\bigr)$ of prime logarithms up to $x$, equal to
$\bigl(\prod_{p \le x} \log p\bigr)^{1 / \pi(\lfloor x \rfloor_+)}$ for all $x \ge 2$. -/
@[expose] public noncomputable def geomMeanLogPrimes (x : ℝ) : ℝ :=
  Real.exp (sumLogLogPrimes x / (Nat.primeCounting ⌊x⌋₊ : ℝ))

/-- Definitional equality for `Real.geomMeanLogPrimes`. -/
public theorem geomMeanLogPrimes_def (x : ℝ) :
    geomMeanLogPrimes x = Real.exp (sumLogLogPrimes x / (Nat.primeCounting ⌊x⌋₊ : ℝ)) :=
  rfl

@[simp]
public theorem log_geomMeanLogPrimes (x : ℝ) :
    Real.log (geomMeanLogPrimes x) = sumLogLogPrimes x / (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  rw [geomMeanLogPrimes_def, Real.log_exp]

@[simp]
public theorem geomMeanLogPrimes_of_lt_two {x : ℝ} (hx : x < 2) : geomMeanLogPrimes x = 1 := by
  rw [geomMeanLogPrimes_def, sumLogLogPrimes_of_lt_two hx, zero_div, Real.exp_zero]

/-- For every real $x$, `Real.geomMeanLogPrimes x` is strictly positive. -/
public theorem geomMeanLogPrimes_pos (x : ℝ) : 0 < geomMeanLogPrimes x := by
  rw [geomMeanLogPrimes_def]
  exact Real.exp_pos _

/-- For every $x \ge 2$, the geometric mean `Real.geomMeanLogPrimes x` equals the
$1 / \pi(\lfloor x \rfloor_+)$-th real power of `Real.prodLogPrimes x`. -/
public theorem geomMeanLogPrimes_eq_rpow_prodLogPrimes {x : ℝ} (hx : 2 ≤ x) :
    geomMeanLogPrimes x = (prodLogPrimes x) ^ (1 / (Nat.primeCounting ⌊x⌋₊ : ℝ)) := by
  have hpi_ne : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≠ 0 := (primeCounting_floor_pos hx).ne'
  rw [Real.rpow_def_of_pos (prodLogPrimes_pos x), log_prodLogPrimes_eq_sumLogLogPrimes,
    geomMeanLogPrimes_def]
  congr 1
  field_simp

private lemma card_primesBelow_floor_succ (x : ℝ) :
    ((Nat.primesBelow (⌊x⌋₊ + 1)).card : ℝ) = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  rw [Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting_eq_primeCounting'_succ]

/-- For every $x \ge 2$, the geometric mean of prime logarithms up to $x$ is at most $\log x$. -/
public theorem geomMeanLogPrimes_le_log {x : ℝ} (hx : 2 ≤ x) :
    geomMeanLogPrimes x ≤ Real.log x := by
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [geomMeanLogPrimes_def, ← Real.exp_log hlogx_pos]
  apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ (primeCounting_floor_pos hx), ← card_primesBelow_floor_succ, sumLogLogPrimes_def,
    mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hmem := Nat.mem_primesBelow.mp hp
  have hp_le : (p : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hmem.1)).trans (Nat.floor_le (by linarith))
  exact Real.log_le_log (log_prime_pos hmem.2)
    (Real.log_le_log (by exact_mod_cast hmem.2.pos) hp_le)

/-- On $[2, \infty)$, `Real.sumLogLogPrimes` is monotone increasing: every newly included prime
satisfies $p \ge 3$ and therefore contributes $\log(\log p) > 0$. -/
public theorem sumLogLogPrimes_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    sumLogLogPrimes x ≤ sumLogLogPrimes y := by
  have hsub : Nat.primesBelow (⌊x⌋₊ + 1) ⊆ Nat.primesBelow (⌊y⌋₊ + 1) :=
    Nat.primesBelow_mono (Nat.add_le_add_right (Nat.floor_le_floor hxy) 1)
  rw [sumLogLogPrimes_def, sumLogLogPrimes_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp hp_not ↦ ?_
  have h2x : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
  have hp_ge3 : 3 ≤ p := by
    by_contra! hlt
    have hmem : p ∈ Nat.primesBelow (⌊x⌋₊ + 1) :=
      Nat.mem_primesBelow.mpr ⟨by omega, hp_prime⟩
    exact hp_not hmem
  exact (Real.log_pos (one_lt_log_of_three_le hp_ge3)).le

/-- On $[2, \infty)$, `Real.prodLogPrimes` is monotone increasing. -/
public theorem prodLogPrimes_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    prodLogPrimes x ≤ prodLogPrimes y := by
  rw [← Real.exp_log (prodLogPrimes_pos x), ← Real.exp_log (prodLogPrimes_pos y),
    log_prodLogPrimes_eq_sumLogLogPrimes, log_prodLogPrimes_eq_sumLogLogPrimes]
  exact Real.exp_le_exp.mpr (sumLogLogPrimes_mono hx hxy)

/-- On $[2, \infty)$, `Real.geomMeanLogPrimes` is monotone increasing: appending primes strictly
exceeding $\lfloor x \rfloor_+$ raises the average of $\log(\log p)$. -/
public theorem geomMeanLogPrimes_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    geomMeanLogPrimes x ≤ geomMeanLogPrimes y := by
  have hy : 2 ≤ y := hx.trans hxy
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have hsub : Nat.primesBelow (⌊x⌋₊ + 1) ⊆ Nat.primesBelow (⌊y⌋₊ + 1) :=
    Nat.primesBelow_mono (Nat.add_le_add_right hfl 1)
  have h2x : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hlogfl_pos : 0 < Real.log (⌊x⌋₊ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊x⌋₊))
  rw [geomMeanLogPrimes_def, geomMeanLogPrimes_def]
  apply Real.exp_le_exp.mpr
  rw [div_le_div_iff₀ (primeCounting_floor_pos hx) (primeCounting_floor_pos hy)]
  have hsum_split : sumLogLogPrimes y = sumLogLogPrimes x +
      ∑ p ∈ Nat.primesBelow (⌊y⌋₊ + 1) \ Nat.primesBelow (⌊x⌋₊ + 1),
        Real.log (Real.log (p : ℝ)) := by
    rw [sumLogLogPrimes_def, sumLogLogPrimes_def, ← Finset.sum_sdiff hsub, add_comm]
  have hcard_sdiff :
      ((Nat.primesBelow (⌊y⌋₊ + 1) \ Nat.primesBelow (⌊x⌋₊ + 1)).card : ℝ) =
        (Nat.primeCounting ⌊y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      card_primesBelow_floor_succ, card_primesBelow_floor_succ]
  have hupper : sumLogLogPrimes x ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log (Real.log (⌊x⌋₊ : ℝ)) := by
    rw [sumLogLogPrimes_def, ← card_primesBelow_floor_succ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hmem := Nat.mem_primesBelow.mp hp
    exact Real.log_le_log (log_prime_pos hmem.2)
      (Real.log_le_log (by exact_mod_cast hmem.2.pos)
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hmem.1)))
  have hlower :
      ((Nat.primeCounting ⌊y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) *
          Real.log (Real.log (⌊x⌋₊ : ℝ)) ≤
        ∑ p ∈ Nat.primesBelow (⌊y⌋₊ + 1) \ Nat.primesBelow (⌊x⌋₊ + 1),
          Real.log (Real.log (p : ℝ)) := by
    rw [← hcard_sdiff, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [Finset.mem_sdiff] at hp
    have hp_gt : ⌊x⌋₊ < p := by
      by_contra! hle
      exact hp.2 (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hle, (Nat.mem_primesBelow.mp hp.1).2⟩)
    exact Real.log_le_log hlogfl_pos
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊x⌋₊)) (Nat.cast_le.mpr hp_gt.le))
  have hpi_le : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) :=
    Nat.cast_le.mpr (Nat.monotone_primeCounting hfl)
  rw [hsum_split]
  nlinarith

/-- Concrete evaluation at $x = 2$: $\prod_{p \le 2} \log p = \log 2$. -/
public theorem prodLogPrimes_two : prodLogPrimes 2 = Real.log 2 := by
  have hpb : Nat.primesBelow 3 = {2} := by decide
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, prodLogPrimes_natCast, hpb,
    Finset.prod_singleton]

/-- Concrete evaluation at $x = 2$: $\sum_{p \le 2} \log(\log p) = \log(\log 2)$. -/
public theorem sumLogLogPrimes_two : sumLogLogPrimes 2 = Real.log (Real.log 2) := by
  have hpb : Nat.primesBelow 3 = {2} := by decide
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, sumLogLogPrimes_natCast, hpb,
    Finset.sum_singleton]

/-- Concrete evaluation at $x = 2$: the geometric mean of prime logarithms up to $2$ is
$\log 2$. -/
public theorem geomMeanLogPrimes_two : geomMeanLogPrimes 2 = Real.log 2 := by
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hpi : Nat.primeCounting 2 = 1 := by decide
  rw [geomMeanLogPrimes_def, sumLogLogPrimes_two, hfl, hpi, Nat.cast_one, div_one,
    Real.exp_log (Real.log_pos one_lt_two)]

/-- For every $x \ge 2$, $\log 2 \le \mathrm{geomMeanLogPrimes}(x)$. -/
public theorem log_two_le_geomMeanLogPrimes {x : ℝ} (hx : 2 ≤ x) :
    Real.log 2 ≤ geomMeanLogPrimes x :=
  geomMeanLogPrimes_two ▸ geomMeanLogPrimes_mono le_rfl hx

/-- Concrete evaluation at $x = 3$: $\prod_{p \le 3} \log p = \log 2 \cdot \log 3$. -/
public theorem prodLogPrimes_three : prodLogPrimes 3 = Real.log 2 * Real.log 3 := by
  have hpb : Nat.primesBelow 4 = {2, 3} := by decide
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, prodLogPrimes_natCast, hpb,
    Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num

/-- Concrete evaluation at $x = 3$:
$\sum_{p \le 3} \log(\log p) = \log(\log 2) + \log(\log 3)$. -/
public theorem sumLogLogPrimes_three :
    sumLogLogPrimes 3 = Real.log (Real.log 2) + Real.log (Real.log 3) := by
  have hpb : Nat.primesBelow 4 = {2, 3} := by decide
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, sumLogLogPrimes_natCast, hpb,
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num

/-- Concrete evaluation at $x = 3$: the geometric mean of prime logarithms up to $3$ is
$\sqrt{\log 2 \cdot \log 3}$. -/
public theorem geomMeanLogPrimes_three :
    geomMeanLogPrimes 3 = Real.sqrt (Real.log 2 * Real.log 3) := by
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have hpi : Nat.primeCounting 3 = 2 := by decide
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [geomMeanLogPrimes_def, sumLogLogPrimes_three, hfl, hpi, Nat.cast_ofNat,
    ← Real.log_mul h2.ne' h3.ne', Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos h2 h3)]
  congr 1
  ring

end DefinitionsAndBasicAPI

/-! ### Exact Abel Summation Identities -/

section AbelSummation

private lemma filter_Icc_zero_prime_eq_primesBelow (n : ℕ) :
    (Finset.Icc 0 n).filter Nat.Prime = Nat.primesBelow (n + 1) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and, Nat.mem_primesBelow,
    Nat.lt_succ_iff]

private lemma sum_Icc_primeIndicator_eq_primeCounting (t : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, if k.Prime then (1 : ℝ) else 0) =
      (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
  rw [← Finset.sum_filter, filter_Icc_zero_prime_eq_primesBelow, Finset.sum_const, nsmul_eq_mul,
    mul_one, card_primesBelow_floor_succ]

private lemma sum_Icc_log_log_mul_primeIndicator (x : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊x⌋₊,
        Real.log (Real.log (k : ℝ)) * (if k.Prime then (1 : ℝ) else 0)) =
      sumLogLogPrimes x := by
  rw [sumLogLogPrimes_def, ← filter_Icc_zero_prime_eq_primesBelow, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

private lemma hasDerivAt_log_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) (1 / (t * Real.log t)) t := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h := (Real.hasDerivAt_log hlog0).comp t (Real.hasDerivAt_log ht0)
  rw [show (Real.log t)⁻¹ * t⁻¹ = 1 / (t * Real.log t) by rw [one_div, mul_inv, mul_comm]] at h
  exact h

private lemma continuousOn_inv_mul_log {a b : ℝ} (ha : 2 ≤ a) :
    ContinuousOn (fun t : ℝ ↦ (t * Real.log t)⁻¹) (Set.Icc a b) := by
  have hlog_cont : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < t).ne'
  refine (continuousOn_id.mul hlog_cont).inv₀ fun t ht ↦ ?_
  have ht1 : 1 < t := by linarith [ht.1]
  exact (mul_pos (zero_lt_one.trans ht1) (Real.log_pos ht1)).ne'

/-- For all $2 \le a \le b$, the function $t \mapsto \frac{\pi(\lfloor t \rfloor_+)}{t \log t}$ is
interval-integrable on $[a, b]$. -/
public theorem intervalIntegrable_primeCounting_div_mul_log {a b : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t))
      volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hint_g : IntegrableOn (fun t : ℝ ↦ (t * Real.log t)⁻¹) (Set.Icc a b) :=
    (continuousOn_inv_mul_log ha).integrableOn_Icc
  have hint_mul := integrableOn_mul_sum_Icc (m := 0)
    (c := fun k : ℕ ↦ if k.Prime then (1 : ℝ) else 0) (by linarith : (0 : ℝ) ≤ a) hint_g
  refine hint_mul.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  dsimp only
  rw [sum_Icc_primeIndicator_eq_primeCounting, div_eq_inv_mul]

/-- For every $x \ge 2$, the Abel summation integral
$\int_2^x \frac{\pi(\lfloor t \rfloor_+)}{t \log t}\,dt$ is nonnegative. -/
public theorem integral_primeCounting_div_mul_log_nonneg {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ ∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t) := by
  refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
  have ht1 : 1 < t := by linarith [ht.1]
  exact div_nonneg (Nat.cast_nonneg _) (mul_pos (zero_lt_one.trans ht1) (Real.log_pos ht1)).le

/-- **Exact Abel summation identity for $\sum_{p \le x} \log(\log p)$**: for every $x \ge 2$,
$\sum_{p \le x} \log(\log p) = \pi(\lfloor x \rfloor_+) \log(\log x) -
\int_2^x \frac{\pi(\lfloor t \rfloor_+)}{t \log t}\,dt$. -/
theorem sumLogLogPrimes_eq_abel {x : ℝ} (hx : 2 ≤ x) :
    sumLogLogPrimes x =
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log (Real.log x) -
        ∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t) := by
  let c : ℕ → ℝ := fun k ↦ if k.Prime then 1 else 0
  let f : ℝ → ℝ := fun t ↦ Real.log (Real.log t)
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ f t :=
    fun t ht ↦ (hasDerivAt_log_log (by linarith [ht.1])).differentiableAt
  have hf_deriv : ∀ t ∈ Set.Icc (2 : ℝ) x, deriv f t = (t * Real.log t)⁻¹ := fun t ht ↦ by
    rw [(hasDerivAt_log_log (by linarith [ht.1])).deriv, one_div]
  have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) x) :=
    (continuousOn_inv_mul_log le_rfl).integrableOn_Icc.congr_fun
      (fun t ht ↦ (hf_deriv t ht).symm) measurableSet_Icc
  have hc0 : c 0 = 0 := by simp [c, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [c, Nat.not_prime_one]
  have habel := sum_mul_eq_sub_integral_mul₁ (c := c) (f := f) hc0 hc1 x hf_diff hf_int
  rw [sum_Icc_log_log_mul_primeIndicator, sum_Icc_primeIndicator_eq_primeCounting] at habel
  have hint_eq :
      (∫ t in Set.Ioc (2 : ℝ) x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
        ∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t) := by
    rw [intervalIntegral.integral_of_le hx]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hf_deriv t (Set.Ioc_subset_Icc_self ht), sum_Icc_primeIndicator_eq_primeCounting,
      div_eq_inv_mul]
  rw [hint_eq] at habel
  dsimp only [f] at habel
  linarith

/-- **Exact exponential-integral formula for `Real.geomMeanLogPrimes`**: for every $x \ge 2$,
$\mathrm{geomMeanLogPrimes}(x) =
\log x \cdot \exp\Bigl(-\frac{1}{\pi(\lfloor x \rfloor_+)}
\int_2^x \frac{\pi(\lfloor t \rfloor_+)}{t \log t}\,dt\Bigr)$. -/
theorem geomMeanLogPrimes_eq_log_mul_exp {x : ℝ} (hx : 2 ≤ x) :
    geomMeanLogPrimes x =
      Real.log x *
        Real.exp (-((∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)) /
          (Nat.primeCounting ⌊x⌋₊ : ℝ))) := by
  have hpi_ne : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≠ 0 := (primeCounting_floor_pos hx).ne'
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [geomMeanLogPrimes_def, sumLogLogPrimes_eq_abel hx, sub_div,
    mul_div_cancel_left₀ _ hpi_ne, Real.exp_sub, Real.exp_log hlogx_pos, Real.exp_neg,
    div_eq_mul_inv]

/-- **Exact Abel-summation product formula for `Real.prodLogPrimes`**: for every $x \ge 2$,
$\prod_{p \le x} \log p = \Bigl(\log x \cdot \exp\Bigl(-\frac{1}{\pi(\lfloor x \rfloor_+)}
\int_2^x \frac{\pi(\lfloor t \rfloor_+)}{t \log t}\,dt\Bigr)\Bigr)^{\pi(\lfloor x \rfloor_+)}$. -/
theorem prodLogPrimes_eq_rpow_log_mul_exp {x : ℝ} (hx : 2 ≤ x) :
    prodLogPrimes x =
      (Real.log x *
        Real.exp (-((∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)) /
          (Nat.primeCounting ⌊x⌋₊ : ℝ)))) ^ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hpi_ne : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≠ 0 := (primeCounting_floor_pos hx).ne'
  rw [← geomMeanLogPrimes_eq_log_mul_exp hx, geomMeanLogPrimes_eq_rpow_prodLogPrimes hx,
    ← Real.rpow_mul (prodLogPrimes_pos x).le, one_div_mul_cancel hpi_ne, Real.rpow_one]

end AbelSummation

/-! ### Unconditional PNT-Driven Integral and Geometric-Mean Asymptotics -/

section UnconditionalAsymptotics

private lemma hasDerivAt_div_log_sq {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ u / (Real.log u) ^ 2)
      ((Real.log t - 2) / (Real.log t) ^ 3) t := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hsq : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ 2) (2 * Real.log t * t⁻¹) t := by
    simpa [pow_one] using (Real.hasDerivAt_log ht0).fun_pow 2
  have hdiv := (hasDerivAt_id' t).fun_div hsq (pow_ne_zero 2 hlog0)
  have hval : (1 * (Real.log t) ^ 2 - t * (2 * Real.log t * t⁻¹)) / ((Real.log t) ^ 2) ^ 2 =
      (Real.log t - 2) / (Real.log t) ^ 3 := by
    field_simp
  rw [hval] at hdiv
  exact hdiv

private lemma continuousOn_deriv_div_log_sq {a b : ℝ} (ha : 2 ≤ a) :
    ContinuousOn (fun t : ℝ ↦ (Real.log t - 2) / (Real.log t) ^ 3) (Set.Icc a b) := by
  have hlog_cont : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < t).ne'
  refine (hlog_cont.sub continuousOn_const).div (hlog_cont.pow 3) fun t ht ↦ ?_
  exact pow_ne_zero 3 (Real.log_pos (by linarith [ht.1])).ne'

private lemma tendsto_log_sq_div_self_zero :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero

private lemma exp_neg_sub_one_add_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Real.exp (-y) - 1 + y ∧ Real.exp (-y) - 1 + y ≤ y ^ 2 := by
  have hlow : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have h1y_pos : 0 < 1 + y := by linarith
  have hexp_ge : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hup : Real.exp (-y) ≤ (1 + y)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ h1y_pos hexp_ge
  have hfrac : (1 + y)⁻¹ - 1 + y ≤ y ^ 2 := by
    have hne : 1 + y ≠ 0 := h1y_pos.ne'
    have heq : (1 + y)⁻¹ - 1 + y = y ^ 2 / (1 + y) := by
      field_simp
      ring
    rw [heq, div_le_iff₀ h1y_pos]
    nlinarith [sq_nonneg y]
  exact ⟨by linarith, by linarith⟩

private lemma primeCounting_div_mul_log_sandwich {t δ : ℝ} (ht : 2 ≤ t)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hpnt : dist ((Nat.primeCounting ⌊t⌋₊ : ℝ) / (t / Real.log t)) 1 < δ)
    (hlog : 2 / δ ≤ Real.log t) :
    (1 - δ) * ((Real.log t - 2) / (Real.log t) ^ 3) ≤
        (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t) ∧
      (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t) ≤
        ((1 + δ) / (1 - δ)) * ((Real.log t - 2) / (Real.log t) ^ 3) := by
  have ht1 : 1 < t := by linarith
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht1
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hratio_eq : (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t) =
      ((Nat.primeCounting ⌊t⌋₊ : ℝ) / (t / Real.log t)) / (Real.log t) ^ 2 := by
    have : t ≠ 0 := ht_pos.ne'
    have : Real.log t ≠ 0 := hlogt_pos.ne'
    field_simp
  rw [Real.dist_eq, abs_lt] at hpnt
  have hlo1 : (1 - δ) / (Real.log t) ^ 2 ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t) := by
    rw [hratio_eq]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hhi1 : (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t) ≤ (1 + δ) / (Real.log t) ^ 2 := by
    rw [hratio_eq]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hderiv_le : (Real.log t - 2) / (Real.log t) ^ 3 ≤ 1 / (Real.log t) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hlogt_pos 3) (sq_pos_of_pos hlogt_pos)]
    nlinarith [sq_pos_of_pos hlogt_pos]
  have h2_le : 2 ≤ Real.log t * δ := (div_le_iff₀ hδ_pos).mp hlog
  have hderiv_ge : (1 - δ) / (Real.log t) ^ 2 ≤ (Real.log t - 2) / (Real.log t) ^ 3 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hlogt_pos) (pow_pos hlogt_pos 3)]
    nlinarith [sq_pos_of_pos hlogt_pos]
  refine ⟨?_, ?_⟩
  · calc (1 - δ) * ((Real.log t - 2) / (Real.log t) ^ 3)
        ≤ (1 - δ) * (1 / (Real.log t) ^ 2) := mul_le_mul_of_nonneg_left hderiv_le h1mδ_pos.le
      _ = (1 - δ) / (Real.log t) ^ 2 := by ring
      _ ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t) := hlo1
  · calc (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)
        ≤ (1 + δ) / (Real.log t) ^ 2 := hhi1
      _ = ((1 + δ) / (1 - δ)) * ((1 - δ) / (Real.log t) ^ 2) := by
            have : 1 - δ ≠ 0 := h1mδ_pos.ne'
            field_simp
      _ ≤ ((1 + δ) / (1 - δ)) * ((Real.log t - 2) / (Real.log t) ^ 3) :=
            mul_le_mul_of_nonneg_left hderiv_ge (div_nonneg (by linarith) h1mδ_pos.le)

/-- **Unconditional integral asymptotic**: by the rational Prime Number Theorem,
$\lim_{x \to \infty} \frac{\int_2^x \frac{\pi(\lfloor t \rfloor_+)}{t \log t}\,dt}
{x / (\log x)^2} = 1$. -/
theorem tendsto_integral_primeCounting_div_mul_log_div :
    Tendsto
      (fun x : ℝ ↦
        (∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)) /
          (x / (Real.log x) ^ 2))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1 / 4) (ε / 6)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 6 := min_le_right _ _
  have h1mδ_pos : 0 < 1 - δ := by linarith
  obtain ⟨T₁, hT₁⟩ :=
    (Metric.tendsto_atTop.mp Nat.tendsto_primeCounting_floor_div_div_log) δ hδ_pos
  obtain ⟨T₂, hT₂⟩ :=
    Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp Real.tendsto_log_atTop) (2 / δ))
  let T : ℝ := max 3 (max T₁ T₂)
  have hT2_ge : 2 ≤ T := by linarith [le_max_left 3 (max T₁ T₂)]
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  let F : ℝ → ℝ := fun t ↦ t / (Real.log t) ^ 2
  let C : ℝ := ∫ t in (2 : ℝ)..T, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)
  have hFT_pos : 0 < F T := div_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith)))
  have hC_nonneg : 0 ≤ C := integral_primeCounting_div_mul_log_nonneg hT2_ge
  have hscale : Tendsto (fun x : ℝ ↦ (C + F T) * ((Real.log x) ^ 2 / x)) atTop (𝓝 0) := by
    simpa using tendsto_log_sq_div_self_zero.const_mul (C + F T)
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp hscale) δ hδ_pos
  refine ⟨max T X₁, fun x hx ↦ ?_⟩
  have hxT : T ≤ x := (le_max_left _ _).trans hx
  have hxX₁ : X₁ ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hFx_pos : 0 < F x := div_pos hx_pos (sq_pos_of_pos hlogx_pos)
  have hsand := fun t (ht : t ∈ Set.Icc T x) ↦ primeCounting_div_mul_log_sandwich
    (hT2_ge.trans ht.1) hδ_pos (by linarith) (hT₁ t (hTT₁.trans ht.1)) (hT₂ t (hTT₂.trans ht.1))
  have hF_int : IntervalIntegrable (fun t : ℝ ↦ (Real.log t - 2) / (Real.log t) ^ 3) volume T x :=
    (continuousOn_deriv_div_log_sq hT2_ge).intervalIntegrable_of_Icc hxT
  have hF_ftc : ∫ t in T..x, (Real.log t - 2) / (Real.log t) ^ 3 = F x - F T :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hasDerivAt_div_log_sq (by linarith [(Set.uIcc_of_le hxT ▸ ht).1])) hF_int
  have hpi_int_Tx := intervalIntegrable_primeCounting_div_mul_log hT2_ge hxT
  have hpi_int_2T := intervalIntegrable_primeCounting_div_mul_log le_rfl hT2_ge
  have hint_lo : (1 - δ) * (F x - F T) ≤
      ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t) := by
    rw [← hF_ftc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hxT (hF_int.const_mul _) hpi_int_Tx
      fun t ht ↦ (hsand t ht).1
  have hint_hi : (∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)) ≤
      ((1 + δ) / (1 - δ)) * (F x - F T) := by
    rw [← hF_ftc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hxT hpi_int_Tx (hF_int.const_mul _)
      fun t ht ↦ (hsand t ht).2
  have hsplit : (∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)) =
      C + ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t) :=
    (intervalIntegral.integral_add_adjacent_intervals hpi_int_2T hpi_int_Tx).symm
  have hsmall : (C + F T) / F x < δ := by
    have hd := hX₁ x hxX₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have heq : (C + F T) / F x = (C + F T) * ((Real.log x) ^ 2 / x) := by
      dsimp only [F]
      have : x ≠ 0 := hx_pos.ne'
      have : Real.log x ≠ 0 := hlogx_pos.ne'
      field_simp
    linarith
  have hFT_small : F T / F x < δ :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hFx_pos.le) hsmall
  have hC_small : C / F x < δ :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hFx_pos.le) hsmall
  have hratio_lo : (1 - δ) * (1 - F T / F x) ≤
      (∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)) / F x := by
    rw [hsplit]
    have h2 := div_le_div_of_nonneg_right (by linarith : (1 - δ) * (F x - F T) ≤
        C + ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)) hFx_pos.le
    have hrew : (1 - δ) * (F x - F T) / F x = (1 - δ) * (1 - F T / F x) := by
      have : F x ≠ 0 := hFx_pos.ne'
      field_simp
    linarith
  have hratio_hi :
      (∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)) / F x ≤
        C / F x + (1 + δ) / (1 - δ) := by
    rw [hsplit, add_div]
    have h1 := div_le_div_of_nonneg_right hint_hi hFx_pos.le
    have h2 : ((1 + δ) / (1 - δ)) * (F x - F T) / F x ≤ (1 + δ) / (1 - δ) := by
      have hcoef : 0 ≤ (1 + δ) / (1 - δ) := div_nonneg (by linarith) h1mδ_pos.le
      rw [div_le_iff₀ hFx_pos]
      nlinarith
    linarith
  have hfrac_le : (1 + δ) / (1 - δ) ≤ 1 + 4 * δ := by
    rw [div_le_iff₀ h1mδ_pos]
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · change -ε < (∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)) / F x - 1
    nlinarith
  · change (∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)) / F x - 1 < ε
    linarith

/-- **Unconditional normalized Abel-integral limit**: by the rational Prime Number Theorem,
$\lim_{x \to \infty} \log x \cdot \frac{\int_2^x \frac{\pi(\lfloor t \rfloor_+)}{t \log t}\,dt}
{\pi(\lfloor x \rfloor_+)} = 1$. -/
theorem tendsto_log_mul_integral_primeCounting_div_mul_log_div_primeCounting :
    Tendsto
      (fun x : ℝ ↦
        Real.log x *
          ((∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)) /
            (Nat.primeCounting ⌊x⌋₊ : ℝ)))
      atTop (𝓝 1) := by
  have hpnt_inv :
      Tendsto (fun x : ℝ ↦ (x / Real.log x) / (Nat.primeCounting ⌊x⌋₊ : ℝ)) atTop (𝓝 1) := by
    simpa [inv_div] using Nat.tendsto_primeCounting_floor_div_div_log.inv₀ one_ne_zero
  have hprod := tendsto_integral_primeCounting_div_mul_log_div.mul hpnt_inv
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_ne : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
  have hlog_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hpi_ne : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≠ 0 := (primeCounting_floor_pos hx).ne'
  field_simp

/-- **Unconditional geometric-mean additive asymptotic**: as $x \to \infty$,
$\bigl(\prod_{p \le x} \log p\bigr)^{1 / \pi(\lfloor x \rfloor_+)} - (\log x - 1) \to 0$. -/
theorem tendsto_geomMeanLogPrimes_sub_log :
    Tendsto (fun x : ℝ ↦ geomMeanLogPrimes x - (Real.log x - 1)) atTop (𝓝 0) := by
  let u : ℝ → ℝ := fun x ↦
    (∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * Real.log t)) /
      (Nat.primeCounting ⌊x⌋₊ : ℝ)
  have hlogu : Tendsto (fun x : ℝ ↦ Real.log x * u x) atTop (𝓝 1) :=
    tendsto_log_mul_integral_primeCounting_div_mul_log_div_primeCounting
  have hu : Tendsto u atTop (𝓝 0) := by
    have h1 := hlogu.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlog_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    dsimp only [Function.comp_def]
    field_simp
  have hquad : Tendsto (fun x : ℝ ↦ Real.log x * (Real.exp (-u x) - 1 + u x)) atTop (𝓝 0) := by
    have hup : Tendsto (fun x : ℝ ↦ (Real.log x * u x) * u x) atTop (𝓝 0) := by
      simpa using hlogu.mul hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hu_nn : 0 ≤ u x :=
        div_nonneg (integral_primeCounting_div_mul_log_nonneg hx) (primeCounting_floor_pos hx).le
      exact mul_nonneg (Real.log_pos (by linarith)).le (exp_neg_sub_one_add_bounds hu_nn).1
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hu_nn : 0 ≤ u x :=
        div_nonneg (integral_primeCounting_div_mul_log_nonneg hx) (primeCounting_floor_pos hx).le
      calc Real.log x * (Real.exp (-u x) - 1 + u x)
          ≤ Real.log x * (u x) ^ 2 := mul_le_mul_of_nonneg_left
              (exp_neg_sub_one_add_bounds hu_nn).2 (Real.log_pos (by linarith)).le
        _ = (Real.log x * u x) * u x := by ring
  have hlin : Tendsto (fun x : ℝ ↦ 1 - Real.log x * u x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlogu
  have hsum : Tendsto
      (fun x : ℝ ↦ Real.log x * (Real.exp (-u x) - 1 + u x) + (1 - Real.log x * u x))
      atTop (𝓝 0) := by
    simpa using hquad.add hlin
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [geomMeanLogPrimes_eq_log_mul_exp hx]
  dsimp only [u]
  ring

/-- **Unconditional geometric-mean ratio asymptotic**: as $x \to \infty$,
$\frac{\mathrm{geomMeanLogPrimes}(x)}{\log x} \to 1$. -/
theorem tendsto_geomMeanLogPrimes_div_log :
    Tendsto (fun x : ℝ ↦ geomMeanLogPrimes x / Real.log x) atTop (𝓝 1) := by
  have hdiff :
      Tendsto (fun x : ℝ ↦ (geomMeanLogPrimes x - (Real.log x - 1)) / Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_geomMeanLogPrimes_sub_log.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have hinv : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hcomb :
      Tendsto (fun x : ℝ ↦
        1 + (geomMeanLogPrimes x - (Real.log x - 1)) / Real.log x - (Real.log x)⁻¹)
        atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hdiff).sub hinv
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hlog_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp
  ring

/-- **Unconditional asymptotic equivalence with $\log x - 1$**: as $x \to \infty$,
$\frac{\mathrm{geomMeanLogPrimes}(x)}{\log x - 1} \to 1$. -/
theorem tendsto_geomMeanLogPrimes_div_log_sub_one :
    Tendsto (fun x : ℝ ↦ geomMeanLogPrimes x / (Real.log x - 1)) atTop (𝓝 1) := by
  have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log x / (Real.log x - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ ↦ (1 - (Real.log x)⁻¹)⁻¹) atTop (𝓝 1) := by
      have hsub : Tendsto (fun x : ℝ ↦ 1 - (Real.log x)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
      simpa using hsub.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp
  have hprod := tendsto_geomMeanLogPrimes_div_log.mul hlog_ratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact div_mul_div_cancel₀ (Real.log_pos hx).ne'

/-- **Natural-number indexed geometric-mean additive asymptotic**: as $B \to \infty$ over
$\mathbb{N}$, $\mathrm{geomMeanLogPrimes}(B) - (\log B - 1) \to 0$. -/
theorem tendsto_geomMeanLogPrimes_nat_sub_log :
    Tendsto (fun B : ℕ ↦ geomMeanLogPrimes (B : ℝ) - (Real.log (B : ℝ) - 1)) atTop (𝓝 0) :=
  tendsto_geomMeanLogPrimes_sub_log.comp tendsto_natCast_atTop_atTop

/-- **Unconditional first-order asymptotic for $\sum_{p \le x} \log(\log p)$**: as $x \to \infty$,
$\frac{\sum_{p \le x} \log(\log p)}{\pi(\lfloor x \rfloor_+) \log(\log x)} \to 1$. -/
theorem tendsto_sumLogLogPrimes_div_mul_log_log :
    Tendsto
      (fun x : ℝ ↦
        sumLogLogPrimes x / ((Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log (Real.log x)))
      atTop (𝓝 1) := by
  have hratio_log : Tendsto (fun x : ℝ ↦ Real.log (geomMeanLogPrimes x / Real.log x))
      atTop (𝓝 0) := by
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_geomMeanLogPrimes_div_log
  have hinv_loglog : Tendsto (fun x : ℝ ↦ (Real.log (Real.log x))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hcomb :
      Tendsto (fun x : ℝ ↦
        1 + Real.log (geomMeanLogPrimes x / Real.log x) * (Real.log (Real.log x))⁻¹)
        atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hratio_log.mul hinv_loglog)
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  have hx2 : 2 ≤ x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
  have hloglog_ne : Real.log (Real.log x) ≠ 0 := (Real.log_pos hlogx_gt1).ne'
  have hpi_ne : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≠ 0 := (primeCounting_floor_pos hx2).ne'
  rw [Real.log_div (geomMeanLogPrimes_pos x).ne' hlogx_pos.ne', log_geomMeanLogPrimes]
  field_simp
  ring

end UnconditionalAsymptotics

end Real
