module

public import PaperLib.NumberTheory.Analytic.SelbergDelange.Coefficients
public import PaperLib.NumberTheory.LSeries.Chi4LogBounds
public import PaperLib.NumberTheory.Analytic.SelbergDelange.SplitPrimeMertens

import PaperLib.NumberTheory.SelbergDelange.DivisorPower
import PaperLib.NumberTheory.SumTwoSquares.EulerProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.Complex.InfiniteProd
import TauCeti.Analysis.Normed.Ring.InfiniteProd
import TauCeti.NumberTheory.LSeries.DirichletEulerLog
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Split-Prime Selberg–Delange Cofactor, Property P, and Complex Profile

This module constructs the analytic Selberg–Delange infrastructure for the multiplicative weighting
$a_z(n) = \mathbf{1}_{\mathcal{A}}(n)\,z^{\omega(n)}$ supported on split-prime squarefree integers
$\mathcal{A}$ (`IsSplitPrimeSquarefree`), building on the holomorphic logarithm and
Borel–Carathéodory bounds for `SumTwoSquares.chi4.LFunction` in `Chi4LogBounds`, under standard
Lean axioms.

## Main definitions

- `PaperLib.AnalyticNumberTheory.splitPrimeOmegaSeq`,
  `PaperLib.AnalyticNumberTheory.splitPrimeOmegaMajorant`: multiplicative sequence
  `1_A(n) * z ^ ω(n)` and its nonnegative real majorant `1_A(n) * r ^ ω(n)`.
- `PaperLib.AnalyticNumberTheory.splitPrimeEulerCorrection`,
  `PaperLib.AnalyticNumberTheory.splitPrimeCofactor`,
  `PaperLib.AnalyticNumberTheory.splitPrimeSelbergProfileComplex`: Euler product correction factor,
  Selberg–Delange cofactor, and entire complex Sathe–Selberg profile.

## Main results

- `PaperLib.AnalyticNumberTheory.LSeries_splitPrimeOmegaSeq_eq_zetaPow_mul_cofactor`,
  `PaperLib.AnalyticNumberTheory.hasPropertyP_splitPrimeOmegaSeq`,
  `PaperLib.AnalyticNumberTheory.hasPropertyP_splitPrimeOmegaMajorant`: Euler product
  factorization and uniform `HasPropertyP` bounds on `‖z‖ ≤ R`.
- `PaperLib.AnalyticNumberTheory.differentiable_splitPrimeSelbergProfileComplex`,
  `PaperLib.AnalyticNumberTheory.selbergDelangeMu_splitPrimeCofactor_zero`: entire analytic
  continuation of the split-prime Sathe–Selberg profile and evaluation of `selbergDelangeMu` at `0`.

## References

- L. G. Sathe, *On a problem of Hardy on the distribution of integers having a given number of
  prime factors, I–IV*, J. Indian Math. Soc. (N.S.) 17 (1953), 63–141; 18 (1954), 27–81.
- A. Selberg, *Note on a paper by L. G. Sathe*, J. Indian Math. Soc. (N.S.) 18 (1954), 83–87.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Grad. Stud.
  Math. 163, Amer. Math. Soc., 2015, Ch. II.6, ISBN 978-0-8218-9854-3.
-/

public section

open AnalyticNumberTheory Complex Filter Metric Real Set Topology
open scoped ArithmeticFunction

namespace PaperLib.AnalyticNumberTheory

/-! ### Part 1: Split-Prime Omega Sequence, Majorant, and Divisor-Power Bound -/

/-- The multiplicative sequence `1_A(n) * z ^ ω(n)` supported on split-prime squarefree positive
integers `IsSplitPrimeSquarefree n`. -/
noncomputable def splitPrimeOmegaSeq (z : ℂ) (n : ℕ) : ℂ := by
  classical
  exact if IsSplitPrimeSquarefree n then z ^ ArithmeticFunction.cardDistinctFactors n else 0

/-- Evaluation of `splitPrimeOmegaSeq` on a split-prime squarefree integer. -/
theorem splitPrimeOmegaSeq_of_isSplitPrimeSquarefree (z : ℂ) {n : ℕ}
    (hn : IsSplitPrimeSquarefree n) :
    splitPrimeOmegaSeq z n = z ^ ArithmeticFunction.cardDistinctFactors n := by
  rw [splitPrimeOmegaSeq]
  split_ifs
  rfl

/-- Evaluation of `splitPrimeOmegaSeq` off split-prime squarefree integers. -/
theorem splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree (z : ℂ) {n : ℕ}
    (hn : ¬ IsSplitPrimeSquarefree n) : splitPrimeOmegaSeq z n = 0 := by
  rw [splitPrimeOmegaSeq]
  split_ifs
  rfl

/-- Definitional expansion of `splitPrimeOmegaSeq`. -/
theorem splitPrimeOmegaSeq_def (z : ℂ) (n : ℕ) [Decidable (IsSplitPrimeSquarefree n)] :
    splitPrimeOmegaSeq z n =
      if IsSplitPrimeSquarefree n then z ^ ArithmeticFunction.cardDistinctFactors n else 0 := by
  by_cases hn : IsSplitPrimeSquarefree n
  · rw [splitPrimeOmegaSeq_of_isSplitPrimeSquarefree z hn, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  · rw [splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree z hn,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- The real-valued majorant sequence `1_A(n) * r ^ ω(n)` supported on split-prime squarefree
positive integers `IsSplitPrimeSquarefree n`. -/
noncomputable def splitPrimeOmegaMajorant (r : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if IsSplitPrimeSquarefree n then r ^ ArithmeticFunction.cardDistinctFactors n else 0

/-- Evaluation of `splitPrimeOmegaMajorant` on a split-prime squarefree integer. -/
theorem splitPrimeOmegaMajorant_of_isSplitPrimeSquarefree (r : ℝ) {n : ℕ}
    (hn : IsSplitPrimeSquarefree n) :
    splitPrimeOmegaMajorant r n = r ^ ArithmeticFunction.cardDistinctFactors n := by
  rw [splitPrimeOmegaMajorant]
  split_ifs
  rfl

/-- Evaluation of `splitPrimeOmegaMajorant` off split-prime squarefree integers. -/
theorem splitPrimeOmegaMajorant_of_not_isSplitPrimeSquarefree (r : ℝ) {n : ℕ}
    (hn : ¬ IsSplitPrimeSquarefree n) : splitPrimeOmegaMajorant r n = 0 := by
  rw [splitPrimeOmegaMajorant]
  split_ifs
  rfl

/-- Definitional expansion of `splitPrimeOmegaMajorant`. -/
theorem splitPrimeOmegaMajorant_def (r : ℝ) (n : ℕ) [Decidable (IsSplitPrimeSquarefree n)] :
    splitPrimeOmegaMajorant r n =
      if IsSplitPrimeSquarefree n then r ^ ArithmeticFunction.cardDistinctFactors n else 0 := by
  by_cases hn : IsSplitPrimeSquarefree n
  · rw [splitPrimeOmegaMajorant_of_isSplitPrimeSquarefree r hn,
      ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  · rw [splitPrimeOmegaMajorant_of_not_isSplitPrimeSquarefree r hn,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- Norm majorization `‖splitPrimeOmegaSeq z n‖ ≤ splitPrimeOmegaMajorant ‖z‖ n`. -/
theorem norm_splitPrimeOmegaSeq_le (z : ℂ) (n : ℕ) :
    ‖splitPrimeOmegaSeq z n‖ ≤ splitPrimeOmegaMajorant ‖z‖ n := by
  by_cases hn : IsSplitPrimeSquarefree n
  · rw [splitPrimeOmegaSeq_of_isSplitPrimeSquarefree z hn,
      splitPrimeOmegaMajorant_of_isSplitPrimeSquarefree ‖z‖ hn, norm_pow]
  · rw [splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree z hn,
      splitPrimeOmegaMajorant_of_not_isSplitPrimeSquarefree ‖z‖ hn, norm_zero]

/-- Nonnegativity of `splitPrimeOmegaMajorant r n` when `0 ≤ r`. -/
theorem splitPrimeOmegaMajorant_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ splitPrimeOmegaMajorant r n := by
  by_cases hn : IsSplitPrimeSquarefree n
  · rw [splitPrimeOmegaMajorant_of_isSplitPrimeSquarefree r hn]
    exact pow_nonneg hr _
  · rw [splitPrimeOmegaMajorant_of_not_isSplitPrimeSquarefree r hn]

/-- Embedding compatibility `splitPrimeOmegaSeq (r : ℂ) n = (splitPrimeOmegaMajorant r n : ℂ)`. -/
theorem splitPrimeOmegaSeq_ofReal (r : ℝ) (n : ℕ) :
    splitPrimeOmegaSeq (r : ℂ) n = (splitPrimeOmegaMajorant r n : ℂ) := by
  by_cases hn : IsSplitPrimeSquarefree n
  · rw [splitPrimeOmegaSeq_of_isSplitPrimeSquarefree (r : ℂ) hn,
      splitPrimeOmegaMajorant_of_isSplitPrimeSquarefree r hn, Complex.ofReal_pow]
  · rw [splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree (r : ℂ) hn,
      splitPrimeOmegaMajorant_of_not_isSplitPrimeSquarefree r hn, Complex.ofReal_zero]

/-- At `n = 0`, `splitPrimeOmegaSeq z 0 = 0`. -/
@[simp]
theorem splitPrimeOmegaSeq_zero (z : ℂ) : splitPrimeOmegaSeq z 0 = 0 :=
  splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree z fun h ↦ absurd h.pos (lt_irrefl 0)

/-- At `n = 1`, `splitPrimeOmegaSeq z 1 = 1`. -/
@[simp]
theorem splitPrimeOmegaSeq_one (z : ℂ) : splitPrimeOmegaSeq z 1 = 1 := by
  rw [splitPrimeOmegaSeq_of_isSplitPrimeSquarefree z isSplitPrimeSquarefree_one,
    ArithmeticFunction.cardDistinctFactors_one, pow_zero]

/-- At a prime `p`, `splitPrimeOmegaSeq z p = if p % 4 = 1 then z else 0`. -/
theorem splitPrimeOmegaSeq_prime (z : ℂ) {p : ℕ} (hp : p.Prime) :
    splitPrimeOmegaSeq z p = if p % 4 = 1 then z else 0 := by
  by_cases hp4 : p % 4 = 1
  · have hsp : IsSplitPrimeSquarefree p := by
      refine (isSplitPrimeSquarefree_iff p).mpr ⟨hp.pos, hp.squarefree, fun q hq hqp ↦ ?_⟩
      rcases (Nat.dvd_prime hp).mp hqp with rfl | rfl
      · exact absurd rfl hq.ne_one
      · exact hp4
    rw [splitPrimeOmegaSeq_of_isSplitPrimeSquarefree z hsp,
      ArithmeticFunction.cardDistinctFactors_apply_prime hp, pow_one, ite_eq_left_iff.mpr]
    exact fun h ↦ absurd hp4 h
  · have hsp : ¬ IsSplitPrimeSquarefree p := fun h ↦ hp4 (h.mod_four hp dvd_rfl)
    rw [splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree z hsp, ite_eq_right_iff.mpr]
    exact fun h ↦ absurd h hp4

/-- At prime powers `p ^ e` with `2 ≤ e`, `splitPrimeOmegaSeq z (p ^ e) = 0`. -/
theorem splitPrimeOmegaSeq_prime_pow_ge_two (z : ℂ) {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    splitPrimeOmegaSeq z (p ^ e) = 0 := by
  refine splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree z fun h ↦ ?_
  have hle := h.squarefree.natFactorization_le_one p
  rw [hp.factorization_pow, Finsupp.single_eq_same] at hle
  omega

private lemma isSplitPrimeSquarefree_mul_iff {m n : ℕ} (hmn : m.Coprime n) :
    IsSplitPrimeSquarefree (m * n) ↔ IsSplitPrimeSquarefree m ∧ IsSplitPrimeSquarefree n := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hn⟩ ↦ ?_⟩
  · have hsq := (Nat.squarefree_mul hmn).mp h.squarefree
    refine ⟨(isSplitPrimeSquarefree_iff m).mpr ⟨Nat.pos_of_mul_pos_right h.pos, hsq.1,
        fun p hp hpm ↦ h.mod_four hp (hpm.trans (dvd_mul_right m n))⟩,
      (isSplitPrimeSquarefree_iff n).mpr ⟨Nat.pos_of_mul_pos_left h.pos, hsq.2,
        fun p hp hpn ↦ h.mod_four hp (hpn.trans (dvd_mul_left n m))⟩⟩
  · refine (isSplitPrimeSquarefree_iff (m * n)).mpr
      ⟨Nat.mul_pos hm.pos hn.pos, (Nat.squarefree_mul hmn).mpr ⟨hm.squarefree, hn.squarefree⟩,
      fun p hp hp_mul ↦ ?_⟩
    rcases hp.dvd_mul.mp hp_mul with hpm | hpn
    · exact hm.mod_four hp hpm
    · exact hn.mod_four hp hpn

/-- Multiplicativity of `splitPrimeOmegaSeq z` on coprime integers. -/
theorem splitPrimeOmegaSeq_mul_of_coprime (z : ℂ) {m n : ℕ} (hmn : m.Coprime n) :
    splitPrimeOmegaSeq z (m * n) = splitPrimeOmegaSeq z m * splitPrimeOmegaSeq z n := by
  by_cases hm : IsSplitPrimeSquarefree m <;> by_cases hn : IsSplitPrimeSquarefree n
  · have hprod : IsSplitPrimeSquarefree (m * n) := (isSplitPrimeSquarefree_mul_iff hmn).mpr ⟨hm, hn⟩
    rw [splitPrimeOmegaSeq_of_isSplitPrimeSquarefree z hprod,
      splitPrimeOmegaSeq_of_isSplitPrimeSquarefree z hm,
      splitPrimeOmegaSeq_of_isSplitPrimeSquarefree z hn,
      ArithmeticFunction.cardDistinctFactors_mul hmn, pow_add]
  · have hprod : ¬ IsSplitPrimeSquarefree (m * n) := fun h ↦
      hn ((isSplitPrimeSquarefree_mul_iff hmn).mp h).2
    rw [splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree z hprod,
      splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree z hn, mul_zero]
  · have hprod : ¬ IsSplitPrimeSquarefree (m * n) := fun h ↦
      hm ((isSplitPrimeSquarefree_mul_iff hmn).mp h).1
    rw [splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree z hprod,
      splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree z hm, zero_mul]
  · have hprod : ¬ IsSplitPrimeSquarefree (m * n) := fun h ↦
      hm ((isSplitPrimeSquarefree_mul_iff hmn).mp h).1
    rw [splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree z hprod,
      splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree z hm, zero_mul]

/-- Pointwise domination of `splitPrimeOmegaMajorant r n` by `divisorPow (⌈R⌉₊ : ℝ) n` for
`0 ≤ r ≤ R`. -/
theorem splitPrimeOmegaMajorant_le_divisorPow {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (n : ℕ) :
    splitPrimeOmegaMajorant r n ≤ ArithmeticFunction.divisorPow ((⌈R⌉₊ : ℕ) : ℝ) n := by
  by_cases hn : IsSplitPrimeSquarefree n
  · have hn0 : n ≠ 0 := hn.pos.ne'
    have hdiv : ArithmeticFunction.divisorPow ((⌈R⌉₊ : ℕ) : ℝ) n =
        ((⌈R⌉₊ : ℕ) : ℝ) ^ ArithmeticFunction.cardDistinctFactors n := by
      rw [ArithmeticFunction.divisorPow_apply_of_ne_zero _ hn0,
        ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hle : n.factorization p ≤ 1 := hn.squarefree.natFactorization_le_one p
      have hpos : 0 < n.factorization p :=
        (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn0
          (Nat.dvd_of_mem_primeFactors hp))
      have heq : n.factorization p = 1 := by omega
      rw [heq, Ring.multichoose_one_right]
    rw [splitPrimeOmegaMajorant_of_isSplitPrimeSquarefree r hn, hdiv]
    exact pow_le_pow_left₀ hr0 (hrR.trans (Nat.le_ceil R)) _
  · rw [splitPrimeOmegaMajorant_of_not_isSplitPrimeSquarefree r hn]
    exact ArithmeticFunction.divisorPow_nonneg (Nat.cast_nonneg _) n

private lemma riemannZeta_ofReal_re_le {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 2 := by
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hσ
  refine le_of_tendsto hsum.tendsto_sum_nat (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hle_int : ∀ n ∈ Finset.Ico 1 N,
      ((n : ℝ) + 1) ^ (-σ) ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-σ) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hle_ab : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by linarith
    have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (-σ)) MeasureTheory.volume
        (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle_ab]
      exact ContinuousOn.rpow continuousOn_id continuousOn_const fun t ht ↦
        Or.inl (hnpos.trans_le ht.1).ne'
    have hconst : ∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((n : ℝ) + 1) ^ (-σ) =
        ((n : ℝ) + 1) ^ (-σ) := by
      simp only [intervalIntegral.integral_const, hcast, add_sub_cancel_left, smul_eq_mul, one_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const hint fun t ht ↦ ?_
    have ht_pos : 0 < t := hnpos.trans_le ht.1
    exact Real.rpow_le_rpow_of_nonpos ht_pos (hcast ▸ ht.2) (by linarith)
  have hsum_adj : ∑ n ∈ Finset.Ico 1 N, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-σ) =
      ∫ t in (1 : ℝ)..(N : ℝ), t ^ (-σ) := by
    have hint_step : ∀ n ∈ Set.Ico 1 N,
        IntervalIntegrable (fun t : ℝ ↦ t ^ (-σ)) MeasureTheory.volume
          (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)]
      exact ContinuousOn.rpow continuousOn_id continuousOn_const fun t ht ↦
        Or.inl (hnpos.trans_le ht.1).ne'
    simpa only [Nat.cast_one] using
      intervalIntegral.sum_integral_adjacent_intervals_Ico
        (f := fun t : ℝ ↦ t ^ (-σ)) (a := (Nat.cast : ℕ → ℝ)) hN hint_step
  have hsum_int : ∑ n ∈ Finset.Ico 1 N, ((n : ℝ) + 1) ^ (-σ) ≤
      ∫ t in (1 : ℝ)..(N : ℝ), t ^ (-σ) :=
    (Finset.sum_le_sum hle_int).trans_eq hsum_adj
  have hint_eval : ∫ t in (1 : ℝ)..(N : ℝ), t ^ (-σ) ≤ 1 / (σ - 1) := by
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hne : -σ ≠ -1 := by linarith
    have hnot : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (N : ℝ) := by
      rw [Set.uIcc_of_le h1N]; intro h0; linarith [h0.1]
    rw [integral_rpow (Or.inr ⟨hne, hnot⟩)]
    have hpos : 0 ≤ (N : ℝ) ^ (-σ + 1) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hdiv : ((N : ℝ) ^ (-σ + 1) - (1 : ℝ) ^ (-σ + 1)) / (-σ + 1) =
        (1 - (N : ℝ) ^ (-σ + 1)) / (σ - 1) := by
      rw [Real.one_rpow]; field_simp [show σ - 1 ≠ 0 by linarith, show -σ + 1 ≠ 0 by linarith]
      ring
    rw [hdiv]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hsplit : ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-σ) =
      1 + ∑ n ∈ Finset.Ico 1 N, ((n : ℝ) + 1) ^ (-σ) := by
    have h1 : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_insert (by simp), Nat.cast_zero, zero_add, Real.one_rpow]
  rw [hsplit]
  linarith

/-- Absolute `LSeries` summability and divisor-power tail bound for `splitPrimeOmegaSeq z` at
real abscissas `c > 1` whenever `‖z‖ ≤ R`. -/
theorem lseriesSummable_and_tsum_norm_splitPrimeOmegaSeq_le {R : ℝ} (_hR : 0 ≤ R) {z : ℂ}
    (hz : ‖z‖ ≤ R) {c : ℝ} (hc : 1 < c) :
    LSeriesSummable (splitPrimeOmegaSeq z) (c : ℂ) ∧
      ∑' n : ℕ, ‖LSeries.term (splitPrimeOmegaSeq z) (c : ℂ) n‖ ≤ (1 / (c - 1) + 2) ^ ⌈R⌉₊ := by
  let k : ℕ := ⌈R⌉₊
  have hc' : 1 < (c : ℂ).re := by simpa using hc
  have hdiv_sum : LSeriesSummable (ArithmeticFunction.divisorPow ((k : ℝ) : ℂ) ·) (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_divisorPow ((k : ℝ) : ℂ) hc'
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (splitPrimeOmegaSeq z) (c : ℂ) n‖ ≤
        ‖LSeries.term (ArithmeticFunction.divisorPow ((k : ℝ) : ℂ) ·) (c : ℂ) n‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.norm_term_eq, ite_eq_right hn0, LSeries.norm_term_eq, ite_eq_right hn0,
        ← ArithmeticFunction.ofReal_divisorPow (k : ℝ) n, Complex.norm_real,
        Real.norm_of_nonneg (ArithmeticFunction.divisorPow_nonneg (Nat.cast_nonneg k) n)]
      gcongr
      exact (norm_splitPrimeOmegaSeq_le z n).trans
        (splitPrimeOmegaMajorant_le_divisorPow (norm_nonneg z) hz n)
  have hsum : LSeriesSummable (splitPrimeOmegaSeq z) (c : ℂ) := by
    rw [LSeriesSummable, ← summable_norm_iff]
    exact hdiv_sum.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hdiv_tsum_norm :
      ∑' n : ℕ, ‖LSeries.term (ArithmeticFunction.divisorPow ((k : ℝ) : ℂ) ·) (c : ℂ) n‖ =
        (LSeries (ArithmeticFunction.divisorPow ((k : ℝ) : ℂ) ·) (c : ℂ)).re := by
    rw [LSeries, Complex.re_tsum hdiv_sum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hreal : LSeries.term (ArithmeticFunction.divisorPow ((k : ℝ) : ℂ) ·) (c : ℂ) n =
          ((ArithmeticFunction.divisorPow (k : ℝ) n / (n : ℝ) ^ c : ℝ) : ℂ) := by
        rw [LSeries.term_of_ne_zero hn0, ← ArithmeticFunction.ofReal_divisorPow (k : ℝ) n,
          ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          ← Complex.ofReal_div]
      rw [hreal, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg]
      exact div_nonneg (ArithmeticFunction.divisorPow_nonneg (Nat.cast_nonneg k) n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hdiv_eval :
      (LSeries (ArithmeticFunction.divisorPow ((k : ℝ) : ℂ) ·) (c : ℂ)).re =
        (riemannZeta (c : ℂ)).re ^ k := by
    rw [ArithmeticFunction.re_LSeries_divisorPow_ofReal (k : ℝ) hc, Real.rpow_natCast]
  have hζ_pos : 0 ≤ (riemannZeta (c : ℂ)).re := by
    have hexp := congrArg Complex.re (Complex.exp_logRiemannZeta hc')
    have him : (Complex.logRiemannZeta (c : ℂ)).im = 0 := by
      have hsum_log := (1 : DirichletCharacter ℂ 1).LSeriesSummable_eulerLogCoeff hc'
      rw [Complex.logRiemannZeta_eq_LSeries_eulerLogCoeff, LSeries, Complex.im_tsum hsum_log]
      have hzero : ∀ n : ℕ,
          (LSeries.term (1 : DirichletCharacter ℂ 1).eulerLogCoeff (c : ℂ) n).im = 0 := by
        intro n
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · rw [LSeries.term_of_ne_zero hn0, DirichletCharacter.eulerLogCoeff_apply,
            MulChar.one_apply (isUnit_of_subsingleton _), one_mul,
            ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
            ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_im]
      simp_rw [hzero, tsum_zero]
    rw [Complex.exp_re, him, Real.cos_zero, mul_one] at hexp
    exact hexp ▸ (Real.exp_pos _).le
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℕ, ‖LSeries.term (splitPrimeOmegaSeq z) (c : ℂ) n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (ArithmeticFunction.divisorPow ((k : ℝ) : ℂ) ·) (c : ℂ) n‖ :=
        hsum.norm.tsum_le_tsum hterm_le hdiv_sum.norm
    _ = (riemannZeta (c : ℂ)).re ^ k := hdiv_tsum_norm.trans hdiv_eval
    _ ≤ (1 / (c - 1) + 2) ^ k := pow_le_pow_left₀ hζ_pos (riemannZeta_ofReal_re_le hc) k

/-- Real-majorant companion to `lseriesSummable_and_tsum_norm_splitPrimeOmegaSeq_le`. -/
theorem lseriesSummable_and_tsum_norm_splitPrimeOmegaMajorant_le {R r : ℝ} (hr0 : 0 ≤ r)
    (hrR : r ≤ R) {c : ℝ} (hc : 1 < c) :
    LSeriesSummable (fun n ↦ (splitPrimeOmegaMajorant r n : ℂ)) (c : ℂ) ∧
      ∑' n : ℕ, ‖LSeries.term (fun n ↦ (splitPrimeOmegaMajorant r n : ℂ)) (c : ℂ) n‖ ≤
        (1 / (c - 1) + 2) ^ ⌈R⌉₊ := by
  have h := lseriesSummable_and_tsum_norm_splitPrimeOmegaSeq_le (hr0.trans hrR) (z := (r : ℂ))
    (by simpa [Real.norm_of_nonneg hr0] using hrR) hc
  simpa only [← funext (splitPrimeOmegaSeq_ofReal r)] using h

/-- Absolute `LSeries` summability of `splitPrimeOmegaSeq z` throughout the half-plane
`1 < s.re`. -/
theorem lseriesSummable_splitPrimeOmegaSeq (z : ℂ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (splitPrimeOmegaSeq z) s := by
  obtain ⟨hsum, _⟩ := lseriesSummable_and_tsum_norm_splitPrimeOmegaSeq_le (norm_nonneg z)
    (z := z) le_rfl hs
  rw [LSeriesSummable, ← summable_norm_iff]
  refine hsum.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [LSeries.norm_term_eq, ite_eq_right hn0, LSeries.norm_term_eq, ite_eq_right hn0,
      Complex.ofReal_re]

/-! ### Part 3: Euler Correction, Cofactor, Factorization, and Property P -/

private lemma norm_exp_sub_one_le_mul (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ (Real.exp ‖w‖ + 2) * ‖w‖ := by
  by_cases hw : ‖w‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_le hw
    nlinarith [Real.exp_pos ‖w‖, norm_nonneg w]
  · push Not at hw
    have h1 : ‖Complex.exp w - 1‖ ≤ Real.exp ‖w‖ + 1 := by
      calc ‖Complex.exp w - 1‖ ≤ ‖Complex.exp w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = Real.exp w.re + 1 := by rw [Complex.norm_exp, norm_one]
        _ ≤ Real.exp ‖w‖ + 1 := by gcongr; exact Complex.re_le_norm w
    nlinarith [Real.exp_pos ‖w‖]

private lemma norm_exp_sub_one_sub_id_le_mul (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ (Real.exp ‖w‖ + 2) * ‖w‖ ^ 2 := by
  by_cases hw : ‖w‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_sub_id_le hw
    nlinarith [Real.exp_pos ‖w‖, sq_nonneg ‖w‖]
  · push Not at hw
    have h1 : ‖Complex.exp w - 1 - w‖ ≤ Real.exp ‖w‖ + 1 + ‖w‖ := by
      calc ‖Complex.exp w - 1 - w‖ ≤ ‖Complex.exp w - 1‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ (‖Complex.exp w‖ + ‖(1 : ℂ)‖) + ‖w‖ := by gcongr; exact norm_sub_le _ _
        _ = Real.exp w.re + 1 + ‖w‖ := by rw [Complex.norm_exp, norm_one]
        _ ≤ Real.exp ‖w‖ + 1 + ‖w‖ := by gcongr; exact Complex.re_le_norm w
    have hsq : 1 ≤ ‖w‖ ^ 2 := by nlinarith
    have hw_sq : ‖w‖ ≤ ‖w‖ ^ 2 := by nlinarith
    nlinarith [Real.exp_pos ‖w‖]

private noncomputable def eulerCorrFactor (z s : ℂ) (p : Nat.Primes) : ℂ :=
  if (p : ℕ) = 2 then 1
  else if (p : ℕ) % 4 = 1 then
    (1 + z * (p : ℂ) ^ (-s)) * Complex.exp (z * Complex.log (1 - (p : ℂ) ^ (-s)))
  else
    Complex.exp ((z / 2) * Complex.log (1 - (p : ℂ) ^ (-2 * s)))

private lemma norm_prime_cpow_neg_eq (p : Nat.Primes) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  have hre : (-s).re = -s.re := by simp
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), hre]

private lemma norm_prime_cpow_neg_two_eq (p : Nat.Primes) (s : ℂ) :
    ‖(p : ℂ) ^ (-2 * s)‖ = (p : ℝ) ^ (-2 * s.re) := by
  have hre : (-2 * s).re = -2 * s.re := by simp
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), hre]

private lemma one_sub_prime_cpow_neg_mem_slitPlane {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (hs : 0 < s.re) : 1 - (p : ℂ) ^ (-s) ∈ Complex.slitPlane := by
  have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hre : (-s).re = -s.re := by simp
    rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
    exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by simpa using hnorm)

private lemma one_sub_prime_cpow_neg_two_mem_slitPlane {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (hs : 0 < s.re) : 1 - (p : ℂ) ^ (-2 * s) ∈ Complex.slitPlane := by
  have h2 : (-2 * s).re = -(2 * s).re := by simp
  have hpos : 0 < (2 * s).re := by simp [hs]
  simpa only [neg_mul] using one_sub_prime_cpow_neg_mem_slitPlane hp hpos

private lemma norm_eulerCorrFactor_sub_one_le {R σ₀ : ℝ} (hR : 0 ≤ R) (hσ₀ : 1 / 2 < σ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ s : ℂ, σ₀ ≤ s.re → ∀ p : Nat.Primes,
      ‖eulerCorrFactor z s p - 1‖ ≤ C * (p : ℝ) ^ (-2 * σ₀) := by
  have h3gt1 : (1 : ℝ) < 3 := by norm_num
  have h3pow_lt : (3 : ℝ) ^ (-σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h3gt1 (by linarith)
  let D₀ : ℝ := (1 - (3 : ℝ) ^ (-σ₀))⁻¹
  have hD₀_pos : 0 < D₀ := inv_pos.mpr (sub_pos.mpr h3pow_lt)
  let K₀ : ℝ := D₀ / 2 + 1
  have hK₀_pos : 0 < K₀ := by positivity
  let C₁ : ℝ := (1 + R) * (Real.exp (R * K₀) + 2) * (R * K₀) ^ 2 + R ^ 2 * K₀ + R * (D₀ / 2)
  let C₂ : ℝ := (Real.exp R + 2) * ((3 / 4) * R)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun z hz s hs p ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hp_rpow_nn : 0 ≤ (p : ℝ) ^ (-2 * σ₀) := Real.rpow_nonneg hp_pos.le _
  dsimp only [eulerCorrFactor]
  by_cases hp2 : (p : ℕ) = 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h), sub_self, norm_zero]
    exact mul_nonneg (add_nonneg hC₁ hC₂) hp_rpow_nn
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp2)]
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := p.prop.two_le; exact_mod_cast (by omega : 3 ≤ (p : ℕ))
    by_cases hp4 : (p : ℕ) % 4 = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp4 h)]
      let u : ℂ := (p : ℂ) ^ (-s)
      have hu_norm : ‖u‖ = (p : ℝ) ^ (-s.re) := norm_prime_cpow_neg_eq p s
      have hu_le_σ₀ : ‖u‖ ≤ (p : ℝ) ^ (-σ₀) := by
        rw [hu_norm]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hu_le_3 : ‖u‖ ≤ (3 : ℝ) ^ (-σ₀) :=
        hu_le_σ₀.trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hp3 (by linarith))
      have hu_lt1 : ‖u‖ < 1 := hu_le_3.trans_lt h3pow_lt
      have h1u_inv : (1 - ‖u‖)⁻¹ ≤ D₀ :=
        inv_anti₀ (sub_pos.mpr h3pow_lt) (by linarith)
      have hlog_sub : ‖Complex.log (1 - u) + u‖ ≤ (D₀ / 2) * ‖u‖ ^ 2 := by
        have h1 := Complex.norm_log_one_add_sub_self_le (z := -u) (by simpa using hu_lt1)
        rw [← sub_eq_add_neg, sub_neg_eq_add, norm_neg] at h1
        calc ‖Complex.log (1 - u) + u‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := h1
          _ ≤ ‖u‖ ^ 2 * D₀ / 2 := by gcongr
          _ = (D₀ / 2) * ‖u‖ ^ 2 := by ring
      have hlog_le : ‖Complex.log (1 - u)‖ ≤ K₀ * ‖u‖ := by
        have h1 := Complex.norm_log_one_add_le (z := -u) (by simpa using hu_lt1)
        rw [← sub_eq_add_neg, norm_neg] at h1
        have hsq : ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 ≤ (D₀ / 2) * ‖u‖ := by
          calc ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 ≤ ‖u‖ ^ 2 * D₀ / 2 := by gcongr
            _ = (D₀ / 2) * (‖u‖ * ‖u‖) := by ring
            _ ≤ (D₀ / 2) * (1 * ‖u‖) := by gcongr
            _ = (D₀ / 2) * ‖u‖ := by ring
        dsimp only [K₀]; linarith
      let a : ℂ := z * u
      let b : ℂ := z * Complex.log (1 - u)
      have ha_le : ‖a‖ ≤ R * ‖u‖ :=
        (norm_mul z u).trans_le (mul_le_mul_of_nonneg_right hz (norm_nonneg u))
      have ha_le_R : ‖a‖ ≤ R := ha_le.trans (mul_le_of_le_one_right hR hu_lt1.le)
      have hb_le : ‖b‖ ≤ (R * K₀) * ‖u‖ := by
        calc ‖b‖ = ‖z‖ * ‖Complex.log (1 - u)‖ := norm_mul _ _
          _ ≤ R * (K₀ * ‖u‖) := mul_le_mul hz hlog_le (norm_nonneg _) hR
          _ = (R * K₀) * ‖u‖ := by ring
      have hb_le_RK : ‖b‖ ≤ R * K₀ := hb_le.trans (mul_le_of_le_one_right (by positivity) hu_lt1.le)
      have hab_le : ‖a + b‖ ≤ (R * (D₀ / 2)) * ‖u‖ ^ 2 := by
        have hfac : a + b = z * (Complex.log (1 - u) + u) := by dsimp only [a, b]; ring
        rw [hfac, norm_mul]
        calc ‖z‖ * ‖Complex.log (1 - u) + u‖ ≤ R * ((D₀ / 2) * ‖u‖ ^ 2) :=
              mul_le_mul hz hlog_sub (norm_nonneg _) hR
          _ = (R * (D₀ / 2)) * ‖u‖ ^ 2 := by ring
      have hid : (1 + a) * Complex.exp b - 1 =
          (1 + a) * (Complex.exp b - 1 - b) + a * b + (a + b) := by ring
      have hterm1 : ‖(1 + a) * (Complex.exp b - 1 - b)‖ ≤
          ((1 + R) * (Real.exp (R * K₀) + 2) * (R * K₀) ^ 2) * ‖u‖ ^ 2 := by
        calc ‖(1 + a) * (Complex.exp b - 1 - b)‖
            = ‖1 + a‖ * ‖Complex.exp b - 1 - b‖ := norm_mul _ _
          _ ≤ (1 + R) * ((Real.exp ‖b‖ + 2) * ‖b‖ ^ 2) := by
              gcongr
              · exact (norm_add_le 1 a).trans (by rw [norm_one]; linarith)
              · exact norm_exp_sub_one_sub_id_le_mul b
          _ ≤ (1 + R) * ((Real.exp (R * K₀) + 2) * ((R * K₀) * ‖u‖) ^ 2) := by gcongr
          _ = ((1 + R) * (Real.exp (R * K₀) + 2) * (R * K₀) ^ 2) * ‖u‖ ^ 2 := by ring
      have hterm2 : ‖a * b‖ ≤ (R ^ 2 * K₀) * ‖u‖ ^ 2 := by
        rw [norm_mul]
        calc ‖a‖ * ‖b‖ ≤ (R * ‖u‖) * ((R * K₀) * ‖u‖) :=
          mul_le_mul ha_le hb_le (norm_nonneg _) (by positivity)
          _ = (R ^ 2 * K₀) * ‖u‖ ^ 2 := by ring
      have hu_sq : ‖u‖ ^ 2 ≤ (p : ℝ) ^ (-2 * σ₀) := by
        calc ‖u‖ ^ 2 ≤ ((p : ℝ) ^ (-σ₀)) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_le_σ₀ 2
          _ = (p : ℝ) ^ (-2 * σ₀) := by
              rw [← Real.rpow_natCast ((p : ℝ) ^ (-σ₀)) 2, ← Real.rpow_mul hp_pos.le]
              congr 1; push_cast; ring
      change ‖(1 + a) * Complex.exp b - 1‖ ≤ (C₁ + C₂) * (p : ℝ) ^ (-2 * σ₀)
      rw [hid]
      calc ‖(1 + a) * (Complex.exp b - 1 - b) + a * b + (a + b)‖
          ≤ ‖(1 + a) * (Complex.exp b - 1 - b)‖ + ‖a * b‖ + ‖a + b‖ := norm_add₃_le
        _ ≤ C₁ * ‖u‖ ^ 2 := by dsimp only [C₁]; linarith
        _ ≤ C₁ * (p : ℝ) ^ (-2 * σ₀) := by gcongr
        _ ≤ (C₁ + C₂) * (p : ℝ) ^ (-2 * σ₀) := by gcongr; linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp4)]
      let v : ℂ := (p : ℂ) ^ (-2 * s)
      have hv_norm : ‖v‖ = (p : ℝ) ^ (-2 * s.re) := norm_prime_cpow_neg_two_eq p s
      have hv_le_σ₀ : ‖v‖ ≤ (p : ℝ) ^ (-2 * σ₀) := by
        rw [hv_norm]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hv_le_half : ‖v‖ ≤ 1 / 2 := by
        calc ‖v‖ ≤ (p : ℝ) ^ (-2 * σ₀) := hv_le_σ₀
          _ ≤ (3 : ℝ) ^ (-2 * σ₀) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp3 (by linarith)
          _ ≤ (3 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ ≤ 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have hlog_v : ‖Complex.log (1 - v)‖ ≤ (3 / 2) * ‖v‖ := by
        have h := Complex.norm_log_one_add_half_le_self (z := -v) (by simpa using hv_le_half)
        simpa [sub_eq_add_neg] using h
      let w : ℂ := (z / 2) * Complex.log (1 - v)
      have hw_le : ‖w‖ ≤ ((3 / 4) * R) * ‖v‖ := by
        calc ‖w‖ = ‖z‖ / 2 * ‖Complex.log (1 - v)‖ := by
              rw [show w = (z / 2) * Complex.log (1 - v) from rfl,
                norm_mul, norm_div, Complex.norm_ofNat]
          _ ≤ (R / 2) * ((3 / 2) * ‖v‖) := by gcongr
          _ = ((3 / 4) * R) * ‖v‖ := by ring
      have hw_le_R : ‖w‖ ≤ R := by
        calc ‖w‖ ≤ ((3 / 4) * R) * (1 / 2) :=
          hw_le.trans (mul_le_mul_of_nonneg_left hv_le_half (by positivity))
          _ ≤ R := by linarith
      change ‖Complex.exp w - 1‖ ≤ (C₁ + C₂) * (p : ℝ) ^ (-2 * σ₀)
      calc ‖Complex.exp w - 1‖ ≤ (Real.exp ‖w‖ + 2) * ‖w‖ := norm_exp_sub_one_le_mul w
        _ ≤ (Real.exp R + 2) * (((3 / 4) * R) * ‖v‖) := by gcongr
        _ = C₂ * ‖v‖ := by dsimp only [C₂]; ring
        _ ≤ C₂ * (p : ℝ) ^ (-2 * σ₀) := by gcongr
        _ ≤ (C₁ + C₂) * (p : ℝ) ^ (-2 * σ₀) := by gcongr; linarith

private lemma summable_prime_rpow_neg_two {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    Summable fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ₀) :=
  (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Nat.Primes.coe_nat_injective

/-- The convergent Euler-product correction factor
`exp ((z / 2) * log (1 - 2 ^ (-s))) * ∏'_{p ≠ 2} ...` holomorphic on `1 / 2 < s.re`. -/
noncomputable def splitPrimeEulerCorrection (z s : ℂ) : ℂ :=
  Complex.exp ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-s))) *
    ∏' p : Nat.Primes, eulerCorrFactor z s p

/-- Definitional expansion of `splitPrimeEulerCorrection`. -/
theorem splitPrimeEulerCorrection_def (z s : ℂ) :
    splitPrimeEulerCorrection z s =
      Complex.exp ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-s))) *
        ∏' p : Nat.Primes,
          if (p : ℕ) = 2 then 1
          else if (p : ℕ) % 4 = 1 then
            (1 + z * (p : ℂ) ^ (-s)) * Complex.exp (z * Complex.log (1 - (p : ℂ) ^ (-s)))
          else
            Complex.exp ((z / 2) * Complex.log (1 - (p : ℂ) ^ (-2 * s))) := by
  rfl

/-- The holomorphic Selberg–Delange cofactor
`splitPrimeCofactor z s := exp ((z / 2) * logLFunctionChi4 s) * splitPrimeEulerCorrection z s`. -/
noncomputable def splitPrimeCofactor (z s : ℂ) : ℂ :=
  Complex.exp ((z / 2) * logLFunctionChi4 s) * splitPrimeEulerCorrection z s

/-- Definitional expansion of `splitPrimeCofactor`. -/
theorem splitPrimeCofactor_def (z s : ℂ) :
    splitPrimeCofactor z s =
      Complex.exp ((z / 2) * logLFunctionChi4 s) * splitPrimeEulerCorrection z s := by
  rfl

/-- Holomorphy of `splitPrimeEulerCorrection z` on `{s : ℂ | 1 / 2 < s.re}` for all `z : ℂ`. -/
theorem differentiableOn_splitPrimeEulerCorrection (z : ℂ) :
    DifferentiableOn ℂ (splitPrimeEulerCorrection z) {s : ℂ | 1 / 2 < s.re} := by
  let Ω : Set ℂ := {s : ℂ | 1 / 2 < s.re}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have htwo : DifferentiableOn ℂ
      (fun s : ℂ ↦ Complex.exp ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-s)))) Ω := by
    intro s hs
    have hslit : 1 - (2 : ℂ) ^ (-s) ∈ Complex.slitPlane :=
      one_sub_prime_cpow_neg_mem_slitPlane le_rfl (by linarith [show (1 / 2 : ℝ) < s.re from hs])
    have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (2 : ℂ) ^ (-w)) s :=
      (differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow (Or.inl (by norm_num)))
    exact (((hpow.clog hslit).const_mul (z / 2)).cexp).differentiableWithinAt
  have hu_diff : ∀ p : Nat.Primes, DifferentiableOn ℂ (fun s ↦ eulerCorrFactor z s p - 1) Ω := by
    intro p s hs
    have hs_pos : 0 < s.re := by linarith [show (1 / 2 : ℝ) < s.re from hs]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
    dsimp only [eulerCorrFactor]
    split_ifs
    · exact (differentiableWithinAt_const _).sub (differentiableWithinAt_const _)
    · have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (p : ℂ) ^ (-w)) s :=
        (differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow (Or.inl hp0))
      have hslit := one_sub_prime_cpow_neg_mem_slitPlane p.prop.two_le hs_pos
      have hfac1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + z * (p : ℂ) ^ (-w)) s :=
        (differentiableAt_const _).add
          ((differentiableAt_const _).mul ((differentiableAt_id.neg).const_cpow (Or.inl hp0)))
      have hfac2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (z * Complex.log (1 -
        (p : ℂ) ^ (-w)))) s :=
        ((hpow.clog hslit).const_mul z).cexp
      exact ((hfac1.mul hfac2).sub (differentiableAt_const _)).differentiableWithinAt
    · have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (p : ℂ) ^ (-2 * w)) s :=
        (differentiableAt_const _).sub
          (((differentiableAt_const (-2 : ℂ)).mul differentiableAt_id).const_cpow (Or.inl hp0))
      have hslit := one_sub_prime_cpow_neg_two_mem_slitPlane p.prop.two_le hs_pos
      exact ((((hpow.clog hslit).const_mul (z / 2)).cexp).sub
        (differentiableAt_const _)).differentiableWithinAt
  have htail : ∀ K ⊆ Ω, IsCompact K →
      SummableUniformlyOn (fun p s ↦ ‖eulerCorrFactor z s p - 1‖) K := by
    intro K hKΩ hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact TauCeti.summableUniformlyOn_empty _
    · obtain ⟨s₀, hs₀K, hs₀min⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
      have hσ₀ : 1 / 2 < s₀.re := hKΩ hs₀K
      obtain ⟨C, _, hC⟩ := norm_eulerCorrFactor_sub_one_le (norm_nonneg z) hσ₀
      refine (hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
        (tendstoUniformlyOn_tsum ((summable_prime_rpow_neg_two hσ₀).mul_left C)
          fun p s hs ↦ ?_)).summableUniformlyOn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hC z le_rfl s (hs₀min hs) p
  have hprod : DifferentiableOn ℂ (fun s ↦ ∏' p : Nat.Primes, eulerCorrFactor z s p) Ω := by
    simpa only [add_sub_cancel] using TauCeti.differentiableOn_tprod_one_add hΩ hu_diff htail
  exact (htwo.mul hprod).congr (fun _ _ ↦ rfl)

/-- Uniform boundedness of `splitPrimeEulerCorrection z s` on `3 / 4 ≤ s.re` for `‖z‖ ≤ R`. -/
theorem exists_norm_splitPrimeEulerCorrection_le {R : ℝ} (hR : 0 ≤ R) :
    ∃ M > 0, ∀ z : ℂ, ‖z‖ ≤ R → ∀ s : ℂ, 3 / 4 ≤ s.re →
      ‖splitPrimeEulerCorrection z s‖ ≤ M := by
  have h34 : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  obtain ⟨C, hC_nn, hC⟩ := norm_eulerCorrFactor_sub_one_le hR h34
  have h2_lt : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let B₂ : ℝ := ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 * (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ / 2 +
    (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let M₁ : ℝ := Real.exp ((R / 2) * B₂)
  let M₂ : ℝ := Real.exp (∑' p : Nat.Primes, C * (p : ℝ) ^ (-2 * (3 / 4 : ℝ)))
  refine ⟨M₁ * M₂, by positivity, fun z hz s hs ↦ ?_⟩
  have h2_norm : ‖(2 : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hre : (-s).re = -s.re := by simp
    rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos two_pos, hre]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2_lt1 : ‖(2 : ℂ) ^ (-s)‖ < 1 := h2_norm.trans_lt h2_lt
  have hlog2 : ‖Complex.log (1 - (2 : ℂ) ^ (-s))‖ ≤ B₂ := by
    have h1 := Complex.norm_log_one_add_le (z := -((2 : ℂ) ^ (-s))) (by simpa using h2_lt1)
    rw [← sub_eq_add_neg, norm_neg] at h1
    have hinv : (1 - ‖(2 : ℂ) ^ (-s)‖)⁻¹ ≤ (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ :=
      inv_anti₀ (sub_pos.mpr h2_lt) (by linarith)
    have hpow : ‖(2 : ℂ) ^ (-s)‖ ^ 2 ≤ ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2_norm 2
    dsimp only [B₂]
    calc ‖Complex.log (1 - (2 : ℂ) ^ (-s))‖
        ≤ ‖(2 : ℂ) ^ (-s)‖ ^ 2 * (1 - ‖(2 : ℂ) ^ (-s)‖)⁻¹ / 2 + ‖(2 : ℂ) ^ (-s)‖ := h1
      _ ≤ ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 * (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ / 2 +
          (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by gcongr
  have hfac1 : ‖Complex.exp ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-s)))‖ ≤ M₁ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-s))).re
        ≤ ‖(z / 2) * Complex.log (1 - (2 : ℂ) ^ (-s))‖ := Complex.re_le_norm _
      _ = ‖z‖ / 2 * ‖Complex.log (1 - (2 : ℂ) ^ (-s))‖ := by
          rw [norm_mul, norm_div, Complex.norm_ofNat]
      _ ≤ (R / 2) * B₂ := mul_le_mul (by linarith) hlog2 (norm_nonneg _) (by positivity)
  have hsum_u : Summable fun p : Nat.Primes ↦ ‖eulerCorrFactor z s p - 1‖ :=
    ((summable_prime_rpow_neg_two h34).mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (hC z hz s hs)
  have hfac2 : ‖∏' p : Nat.Primes, eulerCorrFactor z s p‖ ≤ M₂ := by
    have h1 := TauCeti.norm_tprod_one_add_le_exp_tsum hsum_u
    simp only [add_sub_cancel] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    exact hsum_u.tsum_le_tsum (hC z hz s hs) ((summable_prime_rpow_neg_two h34).mul_left C)
  rw [splitPrimeEulerCorrection, norm_mul]
  exact mul_le_mul hfac1 hfac2 (norm_nonneg _) (Real.exp_pos _).le

/-- Euler product (`HasProd` form) for `LSeries (splitPrimeOmegaSeq z) s` on `1 < s.re`. -/
theorem LSeries_splitPrimeOmegaSeq_eulerProduct_hasProd (z : ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ if (p : ℕ) % 4 = 1 then 1 + z * (p : ℂ) ^ (-s) else 1)
      (LSeries (splitPrimeOmegaSeq z) s) := by
  let f : ArithmeticFunction ℂ :=
    ⟨fun n ↦ LSeries.term (splitPrimeOmegaSeq z) s n, LSeries.term_zero (splitPrimeOmegaSeq z) s⟩
  have hf_mul : f.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨by simp [f], fun {m n} hm hn hmn ↦ ?_⟩
    simp only [f, ArithmeticFunction.coe_mk]
    rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn, splitPrimeOmegaSeq_mul_of_coprime z hmn, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, mul_div_mul_comm]
  have hf_sum : Summable (fun n ↦ ‖f n‖) := (lseriesSummable_splitPrimeOmegaSeq z hs).norm
  have hprod := hf_mul.eulerProduct_hasProd hf_sum
  have htsum : ∑' n : ℕ, f n = LSeries (splitPrimeOmegaSeq z) s := rfl
  rw [htsum] at hprod
  refine hprod.congr_fun fun p ↦ ?_
  have hzero : ∀ e : ℕ, e ∉ ({0, 1} : Finset ℕ) → f ((p : ℕ) ^ e) = 0 := by
    intro e he
    have he2 : 2 ≤ e := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he; omega
    simp only [f, ArithmeticFunction.coe_mk,
      LSeries.term_of_ne_zero (pow_ne_zero e p.prop.ne_zero),
      splitPrimeOmegaSeq_prime_pow_ge_two z p.prop he2, zero_div]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) hzero,
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [f, ArithmeticFunction.coe_mk, pow_zero, pow_one, LSeries.term_of_ne_zero one_ne_zero,
    LSeries.term_of_ne_zero p.prop.ne_zero, Nat.cast_one, Complex.one_cpow, div_one,
    splitPrimeOmegaSeq_one, splitPrimeOmegaSeq_prime z p.prop]
  by_cases hp4 : (p : ℕ) % 4 = 1
  · simp [hp4, div_eq_mul_inv, Complex.cpow_neg]
  · simp [hp4]

private lemma log_one_sub_add_log_one_add {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.log (1 - w) + Complex.log (1 + w) = Complex.log (1 - w ^ 2) := by
  have h1re : 0 < (1 - w).re := by
    have := (Complex.abs_re_le_norm w).trans_lt hw
    simp only [Complex.sub_re, Complex.one_re]; linarith [abs_lt.mp this]
  have h2re : 0 < (1 + w).re := by
    have := (Complex.abs_re_le_norm w).trans_lt hw
    simp only [Complex.add_re, Complex.one_re]; linarith [abs_lt.mp this]
  have h1ne : (1 - w) ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at h1re; linarith
  have h2ne : (1 + w) ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at h2re; linarith
  have harg1 : |(1 - w).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1re)
  have harg2 : |(1 + w).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2re)
  have hmem : (1 - w).arg + (1 + w).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have ha1 := abs_lt.mp harg1
    have ha2 := abs_lt.mp harg2
    exact ⟨by linarith, by linarith⟩
  rw [← (Complex.log_mul_eq_add_log_iff h1ne h2ne).mpr hmem,
    show (1 - w) * (1 + w) = 1 - w ^ 2 by ring]

/-- **Selberg–Delange Dirichlet series factorization**:
`LSeries (splitPrimeOmegaSeq z) s = zetaPow (z / 2) s * splitPrimeCofactor z s` for `1 < s.re`. -/
theorem LSeries_splitPrimeOmegaSeq_eq_zetaPow_mul_cofactor (z : ℂ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (splitPrimeOmegaSeq z) s = zetaPow (z / 2) s * splitPrimeCofactor z s := by
  have hzeta_prod :
      HasProd (fun p : Nat.Primes ↦ Complex.exp ((z / 2) * -Complex.log (1 - (p : ℂ) ^ (-s))))
        (zetaPow (z / 2) s) := by
    rw [zetaPow_eq_exp_mul_logRiemannZeta (z / 2) hs]
    exact ((Complex.hasSum_primes_neg_log_logRiemannZeta hs).mul_left (z / 2)).cexp
  have hchi4_summable :
      Summable fun p : Nat.Primes ↦ -Complex.log (1 - SumTwoSquares.chi4 p * (p : ℂ) ^ (-s)) := by
    have hnat : Summable fun n : ℕ ↦ (n : ℝ) ^ (-s.re) := Real.summable_nat_rpow.mpr (by linarith)
    have hpr : Summable fun p : Nat.Primes ↦ -SumTwoSquares.chi4 p * (p : ℂ) ^ (-s) := by
      refine (hnat.comp_injective Nat.Primes.coe_nat_injective).of_norm_bounded
        fun (p : Nat.Primes) ↦ ?_
      rw [norm_mul, norm_neg, norm_prime_cpow_neg_eq p s]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (SumTwoSquares.chi4.norm_le_one _)
    simpa only [sub_eq_add_neg, neg_mul] using
      (Complex.summable_log_one_add_of_summable hpr).neg
  have hchi4_hasSum :
      HasSum (fun p : Nat.Primes ↦ -Complex.log (1 - SumTwoSquares.chi4 p * (p : ℂ) ^ (-s)))
        (logLFunctionChi4 s) := by
    rw [logLFunctionChi4_eq_LSeries hs]
    have hfun : SumTwoSquares.chi4.eulerLogCoeff =
        fun n : ℕ ↦ SumTwoSquares.chi4 n * Λ n / Real.log n :=
      funext SumTwoSquares.chi4.eulerLogCoeff_apply
    rw [hfun, ← DirichletCharacter.eulerProduct_log_eq_LSeries SumTwoSquares.chi4 hs]
    exact hchi4_summable.hasSum
  have hchi4_prod :
      HasProd (fun p : Nat.Primes ↦
          Complex.exp ((z / 2) * -Complex.log (1 - SumTwoSquares.chi4 p * (p : ℂ) ^ (-s))))
        (Complex.exp ((z / 2) * logLFunctionChi4 s)) :=
    (hchi4_hasSum.mul_left (z / 2)).cexp
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have htwo_prod :
      HasProd (fun p : Nat.Primes ↦
          if p = p2 then Complex.exp ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-s))) else 1)
        (Complex.exp ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-s)))) :=
    hasProd_ite_eq p2 _
  have hs_half : 1 / 2 < s.re := by linarith
  obtain ⟨C, _, hC⟩ := norm_eulerCorrFactor_sub_one_le (norm_nonneg z) hs_half
  have hcorr_sum : Summable fun p : Nat.Primes ↦ eulerCorrFactor z s p - 1 :=
    ((summable_prime_rpow_neg_two hs_half).mul_left C).of_norm_bounded
      (fun p ↦ hC z le_rfl s le_rfl p)
  have hcorr_prod : HasProd (fun p : Nat.Primes ↦ eulerCorrFactor z s p)
      (∏' p : Nat.Primes, eulerCorrFactor z s p) := by
    have hm := Complex.multipliable_one_add_of_summable hcorr_sum
    simpa only [add_sub_cancel] using hm.hasProd
  have hprod_all := ((hzeta_prod.mul hchi4_prod).mul htwo_prod).mul hcorr_prod
  have hrhs :
      zetaPow (z / 2) s * Complex.exp ((z / 2) * logLFunctionChi4 s) *
          Complex.exp ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-s))) *
          ∏' p : Nat.Primes, eulerCorrFactor z s p =
        zetaPow (z / 2) s * splitPrimeCofactor z s := by
    rw [splitPrimeCofactor_def, splitPrimeEulerCorrection]
    ring
  rw [hrhs] at hprod_all
  have hfun_eq :
      (fun p : Nat.Primes ↦
        Complex.exp ((z / 2) * -Complex.log (1 - (p : ℂ) ^ (-s))) *
          Complex.exp ((z / 2) * -Complex.log (1 - SumTwoSquares.chi4 p * (p : ℂ) ^ (-s))) *
          (if p = p2 then Complex.exp ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-s))) else 1) *
          eulerCorrFactor z s p) =
      fun p : Nat.Primes ↦ if (p : ℕ) % 4 = 1 then 1 + z * (p : ℂ) ^ (-s) else 1 := by
    ext p
    by_cases hp2 : p = p2
    · subst hp2
      change Complex.exp ((z / 2) * -Complex.log (1 - (2 : ℂ) ^ (-s))) *
          Complex.exp ((z / 2) * -Complex.log (1 - SumTwoSquares.chi4 (2 : ℕ) * (2 : ℂ) ^ (-s))) *
          (if p2 = p2 then Complex.exp ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-s))) else 1) *
          eulerCorrFactor z s p2 =
        if (2 : ℕ) % 4 = 1 then 1 + z * (2 : ℂ) ^ (-s) else 1
      simp only [SumTwoSquares.chi4_apply_two, zero_mul, sub_zero, Complex.log_one, neg_zero,
        mul_zero, Complex.exp_zero, mul_one, ite_true, eulerCorrFactor,
        show (p2 : ℕ) = 2 from rfl]
      rw [← Complex.exp_add]
      have harg0 : (z / 2) * -Complex.log (1 - (2 : ℂ) ^ (-s)) +
          (z / 2) * Complex.log (1 - (2 : ℂ) ^ (-s)) = 0 := by ring
      rw [harg0, Complex.exp_zero]
      simp
    · have hpne2 : (p : ℕ) ≠ 2 := fun h ↦ hp2 (Subtype.ext h)
      have hchi : SumTwoSquares.chi4 (p : ℕ) = if (p : ℕ) % 4 = 1 then 1 else -1 := by
        rw [SumTwoSquares.chi4_apply_prime p.prop, ite_eq_right_iff.mpr (fun h ↦ absurd h hpne2)]
      dsimp only [eulerCorrFactor]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hpne2), hchi]
      by_cases hp4 : (p : ℕ) % 4 = 1
      · simp only [hp4, ite_true, one_mul, mul_one]
        rw [show ∀ a b c d : ℂ, a * b * (c * d) = (a * b * d) * c from fun _ _ _ _ ↦ by ring,
          ← Complex.exp_add, ← Complex.exp_add]
        have harg0 : ∀ x y : ℂ, (x / 2) * -y + (x / 2) * -y + x * y = 0 := fun _ _ ↦ by ring
        rw [harg0, Complex.exp_zero, one_mul]
      · simp only [hp4, ite_false, neg_one_mul, sub_neg_eq_add, mul_one]
        rw [← Complex.exp_add, ← Complex.exp_add]
        have hwnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
          rw [norm_prime_cpow_neg_eq]
          exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.prop.one_lt) (by linarith)
        have hlog2 := log_one_sub_add_log_one_add hwnorm
        have hsq : ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-2 * s) := by
          rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
        rw [hsq] at hlog2
        have harg0 : (z / 2) * -Complex.log (1 - (p : ℂ) ^ (-s)) +
            (z / 2) * -Complex.log (1 + (p : ℂ) ^ (-s)) +
            (z / 2) * Complex.log (1 - (p : ℂ) ^ (-2 * s)) = 0 := by
          rw [← hlog2]; ring
        rw [harg0, Complex.exp_zero]
  rw [hfun_eq] at hprod_all
  exact (LSeries_splitPrimeOmegaSeq_eulerProduct_hasProd z hs).unique hprod_all

/-- **Selberg–Delange `HasPropertyP` for `splitPrimeOmegaSeq z`**, uniformly for `‖z‖ ≤ R`. -/
theorem hasPropertyP_splitPrimeOmegaSeq {R : ℝ} (hR : 0 ≤ R) :
    ∃ c₀ M : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 4 ∧ 0 < M ∧
      ∀ z : ℂ, ‖z‖ ≤ R →
        HasPropertyP (splitPrimeOmegaSeq z) (splitPrimeCofactor z) (z / 2) c₀ (1 / 2) M := by
  obtain ⟨c₀, C₁, hc₀_pos, hc₀_le, hC₁_pos, hsub_dom, hC₁⟩ :=
    exists_norm_exp_half_mul_logLFunctionChi4_le hR
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_norm_splitPrimeEulerCorrection_le hR
  have hre34 : ∀ s ∈ selbergDelangeRegion c₀, (3 / 4 : ℝ) ≤ s.re := by
    intro s hs
    rw [mem_selbergDelangeRegion] at hs
    have hden : 1 ≤ 1 + max 0 (Real.log |s.im|) := by linarith [le_max_left 0 (Real.log |s.im|)]
    have hdiv : c₀ / (1 + max 0 (Real.log |s.im|)) ≤ 1 / 4 :=
      (div_le_self hc₀_pos.le hden).trans hc₀_le
    linarith
  refine ⟨c₀, C₁ * M₂, hc₀_pos, hc₀_le, mul_pos hC₁_pos hM₂_pos, fun z hz ↦ ?_⟩
  refine
    { hc₀ := hc₀_pos
      hδ₀ := by norm_num
      hδ₁ := by norm_num
      hM := (mul_pos hC₁_pos hM₂_pos).le
      hdiff := ?_
      hbound := ?_
      hmul := fun s hs ↦ LSeries_splitPrimeOmegaSeq_eq_zetaPow_mul_cofactor z hs }
  · have hd1 : DifferentiableOn ℂ (fun s ↦ Complex.exp ((z / 2) * logLFunctionChi4 s))
        (selbergDelangeRegion c₀) :=
      ((differentiableOn_logLFunctionChi4.mono hsub_dom).const_mul (z / 2)).cexp
    have hd2 : DifferentiableOn ℂ (splitPrimeEulerCorrection z) (selbergDelangeRegion c₀) :=
      (differentiableOn_splitPrimeEulerCorrection z).mono fun s hs ↦ by
        change 1 / 2 < s.re; linarith [hre34 s hs]
    exact (hd1.mul hd2).congr fun _ _ ↦ splitPrimeCofactor_def z _
  · intro s hs
    rw [splitPrimeCofactor_def, norm_mul]
    have h1 := hC₁ z hz s hs
    have h2 := hM₂ z hz s (hre34 s hs)
    have hexp : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hexp]
    calc ‖Complex.exp ((z / 2) * logLFunctionChi4 s)‖ * ‖splitPrimeEulerCorrection z s‖
        ≤ (C₁ * (1 + |s.im|) ^ (1 / 2 : ℝ)) * M₂ :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (C₁ * M₂) * (1 + |s.im|) ^ (1 / 2 : ℝ) := by ring

/-- Real-majorant companion to `hasPropertyP_splitPrimeOmegaSeq`. -/
theorem hasPropertyP_splitPrimeOmegaMajorant {R : ℝ} (hR : 0 ≤ R) :
    ∃ c₀ M : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 4 ∧ 0 < M ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ R →
        HasPropertyP (fun n ↦ (splitPrimeOmegaMajorant r n : ℂ))
          (splitPrimeCofactor (r : ℂ)) ((r : ℂ) / 2) c₀ (1 / 2) M := by
  obtain ⟨c₀, M, hc₀_pos, hc₀_le, hM_pos, hP⟩ := hasPropertyP_splitPrimeOmegaSeq hR
  refine ⟨c₀, M, hc₀_pos, hc₀_le, hM_pos, fun r hr0 hrR ↦ ?_⟩
  have hz : ‖(r : ℂ)‖ ≤ R := by simpa [Real.norm_of_nonneg hr0] using hrR
  simpa only [← funext (splitPrimeOmegaSeq_ofReal r)] using hP (r : ℂ) hz

/-! ### Part 4: Holomorphic Complex Profile `splitPrimeSelbergProfileComplex` and `μ_0` Identity -/

/-- Entire analytic continuation of the split-prime Sathe–Selberg leading profile `G_A(z)` to
`ℂ`: `(2 * Γ(z / 2 + 1))⁻¹ * (π / 8) ^ (z / 2) * ∏'_{p ≡ 1 (4)} (1 + z/p)(1 - p⁻¹)^z *
∏'_{p ≡ 3 (4)} (1 - p⁻²)^(z/2)`. -/
noncomputable def splitPrimeSelbergProfileComplex (z : ℂ) : ℂ :=
  (2 * Complex.Gamma (z / 2 + 1))⁻¹ * ((Real.pi / 8 : ℝ) : ℂ) ^ (z / 2) *
    (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1},
      (1 + z / (p : ℂ)) * Complex.exp (z * Complex.log (1 - (p : ℂ)⁻¹))) *
    (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3},
      Complex.exp ((z / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹)))

/-- Definitional expansion of `splitPrimeSelbergProfileComplex`. -/
theorem splitPrimeSelbergProfileComplex_def (z : ℂ) :
    splitPrimeSelbergProfileComplex z =
      (2 * Complex.Gamma (z / 2 + 1))⁻¹ * ((Real.pi / 8 : ℝ) : ℂ) ^ (z / 2) *
        (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1},
          (1 + z / (p : ℂ)) * Complex.exp (z * Complex.log (1 - (p : ℂ)⁻¹))) *
        (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3},
          Complex.exp ((z / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹))) := by
  rfl

/-- `splitPrimeSelbergProfileComplex` is entire (`Differentiable ℂ`). -/
theorem differentiable_splitPrimeSelbergProfileComplex :
    Differentiable ℂ splitPrimeSelbergProfileComplex := by
  have hgam : Differentiable ℂ (fun z : ℂ ↦ (2 * Complex.Gamma (z / 2 + 1))⁻¹) := by
    intro z
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (w / 2 + 1))⁻¹) z :=
      (Complex.differentiable_one_div_Gamma.comp ((differentiable_id.div_const 2).add_const 1)) z
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (2 : ℂ)⁻¹ * (Complex.Gamma (w / 2 + 1))⁻¹) z :=
      (differentiableAt_const (2 : ℂ)⁻¹).mul h1
    exact h2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [mul_inv_rev, mul_comm])
  have hpi : Differentiable ℂ (fun z : ℂ ↦ ((Real.pi / 8 : ℝ) : ℂ) ^ (z / 2)) :=
    (differentiable_id.div_const 2).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (div_ne_zero Real.pi_ne_zero (by norm_num))))
  have hp1_diff : ∀ p : {p : ℕ // p.Prime ∧ p % 4 = 1},
      DifferentiableOn ℂ (fun z : ℂ ↦
        (1 + z / (p : ℂ)) * Complex.exp (z * Complex.log (1 - (p : ℂ)⁻¹)) - 1) Set.univ :=
    fun p ↦ (((differentiable_const _).add (differentiable_id.div_const _)).mul
      ((differentiable_id.mul_const _).cexp)).sub_const 1 |>.differentiableOn
  have hp3_diff : ∀ p : {p : ℕ // p.Prime ∧ p % 4 = 3},
      DifferentiableOn ℂ (fun z : ℂ ↦
        Complex.exp ((z / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹)) - 1) Set.univ :=
    fun p ↦ (((differentiable_id.div_const 2).mul_const _).cexp.sub_const 1).differentiableOn
  have hp1_tail : ∀ K ⊆ (Set.univ : Set ℂ), IsCompact K →
      SummableUniformlyOn (fun (p : {p : ℕ // p.Prime ∧ p % 4 = 1}) z ↦
        ‖(1 + z / (p : ℂ)) * Complex.exp (z * Complex.log (1 - (p : ℂ)⁻¹)) - 1‖) K := by
    intro K _ hK
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact TauCeti.summableUniformlyOn_empty _
    · obtain ⟨R, hRbd⟩ := hK.isBounded.subset_ball (0 : ℂ)
      let R' : ℝ := max R 0
      obtain ⟨C, _, hC⟩ := norm_eulerCorrFactor_sub_one_le (σ₀ := 1) (le_max_right R 0)
        (by norm_num)
      have hsum : Summable fun p : {p : ℕ // p.Prime ∧ p % 4 = 1} ↦ C * (p.1 : ℝ) ^ (-2 : ℝ) :=
        ((Real.summable_nat_rpow.mpr (by norm_num)).comp_injective Subtype.val_injective).mul_left C
      refine (hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
        (tendstoUniformlyOn_tsum hsum fun p z hz ↦ ?_)).summableUniformlyOn
      have hzR : ‖z‖ ≤ R' := (mem_ball_zero_iff.mp (hRbd hz)).le.trans (le_max_left R 0)
      let hp_prime : Nat.Primes := ⟨p.1, p.2.1⟩
      have hpne2 : (hp_prime : ℕ) ≠ 2 := by change p.1 ≠ 2; have := p.2.2; omega
      have hp4 : (hp_prime : ℕ) % 4 = 1 := p.2.2
      have hval := hC z hzR 1 le_rfl hp_prime
      dsimp only [eulerCorrFactor] at hval
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpne2),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp4 h), Complex.cpow_neg_one] at hval
      dsimp only [hp_prime] at hval
      simpa [div_eq_mul_inv] using hval
  have hp3_tail : ∀ K ⊆ (Set.univ : Set ℂ), IsCompact K →
      SummableUniformlyOn (fun (p : {p : ℕ // p.Prime ∧ p % 4 = 3}) z ↦
        ‖Complex.exp ((z / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹)) - 1‖) K := by
    intro K _ hK
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact TauCeti.summableUniformlyOn_empty _
    · obtain ⟨R, hRbd⟩ := hK.isBounded.subset_ball (0 : ℂ)
      let R' : ℝ := max R 0
      obtain ⟨C, _, hC⟩ := norm_eulerCorrFactor_sub_one_le (σ₀ := 1) (le_max_right R 0)
        (by norm_num)
      have hsum : Summable fun p : {p : ℕ // p.Prime ∧ p % 4 = 3} ↦ C * (p.1 : ℝ) ^ (-2 : ℝ) :=
        ((Real.summable_nat_rpow.mpr (by norm_num)).comp_injective Subtype.val_injective).mul_left C
      refine (hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
        (tendstoUniformlyOn_tsum hsum fun p z hz ↦ ?_)).summableUniformlyOn
      have hzR : ‖z‖ ≤ R' := (mem_ball_zero_iff.mp (hRbd hz)).le.trans (le_max_left R 0)
      let hp_prime : Nat.Primes := ⟨p.1, p.2.1⟩
      have hpne2 : (hp_prime : ℕ) ≠ 2 := by change p.1 ≠ 2; have := p.2.2; omega
      have hp4 : (hp_prime : ℕ) % 4 ≠ 1 := by change p.1 % 4 ≠ 1; have := p.2.2; omega
      have hval := hC z hzR 1 le_rfl hp_prime
      dsimp only [eulerCorrFactor] at hval
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpne2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hp4)] at hval
      dsimp only [hp_prime] at hval
      have hpow2 : (p.1 : ℂ) ^ (-2 * (1 : ℂ)) = ((p.1 : ℂ) ^ 2)⁻¹ := by
        rw [mul_one, show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
          Complex.cpow_natCast]
      rw [hpow2] at hval
      simpa using hval
  have hp1 : Differentiable ℂ (fun z : ℂ ↦ ∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1},
      (1 + z / (p : ℂ)) * Complex.exp (z * Complex.log (1 - (p : ℂ)⁻¹))) := by
    rw [← differentiableOn_univ]
    simpa only [add_sub_cancel] using
      TauCeti.differentiableOn_tprod_one_add isOpen_univ hp1_diff hp1_tail
  have hp3 : Differentiable ℂ (fun z : ℂ ↦ ∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3},
      Complex.exp ((z / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹))) := by
    rw [← differentiableOn_univ]
    simpa only [add_sub_cancel] using
      TauCeti.differentiableOn_tprod_one_add isOpen_univ hp3_diff hp3_tail
  intro z
  exact ((((hgam z).mul (hpi z)).mul (hp1 z)).mul (hp3 z)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ (splitPrimeSelbergProfileComplex_def w).symm)

private lemma tprod_eulerCorrFactor_one_eq (z : ℂ) :
    ∏' p : Nat.Primes, eulerCorrFactor z 1 p =
      (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1},
        (1 + z / (p : ℂ)) * Complex.exp (z * Complex.log (1 - (p : ℂ)⁻¹))) *
      (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3},
        Complex.exp ((z / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹))) := by
  obtain ⟨C, _, hC⟩ :=
    norm_eulerCorrFactor_sub_one_le (norm_nonneg z) (by norm_num : (1 / 2 : ℝ) < 1)
  have hsum_all : Summable fun p : Nat.Primes ↦ eulerCorrFactor z 1 p - 1 :=
    ((summable_prime_rpow_neg_two (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C).of_norm_bounded
      (fun p ↦ hC z le_rfl 1 le_rfl p)
  let f₁ : Nat.Primes → ℂ := fun p ↦
    if (p : ℕ) % 4 = 1 then
      (1 + z / (p : ℂ)) * Complex.exp (z * Complex.log (1 - (p : ℂ)⁻¹))
    else 1
  let f₃ : Nat.Primes → ℂ := fun p ↦
    if (p : ℕ) % 4 = 3 then
      Complex.exp ((z / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹))
    else 1
  have hpow2 : ∀ p : Nat.Primes, (p : ℂ) ^ (-2 : ℂ) = ((p : ℂ) ^ 2)⁻¹ := fun p ↦ by
    rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  have hsplit_fun : (fun p : Nat.Primes ↦ eulerCorrFactor z 1 p) = fun p ↦ f₁ p * f₃ p := by
    ext p
    dsimp only [eulerCorrFactor, f₁, f₃]
    by_cases hp2 : (p : ℕ) = 2
    · simp [hp2]
    · have hodd := p.prop.eq_two_or_odd.resolve_left hp2
      by_cases hp4 : (p : ℕ) % 4 = 1
      · simp [hp2, hp4, Complex.cpow_neg_one, div_eq_mul_inv]
      · have hp3 : (p : ℕ) % 4 = 3 := by omega
        simp [hp2, hp3, hpow2 p]
  have hf₁_mul : Multipliable f₁ := by
    have hsum₁ : Summable fun p : Nat.Primes ↦ f₁ p - 1 := by
      refine hsum_all.norm.of_norm_bounded fun p ↦ ?_
      dsimp only [f₁, eulerCorrFactor]
      by_cases hp2 : (p : ℕ) = 2
      · simp [hp2]
      · by_cases hp4 : (p : ℕ) % 4 = 1
        · simp [hp2, hp4, Complex.cpow_neg_one, div_eq_mul_inv]
        · simp [hp4]
    have hfun : (fun p : Nat.Primes ↦ 1 + (f₁ p - 1)) = f₁ :=
      funext fun p ↦ add_sub_cancel 1 (f₁ p)
    exact hfun ▸ Complex.multipliable_one_add_of_summable hsum₁
  have hf₃_mul : Multipliable f₃ := by
    have hsum₃ : Summable fun p : Nat.Primes ↦ f₃ p - 1 := by
      refine hsum_all.norm.of_norm_bounded fun p ↦ ?_
      dsimp only [f₃, eulerCorrFactor]
      by_cases hp2 : (p : ℕ) = 2
      · simp [hp2]
      · by_cases hp4 : (p : ℕ) % 4 = 1
        · simp [hp4]
        · have hp3 : (p : ℕ) % 4 = 3 := by
            have := p.prop.eq_two_or_odd.resolve_left hp2; omega
          simp [hp2, hp3, hpow2 p]
    have hfun : (fun p : Nat.Primes ↦ 1 + (f₃ p - 1)) = f₃ :=
      funext fun p ↦ add_sub_cancel 1 (f₃ p)
    exact hfun ▸ Complex.multipliable_one_add_of_summable hsum₃
  let g₁ : {p : ℕ // p.Prime ∧ p % 4 = 1} → Nat.Primes := fun p ↦ ⟨p.1, p.2.1⟩
  have hg₁ : Function.Injective g₁ :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)
  have hsupp₁ : Function.mulSupport f₁ ⊆ Set.range g₁ := by
    intro p hp
    have hp4 : (p : ℕ) % 4 = 1 := by
      by_contra hne
      exact hp (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    exact ⟨⟨p.1, p.2, hp4⟩, rfl⟩
  have hprod₁ : ∏' p : Nat.Primes, f₁ p =
      ∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1},
        (1 + z / (p : ℂ)) * Complex.exp (z * Complex.log (1 - (p : ℂ)⁻¹)) := by
    rw [← hg₁.tprod_eq hsupp₁]
    refine tprod_congr fun p ↦ ?_
    simp [f₁, g₁, p.2.2]
  let g₃ : {p : ℕ // p.Prime ∧ p % 4 = 3} → Nat.Primes := fun p ↦ ⟨p.1, p.2.1⟩
  have hg₃ : Function.Injective g₃ :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)
  have hsupp₃ : Function.mulSupport f₃ ⊆ Set.range g₃ := by
    intro p hp
    have hp4 : (p : ℕ) % 4 = 3 := by
      by_contra hne
      exact hp (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    exact ⟨⟨p.1, p.2, hp4⟩, rfl⟩
  have hprod₃ : ∏' p : Nat.Primes, f₃ p =
      ∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3},
        Complex.exp ((z / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹)) := by
    rw [← hg₃.tprod_eq hsupp₃]
    refine tprod_congr fun p ↦ ?_
    simp [f₃, g₃, p.2.2]
  rw [hsplit_fun, hf₁_mul.tprod_mul hf₃_mul, hprod₁, hprod₃]

/-- Exact evaluation `selbergDelangeMu (splitPrimeCofactor z) (z / 2) 0 =
z * splitPrimeSelbergProfileComplex z` for all `z : ℂ`. -/
theorem selbergDelangeMu_splitPrimeCofactor_zero (z : ℂ) :
    selbergDelangeMu (splitPrimeCofactor z) (z / 2) 0 = z * splitPrimeSelbergProfileComplex z := by
  rw [selbergDelangeMu_zero, div_eq_mul_inv, mul_comm (splitPrimeCofactor z 1),
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z / 2), splitPrimeCofactor_def,
    splitPrimeEulerCorrection, logLFunctionChi4_one, tprod_eulerCorrFactor_one_eq z,
    splitPrimeSelbergProfileComplex_def]
  have hgamma : (z / 2) * (Complex.Gamma (z / 2 + 1))⁻¹ =
      z * (2 * Complex.Gamma (z / 2 + 1))⁻¹ := by rw [mul_inv]; ring
  have hpi : Complex.exp ((z / 2) * (Real.log (Real.pi / 4) : ℂ)) *
      Complex.exp ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-(1 : ℂ)))) =
      ((Real.pi / 8 : ℝ) : ℂ) ^ (z / 2) := by
    have h12 : (1 - (2 : ℂ) ^ (-(1 : ℂ))) = ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.cpow_neg_one]; norm_num
    rw [h12, ← Complex.ofReal_log (by norm_num), ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
      ← Real.log_mul (div_ne_zero Real.pi_ne_zero (by norm_num)) (by norm_num),
      show (Real.pi / 4) * (1 / 2 : ℝ) = Real.pi / 8 by ring,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr
        (div_ne_zero Real.pi_ne_zero (by norm_num))),
      ← Complex.ofReal_log (div_pos Real.pi_pos (by norm_num)).le, mul_comm (z / 2)]
  calc z / 2 * (Complex.Gamma (z / 2 + 1))⁻¹ *
        (Complex.exp ((z / 2) * (Real.log (Real.pi / 4) : ℂ)) *
          (Complex.exp ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-(1 : ℂ)))) *
            ((∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1},
                (1 + z / (p : ℂ)) * Complex.exp (z * Complex.log (1 - (p : ℂ)⁻¹))) *
              (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3},
                Complex.exp ((z / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹))))))
      = (z / 2 * (Complex.Gamma (z / 2 + 1))⁻¹) *
          (Complex.exp ((z / 2) * (Real.log (Real.pi / 4) : ℂ)) *
            Complex.exp ((z / 2) * Complex.log (1 - (2 : ℂ) ^ (-(1 : ℂ))))) *
          (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1},
            (1 + z / (p : ℂ)) * Complex.exp (z * Complex.log (1 - (p : ℂ)⁻¹))) *
          (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3},
            Complex.exp ((z / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹))) := by ring
    _ = z * ((2 * Complex.Gamma (z / 2 + 1))⁻¹ * ((Real.pi / 8 : ℝ) : ℂ) ^ (z / 2) *
          (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1},
            (1 + z / (p : ℂ)) * Complex.exp (z * Complex.log (1 - (p : ℂ)⁻¹))) *
          (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3},
            Complex.exp ((z / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹)))) := by
        rw [hgamma, hpi]; ring

end PaperLib.AnalyticNumberTheory

end
