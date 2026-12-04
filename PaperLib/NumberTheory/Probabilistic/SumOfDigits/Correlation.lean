module

public import PaperLib.Data.Nat.CusickConjecture
public import PaperLib.NumberTheory.Probabilistic.SumOfDigits.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Binary Digit-Sum Correlations, Asymptotic Density Measures, and Cusick's Conjecture

This module develops the correlation theory of the binary sum-of-digits (Hamming-weight) function
`Nat.popcount` from `PaperLib.Data.Nat.Popcount` (Bésineau 1972; Cusick 1999;
Drmota–Kauers–Spiegelhofer 2016): level sets `PaperLib.Nat.binaryDigitDiffSet` of shifted
digit-sum differences $s(n + t) - s(n) = d$, the recursively defined asymptotic density
`PaperLib.Nat.sumOfDigitsDensity`, the unconditional Bésineau existence theorem
`PaperLib.Nat.hasAsymptoticDensity_binaryDigitDiffSet`, the induced probability mass function
`PaperLib.Nat.sumOfDigitsMeasure` on $\mathbb{Z}$ with vanishing mean and explicit variance at
$t = 1$, and the measure-theoretic bridge to `Nat.cusickSet`, `Nat.cusickDensity`, and
`Nat.CusickConjecture` from `PaperLib.Data.Nat.CusickConjecture` together with unconditional base
cases and sharpness witnesses.

## Main declarations

* `PaperLib.Nat.binaryDigitDiffSet`, `PaperLib.Nat.binaryDigitDiffSet_def`,
  `PaperLib.Nat.mem_binaryDigitDiffSet_iff`, `PaperLib.Nat.binaryDigitDiffSet_zero`,
  `PaperLib.Nat.binaryDigitDiffSet_one`, `PaperLib.Nat.binaryDigitDiffSet_two_mul`,
  `PaperLib.Nat.binaryDigitDiffSet_two_mul_add_one`,
  `PaperLib.Nat.binaryDigitDiffSet_eq_empty_of_lt`: level sets
  $\{n \in \mathbb{N} \mid s(n + t) - s(n) = d\}$, base evaluations, even/odd splitting, and
  vanishing above $s(t)$.
* `PaperLib.Nat.sumOfDigitsDensity`, `PaperLib.Nat.sumOfDigitsDensity_zero`,
  `PaperLib.Nat.sumOfDigitsDensity_one`, `PaperLib.Nat.sumOfDigitsDensity_two_mul`,
  `PaperLib.Nat.sumOfDigitsDensity_two_mul_add_one`,
  `PaperLib.Nat.sumOfDigitsDensity_two_pow_mul`, `PaperLib.Nat.sumOfDigitsDensity_nonneg`,
  `PaperLib.Nat.sumOfDigitsDensity_eq_zero_of_lt`, `PaperLib.Nat.sumOfDigitsDensity_le_one`:
  recursive correlation density $\gamma_t(d)$, dyadic recurrences, nonnegativity, and upper
  vanishing above $s(t)$.
* `PaperLib.Nat.hasAsymptoticDensity_binaryDigitDiffSet`: unconditional existence of the
  asymptotic natural density $\delta(\{n \in \mathbb{N} \mid s(n + t) - s(n) = d\}) = \gamma_t(d)$.
* `PaperLib.Nat.hasSum_sumOfDigitsDensity`, `PaperLib.Nat.summable_sumOfDigitsDensity_natCast`,
  `PaperLib.Nat.tsum_sumOfDigitsDensity_natCast_eq_sum`, `PaperLib.Nat.sumOfDigitsMeasure`,
  `PaperLib.Nat.sumOfDigitsMeasure_apply`, `PaperLib.Nat.toReal_sumOfDigitsMeasure_apply`,
  `PaperLib.Nat.sumOfDigitsMeasure_zero`, `PaperLib.Nat.sumOfDigitsMeasure_one`,
  `PaperLib.Nat.sumOfDigitsMeasure_two_mul`, `PaperLib.Nat.sumOfDigitsMeasure_two_mul_add_one`,
  `PaperLib.Nat.sumOfDigitsMeasure_two_pow_mul`: the probability mass function
  $\mu_t \in \mathrm{PMF}(\mathbb{Z})$ and its recurrences.
* `PaperLib.Nat.integrable_sq_intCast_sumOfDigitsMeasure`,
  `PaperLib.Nat.integrable_intCast_sumOfDigitsMeasure`,
  `PaperLib.Nat.integral_intCast_sumOfDigitsMeasure`,
  `PaperLib.Nat.integral_sq_intCast_sumOfDigitsMeasure_one`,
  `PaperLib.Nat.variance_intCast_sumOfDigitsMeasure_one`,
  `PaperLib.Nat.toMeasure_nonneg_sumOfDigitsMeasure`,
  `PaperLib.Nat.measureReal_nonneg_sumOfDigitsMeasure`,
  `PaperLib.Nat.measureReal_nonneg_sumOfDigitsMeasure_eq_sum`,
  `PaperLib.Nat.hasAsymptoticDensity_cusickSet_sumOfDigitsMeasure`,
  `PaperLib.Nat.measureReal_nonneg_sumOfDigitsMeasure_eq_cusickDensity`: first and second moment
  integrability, vanishing mean $\mathbb{E}[X_t] = 0$, unit-shift second moment and variance
  $\mathrm{Var}[X_1] = 2$, and the tail-mass identification with `Nat.cusickDensity`.
* `PaperLib.Nat.cusickConjecture_iff_measureReal`,
  `PaperLib.Nat.cusickConjecture_iff_tsum_sumOfDigitsDensity`,
  `PaperLib.Nat.cusickConjecture_iff_odd_sumOfDigitsMeasure`,
  `PaperLib.Nat.half_lt_measureReal_sumOfDigitsMeasure_of_cusickConjecture`,
  `PaperLib.Nat.measureReal_nonneg_sumOfDigitsMeasure_zero`,
  `PaperLib.Nat.measureReal_nonneg_sumOfDigitsMeasure_one`,
  `PaperLib.Nat.measureReal_nonneg_sumOfDigitsMeasure_three`,
  `PaperLib.Nat.measureReal_nonneg_sumOfDigitsMeasure_two_pow`,
  `PaperLib.Nat.measureReal_pos_sumOfDigitsMeasure_one`: measure-theoretic characterizations of
  `Nat.CusickConjecture`, unconditional base cases ($t = 0, 1, 3, 2^k$), and strict-threshold
  sharpness at $t = 1$.

## References

* J. Bésineau, *Indépendance statistique d'ensembles liés à la fonction "somme des chiffres"*,
  Acta Arith. 20 (1972), 401–416, `doi:10.4064/aa-20-4-401-416`.
* H. Delange, *Sur la fonction sommatoire de la fonction somme des chiffres*, Enseign. Math. 21
  (1975), 31–47, `doi:10.5169/seals-47328`.
* M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*, Springer, 1997,
  `doi:10.1007/bfb0093404`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  `doi:10.1017/cbo9780511546563`.
* M. Drmota, M. Kauers, and L. Spiegelhofer, *On a Conjecture of Cusick Concerning the Sum of
  Digits of $n$ and $n + t$*, SIAM J. Discrete Math. (2016), `doi:10.1137/15m1041857`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Nat
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.Nat

/-! ### 1. Shifted Digit-Sum Difference Level Sets -/

/-- The level set $\{n \in \mathbb{N} \mid s(n + t) - s(n) = d\}$ of natural numbers whose
base-$2$ digit sum `Nat.popcount` changes by $d \in \mathbb{Z}$ under a shift by $t \in \mathbb{N}$.
-/
def binaryDigitDiffSet (t : ℕ) (d : ℤ) : Set ℕ :=
  {n : ℕ | ((n + t).popcount : ℤ) - n.popcount = d}

/-- Definitional equality for `PaperLib.Nat.binaryDigitDiffSet`. -/
lemma binaryDigitDiffSet_def (t : ℕ) (d : ℤ) :
    binaryDigitDiffSet t d = {n : ℕ | ((n + t).popcount : ℤ) - n.popcount = d} := by
  rw [binaryDigitDiffSet]

/-- Membership characterization for `PaperLib.Nat.binaryDigitDiffSet`. -/
@[simp, grind =]
lemma mem_binaryDigitDiffSet_iff {t : ℕ} {d : ℤ} {n : ℕ} :
    n ∈ binaryDigitDiffSet t d ↔ ((n + t).popcount : ℤ) - n.popcount = d := by
  rw [binaryDigitDiffSet_def]; rfl

/-- At shift $t = 0$, the level set `PaperLib.Nat.binaryDigitDiffSet 0 d` is $\mathbb{N}$ when
$d = 0$ and empty otherwise. -/
theorem binaryDigitDiffSet_zero (d : ℤ) :
    binaryDigitDiffSet 0 d = if d = 0 then Set.univ else ∅ := by
  ext n
  rw [mem_binaryDigitDiffSet_iff, add_zero, sub_self]
  split_ifs with hd <;> simp [eq_comm, hd]

/-- At shift $t = 1$, the level set `PaperLib.Nat.binaryDigitDiffSet 1 d` is the congruence class
$\{n \in \mathbb{N} \mid n \bmod 2^{2 - d} = 2^{1 - d} - 1\}$ when $d \le 1$, and empty when
$1 < d$. -/
theorem binaryDigitDiffSet_one (d : ℤ) :
    binaryDigitDiffSet 1 d =
      if d ≤ 1 then {n : ℕ | n % 2 ^ (2 - d).toNat = 2 ^ (1 - d).toNat - 1} else ∅ := by
  ext n
  split_ifs with hd
  · change ((n + 1).popcount : ℤ) - n.popcount = d ↔ _
    rw [← binaryDigitDiffSucc_def, binaryDigitDiffSucc_eq_iff' hd]
    rfl
  · have hlt : 1 < d := by omega
    change ((n + 1).popcount : ℤ) - n.popcount = d ↔ False
    rw [← binaryDigitDiffSucc_def]
    exact iff_false_intro (binaryDigitDiffSucc_ne_of_one_lt hlt)

private lemma mem_even_odd_union_two_mul (A B : Set ℕ) (m : ℕ) :
    2 * m ∈ (fun k ↦ 2 * k) '' A ∪ (fun k ↦ 2 * k + 1) '' B ↔ m ∈ A := by
  simp only [Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨k, hk, hkm⟩ | ⟨k, _, hkm⟩)
    · have : k = m := by omega
      rwa [← this]
    · omega
  · exact fun hm ↦ Or.inl ⟨m, hm, rfl⟩

private lemma mem_even_odd_union_two_mul_add_one (A B : Set ℕ) (m : ℕ) :
    2 * m + 1 ∈ (fun k ↦ 2 * k) '' A ∪ (fun k ↦ 2 * k + 1) '' B ↔ m ∈ B := by
  simp only [Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨k, _, hkm⟩ | ⟨k, hk, hkm⟩)
    · omega
    · have : k = m := by omega
      rwa [← this]
  · exact fun hm ↦ Or.inr ⟨m, hm, rfl⟩

/-- Even-shift splitting of `PaperLib.Nat.binaryDigitDiffSet`: for all $t \in \mathbb{N}$ and
$d \in \mathbb{Z}$, `binaryDigitDiffSet (2 * t) d` splits by parity into the doubles and
odd-successors of `binaryDigitDiffSet t d`. -/
theorem binaryDigitDiffSet_two_mul (t : ℕ) (d : ℤ) :
    binaryDigitDiffSet (2 * t) d =
      (fun m ↦ 2 * m) '' binaryDigitDiffSet t d ∪
        (fun m ↦ 2 * m + 1) '' binaryDigitDiffSet t d := by
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [mem_even_odd_union_two_mul, mem_binaryDigitDiffSet_iff, mem_binaryDigitDiffSet_iff,
      show 2 * m + 2 * t = 2 * (m + t) by omega, Nat.popcount_two_mul, Nat.popcount_two_mul]
  · rw [mem_even_odd_union_two_mul_add_one, mem_binaryDigitDiffSet_iff,
      mem_binaryDigitDiffSet_iff, show 2 * m + 1 + 2 * t = 2 * (m + t) + 1 by omega,
      Nat.popcount_two_mul_add_one, Nat.popcount_two_mul_add_one]
    push_cast
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Odd-shift splitting of `PaperLib.Nat.binaryDigitDiffSet`: for all $t \in \mathbb{N}$ and
$d \in \mathbb{Z}$, `binaryDigitDiffSet (2 * t + 1) d` splits into doubles of
`binaryDigitDiffSet t (d - 1)` and odd-successors of `binaryDigitDiffSet (t + 1) (d + 1)`. -/
theorem binaryDigitDiffSet_two_mul_add_one (t : ℕ) (d : ℤ) :
    binaryDigitDiffSet (2 * t + 1) d =
      (fun m ↦ 2 * m) '' binaryDigitDiffSet t (d - 1) ∪
        (fun m ↦ 2 * m + 1) '' binaryDigitDiffSet (t + 1) (d + 1) := by
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [mem_even_odd_union_two_mul, mem_binaryDigitDiffSet_iff, mem_binaryDigitDiffSet_iff,
      show 2 * m + (2 * t + 1) = 2 * (m + t) + 1 by omega,
      Nat.popcount_two_mul_add_one, Nat.popcount_two_mul]
    push_cast
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · rw [mem_even_odd_union_two_mul_add_one, mem_binaryDigitDiffSet_iff,
      mem_binaryDigitDiffSet_iff, show 2 * m + 1 + (2 * t + 1) = 2 * (m + (t + 1)) by omega,
      Nat.popcount_two_mul, Nat.popcount_two_mul_add_one]
    push_cast
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Upper vanishing of `PaperLib.Nat.binaryDigitDiffSet`: if $s(t) < d$, then no natural number
$n$ satisfies $s(n + t) - s(n) = d$. -/
theorem binaryDigitDiffSet_eq_empty_of_lt {t : ℕ} {d : ℤ}
    (hd : (t.popcount : ℤ) < d) : binaryDigitDiffSet t d = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro n hn
  rw [mem_binaryDigitDiffSet_iff] at hn
  have hle : ((n + t).popcount : ℤ) ≤ n.popcount + t.popcount := by
    exact_mod_cast Nat.popcount_add_le n t
  omega

/-! ### 2. Recursive Asymptotic Correlation Density -/

/-- Recursive asymptotic density $\gamma_t(d) \in \mathbb{R}$ of the shifted digit-sum level set
$\{n \in \mathbb{N} \mid s(n + t) - s(n) = d\}$, satisfying $\gamma_0(d) = \mathbf{1}_{d = 0}$,
$\gamma_1(d) = 2^{d - 2} \mathbf{1}_{d \le 1}$, $\gamma_{2u}(d) = \gamma_u(d)$, and
$\gamma_{2u + 1}(d) = \tfrac{1}{2}(\gamma_u(d - 1) + \gamma_{u + 1}(d + 1))$. -/
noncomputable def sumOfDigitsDensity : ℕ → ℤ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | 1, d => if d ≤ 1 then (2 : ℝ) ^ (d - 2) else 0
  | t + 2, d =>
    if (t + 2) % 2 = 0 then
      sumOfDigitsDensity ((t + 2) / 2) d
    else
      (sumOfDigitsDensity ((t + 2) / 2) (d - 1) +
        sumOfDigitsDensity ((t + 2) / 2 + 1) (d + 1)) / 2
termination_by t _ => t
decreasing_by all_goals omega

/-- Base evaluation of `PaperLib.Nat.sumOfDigitsDensity` at $t = 0$:
$\gamma_0(d) = \mathbf{1}_{d = 0}$. -/
@[simp, grind =]
theorem sumOfDigitsDensity_zero (d : ℤ) :
    sumOfDigitsDensity 0 d = if d = 0 then 1 else 0 := by
  simp [sumOfDigitsDensity]

/-- Base evaluation of `PaperLib.Nat.sumOfDigitsDensity` at $t = 1$:
$\gamma_1(d) = 2^{d - 2} \mathbf{1}_{d \le 1}$. -/
@[simp, grind =]
theorem sumOfDigitsDensity_one (d : ℤ) :
    sumOfDigitsDensity 1 d = if d ≤ 1 then (2 : ℝ) ^ (d - 2) else 0 := by
  simp [sumOfDigitsDensity]

/-- Even-shift invariance of `PaperLib.Nat.sumOfDigitsDensity`: $\gamma_{2t}(d) = \gamma_t(d)$
for all $t \in \mathbb{N}$ and $d \in \mathbb{Z}$. -/
@[simp, grind =]
theorem sumOfDigitsDensity_two_mul (t : ℕ) (d : ℤ) :
    sumOfDigitsDensity (2 * t) d = sumOfDigitsDensity t d := by
  rcases t with _ | k
  · simp
  · rw [show 2 * (k + 1) = (2 * k) + 2 by omega, sumOfDigitsDensity]
    have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
    split_ifs with hmod
    · rw [hdiv]
    · omega

/-- Odd-shift recurrence of `PaperLib.Nat.sumOfDigitsDensity`:
$\gamma_{2t + 1}(d) = \frac{\gamma_t(d - 1) + \gamma_{t + 1}(d + 1)}{2}$ for all
$t \in \mathbb{N}$ and $d \in \mathbb{Z}$. -/
@[simp, grind =]
theorem sumOfDigitsDensity_two_mul_add_one (t : ℕ) (d : ℤ) :
    sumOfDigitsDensity (2 * t + 1) d =
      (sumOfDigitsDensity t (d - 1) + sumOfDigitsDensity (t + 1) (d + 1)) / 2 := by
  rcases t with _ | k
  · simp only [Nat.mul_zero, Nat.zero_add, sumOfDigitsDensity_one, sumOfDigitsDensity_zero]
    rcases lt_trichotomy d 1 with hlt | rfl | hgt
    · have hpow : (2 : ℝ) ^ (d + 1 - 2) = (2 : ℝ) ^ (d - 2) * 2 := by
        rw [show d + 1 - 2 = (d - 2) + 1 by omega, zpow_add_one₀ (by norm_num)]
      split_ifs <;> first | omega | (rw [hpow]; ring)
    · norm_num
    · split_ifs <;> first | omega | norm_num
  · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, sumOfDigitsDensity]
    have hdiv : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    split_ifs with hmod
    · omega
    · rw [hdiv]

/-- Dyadic-scaling invariance of `PaperLib.Nat.sumOfDigitsDensity`:
$\gamma_{2^k t}(d) = \gamma_t(d)$ for all $k, t \in \mathbb{N}$ and $d \in \mathbb{Z}$. -/
theorem sumOfDigitsDensity_two_pow_mul (k t : ℕ) (d : ℤ) :
    sumOfDigitsDensity (2 ^ k * t) d = sumOfDigitsDensity t d := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, sumOfDigitsDensity_two_mul, ih]

/-- Nonnegativity of `PaperLib.Nat.sumOfDigitsDensity`: $0 \le \gamma_t(d)$ for all
$t \in \mathbb{N}$ and $d \in \mathbb{Z}$. -/
theorem sumOfDigitsDensity_nonneg (t : ℕ) (d : ℤ) : 0 ≤ sumOfDigitsDensity t d := by
  induction t using Nat.strong_induction_on generalizing d with
  | ind t ih =>
    rcases t with _ | _ | k
    · rw [sumOfDigitsDensity_zero]; split_ifs <;> norm_num
    · rw [sumOfDigitsDensity_one]; split_ifs <;> positivity
    · rcases Nat.even_or_odd' (k + 2) with ⟨u, hu | hu⟩
      · rw [hu, sumOfDigitsDensity_two_mul]; exact ih u (by omega) d
      · rw [hu, sumOfDigitsDensity_two_mul_add_one]
        have h1 := ih u (by omega) (d - 1)
        have h2 := ih (u + 1) (by omega) (d + 1)
        linarith

/-- Vanishing of `PaperLib.Nat.sumOfDigitsDensity` above $s(t)$: if $s(t) < d$, then
$\gamma_t(d) = 0$. -/
theorem sumOfDigitsDensity_eq_zero_of_lt {t : ℕ} {d : ℤ}
    (hd : (t.popcount : ℤ) < d) : sumOfDigitsDensity t d = 0 := by
  induction t using Nat.strong_induction_on generalizing d with
  | ind t ih =>
    rcases t with _ | _ | k
    · rw [Nat.popcount_zero] at hd
      rw [sumOfDigitsDensity_zero]; split_ifs <;> first | omega | rfl
    · rw [Nat.popcount_one] at hd
      rw [sumOfDigitsDensity_one]; split_ifs <;> first | omega | rfl
    · rcases Nat.even_or_odd' (k + 2) with ⟨u, hu | hu⟩
      · rw [hu] at hd ⊢
        rw [Nat.popcount_two_mul] at hd
        rw [sumOfDigitsDensity_two_mul]
        exact ih u (by omega) hd
      · rw [hu] at hd ⊢
        rw [Nat.popcount_two_mul_add_one] at hd
        rw [sumOfDigitsDensity_two_mul_add_one]
        have hle : ((u + 1).popcount : ℤ) ≤ u.popcount + 1 := by
          have h := Nat.popcount_add_le u 1
          rw [Nat.popcount_one] at h
          exact_mod_cast h
        rw [ih u (by omega) (by omega), ih (u + 1) (by omega) (by omega)]
        ring

/-! ### 3. Existence of Asymptotic Natural Density -/

private lemma natInitialCount_even_odd_union (A B : Set ℕ) (n : ℕ) :
    ProbabilityTheory.natInitialCount
        ((fun m ↦ 2 * m) '' A ∪ (fun m ↦ 2 * m + 1) '' B) n =
      ProbabilityTheory.natInitialCount A ((n + 1) / 2) +
        ProbabilityTheory.natInitialCount B (n / 2) := by
  classical
  let S : Set ℕ := (fun m ↦ 2 * m) '' A ∪ (fun m ↦ 2 * m + 1) '' B
  let E : Finset ℕ := ((Finset.range ((n + 1) / 2)).filter (· ∈ A)).image (fun m ↦ 2 * m)
  let O : Finset ℕ := ((Finset.range (n / 2)).filter (· ∈ B)).image (fun m ↦ 2 * m + 1)
  have hpart : (Finset.range n).filter (· ∈ S) = E ∪ O := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image, E, O, S,
      Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hkn, ⟨m, hmA, rfl⟩ | ⟨m, hmB, rfl⟩⟩
      · exact Or.inl ⟨m, ⟨by omega, hmA⟩, rfl⟩
      · exact Or.inr ⟨m, ⟨by omega, hmB⟩, rfl⟩
    · rintro (⟨m, ⟨hm, hmA⟩, rfl⟩ | ⟨m, ⟨hm, hmB⟩, rfl⟩)
      · exact ⟨by omega, Or.inl ⟨m, hmA, rfl⟩⟩
      · exact ⟨by omega, Or.inr ⟨m, hmB, rfl⟩⟩
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro k hkE hkO
    simp only [Finset.mem_image, E, O] at hkE hkO
    obtain ⟨m₁, -, hm1⟩ := hkE
    obtain ⟨m₂, -, hm2⟩ := hkO
    omega
  rw [ProbabilityTheory.natInitialCount_eq_card_filter, hpart,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
    ← ProbabilityTheory.natInitialCount_eq_card_filter,
    ← ProbabilityTheory.natInitialCount_eq_card_filter]

private lemma tendsto_half_ceil_div :
    Tendsto (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hhi : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / (2 * (n : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / (n : ℝ))) atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_const_div_atTop_nhds_zero_nat 1)
    simpa [mul_zero, add_zero, div_eq_mul_inv, mul_comm] using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
    rw [div_le_div_iff₀ (by norm_num) hn_pos]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * ((n + 1) / 2) ≤ n + 1)
    have hdiv : (1 / 2 : ℝ) + 1 / (2 * (n : ℝ)) = ((n : ℝ) + 1) / (2 * (n : ℝ)) := by
      field_simp
    rw [hdiv, div_le_div_iff₀ hn_pos (by positivity)]
    nlinarith

private lemma tendsto_half_floor_div :
    Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hlo : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (2 * (n : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / (n : ℝ))) atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_const_div_atTop_nhds_zero_nat 1)
    simpa [mul_zero, sub_zero, div_eq_mul_inv, mul_comm] using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
      have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      linarith
    have hdiv : (1 / 2 : ℝ) - 1 / (2 * (n : ℝ)) = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
      field_simp
    rw [hdiv, div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    nlinarith

private lemma hasAsymptoticDensity_even_odd_union {A B : Set ℕ} {dA dB : ℝ}
    (hA : ProbabilityTheory.HasAsymptoticDensity A dA)
    (hB : ProbabilityTheory.HasAsymptoticDensity B dB) :
    ProbabilityTheory.HasAsymptoticDensity
      ((fun m ↦ 2 * m) '' A ∪ (fun m ↦ 2 * m + 1) '' B) ((dA + dB) / 2) := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hA hB ⊢
  have ht1 : Tendsto (fun n : ℕ ↦ (n + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have ht2 : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hprod : Tendsto
      (fun n : ℕ ↦
        ((((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ)) * ProbabilityTheory.natInitialDensity A ((n + 1) / 2) +
          (((n / 2 : ℕ) : ℝ) / (n : ℝ)) * ProbabilityTheory.natInitialDensity B (n / 2))
      atTop (𝓝 ((1 / 2 : ℝ) * dA + (1 / 2 : ℝ) * dB)) :=
    (tendsto_half_ceil_div.mul (hA.comp ht1)).add (tendsto_half_floor_div.mul (hB.comp ht2))
  rw [show (1 / 2 : ℝ) * dA + (1 / 2 : ℝ) * dB = (dA + dB) / 2 by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (((n + 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((n / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialDensity_def,
    ProbabilityTheory.natInitialDensity_def, natInitialCount_even_odd_union, Nat.cast_add]
  field_simp

/-- **Bésineau–Drmota–Kauers–Spiegelhofer Density Theorem**: for every shift $t \in \mathbb{N}$
and every difference $d \in \mathbb{Z}$, the level set
`PaperLib.Nat.binaryDigitDiffSet t d = {n : ℕ | s(n + t) - s(n) = d}` admits asymptotic natural
density equal to `PaperLib.Nat.sumOfDigitsDensity t d`. -/
theorem hasAsymptoticDensity_binaryDigitDiffSet (t : ℕ) (d : ℤ) :
    ProbabilityTheory.HasAsymptoticDensity (binaryDigitDiffSet t d) (sumOfDigitsDensity t d) := by
  induction t using Nat.strong_induction_on generalizing d with
  | ind t ih =>
    rcases t with _ | _ | k
    · rw [binaryDigitDiffSet_zero, sumOfDigitsDensity_zero]
      split_ifs
      · exact ProbabilityTheory.hasAsymptoticDensity_univ
      · exact ProbabilityTheory.hasAsymptoticDensity_empty
    · rw [binaryDigitDiffSet_one, sumOfDigitsDensity_one]
      split_ifs with hd
      · have h2 : ((2 - d).toNat : ℤ) = 2 - d := Int.toNat_of_nonneg (by omega)
        have h21 : (2 - d).toNat = (1 - d).toNat + 1 := by omega
        set m : ℕ := 2 ^ (2 - d).toNat
        set r : ℕ := 2 ^ (1 - d).toNat - 1
        have hm_ne : m ≠ 0 := Nat.ne_of_gt (by positivity)
        have hrm : r < m := by
          dsimp only [m, r]
          rw [h21, pow_succ']
          have hpos : 1 ≤ 2 ^ (1 - d).toNat := Nat.one_le_two_pow
          omega
        have hset : {n : ℕ | n % m = r} = {n : ℕ | n % m = r % m} := by
          rw [Nat.mod_eq_of_lt hrm]
        have hdens : (1 : ℝ) / (m : ℝ) = (2 : ℝ) ^ (d - 2) := by
          dsimp only [m]
          rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) (2 - d).toNat, h2,
            one_div, ← zpow_neg, show -(2 - d) = d - 2 by omega]
        rw [hset, ← hdens]
        exact ProbabilityTheory.hasAsymptoticDensity_mod hm_ne r
      · exact ProbabilityTheory.hasAsymptoticDensity_empty
    · rcases Nat.even_or_odd' (k + 2) with ⟨u, hu | hu⟩
      · rw [hu, binaryDigitDiffSet_two_mul, sumOfDigitsDensity_two_mul]
        have hiu := ih u (by omega) d
        simpa [add_halves] using hasAsymptoticDensity_even_odd_union hiu hiu
      · rw [hu, binaryDigitDiffSet_two_mul_add_one, sumOfDigitsDensity_two_mul_add_one]
        exact hasAsymptoticDensity_even_odd_union
          (ih u (by omega) (d - 1)) (ih (u + 1) (by omega) (d + 1))

/-- Upper bound: every correlation density `PaperLib.Nat.sumOfDigitsDensity t d` is at most
$1$. -/
theorem sumOfDigitsDensity_le_one (t : ℕ) (d : ℤ) : sumOfDigitsDensity t d ≤ 1 :=
  (hasAsymptoticDensity_binaryDigitDiffSet t d).le_one

/-! ### 4. The Correlation Probability Measure on $\mathbb{Z}$ and Its Moments -/

private lemma hasSum_of_support_le_one {F : ℤ → ℝ} (h0 : ∀ d : ℤ, 1 < d → F d = 0)
    {s : ℝ} (hnat : HasSum (fun n : ℕ ↦ F (1 - (n : ℤ))) s) :
    HasSum F s := by
  let g : ℕ → ℤ := fun n ↦ 1 - (n : ℤ)
  have hg_inj : Function.Injective g := fun a b h ↦ by dsimp only [g] at h; omega
  have hnot : ∀ d ∉ Set.range g, F d = 0 := fun d hd ↦ h0 d <| by
    by_contra! hle
    have h1d : ((1 - d).toNat : ℤ) = 1 - d := Int.toNat_of_nonneg (by omega)
    exact hd ⟨(1 - d).toNat, by dsimp only [g]; omega⟩
  exact (hg_inj.hasSum_iff hnot).mp hnat

private lemma hasSum_half_pow_zero : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 :=
  (hasSum_geometric_two' (1 : ℝ)).congr_fun fun n ↦ by
    rw [one_div, pow_succ, div_eq_mul_inv, inv_pow, mul_comm]

private lemma hasSum_half_pow_one : HasSum (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have hcoe := (hasSum_coe_mul_geometric_of_norm_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num)).mul_left (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 2) = 1 by norm_num] at hcoe
  exact hcoe.congr_fun fun n ↦ by rw [pow_add, pow_one]; ring

private lemma hasSum_half_pow_two : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (n + 1)) 3 := by
  have hsq := (hasSum_sq_mul_geometric_of_norm_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num)).mul_left (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 + 1 / 2) / (1 - (1 / 2 : ℝ)) ^ 3) = 3 by norm_num] at hsq
  exact hsq.congr_fun fun n ↦ by rw [pow_add, pow_one]; ring

private lemma sumOfDigitsDensity_one_sub (n : ℕ) :
    sumOfDigitsDensity 1 (1 - (n : ℤ)) = (1 / 2 : ℝ) ^ (n + 1) := by
  have hle : 1 - (n : ℤ) ≤ 1 := by omega
  rw [sumOfDigitsDensity_one]
  simp only [hle, ↓reduceIte]
  rw [show (1 - (n : ℤ)) - 2 = -((n + 1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, one_div, inv_pow]

/-- For every shift $t \in \mathbb{N}$, the correlation densities $d \mapsto \gamma_t(d)$ are
summable over $\mathbb{Z}$ with total mass $1$. -/
theorem hasSum_sumOfDigitsDensity (t : ℕ) : HasSum (sumOfDigitsDensity t) 1 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · rw [show sumOfDigitsDensity 0 = fun d : ℤ ↦ if d = 0 then (1 : ℝ) else 0 from
        funext sumOfDigitsDensity_zero]
      exact hasSum_ite_eq (0 : ℤ) (1 : ℝ)
    · change HasSum (sumOfDigitsDensity 1) 1
      refine hasSum_of_support_le_one (fun d hd ↦ by rw [sumOfDigitsDensity_one]; split_ifs <;>
        first | omega | rfl) ?_
      exact hasSum_half_pow_zero.congr_fun fun n ↦ sumOfDigitsDensity_one_sub n
    · rcases Nat.even_or_odd' (k + 2) with ⟨u, hu | hu⟩
      · rw [hu, funext (sumOfDigitsDensity_two_mul u)]
        exact ih u (by omega)
      · rw [hu]
        have h1 : HasSum (fun d : ℤ ↦ sumOfDigitsDensity u (d - 1)) 1 :=
          (Equiv.addRight (-1 : ℤ)).hasSum_iff.mpr (ih u (by omega))
        have h2 : HasSum (fun d : ℤ ↦ sumOfDigitsDensity (u + 1) (d + 1)) 1 :=
          (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (ih (u + 1) (by omega))
        rw [funext (sumOfDigitsDensity_two_mul_add_one u)]
        simpa using (h1.add h2).div_const 2

/-- Summability of `PaperLib.Nat.sumOfDigitsDensity t` restricted to nonnegative integers
$\mathbb{N}$. -/
theorem summable_sumOfDigitsDensity_natCast (t : ℕ) :
    Summable (fun n : ℕ ↦ sumOfDigitsDensity t (n : ℤ)) :=
  (hasSum_sumOfDigitsDensity t).summable.comp_injective Nat.cast_injective

/-- Finite-sum truncation of $\sum_{n=0}^{\infty} \gamma_t(n)$ to $0 \le n \le s(t)$. -/
theorem tsum_sumOfDigitsDensity_natCast_eq_sum (t : ℕ) :
    ∑' n : ℕ, sumOfDigitsDensity t (n : ℤ) =
      ∑ n ∈ Finset.range (t.popcount + 1), sumOfDigitsDensity t (n : ℤ) := by
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  exact sumOfDigitsDensity_eq_zero_of_lt (by exact_mod_cast hn)

/-- The asymptotic correlation probability mass function $\mu_t \in \mathrm{PMF}(\mathbb{Z})$
assigning probability mass $\gamma_t(d)$ to each $d \in \mathbb{Z}$. -/
noncomputable def sumOfDigitsMeasure (t : ℕ) : PMF ℤ :=
  ⟨fun d ↦ ENNReal.ofReal (sumOfDigitsDensity t d), by
    have hs := hasSum_sumOfDigitsDensity t
    have htsum : ∑' d : ℤ, ENNReal.ofReal (sumOfDigitsDensity t d) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (sumOfDigitsDensity_nonneg t) hs.summable, hs.tsum_eq,
        ENNReal.ofReal_one]
    exact htsum ▸ CompleteLattice.summable.hasSum⟩

/-- Pointwise mass evaluation of `PaperLib.Nat.sumOfDigitsMeasure` in
$\mathbb{R}_{\ge 0}^{\infty}$. -/
lemma sumOfDigitsMeasure_apply (t : ℕ) (d : ℤ) :
    sumOfDigitsMeasure t d = ENNReal.ofReal (sumOfDigitsDensity t d) := by
  rw [sumOfDigitsMeasure]; rfl

/-- Real-valued point mass evaluation of `PaperLib.Nat.sumOfDigitsMeasure`:
`((sumOfDigitsMeasure t d).toReal) = sumOfDigitsDensity t d`. -/
@[simp, grind =]
theorem toReal_sumOfDigitsMeasure_apply (t : ℕ) (d : ℤ) :
    (sumOfDigitsMeasure t d).toReal = sumOfDigitsDensity t d := by
  rw [sumOfDigitsMeasure_apply, ENNReal.toReal_ofReal (sumOfDigitsDensity_nonneg t d)]

/-- At shift $t = 0$, `PaperLib.Nat.sumOfDigitsMeasure 0` is the Dirac mass at $0$. -/
theorem sumOfDigitsMeasure_zero : sumOfDigitsMeasure 0 = PMF.pure 0 := by
  ext d
  rw [sumOfDigitsMeasure_apply, sumOfDigitsDensity_zero, PMF.pure_apply]
  split_ifs <;> simp

/-- At shift $t = 1$, `PaperLib.Nat.sumOfDigitsMeasure 1` assigns mass
$\mathrm{ofReal}(2^{d - 2})$ for $d \le 1$ and $0$ for $1 < d$. -/
theorem sumOfDigitsMeasure_one (d : ℤ) :
    sumOfDigitsMeasure 1 d = if d ≤ 1 then ENNReal.ofReal ((2 : ℝ) ^ (d - 2)) else 0 := by
  rw [sumOfDigitsMeasure_apply, sumOfDigitsDensity_one]
  split_ifs <;> simp

/-- Even-shift invariance of `PaperLib.Nat.sumOfDigitsMeasure`: $\mu_{2t} = \mu_t$ for all
$t \in \mathbb{N}$. -/
theorem sumOfDigitsMeasure_two_mul (t : ℕ) :
    sumOfDigitsMeasure (2 * t) = sumOfDigitsMeasure t := by
  ext d
  rw [sumOfDigitsMeasure_apply, sumOfDigitsMeasure_apply, sumOfDigitsDensity_two_mul]

/-- Odd-shift recurrence for `PaperLib.Nat.sumOfDigitsMeasure`:
$\mu_{2t + 1}(d) = \frac{\mu_t(d - 1) + \mu_{t + 1}(d + 1)}{2}$ for all $t \in \mathbb{N}$
and $d \in \mathbb{Z}$. -/
theorem sumOfDigitsMeasure_two_mul_add_one (t : ℕ) (d : ℤ) :
    sumOfDigitsMeasure (2 * t + 1) d =
      (sumOfDigitsMeasure t (d - 1) + sumOfDigitsMeasure (t + 1) (d + 1)) / 2 := by
  rw [sumOfDigitsMeasure_apply, sumOfDigitsMeasure_apply, sumOfDigitsMeasure_apply,
    sumOfDigitsDensity_two_mul_add_one,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_add (sumOfDigitsDensity_nonneg t (d - 1))
      (sumOfDigitsDensity_nonneg (t + 1) (d + 1)),
    ENNReal.ofReal_ofNat]

/-- Dyadic-scaling invariance of `PaperLib.Nat.sumOfDigitsMeasure`: $\mu_{2^k t} = \mu_t$ for
all $k, t \in \mathbb{N}$. -/
theorem sumOfDigitsMeasure_two_pow_mul (k t : ℕ) :
    sumOfDigitsMeasure (2 ^ k * t) = sumOfDigitsMeasure t := by
  ext d
  rw [sumOfDigitsMeasure_apply, sumOfDigitsMeasure_apply, sumOfDigitsDensity_two_pow_mul]

private lemma integrable_iff_summable_sumOfDigitsDensity (t : ℕ) (f : ℤ → ℝ) :
    MeasureTheory.Integrable f (sumOfDigitsMeasure t).toMeasure ↔
      Summable (fun d : ℤ ↦ sumOfDigitsDensity t d * ‖f d‖) := by
  have hmeas :
      Measure.sum (fun d : ℤ ↦ sumOfDigitsMeasure t d • Measure.dirac d) =
        (sumOfDigitsMeasure t).toMeasure := by
    refine (Measure.sum_smul_dirac (sumOfDigitsMeasure t).toMeasure).symm.trans ?_ |>.symm
    congr 1 with d
    rw [PMF.toMeasure_apply_singleton _ d (measurableSet_singleton d)]
  rw [← hmeas, integrable_sum_dirac_iff (fun d ↦ (sumOfDigitsMeasure t).apply_ne_top d)]
  simp only [toReal_sumOfDigitsMeasure_apply]

private lemma hasSum_sq_sumOfDigitsDensity_one :
    HasSum (fun d : ℤ ↦ sumOfDigitsDensity 1 d * (d : ℝ) ^ 2) 2 := by
  refine hasSum_of_support_le_one (fun d hd ↦ by
    rw [sumOfDigitsDensity_one]; split_ifs <;> first | omega | simp) ?_
  have hcomb := (hasSum_half_pow_zero.sub (hasSum_half_pow_one.mul_left 2)).add hasSum_half_pow_two
  rw [show (1 : ℝ) - 2 * 1 + 3 = 2 by norm_num] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [sumOfDigitsDensity_one_sub]
  push_cast
  ring

private lemma hasSum_intCast_sumOfDigitsDensity_one :
    HasSum (fun d : ℤ ↦ sumOfDigitsDensity 1 d * (d : ℝ)) 0 := by
  refine hasSum_of_support_le_one (fun d hd ↦ by
    rw [sumOfDigitsDensity_one]; split_ifs <;> first | omega | simp) ?_
  have hcomb := hasSum_half_pow_zero.sub hasSum_half_pow_one
  rw [sub_self] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [sumOfDigitsDensity_one_sub]
  push_cast
  ring

private lemma summable_sq_sumOfDigitsDensity (t : ℕ) :
    Summable (fun d : ℤ ↦ sumOfDigitsDensity t d * (d : ℝ) ^ 2) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · have hz : (fun d : ℤ ↦ sumOfDigitsDensity 0 d * (d : ℝ) ^ 2) = 0 := by
        ext d; rw [sumOfDigitsDensity_zero]; split_ifs with h <;> simp [h]
      rw [hz]; exact summable_zero
    · exact hasSum_sq_sumOfDigitsDensity_one.summable
    · rcases Nat.even_or_odd' (k + 2) with ⟨u, hu | hu⟩
      · rw [hu]; simpa only [sumOfDigitsDensity_two_mul] using ih u (by omega)
      · rw [hu]
        have h1_base :
            Summable (fun d' : ℤ ↦ sumOfDigitsDensity u d' * ((d' : ℝ) + 1) ^ 2) := by
          have hdom : Summable (fun d' : ℤ ↦
              2 * (sumOfDigitsDensity u d' * (d' : ℝ) ^ 2) + 2 * sumOfDigitsDensity u d') :=
            ((ih u (by omega)).mul_left 2).add ((hasSum_sumOfDigitsDensity u).summable.mul_left 2)
          refine Summable.of_nonneg_of_le
            (fun d' ↦ mul_nonneg (sumOfDigitsDensity_nonneg u d') (sq_nonneg _))
            (fun d' ↦ ?_) hdom
          have hnonneg := sumOfDigitsDensity_nonneg u d'
          have hsq : ((d' : ℝ) + 1) ^ 2 ≤ 2 * (d' : ℝ) ^ 2 + 2 := by
            nlinarith [sq_nonneg ((d' : ℝ) - 1)]
          nlinarith
        have h2_base :
            Summable (fun d' : ℤ ↦ sumOfDigitsDensity (u + 1) d' * ((d' : ℝ) - 1) ^ 2) := by
          have hdom : Summable (fun d' : ℤ ↦
              2 * (sumOfDigitsDensity (u + 1) d' * (d' : ℝ) ^ 2) +
                2 * sumOfDigitsDensity (u + 1) d') :=
            ((ih (u + 1) (by omega)).mul_left 2).add
              ((hasSum_sumOfDigitsDensity (u + 1)).summable.mul_left 2)
          refine Summable.of_nonneg_of_le
            (fun d' ↦ mul_nonneg (sumOfDigitsDensity_nonneg (u + 1) d') (sq_nonneg _))
            (fun d' ↦ ?_) hdom
          have hnonneg := sumOfDigitsDensity_nonneg (u + 1) d'
          have hsq : ((d' : ℝ) - 1) ^ 2 ≤ 2 * (d' : ℝ) ^ 2 + 2 := by
            nlinarith [sq_nonneg ((d' : ℝ) + 1)]
          nlinarith
        have h1 : Summable (fun d : ℤ ↦ sumOfDigitsDensity u (d - 1) * (d : ℝ) ^ 2) :=
          (Equiv.addRight (1 : ℤ)).summable_iff.mp <| h1_base.congr fun d' ↦ by
            change sumOfDigitsDensity u d' * ((d' : ℝ) + 1) ^ 2 =
              sumOfDigitsDensity u ((d' + 1) - 1) * ((d' + 1 : ℤ) : ℝ) ^ 2
            rw [add_sub_cancel_right]; push_cast; rfl
        have h2 : Summable (fun d : ℤ ↦ sumOfDigitsDensity (u + 1) (d + 1) * (d : ℝ) ^ 2) :=
          (Equiv.addRight (-1 : ℤ)).summable_iff.mp <| h2_base.congr fun d' ↦ by
            change sumOfDigitsDensity (u + 1) d' * ((d' : ℝ) - 1) ^ 2 =
              sumOfDigitsDensity (u + 1) ((d' + -1) + 1) * ((d' + -1 : ℤ) : ℝ) ^ 2
            rw [show (d' + -1 : ℤ) + 1 = d' by omega]; push_cast; ring
        refine ((h1.add h2).div_const 2).congr fun d ↦ ?_
        rw [sumOfDigitsDensity_two_mul_add_one]; ring

/-- Square-integrability of $d \mapsto d^2$ under `PaperLib.Nat.sumOfDigitsMeasure`. -/
@[fun_prop]
theorem integrable_sq_intCast_sumOfDigitsMeasure (t : ℕ) :
    MeasureTheory.Integrable (fun d : ℤ ↦ (d : ℝ) ^ 2) (sumOfDigitsMeasure t).toMeasure := by
  rw [integrable_iff_summable_sumOfDigitsDensity]
  exact (summable_sq_sumOfDigitsDensity t).congr fun d ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]

/-- First-moment integrability of $d \mapsto d$ under `PaperLib.Nat.sumOfDigitsMeasure`. -/
@[fun_prop]
theorem integrable_intCast_sumOfDigitsMeasure (t : ℕ) :
    MeasureTheory.Integrable (fun d : ℤ ↦ (d : ℝ)) (sumOfDigitsMeasure t).toMeasure := by
  rw [integrable_iff_summable_sumOfDigitsDensity]
  refine Summable.of_nonneg_of_le
    (fun d ↦ mul_nonneg (sumOfDigitsDensity_nonneg t d) (norm_nonneg _))
    (fun d ↦ ?_) (summable_sq_sumOfDigitsDensity t)
  have hnonneg := sumOfDigitsDensity_nonneg t d
  have hle : ‖(d : ℝ)‖ ≤ (d : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, ← sq_abs]
    have habs : 0 ≤ |d| := abs_nonneg d
    have hle1 : |d| = 0 ∨ 1 ≤ |d| := by omega
    rcases hle1 with h0 | h1
    · simp [abs_eq_zero.mp h0]
    · have h1r : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast h1
      nlinarith
  exact mul_le_mul_of_nonneg_left hle hnonneg

private lemma hasSum_intCast_sumOfDigitsDensity (t : ℕ) :
    HasSum (fun d : ℤ ↦ sumOfDigitsDensity t d * (d : ℝ)) 0 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · have hz : (fun d : ℤ ↦ sumOfDigitsDensity 0 d * (d : ℝ)) = 0 := by
        ext d; rw [sumOfDigitsDensity_zero]; split_ifs with h <;> simp [h]
      rw [hz]; exact hasSum_zero
    · exact hasSum_intCast_sumOfDigitsDensity_one
    · rcases Nat.even_or_odd' (k + 2) with ⟨u, hu | hu⟩
      · rw [hu]; simpa only [sumOfDigitsDensity_two_mul] using ih u (by omega)
      · rw [hu]
        have h1_shift :
            HasSum (fun d' : ℤ ↦ sumOfDigitsDensity u d' * ((d' : ℝ) + 1)) 1 := by
          have hsum := (ih u (by omega)).add (hasSum_sumOfDigitsDensity u)
          rw [zero_add] at hsum
          exact hsum.congr_fun fun d' ↦ by ring
        have h2_shift :
            HasSum (fun d' : ℤ ↦ sumOfDigitsDensity (u + 1) d' * ((d' : ℝ) - 1)) (-1) := by
          have hsum := (ih (u + 1) (by omega)).sub (hasSum_sumOfDigitsDensity (u + 1))
          rw [zero_sub] at hsum
          exact hsum.congr_fun fun d' ↦ by ring
        have h1 : HasSum (fun d : ℤ ↦ sumOfDigitsDensity u (d - 1) * (d : ℝ)) 1 :=
          (Equiv.addRight (1 : ℤ)).hasSum_iff.mp <| h1_shift.congr_fun fun d' ↦ by
            change sumOfDigitsDensity u ((d' + 1) - 1) * ((d' + 1 : ℤ) : ℝ) =
              sumOfDigitsDensity u d' * ((d' : ℝ) + 1)
            rw [add_sub_cancel_right]; push_cast; rfl
        have h2 : HasSum (fun d : ℤ ↦ sumOfDigitsDensity (u + 1) (d + 1) * (d : ℝ)) (-1) :=
          (Equiv.addRight (-1 : ℤ)).hasSum_iff.mp <| h2_shift.congr_fun fun d' ↦ by
            change sumOfDigitsDensity (u + 1) ((d' + -1) + 1) * ((d' + -1 : ℤ) : ℝ) =
              sumOfDigitsDensity (u + 1) d' * ((d' : ℝ) - 1)
            rw [show (d' + -1 : ℤ) + 1 = d' by omega]; push_cast; ring
        have htot := (h1.add h2).div_const 2
        rw [show ((1 : ℝ) + -1) / 2 = 0 by norm_num] at htot
        refine htot.congr_fun fun d ↦ ?_
        rw [sumOfDigitsDensity_two_mul_add_one]; ring

/-- Vanishing mean of `PaperLib.Nat.sumOfDigitsMeasure`: for every shift $t \in \mathbb{N}$,
$\int_{\mathbb{Z}} d \,\mathrm{d}\mu_t(d) = 0$. -/
theorem integral_intCast_sumOfDigitsMeasure (t : ℕ) :
    ∫ d : ℤ, (d : ℝ) ∂(sumOfDigitsMeasure t).toMeasure = 0 := by
  rw [PMF.integral_eq_tsum _ _ (integrable_intCast_sumOfDigitsMeasure t)]
  simp only [smul_eq_mul, toReal_sumOfDigitsMeasure_apply]
  exact (hasSum_intCast_sumOfDigitsDensity t).tsum_eq

/-- Exact second moment at shift $t = 1$:
$\int_{\mathbb{Z}} d^2 \,\mathrm{d}\mu_1(d) = 2$. -/
theorem integral_sq_intCast_sumOfDigitsMeasure_one :
    ∫ d : ℤ, (d : ℝ) ^ 2 ∂(sumOfDigitsMeasure 1).toMeasure = 2 := by
  rw [PMF.integral_eq_tsum _ _ (integrable_sq_intCast_sumOfDigitsMeasure 1)]
  simp only [smul_eq_mul, toReal_sumOfDigitsMeasure_apply]
  exact hasSum_sq_sumOfDigitsDensity_one.tsum_eq

/-- Exact variance at shift $t = 1$: $\mathrm{Var}_{\mu_1}(d \mapsto d) = 2$. -/
theorem variance_intCast_sumOfDigitsMeasure_one :
    ProbabilityTheory.variance (fun d : ℤ ↦ (d : ℝ)) (sumOfDigitsMeasure 1).toMeasure = 2 := by
  rw [ProbabilityTheory.variance_of_integral_eq_zero
      (Measurable.aemeasurable measurable_from_top) (integral_intCast_sumOfDigitsMeasure 1),
    integral_sq_intCast_sumOfDigitsMeasure_one]

/-- Extended-real tail mass of $\{d \in \mathbb{Z} \mid 0 \le d\}$ under
`PaperLib.Nat.sumOfDigitsMeasure` equals $\sum_{n = 0}^\infty \mu_t(n)$. -/
theorem toMeasure_nonneg_sumOfDigitsMeasure (t : ℕ) :
    (sumOfDigitsMeasure t).toMeasure {d : ℤ | 0 ≤ d} = ∑' n : ℕ, sumOfDigitsMeasure t (n : ℤ) := by
  rw [PMF.toMeasure_apply_eq_tsum]
  let e : ℕ ≃ {d : ℤ | 0 ≤ d} :=
    { toFun := fun n ↦ ⟨(n : ℤ), Int.natCast_nonneg n⟩
      invFun := fun d ↦ d.1.toNat
      left_inv := fun n ↦ Int.toNat_natCast n
      right_inv := fun d ↦ Subtype.ext (Int.toNat_of_nonneg d.2) }
  rw [← tsum_subtype {d : ℤ | 0 ≤ d} (sumOfDigitsMeasure t)]
  simpa [e] using (e.tsum_eq (fun d : {d : ℤ | 0 ≤ d} ↦ sumOfDigitsMeasure t d.1)).symm

/-- Real-valued tail mass of $\{d \in \mathbb{Z} \mid 0 \le d\}$ under
`PaperLib.Nat.sumOfDigitsMeasure`:
`(sumOfDigitsMeasure t).toMeasure.real {d : ℤ | 0 ≤ d} = ∑' n : ℕ, sumOfDigitsDensity t (n : ℤ)`.
-/
theorem measureReal_nonneg_sumOfDigitsMeasure (t : ℕ) :
    (sumOfDigitsMeasure t).toMeasure.real {d : ℤ | 0 ≤ d} =
      ∑' n : ℕ, sumOfDigitsDensity t (n : ℤ) := by
  rw [Measure.real, toMeasure_nonneg_sumOfDigitsMeasure]
  simp only [sumOfDigitsMeasure_apply]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun n : ℕ ↦ sumOfDigitsDensity t (n : ℤ))
      (fun n ↦ sumOfDigitsDensity_nonneg t (n : ℤ)) (summable_sumOfDigitsDensity_natCast t),
    ENNReal.toReal_ofReal
      (tsum_nonneg fun n : ℕ ↦ sumOfDigitsDensity_nonneg t (n : ℤ))]

/-- Finite-sum formula for `((sumOfDigitsMeasure t).toMeasure.real {d : ℤ | 0 ≤ d})` over
$0 \le n \le s(t)$. -/
theorem measureReal_nonneg_sumOfDigitsMeasure_eq_sum (t : ℕ) :
    (sumOfDigitsMeasure t).toMeasure.real {d : ℤ | 0 ≤ d} =
      ∑ n ∈ Finset.range (t.popcount + 1), sumOfDigitsDensity t (n : ℤ) := by
  rw [measureReal_nonneg_sumOfDigitsMeasure, tsum_sumOfDigitsDensity_natCast_eq_sum]

/-- Bridge between the correlation measure tail probability and natural density: for every
$t \in \mathbb{N}$, the Cusick set `Nat.cusickSet t = {n : ℕ | n.popcount ≤ (n + t).popcount}`
has asymptotic natural density equal to
`((sumOfDigitsMeasure t).toMeasure.real {d : ℤ | 0 ≤ d})`. -/
theorem hasAsymptoticDensity_cusickSet_sumOfDigitsMeasure (t : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity (Nat.cusickSet t)
      ((sumOfDigitsMeasure t).toMeasure.real {d : ℤ | 0 ≤ d}) := by
  have hunion :
      Nat.cusickSet t =
        ⋃ d ∈ Finset.range (t.popcount + 1), binaryDigitDiffSet t (d : ℤ) := by
    ext n
    simp only [Nat.mem_cusickSet, Set.mem_iUnion, Finset.mem_range, mem_binaryDigitDiffSet_iff]
    constructor
    · intro hn
      have hle : ((n + t).popcount : ℤ) - n.popcount ≤ t.popcount := by
        have h := Nat.popcount_add_le n t
        omega
      lift ((n + t).popcount : ℤ) - n.popcount to ℕ using (by omega) with k hk
      exact ⟨k, by omega, rfl⟩
    · rintro ⟨d, -, hd⟩
      omega
  have hdisj :
      ((Finset.range (t.popcount + 1) : Set ℕ)).PairwiseDisjoint
        (fun d ↦ binaryDigitDiffSet t (d : ℤ)) := by
    intro d₁ _ d₂ _ hne
    simp only [Function.onFun, Set.disjoint_left, mem_binaryDigitDiffSet_iff]
    intro n hn₁ hn₂
    exact hne (by omega)
  rw [hunion, measureReal_nonneg_sumOfDigitsMeasure_eq_sum]
  exact ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint
    (Finset.range (t.popcount + 1)) hdisj
    fun d _ ↦ hasAsymptoticDensity_binaryDigitDiffSet t (d : ℤ)

/-- Identification of the nonnegative tail mass of `PaperLib.Nat.sumOfDigitsMeasure` with
`Nat.cusickDensity`: `(sumOfDigitsMeasure t).toMeasure.real {d : ℤ | 0 ≤ d} = t.cusickDensity`
for all $t \in \mathbb{N}$. -/
theorem measureReal_nonneg_sumOfDigitsMeasure_eq_cusickDensity (t : ℕ) :
    (sumOfDigitsMeasure t).toMeasure.real {d : ℤ | 0 ≤ d} = t.cusickDensity :=
  (hasAsymptoticDensity_cusickSet_sumOfDigitsMeasure t).unique
    (Nat.hasAsymptoticDensity_cusickSet t)

/-! ### 5. Measure Characterizations of Cusick's Conjecture, Base Cases, and Sharpness -/

/-- Measure-theoretic characterization of `Nat.CusickConjecture`: Cusick's conjecture holds if and
only if $\mu_t(\{d \in \mathbb{Z} \mid 0 \le d\}) > 1 / 2$ for every positive shift $t > 0$. -/
theorem cusickConjecture_iff_measureReal :
    Nat.CusickConjecture ↔
      ∀ t : ℕ, 0 < t → (1 / 2 : ℝ) < (sumOfDigitsMeasure t).toMeasure.real {d : ℤ | 0 ≤ d} := by
  rw [Nat.cusickConjecture_iff]
  constructor
  · intro h t _
    rw [measureReal_nonneg_sumOfDigitsMeasure_eq_cusickDensity]
    exact h t
  · intro h t
    rcases eq_or_ne t 0 with rfl | ht0
    · exact Nat.half_lt_cusickDensity_zero
    · rw [← measureReal_nonneg_sumOfDigitsMeasure_eq_cusickDensity]
      exact h t (Nat.pos_of_ne_zero ht0)

/-- Infinite-series characterization of `Nat.CusickConjecture` in terms of
`PaperLib.Nat.sumOfDigitsDensity`. -/
theorem cusickConjecture_iff_tsum_sumOfDigitsDensity :
    Nat.CusickConjecture ↔
      ∀ t : ℕ, 0 < t → (1 / 2 : ℝ) < ∑' n : ℕ, sumOfDigitsDensity t (n : ℤ) := by
  rw [cusickConjecture_iff_measureReal]
  exact forall₂_congr fun t _ ↦ by rw [measureReal_nonneg_sumOfDigitsMeasure]

/-- Odd-shift measure characterization of `Nat.CusickConjecture`: it suffices to verify
$1 / 2 < \mu_t(\{d \ge 0\})$ for odd shifts $t$. -/
theorem cusickConjecture_iff_odd_sumOfDigitsMeasure :
    Nat.CusickConjecture ↔
      ∀ t : ℕ, Odd t → (1 / 2 : ℝ) < (sumOfDigitsMeasure t).toMeasure.real {d : ℤ | 0 ≤ d} := by
  rw [Nat.cusickConjecture_iff_odd]
  constructor
  · intro h t ht
    obtain ⟨m, rfl⟩ := ht
    rw [measureReal_nonneg_sumOfDigitsMeasure_eq_cusickDensity]
    exact h m
  · intro h m
    rw [← measureReal_nonneg_sumOfDigitsMeasure_eq_cusickDensity]
    exact h (2 * m + 1) ⟨m, rfl⟩

/-- Conditional corollary of `Nat.CusickConjecture`: under Cusick's conjecture, the nonnegative
tail probability $\mu_t(\{d \in \mathbb{Z} \mid 0 \le d\})$ strictly exceeds $1 / 2$ for every
shift $t \in \mathbb{N}$. -/
theorem half_lt_measureReal_sumOfDigitsMeasure_of_cusickConjecture
    (h : Nat.CusickConjecture) (t : ℕ) :
    (1 / 2 : ℝ) < (sumOfDigitsMeasure t).toMeasure.real {d : ℤ | 0 ≤ d} := by
  rw [measureReal_nonneg_sumOfDigitsMeasure_eq_cusickDensity]
  exact h t

/-- Unconditional evaluation at $t = 0$: $\mu_0(\{d \in \mathbb{Z} \mid 0 \le d\}) = 1$. -/
theorem measureReal_nonneg_sumOfDigitsMeasure_zero :
    (sumOfDigitsMeasure 0).toMeasure.real {d : ℤ | 0 ≤ d} = 1 := by
  rw [measureReal_nonneg_sumOfDigitsMeasure_eq_sum, Nat.popcount_zero]
  norm_num [Finset.sum_range_one]

/-- Unconditional base case at $t = 1$:
$\mu_1(\{d \in \mathbb{Z} \mid 0 \le d\}) = 3 / 4 > 1 / 2$. -/
theorem measureReal_nonneg_sumOfDigitsMeasure_one :
    (sumOfDigitsMeasure 1).toMeasure.real {d : ℤ | 0 ≤ d} = 3 / 4 := by
  rw [measureReal_nonneg_sumOfDigitsMeasure_eq_sum, Nat.popcount_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Unconditional base case at $t = 3$:
$\mu_3(\{d \in \mathbb{Z} \mid 0 \le d\}) = 11 / 16 > 1 / 2$. -/
theorem measureReal_nonneg_sumOfDigitsMeasure_three :
    (sumOfDigitsMeasure 3).toMeasure.real {d : ℤ | 0 ≤ d} = 11 / 16 := by
  have hs3 : (3 : ℕ).popcount = 2 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, Nat.popcount_two_mul_add_one, Nat.popcount_one]
  have h3 (d : ℤ) :
      sumOfDigitsDensity 3 d =
        (sumOfDigitsDensity 1 (d - 1) + sumOfDigitsDensity 1 (d + 1)) / 2 := by
    trans sumOfDigitsDensity (2 * 1 + 1) d
    · rfl
    · rw [sumOfDigitsDensity_two_mul_add_one, show (1 + 1 : ℕ) = 2 * 1 by rfl,
        sumOfDigitsDensity_two_mul]
  rw [measureReal_nonneg_sumOfDigitsMeasure_eq_sum, hs3,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [h3]
  norm_num

/-- Unconditional family of dyadic base cases ($t = 2^k$): for every $k \in \mathbb{N}$,
$\mu_{2^k}(\{d \in \mathbb{Z} \mid 0 \le d\}) = 3 / 4 > 1 / 2$. -/
theorem measureReal_nonneg_sumOfDigitsMeasure_two_pow (k : ℕ) :
    (sumOfDigitsMeasure (2 ^ k)).toMeasure.real {d : ℤ | 0 ≤ d} = 3 / 4 := by
  rw [show (2 ^ k : ℕ) = 2 ^ k * 1 by ring, sumOfDigitsMeasure_two_pow_mul,
    measureReal_nonneg_sumOfDigitsMeasure_one]

/-- Sharpness of $0 \le d$ vs $1 \le d$ in `Nat.CusickConjecture`: at $t = 1$,
the strict non-decrease tail has exact probability
$\mu_1(\{d \in \mathbb{Z} \mid 1 \le d\}) = 1 / 2$, so the strict inequality
$1 / 2 < \mu_t(\{d \ge 1\})$ fails already at $t = 1$. -/
theorem measureReal_pos_sumOfDigitsMeasure_one :
    (sumOfDigitsMeasure 1).toMeasure.real {d : ℤ | 1 ≤ d} = 1 / 2 := by
  have hmeas : (sumOfDigitsMeasure 1).toMeasure {d : ℤ | 1 ≤ d} = ENNReal.ofReal (1 / 2) := by
    rw [PMF.toMeasure_apply_eq_tsum, tsum_eq_single (1 : ℤ)]
    · rw [Set.indicator_of_mem
          (show (1 : ℤ) ∈ {d : ℤ | 1 ≤ d} from Set.mem_ofPred_eq.mpr le_rfl),
        sumOfDigitsMeasure_one]
      split_ifs <;> first | omega | norm_num
    · intro d hd
      by_cases hle : 1 ≤ d
      · rw [Set.indicator_of_mem
            (show d ∈ {d : ℤ | 1 ≤ d} from Set.mem_ofPred_eq.mpr hle),
          sumOfDigitsMeasure_one]
        split_ifs <;> first | omega | rfl
      · exact Set.indicator_of_notMem (show d ∉ {d : ℤ | 1 ≤ d} from hle) _
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal (by norm_num)]

end PaperLib.Nat
