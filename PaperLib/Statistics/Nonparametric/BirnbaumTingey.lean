module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abel's Binomial Identity and the Birnbaum–Tingey Uniform Empirical CDF Formula

This module develops Abel's binomial identities over arbitrary commutative rings together with
the exact Birnbaum–Tingey (1951) / Smirnov (1944) finite-sample distribution formula for the
one-sided empirical cumulative distribution supremum of independent standard uniform random
variables.

## Main declarations

- `ProbabilityTheory.abelBinomialTerm`, `ProbabilityTheory.abelBinomialSum`: summand and full Abel
  binomial sum over a `CommRing`.
- `ProbabilityTheory.abel_binomial_identity`, `ProbabilityTheory.abel_shifted_binomial_identity`:
  Abel's two binomial identities over any commutative ring.
- `ProbabilityTheory.birnbaumTingeyTerm`, `ProbabilityTheory.birnbaumTingeySum`: summands and
  truncated Birnbaum–Tingey sum.
- `ProbabilityTheory.volume_simplexBallotSet`: exact Lebesgue volume
  `a * (a + k * b) ^ (k - 1) / k!` of the `k`-dimensional ballot simplex.
- `ProbabilityTheory.measureReal_oneSidedUniformSup_gt_eq_birnbaumTingeySum`,
  `ProbabilityTheory.measureReal_oneSidedUniformSup_ge_eq_birnbaumTingeySum`: exact Birnbaum–Tingey
  boundary-crossing probability for i.i.d. `uniformMeasure 0 1` random variables.
-/

@[expose] public section

open scoped BigOperators Finset ENNReal ProbabilityTheory Nat

namespace ProbabilityTheory

section AbelIdentity

variable {R : Type*} [CommRing R]

/-- The `k`-th summand of Abel's first binomial identity for `(x + y) ^ n` with step `c`:
`y ^ n` at `k = 0` and `(n.choose k : R) * x * (x + k * c) ^ (k - 1) * (y - k * c) ^ (n - k)`
for `k ≥ 1`. -/
def abelBinomialTerm (x y c : R) (n k : ℕ) : R :=
  if k = 0 then y ^ n
  else (n.choose k : R) * x * (x + (k : R) * c) ^ (k - 1) * (y - (k : R) * c) ^ (n - k)

/-- Unfolding identity for `abelBinomialTerm`. -/
lemma abelBinomialTerm_def (x y c : R) (n k : ℕ) :
    abelBinomialTerm x y c n k =
      if k = 0 then y ^ n
      else (n.choose k : R) * x * (x + (k : R) * c) ^ (k - 1) * (y - (k : R) * c) ^ (n - k) :=
  rfl

@[simp, grind =]
lemma abelBinomialTerm_zero (x y c : R) (n : ℕ) : abelBinomialTerm x y c n 0 = y ^ n := by
  simp [abelBinomialTerm]

@[simp, grind =]
lemma abelBinomialTerm_succ (x y c : R) (n k : ℕ) :
    abelBinomialTerm x y c n (k + 1) =
      (n.choose (k + 1) : R) * x * (x + ((k + 1 : ℕ) : R) * c) ^ k *
        (y - ((k + 1 : ℕ) : R) * c) ^ (n - (k + 1)) := by
  simp [abelBinomialTerm]

/-- The full Abel binomial sum `∑ k ∈ Finset.range (n + 1), abelBinomialTerm x y c n k`. -/
def abelBinomialSum (x y c : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), abelBinomialTerm x y c n k

/-- Unfolding identity for `abelBinomialSum`. -/
lemma abelBinomialSum_def (x y c : R) (n : ℕ) :
    abelBinomialSum x y c n = ∑ k ∈ Finset.range (n + 1), abelBinomialTerm x y c n k :=
  rfl

private def abelShiftedSum (x y c : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : R) * (x + (k : R) * c) ^ k * (y - (k : R) * c) ^ (n - k)

private lemma abelShiftedSum_eq_abelBinomialSum_add (x y c : R) (n : ℕ) :
    abelShiftedSum x y c (n + 1) =
      abelBinomialSum x y c (n + 1) +
        ((n + 1 : ℕ) : R) * c * abelShiftedSum (x + c) (y - c) c n := by
  have hL : abelShiftedSum x y c (n + 1) =
      (∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose (k + 1) : R) * (x + ((k + 1 : ℕ) : R) * c) ^ (k + 1) *
          (y - ((k + 1 : ℕ) : R) * c) ^ (n + 1 - (k + 1))) + y ^ (n + 1) := by
    rw [abelShiftedSum, Finset.sum_range_succ']
    simp
  have hR : abelBinomialSum x y c (n + 1) =
      (∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose (k + 1) : R) * x * (x + ((k + 1 : ℕ) : R) * c) ^ k *
          (y - ((k + 1 : ℕ) : R) * c) ^ (n + 1 - (k + 1))) + y ^ (n + 1) := by
    rw [abelBinomialSum, Finset.sum_range_succ']
    simp only [abelBinomialTerm_zero, abelBinomialTerm_succ]
  have hsplit : ∀ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : R) * (x + ((k + 1 : ℕ) : R) * c) ^ (k + 1) *
        (y - ((k + 1 : ℕ) : R) * c) ^ (n + 1 - (k + 1)) =
      ((n + 1).choose (k + 1) : R) * x * (x + ((k + 1 : ℕ) : R) * c) ^ k *
        (y - ((k + 1 : ℕ) : R) * c) ^ (n + 1 - (k + 1)) +
      ((n + 1 : ℕ) : R) * c *
        ((n.choose k : R) * ((x + c) + (k : R) * c) ^ k * ((y - c) - (k : R) * c) ^ (n - k)) := by
    intro k _
    have hch : ((n + 1).choose (k + 1) : R) * ((k + 1 : ℕ) : R) =
        ((n + 1 : ℕ) : R) * (n.choose k : R) := by
      have h := congrArg (Nat.cast (R := R)) (Nat.add_one_mul_choose_eq n k).symm
      simpa only [Nat.cast_mul] using h
    have hpow : (x + ((k + 1 : ℕ) : R) * c) ^ (k + 1) =
        (x + ((k + 1 : ℕ) : R) * c) ^ k * (x + ((k + 1 : ℕ) : R) * c) := pow_succ _ _
    have hx : x + ((k + 1 : ℕ) : R) * c = (x + c) + (k : R) * c := by push_cast; ring
    have hy : y - ((k + 1 : ℕ) : R) * c = (y - c) - (k : R) * c := by push_cast; ring
    have hexp : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ_eq_sub n k
    rw [hpow, mul_add]
    calc
      ((n + 1).choose (k + 1) : R) *
          ((x + ((k + 1 : ℕ) : R) * c) ^ k * x +
            (x + ((k + 1 : ℕ) : R) * c) ^ k * (((k + 1 : ℕ) : R) * c)) *
          (y - ((k + 1 : ℕ) : R) * c) ^ (n + 1 - (k + 1))
        = ((n + 1).choose (k + 1) : R) * x * (x + ((k + 1 : ℕ) : R) * c) ^ k *
            (y - ((k + 1 : ℕ) : R) * c) ^ (n + 1 - (k + 1)) +
          (((n + 1).choose (k + 1) : R) * ((k + 1 : ℕ) : R)) * c *
            (x + ((k + 1 : ℕ) : R) * c) ^ k *
            (y - ((k + 1 : ℕ) : R) * c) ^ (n + 1 - (k + 1)) := by ring
      _ = _ := by rw [hch, hx, hy, hexp]; ring
  rw [hL, hR, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, abelShiftedSum]
  ring

private lemma abelBinomialSum_succ_eq (x y c : R) (n : ℕ) :
    abelBinomialSum x y c (n + 1) =
      (x + y) * abelBinomialSum x y c n +
        x * (abelShiftedSum (x + c) (y - c) c n - abelShiftedSum x y c n) := by
  have hL : abelBinomialSum x y c (n + 1) =
      (∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose (k + 1) : R) * x * (x + ((k + 1 : ℕ) : R) * c) ^ k *
          (y - ((k + 1 : ℕ) : R) * c) ^ (n + 1 - (k + 1))) + y ^ (n + 1) := by
    rw [abelBinomialSum, Finset.sum_range_succ']
    simp only [abelBinomialTerm_zero, abelBinomialTerm_succ]
  have hR : abelBinomialSum x y c n =
      (∑ k ∈ Finset.range n,
        (n.choose (k + 1) : R) * x * (x + ((k + 1 : ℕ) : R) * c) ^ k *
          (y - ((k + 1 : ℕ) : R) * c) ^ (n - (k + 1))) + y ^ n := by
    rw [abelBinomialSum, Finset.sum_range_succ']
    simp only [abelBinomialTerm_zero, abelBinomialTerm_succ]
  have h1 : ∀ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : R) * x * (x + ((k + 1 : ℕ) : R) * c) ^ k *
        (y - ((k + 1 : ℕ) : R) * c) ^ (n + 1 - (k + 1)) =
      (n.choose (k + 1) : R) * x * (x + ((k + 1 : ℕ) : R) * c) ^ k *
        (y - ((k + 1 : ℕ) : R) * c) ^ (n + 1 - (k + 1)) +
      (n.choose k : R) * x * ((x + c) + (k : R) * c) ^ k * ((y - c) - (k : R) * c) ^ (n - k) := by
    intro k _
    have hch : ((n + 1).choose (k + 1) : R) = (n.choose (k + 1) : R) + (n.choose k : R) := by
      have h := congrArg (Nat.cast (R := R)) (Nat.choose_succ_succ n k)
      simpa only [Nat.cast_add, add_comm] using h
    have hx : x + ((k + 1 : ℕ) : R) * c = (x + c) + (k : R) * c := by push_cast; ring
    have hy : y - ((k + 1 : ℕ) : R) * c = (y - c) - (k : R) * c := by push_cast; ring
    have hexp : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ_eq_sub n k
    rw [hch, add_mul, add_mul, add_mul, hx, hy, hexp]
  have hleft :
      ∑ k ∈ Finset.range (n + 1),
        (n.choose (k + 1) : R) * x * (x + ((k + 1 : ℕ) : R) * c) ^ k *
          (y - ((k + 1 : ℕ) : R) * c) ^ (n + 1 - (k + 1)) =
      (x + y) * ∑ k ∈ Finset.range n,
        (n.choose (k + 1) : R) * x * (x + ((k + 1 : ℕ) : R) * c) ^ k *
          (y - ((k + 1 : ℕ) : R) * c) ^ (n - (k + 1)) -
      x * ∑ k ∈ Finset.range n,
        (n.choose (k + 1) : R) * (x + ((k + 1 : ℕ) : R) * c) ^ (k + 1) *
          (y - ((k + 1 : ℕ) : R) * c) ^ (n - (k + 1)) := by
    rw [Finset.sum_range_succ]
    have hlast : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
    simp only [hlast, Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k + 1 ≤ n := Finset.mem_range.mp hk
    have hexp : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
    rw [hexp, pow_succ, pow_succ]
    ring
  have hright :
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * x * ((x + c) + (k : R) * c) ^ k * ((y - c) - (k : R) * c) ^ (n - k) =
      x * abelShiftedSum (x + c) (y - c) c n := by
    rw [abelShiftedSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hshift0 : abelShiftedSum x y c n =
      (∑ k ∈ Finset.range n,
        (n.choose (k + 1) : R) * (x + ((k + 1 : ℕ) : R) * c) ^ (k + 1) *
          (y - ((k + 1 : ℕ) : R) * c) ^ (n - (k + 1))) + y ^ n := by
    rw [abelShiftedSum, Finset.sum_range_succ']
    simp
  rw [hL, hR, Finset.sum_congr rfl h1, Finset.sum_add_distrib, hleft, hright, hshift0]
  ring

private lemma abel_mutual_induction (n : ℕ) :
    (∀ x y c : R, abelBinomialSum x y c n = (x + y) ^ n) ∧
      (∀ x y c : R, abelShiftedSum x y c n =
        ∑ k ∈ Finset.range (n + 1), (n.descFactorial k : R) * c ^ k * (x + y) ^ (n - k)) := by
  induction n with
  | zero =>
    constructor <;> intro x y c <;> simp [abelBinomialSum, abelShiftedSum]
  | succ n ih =>
    rcases ih with ⟨ihA, ihB⟩
    have hB_inv : ∀ x y c : R, abelShiftedSum (x + c) (y - c) c n = abelShiftedSum x y c n := by
      intro x y c
      rw [ihB (x + c) (y - c) c, ihB x y c]
      have hxy : (x + c) + (y - c) = x + y := by ring
      rw [hxy]
    have hA_succ : ∀ x y c : R, abelBinomialSum x y c (n + 1) = (x + y) ^ (n + 1) := by
      intro x y c
      rw [abelBinomialSum_succ_eq, hB_inv x y c, sub_self, mul_zero, add_zero, ihA,
        pow_succ']
    refine ⟨hA_succ, fun x y c ↦ ?_⟩
    rw [abelShiftedSum_eq_abelBinomialSum_add, hA_succ, ihB (x + c) (y - c) c]
    have hxy : (x + c) + (y - c) = x + y := by ring
    rw [hxy, Finset.mul_sum, Finset.sum_range_succ' (fun k ↦
      ((n + 1).descFactorial k : R) * c ^ k * (x + y) ^ (n + 1 - k))]
    simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul]
    rw [add_comm ((x + y) ^ (n + 1))]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdesc : ((n + 1).descFactorial (k + 1) : R) =
        ((n + 1 : ℕ) : R) * (n.descFactorial k : R) := by
      have h := congrArg (Nat.cast (R := R)) (Nat.succ_descFactorial_succ n k)
      simpa only [Nat.cast_mul] using h
    have hexp : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ_eq_sub n k
    rw [hdesc, hexp, pow_succ']
    ring

/-- **Abel's binomial identity** over any commutative ring `R`:
`y ^ n + ∑ k ∈ Finset.Icc 1 n, (n.choose k : R) * x * (x + k * c) ^ (k - 1) * (y - k * c) ^ (n - k)`
equals `(x + y) ^ n`. -/
theorem abel_binomial_identity (x y c : R) (n : ℕ) :
    abelBinomialSum x y c n = (x + y) ^ n :=
  (abel_mutual_induction (R := R) n).1 x y c

/-- **Abel's shifted binomial identity** over any commutative ring `R`:
`∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (x + k * c) ^ k * (y - k * c) ^ (n - k)`
equals `∑ k ∈ Finset.range (n + 1), (n.descFactorial k : R) * c ^ k * (x + y) ^ (n - k)`. -/
theorem abel_shifted_binomial_identity (x y c : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * (x + (k : R) * c) ^ k * (y - (k : R) * c) ^ (n - k)) =
    ∑ k ∈ Finset.range (n + 1), (n.descFactorial k : R) * c ^ k * (x + y) ^ (n - k) :=
  (abel_mutual_induction (R := R) n).2 x y c

end AbelIdentity

open MeasureTheory Set Filter
open TauCeti.Probability

/-! ### Ballot Simplex Volumes and Unordered Ballot Events -/

section BallotSimplex

/-- Recursive `k`-dimensional ballot simplex:
`{y : Fin k → ℝ | (∀ i, 0 < y i) ∧ StrictMono y ∧ ∀ i, y i ≤ a + i * b}`. -/
def simplexBallotSet : (k : ℕ) → ℝ → ℝ → Set (Fin k → ℝ)
  | 0, _, _ => Set.univ
  | k + 1, a, b =>
    {y : Fin (k + 1) → ℝ | 0 < y 0 ∧ y 0 ≤ a ∧
      (fun i : Fin k ↦ y i.succ - y 0) ∈ simplexBallotSet k (a + b - y 0) b}

lemma mem_simplexBallotSet_iff : ∀ (k : ℕ) (a b : ℝ) (y : Fin k → ℝ),
    y ∈ simplexBallotSet k a b ↔
      (∀ i : Fin k, 0 < y i) ∧ StrictMono y ∧ ∀ i : Fin k, y i ≤ a + (i : ℝ) * b
  | 0, _, _, y => by
    simp [simplexBallotSet, StrictMono]
  | k + 1, a, b, y => by
    rw [simplexBallotSet, Set.mem_ofPred_eq, mem_simplexBallotSet_iff k]
    constructor
    · rintro ⟨hy0_pos, hy0_le, hpos, hmono, hle⟩
      refine ⟨Fin.cases hy0_pos (fun i ↦ by linarith [hpos i]), ?_, ?_⟩
      · intro i j hij
        refine Fin.cases (fun j hij ↦ ?_) (fun i j hij ↦ ?_) i j hij
        · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.pos_iff_ne_zero.mp hij)
          linarith [hpos j']
        · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (by
            have : (0 : Fin (k + 1)) < j := lt_of_le_of_lt (Fin.zero_le _) hij
            exact Fin.pos_iff_ne_zero.mp this)
          have hlt : i < j' := Fin.succ_lt_succ_iff.mp hij
          linarith [hmono hlt]
      · refine Fin.cases (by simpa using hy0_le) (fun i ↦ ?_)
        have hi := hle i
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        linarith
    · rintro ⟨hpos, hmono, hle⟩
      refine ⟨hpos 0, by simpa using hle 0, fun i ↦ sub_pos.mpr (hmono (Fin.succ_pos i)),
        fun i j hij ↦ sub_lt_sub_right (hmono (Fin.succ_lt_succ_iff.mpr hij)) (y 0), fun i ↦ ?_⟩
      have hi := hle i.succ
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hi
      linarith

lemma measurableSet_simplexBallotSet (k : ℕ) (a b : ℝ) :
    MeasurableSet (simplexBallotSet k a b) := by
  have heq : simplexBallotSet k a b =
      (⋂ i : Fin k, {y | 0 < y i}) ∩
      (⋂ (i : Fin k) (j : Fin k), if i < j then {y | y i < y j} else Set.univ) ∩
      ⋂ i : Fin k, {y | y i ≤ a + (i : ℝ) * b} := by
    ext y; simp [mem_simplexBallotSet_iff, StrictMono, and_assoc]
  rw [heq]
  refine ((MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
    (measurable_pi_apply i)).inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      by split_ifs <;> [exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j);
        exact MeasurableSet.univ])).inter
    (MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const)

private lemma volume_ballot_integral (m : ℕ) {a b : ℝ} (_ha : 0 ≤ a) :
    ∫ y0 in (0 : ℝ)..a, (a + b - y0) * (a + ((m + 2 : ℕ) : ℝ) * b - y0) ^ m /
        ((Nat.factorial (m + 1) : ℕ) : ℝ) =
      a * (a + ((m + 2 : ℕ) : ℝ) * b) ^ (m + 1) / ((Nat.factorial (m + 2) : ℕ) : ℝ) := by
  set c : ℝ := a + ((m + 2 : ℕ) : ℝ) * b
  set F : ℝ → ℝ := fun t ↦ (t - a) * (c - t) ^ (m + 1) / ((Nat.factorial (m + 2) : ℕ) : ℝ)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt F ((a + b - x) * (a + ((m + 2 : ℕ) : ℝ) * b - x) ^ m /
        ((Nat.factorial (m + 1) : ℕ) : ℝ)) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have hd_inner : HasDerivAt (fun t : ℝ ↦ c - t) (-1) x := (hasDerivAt_id x).const_sub c
    have hd2 : HasDerivAt (fun t : ℝ ↦ (c - t) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (c - x) ^ m * (-1)) x :=
      (hasDerivAt_pow (m + 1) (c - x)).comp x hd_inner
    have hmul := (hd1.mul hd2).div_const ((Nat.factorial (m + 2) : ℕ) : ℝ)
    refine hmul.congr_deriv ?_
    have hfac : ((Nat.factorial (m + 2) : ℕ) : ℝ) =
        ((m + 2 : ℕ) : ℝ) * ((Nat.factorial (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_succ (m + 1)
    have hfac_ne : ((Nat.factorial (m + 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac]
    simp only [c]
    rw [pow_succ']
    push_cast
    field_simp [hfac_ne, hm2_ne]
    ring
  have hint : IntervalIntegrable
      (fun y0 : ℝ ↦ (a + b - y0) * (a + ((m + 2 : ℕ) : ℝ) * b - y0) ^ m /
        ((Nat.factorial (m + 1) : ℕ) : ℝ)) volume 0 a := by
    refine Continuous.intervalIntegrable ?_ 0 a
    exact (((continuous_const.sub continuous_id).mul
      ((continuous_const.sub continuous_id).pow m)).div_const _)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [heq]
  simp only [F, c]
  ring

/-- Exact Lebesgue volume of the `k`-dimensional ballot simplex `simplexBallotSet k a b`:
`1` for `k = 0` and `a * (a + k * b) ^ (k - 1) / k!` for `k ≥ 1` (`0 ≤ a`, `0 ≤ b`). -/
theorem volume_simplexBallotSet : ∀ (k : ℕ) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    volume (simplexBallotSet k a b) =
      ENNReal.ofReal
        (if k = 0 then 1 else a * (a + (k : ℝ) * b) ^ (k - 1) / ((Nat.factorial k : ℕ) : ℝ))
  | 0, a, b, _, _ => by
    simp only [simplexBallotSet, ↓reduceIte, ENNReal.ofReal_one]
    change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ (volume : Measure ℝ)) default]
    simp
  | k + 1, a, b, ha, hb => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have hpre : e.symm ⁻¹' simplexBallotSet (k + 1) a b =
        {p : ℝ × (Fin k → ℝ) | 0 < p.1 ∧ p.1 ≤ a ∧
          (fun i : Fin k ↦ p.2 i - p.1) ∈ simplexBallotSet k (a + b - p.1) b} := by
      ext ⟨y0, w⟩; simp [e, simplexBallotSet, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hm_pre := e.symm.measurable (measurableSet_simplexBallotSet (k + 1) a b)
    rw [← hmp.measure_preimage (measurableSet_simplexBallotSet (k + 1) a b).nullMeasurableSet,
      Measure.prod_apply hm_pre]
    have hslice : ∀ y0 : ℝ, volume (Prod.mk y0 ⁻¹' (e.symm ⁻¹' simplexBallotSet (k + 1) a b)) =
        (Set.Ioc (0 : ℝ) a).indicator (fun y0 ↦ ENNReal.ofReal
          (if k = 0 then 1 else (a + b - y0) * (a + ((k + 1 : ℕ) : ℝ) * b - y0) ^ (k - 1) /
            ((Nat.factorial k : ℕ) : ℝ))) y0 := by
      intro y0; rw [hpre]
      by_cases hy : y0 ∈ Set.Ioc 0 a
      · rw [Set.indicator_of_mem hy]
        have hfib : Prod.mk y0 ⁻¹' {p : ℝ × (Fin k → ℝ) | 0 < p.1 ∧ p.1 ≤ a ∧
            (fun i : Fin k ↦ p.2 i - p.1) ∈ simplexBallotSet k (a + b - p.1) b} =
            (fun w : Fin k → ℝ ↦ (fun _ : Fin k ↦ -y0) + w) ⁻¹'
              simplexBallotSet k (a + b - y0) b := by
          ext w; simp [hy.1, hy.2, sub_eq_neg_add, Pi.add_def]
        rw [hfib, measure_preimage_add]
        have hy_le : 0 ≤ a + b - y0 := by linarith [hy.2]
        have hih := volume_simplexBallotSet k hy_le hb
        rcases k with _ | m
        · simpa using hih
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel] at hih ⊢
          convert hih using 3; push_cast; ring
      · rw [Set.indicator_of_notMem hy]
        have hempty : Prod.mk y0 ⁻¹' {p : ℝ × (Fin k → ℝ) | 0 < p.1 ∧ p.1 ≤ a ∧
            (fun i : Fin k ↦ p.2 i - p.1) ∈ simplexBallotSet k (a + b - p.1) b} = ∅ := by
          ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          rintro ⟨h1, h2, _⟩; exact hy ⟨h1, h2⟩
        rw [hempty, measure_empty]
    simp_rw [hslice]; rw [lintegral_indicator measurableSet_Ioc]
    rcases k with _ | m
    · simp [Real.volume_Ioc]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      set g : ℝ → ℝ := fun y0 ↦
        (a + b - y0) * (a + ((m + 2 : ℕ) : ℝ) * b - y0) ^ m / ((Nat.factorial (m + 1) : ℕ) : ℝ)
      have hg_nonneg : ∀ y0 ∈ Set.Ioc 0 a, 0 ≤ g y0 := fun y0 hy ↦
        div_nonneg (mul_nonneg (by linarith [hy.2]) (pow_nonneg (by
          have : 0 ≤ ((m + 2 : ℕ) : ℝ) * b := by positivity
          linarith [hy.2]) m)) (Nat.cast_nonneg _)
      have hg_int : IntegrableOn g (Set.Ioc 0 a) volume :=
        ((((continuous_const.sub continuous_id).mul
          ((continuous_const.sub continuous_id).pow m)).div_const _).continuousOn.integrableOn_Icc
          ).mono_set Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_restrict_of_forall_mem measurableSet_Ioc hg_nonneg),
        ← intervalIntegral.integral_of_le ha, volume_ballot_integral m (b := b) ha]

/-- Unordered injective `k`-tuples in `(0, ∞)^k` satisfying the `k`-step ballot condition
`orderStatistic i z ≤ a + i * b` for all `i : Fin k`. -/
def unorderedBallotSet (k : ℕ) (a b : ℝ) : Set (Fin k → ℝ) :=
  {z : Fin k → ℝ | (∀ i : Fin k, 0 < z i) ∧ Function.Injective z ∧
    ∀ i : Fin k, TauCeti.orderStatistic i z ≤ a + (i : ℝ) * b}

lemma measurableSet_unorderedBallotSet (k : ℕ) (a b : ℝ) :
    MeasurableSet (unorderedBallotSet k a b) := by
  have heq : unorderedBallotSet k a b =
      (⋂ i : Fin k, {z | 0 < z i}) ∩
      (⋂ (i : Fin k) (j : Fin k), if i ≠ j then {z | z i = z j}ᶜ else Set.univ) ∩
      ⋂ i : Fin k, {z | TauCeti.orderStatistic i z ≤ a + (i : ℝ) * b} := by
    ext z; simp [unorderedBallotSet, Function.Injective, not_imp_not, and_assoc]
  rw [heq]
  refine ((MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
    (measurable_pi_apply i)).inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      by split_ifs <;> [exact (measurableSet_eq_fun (measurable_pi_apply i)
        (measurable_pi_apply j)).compl; exact MeasurableSet.univ])).inter
    (MeasurableSet.iInter fun i ↦
      measurableSet_le (TauCeti.measurable_orderStatistic i) measurable_const)

theorem volume_unorderedBallotSet (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume (unorderedBallotSet k a b) =
      ENNReal.ofReal (if k = 0 then 1 else a * (a + (k : ℝ) * b) ^ (k - 1)) := by
  have hunion : unorderedBallotSet k a b =
      ⋃ σ : Equiv.Perm (Fin k), (fun z : Fin k → ℝ ↦ z ∘ σ) ⁻¹' simplexBallotSet k a b := by
    ext z
    simp only [unorderedBallotSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
      mem_simplexBallotSet_iff]
    constructor
    · rintro ⟨hpos, hinj, hstat⟩
      refine ⟨Tuple.sort z, fun i ↦ hpos _,
        (Tuple.monotone_sort z).strictMono_of_injective (hinj.comp (Tuple.sort z).injective),
        fun i ↦ by simpa [Function.comp_apply, TauCeti.orderStatistic_def] using hstat i⟩
    · rintro ⟨σ, hpos, hmono, hle⟩
      refine ⟨fun i ↦ by simpa using hpos (σ.symm i),
        Function.Injective.of_comp_right (f := z) hmono.injective σ.surjective, fun i ↦ ?_⟩
      have hsort := Tuple.unique_monotone (Tuple.monotone_sort z) hmono.monotone
      have hval : TauCeti.orderStatistic i z = (z ∘ σ) i := by
        rw [TauCeti.orderStatistic_def]; exact congrFun hsort i
      simpa [hval] using hle i
  have hdisj : Pairwise (fun σ₁ σ₂ : Equiv.Perm (Fin k) ↦ Disjoint
      ((fun z : Fin k → ℝ ↦ z ∘ σ₁) ⁻¹' simplexBallotSet k a b)
      ((fun z : Fin k → ℝ ↦ z ∘ σ₂) ⁻¹' simplexBallotSet k a b)) := by
    intro σ₁ σ₂ hne; rw [Set.disjoint_left]; intro z hz1 hz2
    rw [Set.mem_preimage, mem_simplexBallotSet_iff] at hz1 hz2
    have hsort1 := Tuple.unique_monotone (Tuple.monotone_sort z) hz1.2.1.monotone
    have hsort2 := Tuple.unique_monotone (Tuple.monotone_sort z) hz2.2.1.monotone
    have hinj := Function.Injective.of_comp_right (f := z) hz1.2.1.injective σ₁.surjective
    exact hne (Equiv.ext fun i ↦ hinj (congrFun (hsort1.symm.trans hsort2) i))
  have hmeas : ∀ σ : Equiv.Perm (Fin k), MeasurableSet
      ((fun z : Fin k → ℝ ↦ z ∘ σ) ⁻¹' simplexBallotSet k a b) := fun σ ↦
    (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)) (measurableSet_simplexBallotSet k a b)
  rw [hunion, measure_iUnion hdisj hmeas]
  have hpiece : ∀ σ : Equiv.Perm (Fin k),
      volume ((fun z : Fin k → ℝ ↦ z ∘ σ) ⁻¹' simplexBallotSet k a b) =
        volume (simplexBallotSet k a b) := fun σ ↦ by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm
    have heq : (fun z : Fin k → ℝ ↦ z ∘ σ) = e := by
      ext z i; simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [heq]; exact hmp.measure_preimage (measurableSet_simplexBallotSet k a b).nullMeasurableSet
  simp_rw [hpiece, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, volume_simplexBallotSet k ha hb]
  rcases k with _ | m
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hfac_pos : (0 : ℝ) < ((Nat.factorial (m + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; field_simp [hfac_pos.ne']

end BallotSimplex

/-! ### Exact Birnbaum–Tingey Formula for Uniform Empirical CDF Crossing -/

section BirnbaumTingeyFormula

/-- The `k`-th summand of the Birnbaum–Tingey formula for `ℙ(sup_t (F_n(t) - t) > ε)`:
`(1 - ε) ^ n` at `k = 0`, and
`(n.choose k : ℝ) * ε * (ε + k / n) ^ (k - 1) * (1 - ε - k / n) ^ (n - k)` for `k ≥ 1`. -/
noncomputable def birnbaumTingeyTerm (n : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  abelBinomialTerm ε (1 - ε) (1 / (n : ℝ)) n k

/-- Unfolding identity for `birnbaumTingeyTerm`. -/
lemma birnbaumTingeyTerm_def (n : ℕ) (ε : ℝ) (k : ℕ) :
    birnbaumTingeyTerm n ε k = abelBinomialTerm ε (1 - ε) (1 / (n : ℝ)) n k :=
  rfl

@[simp, grind =]
lemma birnbaumTingeyTerm_zero (n : ℕ) (ε : ℝ) :
    birnbaumTingeyTerm n ε 0 = (1 - ε) ^ n := by
  simp [birnbaumTingeyTerm]

@[simp, grind =]
lemma birnbaumTingeyTerm_succ (n : ℕ) (ε : ℝ) (k : ℕ) :
    birnbaumTingeyTerm n ε (k + 1) =
      (n.choose (k + 1) : ℝ) * ε * (ε + ((k + 1 : ℕ) : ℝ) * (1 / (n : ℝ))) ^ k *
        (1 - ε - ((k + 1 : ℕ) : ℝ) * (1 / (n : ℝ))) ^ (n - (k + 1)) := by
  simp [birnbaumTingeyTerm]

/-- The Birnbaum–Tingey probability sum
`∑ k ∈ Finset.range (⌊n * (1 - ε)⌋₊ + 1), birnbaumTingeyTerm n ε k`. -/
noncomputable def birnbaumTingeySum (n : ℕ) (ε : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Nat.floor ((n : ℝ) * (1 - ε)) + 1), birnbaumTingeyTerm n ε k

/-- Unfolding identity for `birnbaumTingeySum`. -/
lemma birnbaumTingeySum_def (n : ℕ) (ε : ℝ) :
    birnbaumTingeySum n ε =
      ∑ k ∈ Finset.range (Nat.floor ((n : ℝ) * (1 - ε)) + 1), birnbaumTingeyTerm n ε k :=
  rfl

private lemma nullSingletonClass_uniformMeasure_zero_one :
    NullSingletonClass (uniformMeasure 0 1) := by
  refine ⟨fun x ↦ ?_⟩
  rw [uniformMeasure_apply]
  have hsub : ({x} ∩ Set.Ioc (0 : ℝ) 1 : Set ℝ) ⊆ {x} := Set.inter_subset_left
  have hv : volume ({x} ∩ Set.Ioc (0 : ℝ) 1 : Set ℝ) = 0 :=
    measure_mono_null hsub (measure_singleton x)
  simp [hv]

private lemma uniformMeasure_zero_one_Ioo :
    uniformMeasure 0 1 (Set.Ioo 0 1) = 1 := by
  rw [uniformMeasure_apply, Set.inter_eq_left.mpr Set.Ioo_subset_Ioc_self]
  simp [Real.volume_Ioo]

private lemma uniformMeasure_zero_one_eq_restrict :
    uniformMeasure 0 1 = volume.restrict (Set.Ioc 0 1) := by
  rw [uniformMeasure_eq_smul]
  simp

private lemma measurePreserving_one_sub_uniformMeasure_zero_one :
    MeasurePreserving (fun x : ℝ ↦ 1 - x) (uniformMeasure 0 1) (uniformMeasure 0 1) := by
  have hm : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  refine ⟨hm, ?_⟩
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply hm measurableSet_Iic, uniformMeasure_zero_one_eq_restrict]
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Iic t = Set.Ici (1 - t) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]; exact sub_le_comm
  rw [hpre, Measure.restrict_apply measurableSet_Ici, Measure.restrict_apply measurableSet_Iic]
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left 1
  rw [← hmp.measure_preimage (measurableSet_Ici.inter measurableSet_Ioc).nullMeasurableSet]
  have h1 : (fun x : ℝ ↦ 1 - x) ⁻¹' (Set.Ici (1 - t) ∩ Set.Ioc (0 : ℝ) 1) =
      Set.Iic t ∩ Set.Ico (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Iic,
      Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  rw [h1]
  refine measure_congr (Filter.mem_of_superset
    (compl_mem_ae_iff.mpr ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)) fun x hx ↦ ?_)
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ico, Set.mem_Ioc]
  exact ⟨fun ⟨htx, h0, h1⟩ ↦ ⟨htx, lt_of_le_of_ne h0 (Ne.symm hx.1), h1.le⟩,
    fun ⟨htx, h0, h1⟩ ↦ ⟨htx, h0.le, lt_of_le_of_ne h1 hx.2⟩⟩

private lemma measurePreserving_pi_one_sub (n : ℕ) :
    MeasurePreserving (fun (V : Fin n → ℝ) i ↦ 1 - V i)
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) := by
  have hm : Measurable (fun (V : Fin n → ℝ) i ↦ 1 - V i) :=
    Measurable.of_eval fun i ↦ measurable_const.sub (measurable_pi_apply i)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (V : Fin n → ℝ) i ↦ 1 - V i) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun i ↦ (fun x : ℝ ↦ 1 - x) ⁻¹' s i := by
    ext V; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦
    measurePreserving_one_sub_uniformMeasure_zero_one.measure_preimage (hs i).nullMeasurableSet

private lemma measure_pi_uniformMeasure_unorderedBallotSet (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : k = 0 ∨ a + ((k - 1 : ℕ) : ℝ) * b ≤ 1) :
    (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) (unorderedBallotSet k a b) =
      ENNReal.ofReal (if k = 0 then 1 else a * (a + (k : ℝ) * b) ^ (k - 1)) := by
  have hsub : unorderedBallotSet k a b ⊆ Set.univ.pi fun _ : Fin k ↦ Set.Ioc (0 : ℝ) 1 := by
    intro z hz i _
    rcases hz with ⟨hpos, _, hstat⟩
    refine ⟨hpos i, ?_⟩
    rcases hle with rfl | hle'
    · exact i.elim0
    · rcases k with _ | m
      · exact i.elim0
      · have hmax : z i ≤ TauCeti.orderStatistic (Fin.last m) z := by
          rw [TauCeti.orderStatistic_def]
          simpa using (Tuple.monotone_sort z) (Fin.le_last ((Tuple.sort z).symm i))
        have hlast : TauCeti.orderStatistic (Fin.last m) z ≤ a + ((m : ℕ) : ℝ) * b := by
          simpa using hstat (Fin.last m)
        simp only [Nat.succ_sub_one] at hle'
        linarith
  have hpi : (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) (unorderedBallotSet k a b) =
      volume (unorderedBallotSet k a b) := by
    have hr : (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) =
        (volume : Measure (Fin k → ℝ)).restrict
          (Set.univ.pi fun _ : Fin k ↦ Set.Ioc (0 : ℝ) 1) := by
      simp_rw [uniformMeasure_zero_one_eq_restrict]
      exact (Measure.restrict_pi_pi (fun _ : Fin k ↦ (volume : Measure ℝ))
        (fun _ : Fin k ↦ Set.Ioc (0 : ℝ) 1)).symm
    rw [hr, Measure.restrict_apply (measurableSet_unorderedBallotSet k a b),
      Set.inter_eq_left.mpr hsub, MeasureTheory.volume_pi]
  rw [hpi, volume_unorderedBallotSet k ha hb]

private lemma measure_pi_uniformMeasure_Ioi (k : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1)
        {w : Fin k → ℝ | ∀ i : Fin k, c < w i} =
      ENNReal.ofReal ((1 - c) ^ k) := by
  have hset : {w : Fin k → ℝ | ∀ i : Fin k, c < w i} = Set.univ.pi fun _ : Fin k ↦ Set.Ioi c := by
    ext w; simp
  rw [hset, Measure.pi_pi]
  have h1 : uniformMeasure 0 1 (Set.Ioi c) = ENNReal.ofReal (1 - c) := by
    rw [uniformMeasure_apply]
    have hinter : Set.Ioi c ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc c 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨hx1, _, hx2⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hc0.trans_lt hx1, hx2⟩⟩
    rw [hinter, Real.volume_Ioc]
    simp
  simp [h1, ENNReal.ofReal_pow (sub_nonneg.mpr hc1)]

private lemma ae_non_injective_pi_uniformMeasure (k : ℕ) :
    ∀ᵐ z : Fin k → ℝ ∂(Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1), Function.Injective z := by
  have : NullSingletonClass (uniformMeasure 0 1) := nullSingletonClass_uniformMeasure_zero_one
  have hij : ∀ i j : Fin k, i ≠ j →
      (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) {z : Fin k → ℝ | z i = z j} = 0 := by
    intro i j hne
    rcases k with _ | m
    · exact i.elim0
    · let μ := uniformMeasure 0 1
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) i
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne.symm
      have hpre : {z : Fin (m + 1) → ℝ | z i = z (i.succAbove r)} =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i) ⁻¹'
            {p : ℝ × (Fin m → ℝ) | p.1 = p.2 r} := rfl
      have hms : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = p.2 r} :=
        measurableSet_eq_fun (measurable_fst (α := ℝ) (β := Fin m → ℝ))
          ((measurable_pi_apply r).comp measurable_snd)
      rw [hpre, hmp.measure_preimage hms.nullMeasurableSet, Measure.prod_apply_symm hms]
      simp [measure_singleton]
  rw [Filter.eventually_iff, mem_ae_iff]
  have hsub : {z : Fin k → ℝ | Function.Injective z}ᶜ =
      ⋃ (i : Fin k) (j : Fin k) (_ : i ≠ j), {z : Fin k → ℝ | z i = z j} := by
    ext z; simp [Function.Injective, not_forall]; tauto
  rw [hsub]
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_
  by_cases hne : i = j
  · subst hne; simp
  · simpa [hne] using hij i j hne

private lemma ae_good_uniform (n : ℕ) (ε : ℝ) :
    ∀ᵐ V : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1),
      (∀ i : Fin n, V i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i : Fin n, ∀ k ∈ Finset.range (n + 1), V i ≠ ε + (k : ℝ) / (n : ℝ)) ∧
      Function.Injective V := by
  have : NullSingletonClass (uniformMeasure 0 1) := nullSingletonClass_uniformMeasure_zero_one
  have h1 : ∀ᵐ V : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1),
      ∀ i : Fin n, V i ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [MeasureTheory.ae_all_iff]
    intro i
    have heval := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure 0 1) i
    refine heval.quasiMeasurePreserving.ae ?_
    rw [ae_iff]
    change (uniformMeasure 0 1) (Set.Ioo (0 : ℝ) 1)ᶜ = 0
    rw [measure_compl measurableSet_Ioo (by simp), uniformMeasure_zero_one_Ioo, measure_univ,
      tsub_self]
  have h2 : ∀ᵐ V : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1),
      ∀ i : Fin n, ∀ k ∈ Finset.range (n + 1), V i ≠ ε + (k : ℝ) / (n : ℝ) := by
    rw [MeasureTheory.ae_all_iff]; intro i
    rw [MeasureTheory.ae_all_iff]; intro k
    rw [ae_iff]
    by_cases hk : k ∈ Finset.range (n + 1)
    · simp only [hk, true_imp_iff, not_not]; exact Measure.pi_hyperplane _ i _
    · simp [hk]
  exact h1.and (h2.and (ae_non_injective_pi_uniformMeasure n))

private lemma exists_empirical_gt_iff_exists_count_le {n : ℕ} [Nonempty (Fin n)] {ε : ℝ}
    (hε0 : 0 < ε) (_hε1 : ε ≤ 1) {V : Fin n → ℝ}
    (hV_Ioo : ∀ i : Fin n, V i ∈ Set.Ioo (0 : ℝ) 1)
    (_hV_ne : ∀ i : Fin n, ∀ k ∈ Finset.range (n + 1), V i ≠ ε + (k : ℝ) / (n : ℝ)) :
    (∃ t : ℝ, ε < empiricalCdfOfFintype (fun i ↦ 1 - V i) t - cdf (uniformMeasure 0 1) t) ↔
      ∃ k ∈ Finset.range n,
        (Finset.univ.filter fun i : Fin n ↦ V i ≤ ε + (k : ℝ) / (n : ℝ)).card ≤ k := by
  have hn : 0 < n := by simpa using Fintype.card_pos (α := Fin n)
  let U : Fin n → ℝ := fun i ↦ 1 - V i
  have hU_Ioo : ∀ i, U i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦
    ⟨sub_pos.mpr (hV_Ioo i).2, sub_lt_self 1 (hV_Ioo i).1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · rintro ⟨t, ht⟩
    have ht0 : 0 ≤ t := by
      by_contra hlt
      have hle : t ≤ 0 := (lt_of_not_ge hlt).le
      have hc1 : cdf (uniformMeasure 0 1) t = 0 := by
        rw [cdf_uniformMeasure zero_lt_one]; split_ifs; rfl
      have hc2 : empiricalCdfOfFintype U t = 0 := by
        rw [empiricalCdfOfFintype_apply]
        have hsum : ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (U i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
            (fun hi ↦ absurd (Set.mem_Iic.mp hi) (not_le.mpr (by linarith [(hU_Ioo i).1]))) _
        rw [hsum, mul_zero]
      linarith
    have ht1 : t < 1 := by
      by_contra hge
      have h1t : 1 ≤ t := not_lt.mp hge
      have hc1 : cdf (uniformMeasure 0 1) t = 1 := by
        rw [cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith
      have hc2 : empiricalCdfOfFintype U t ≤ 1 := empiricalCdfOfFintype_le_one U t
      linarith
    have hcdf : cdf (uniformMeasure 0 1) t = t := by
      rw [cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith
    rw [hcdf, empiricalCdfOfFintype_apply, Fintype.card_fin] at ht
    let S := Finset.univ.filter fun i : Fin n ↦ U i ≤ t
    have hsum : ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (U i) = (S.card : ℝ) := by
      trans ∑ _i ∈ S, (1 : ℝ)
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : U i ≤ t <;> simp [hi]
      · simp
    rw [hsum] at ht
    have hS_pos : 0 < S.card := by
      by_contra h0
      have hcard0 : S.card = 0 := Nat.eq_zero_of_not_pos h0
      rw [hcard0, Nat.cast_zero, mul_zero] at ht
      linarith
    let k := n - S.card
    have hk_lt : k < n := Nat.sub_lt hn hS_pos
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    have hcard_le : S.card ≤ n := by simpa using S.card_le_univ
    have hS_eq : (S.card : ℝ) = ((n - k : ℕ) : ℝ) := by congr 1; omega
    have ht_lt : (k : ℝ) / (n : ℝ) < 1 - t - ε := by
      rw [hS_eq, Nat.cast_sub hk_lt.le, inv_mul_eq_div] at ht
      have hdiv : ((n : ℝ) - (k : ℝ)) / (n : ℝ) = 1 - (k : ℝ) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    have hsub : (Finset.univ.filter fun i : Fin n ↦ V i ≤ ε + (k : ℝ) / (n : ℝ)) ⊆ Sᶜ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, S] at hi ⊢
      intro hUi
      have hVi : V i = 1 - U i := by simp [U]
      linarith
    calc
      (Finset.univ.filter fun i : Fin n ↦ V i ≤ ε + (k : ℝ) / (n : ℝ)).card
        ≤ (Sᶜ).card := Finset.card_le_card hsub
      _ = n - S.card := by simp [Finset.card_compl, Fintype.card_fin]
      _ = k := rfl
  · rintro ⟨k, hk_mem, hcount⟩
    have hk_lt : k < n := Finset.mem_range.mp hk_mem
    let c : ℝ := ε + (k : ℝ) / (n : ℝ)
    let A := Finset.univ.filter fun i : Fin n ↦ V i ≤ c
    have hA_le : A.card ≤ k := hcount
    have hc_lt_one : c < 1 := by
      by_contra hge
      have h1c : 1 ≤ c := not_lt.mp hge
      have hA_eq : A = Finset.univ := by
        ext i
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (hV_Ioo i).2.le.trans h1c
      have hcard : A.card = n := by rw [hA_eq]; simp
      omega
    have hc_pos : 0 < c := by positivity
    have hAc_nonempty : Aᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hA_eq : A = Finset.univ := by rw [← compl_compl A, hempty]; simp
      have hcard : A.card = n := by rw [hA_eq]; simp
      omega
    have hgt : ∀ i ∈ Aᶜ, c < V i := fun i hi ↦ by
      simpa [A, Finset.mem_compl, Finset.mem_filter] using hi
    let m := Aᶜ.inf' hAc_nonempty (fun i ↦ V i - c)
    have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun i hi ↦ sub_pos.mpr (hgt i hi)
    let δ : ℝ := min (m / 2) ((1 - c) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hm_pos) (half_pos (sub_pos.mpr hc_lt_one))
    have hδ_lt_m : δ < m := (min_le_left _ _).trans_lt (half_lt_self hm_pos)
    have hδ_lt_1c : δ < 1 - c := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hc_lt_one))
    let t : ℝ := 1 - c - δ
    have ht_pos : 0 < t := by linarith
    have ht_lt_one : t < 1 := by linarith
    refine ⟨t, ?_⟩
    have hcdf : cdf (uniformMeasure 0 1) t = t := by
      rw [cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith
    rw [hcdf, empiricalCdfOfFintype_apply, Fintype.card_fin]
    have hAc_le : ∀ i ∈ Aᶜ, U i ≤ t := fun i hi ↦ by
      have hm_le : m ≤ V i - c := Finset.inf'_le _ hi
      have : V i - c > δ := hδ_lt_m.trans_le hm_le
      simp only [U]; linarith
    have hsum_ge : ((Aᶜ).card : ℝ) ≤ ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (U i) := by
      have h1 : ∑ i ∈ Aᶜ, (1 : ℝ) ≤
          ∑ i ∈ Aᶜ, (Set.Iic t).indicator (1 : ℝ → ℝ) (U i) :=
        Finset.sum_le_sum fun i hi ↦ by
          rw [Set.indicator_of_mem (Set.mem_Iic.mpr (hAc_le i hi)), Pi.one_apply]
      have h2 : ∑ i ∈ Aᶜ, (Set.Iic t).indicator (1 : ℝ → ℝ) (U i) ≤
          ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (U i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ by
          by_cases hi : U i ≤ t <;> simp [hi]
      simpa using h1.trans h2
    have hAc_card_real : (n : ℝ) - (k : ℝ) ≤ ((Aᶜ).card : ℝ) := by
      have hAc_card : n - k ≤ (Aᶜ).card := by
        rw [Finset.card_compl, Fintype.card_fin]; exact Nat.sub_le_sub_left hcount n
      have hsub_eq : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_lt.le
      exact_mod_cast hsub_eq ▸ (by exact_mod_cast hAc_card : ((n - k : ℕ) : ℝ) ≤ ((Aᶜ).card : ℝ))
    have hemp_ge : ((n : ℝ) - (k : ℝ)) / (n : ℝ) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (U i) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hAc_card_real.trans hsum_ge) (inv_nonneg.mpr hn_pos.le)
    have heq_rhs : ((n : ℝ) - (k : ℝ)) / (n : ℝ) - t = ε + δ := by
      have : ((n : ℝ) - (k : ℝ)) / (n : ℝ) = 1 - (k : ℝ) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      simp only [t, c]; linarith
    linarith

private noncomputable def crossingCount (n : ℕ) (ε : ℝ) (V : Fin n → ℝ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ V i ≤ ε + (k : ℝ) / (n : ℝ)).card

private lemma monotone_crossingCount (n : ℕ) (ε : ℝ) (V : Fin n → ℝ) :
    Monotone (crossingCount n ε V) := by
  intro i j hij
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  have hij' : (i : ℝ) / (n : ℝ) ≤ (j : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)
  linarith

private def crossingEvent (n : ℕ) (ε : ℝ) (k : ℕ) : Set (Fin n → ℝ) :=
  {V : Fin n → ℝ | crossingCount n ε V k = k ∧ ∀ i < k, i + 1 ≤ crossingCount n ε V i}

private lemma measurable_crossingCount (n : ℕ) (ε : ℝ) (k : ℕ) :
    Measurable (fun V : Fin n → ℝ ↦ crossingCount n ε V k) := by
  have heq : (fun V : Fin n → ℝ ↦ crossingCount n ε V k) =
      fun V ↦ ∑ i : Fin n, if V i ≤ ε + (k : ℝ) / (n : ℝ) then 1 else 0 := by
    ext V
    rw [crossingCount, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const

private lemma measurableSet_crossingEvent (n : ℕ) (ε : ℝ) (k : ℕ) :
    MeasurableSet (crossingEvent n ε k) := by
  have heq : crossingEvent n ε k =
      {V : Fin n → ℝ | crossingCount n ε V k = k} ∩
        ⋂ i ∈ Finset.range k, {V : Fin n → ℝ | i + 1 ≤ crossingCount n ε V i} := by
    ext V
    simp [crossingEvent, Finset.mem_range]
  rw [heq]
  refine ((measurable_crossingCount n ε k) (MeasurableSet.singleton k)).inter ?_
  exact Finset.measurableSet_biInter _ fun i _ ↦
    (measurable_crossingCount n ε i) measurableSet_Ici

private lemma measure_crossingEvent {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {k : ℕ} (hk : k ≤ Nat.floor ((n : ℝ) * (1 - ε))) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) (crossingEvent n ε k) =
      ENNReal.ofReal (birnbaumTingeyTerm n ε k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_le_real : (k : ℝ) ≤ (n : ℝ) * (1 - ε) :=
    (Nat.le_floor_iff (mul_nonneg hn_pos.le (sub_nonneg.mpr hε1))).mp hk
  have hk_lt_n : k < n := by
    by_contra hge
    have hn_le_k : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp hge)
    nlinarith
  have hc_le_one : ε + (k : ℝ) / (n : ℝ) ≤ 1 := by
    have : (k : ℝ) / (n : ℝ) ≤ 1 - ε := (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith
  rcases eq_or_lt_of_le hc_le_one with hc_eq | hc_lt
  · have hterm0 : birnbaumTingeyTerm n ε k = 0 := by
      rcases k with _ | m
      · have hε_eq : ε = 1 := by simpa using hc_eq
        simp [hε_eq, hk_lt_n.ne']
      · simp only [birnbaumTingeyTerm_succ, one_div]
        have hbase : 1 - ε - ((m + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ = 0 := by
          rw [← div_eq_mul_inv]; linarith
        have hexp : n - (m + 1) ≠ 0 := by omega
        rw [hbase, zero_pow hexp, mul_zero]
    rw [hterm0, ENNReal.ofReal_zero]
    refine measure_mono_null (fun V hV ↦ ?_) (by
      have hbad : (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)
          {V : Fin n → ℝ | ¬ ∀ i : Fin n, V i < 1} = 0 := by
        rw [← ae_iff]
        filter_upwards [ae_good_uniform n ε] with V hV
        exact fun i ↦ (hV.1 i).2
      exact hbad)
    intro hlt1
    have hcount_n : crossingCount n ε V k = n := by
      rw [crossingCount]
      trans (Finset.univ : Finset (Fin n)).card
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (hlt1 i).le.trans hc_eq.symm.le
      · simp
    have hcount_k : crossingCount n ε V k = k := hV.1
    omega
  · let c : ℝ := ε + (k : ℝ) / (n : ℝ)
    let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
    have hc_pos : 0 < c := by positivity
    let piece : Finset (Fin n) → Set (Fin n → ℝ) := fun S ↦
      {V : Fin n → ℝ | (∀ i ∈ S, V i ≤ c) ∧ (∀ i ∉ S, c < V i) ∧
        ∀ i < k, i + 1 ≤ (S.filter fun j ↦ V j ≤ ε + (i : ℝ) / (n : ℝ)).card}
    have hfilt_eq : ∀ (V : Fin n → ℝ) (S : Finset (Fin n)) (i : ℕ),
        (∀ j ∈ S, V j ≤ c) → (∀ j ∉ S, c < V j) → i < k →
        (Finset.univ.filter fun j : Fin n ↦ V j ≤ ε + (i : ℝ) / (n : ℝ)) =
          S.filter fun j ↦ V j ≤ ε + (i : ℝ) / (n : ℝ) := by
      intro V S i _ hgt hi
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hj ↦ ⟨?_, hj⟩, fun hj ↦ hj.2⟩
      by_contra hjS
      have h1 : (i : ℝ) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.le) hn_pos.le
      have h2 := hgt j hjS
      simp only [c] at h2
      linarith
    have hpart : crossingEvent n ε k =
        ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, piece S := by
      ext V
      simp only [crossingEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, exists_prop, piece]
      constructor
      · rintro ⟨hcard, hlt⟩
        let S := Finset.univ.filter fun i : Fin n ↦ V i ≤ c
        have hle : ∀ i ∈ S, V i ≤ c := fun i hi ↦ (Finset.mem_filter.mp hi).2
        have hgt : ∀ i ∉ S, c < V i := fun i hi ↦ by simpa [S, Finset.mem_filter] using hi
        refine ⟨S, hcard, hle, hgt, fun i hi ↦ ?_⟩
        rw [← hfilt_eq V S i hle hgt hi]
        exact hlt i hi
      · rintro ⟨S, hScard, hle, hgt, hsub⟩
        have hS : (Finset.univ.filter fun i : Fin n ↦ V i ≤ c) = S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hi ↦ by by_contra hiS; linarith [hgt i hiS], fun hi ↦ hle i hi⟩
        refine ⟨by rw [crossingCount, hS, hScard], fun i hi ↦ ?_⟩
        rw [crossingCount, hfilt_eq V S i hle hgt hi]
        exact hsub i hi
    have hdisj : Set.PairwiseDisjoint
        ↑((Finset.univ : Finset (Fin n)).powersetCard k) piece := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro V hV1 hV2
      apply hne
      ext i
      exact ⟨fun hi ↦ by by_contra hi2; linarith [hV1.1 i hi, hV2.2.1 i hi2],
        fun hi ↦ by by_contra hi1; linarith [hV2.1 i hi, hV1.2.1 i hi1]⟩
    have hmeas_piece : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        MeasurableSet (piece S) := by
      intro S _
      have hs1 : MeasurableSet {V : Fin n → ℝ | ∀ i ∈ S, V i ≤ c} := by
        rw [show {V : Fin n → ℝ | ∀ i ∈ S, V i ≤ c} = ⋂ i ∈ S, {V | V i ≤ c} by ext; simp]
        exact Finset.measurableSet_biInter _ fun i _ ↦
          measurableSet_le (measurable_pi_apply i) measurable_const
      have hs2 : MeasurableSet {V : Fin n → ℝ | ∀ i ∉ S, c < V i} := by
        rw [show {V : Fin n → ℝ | ∀ i ∉ S, c < V i} = ⋂ i ∈ (Finset.univ \ S), {V | c < V i} by
          ext; simp]
        exact Finset.measurableSet_biInter _ fun i _ ↦
          measurableSet_lt measurable_const (measurable_pi_apply i)
      have hmf : ∀ i : ℕ, Measurable (fun V : Fin n → ℝ ↦
          (S.filter fun j ↦ V j ≤ ε + (i : ℝ) / (n : ℝ)).card) := fun i ↦ by
        have heq : (fun V : Fin n → ℝ ↦
            (S.filter fun j ↦ V j ≤ ε + (i : ℝ) / (n : ℝ)).card) =
            fun V ↦ ∑ j ∈ S, if V j ≤ ε + (i : ℝ) / (n : ℝ) then 1 else 0 := by
          ext V
          rw [Finset.card_filter]
        rw [heq]
        exact Finset.measurable_sum S fun j _ ↦
          Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
            measurable_const measurable_const
      have hs3 : MeasurableSet {V : Fin n → ℝ |
          ∀ i < k, i + 1 ≤ (S.filter fun j ↦ V j ≤ ε + (i : ℝ) / (n : ℝ)).card} := by
        rw [show {V : Fin n → ℝ |
            ∀ i < k, i + 1 ≤ (S.filter fun j ↦ V j ≤ ε + (i : ℝ) / (n : ℝ)).card} =
            ⋂ i ∈ Finset.range k, {V |
              i + 1 ≤ (S.filter fun j ↦ V j ≤ ε + (i : ℝ) / (n : ℝ)).card} by
          ext; simp [Finset.mem_range]]
        exact Finset.measurableSet_biInter _ fun i _ ↦ (hmf i) measurableSet_Ici
      exact hs1.inter (hs2.inter hs3)
    have hpiece_val : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        μn (piece S) =
          ENNReal.ofReal ((if k = 0 then 1 else ε * (ε + (k : ℝ) / (n : ℝ)) ^ (k - 1)) *
            (1 - ε - (k : ℝ) / (n : ℝ)) ^ (n - k)) := by
      intro S hSmem
      obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hSmem
      have hScard_c : (Finset.univ \ S).card = n - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          hScard]
      let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (· ∈ S)
      have heSplit : MeasurePreserving eSplit μn
          ((Measure.pi fun _ : {i : Fin n // i ∈ S} ↦ uniformMeasure 0 1).prod
           (Measure.pi fun _ : {i : Fin n // ¬ i ∈ S} ↦ uniformMeasure 0 1)) := by
        convert MeasureTheory.measurePreserving_piEquivPiSubtypeProd
          (fun _ : Fin n ↦ uniformMeasure 0 1) (· ∈ S)
      let eS := S.equivFinOfCardEq hScard
      let eSc : {i : Fin n // ¬ i ∈ S} ≃ Fin (n - k) :=
        (Equiv.subtypeEquivRight (by simp [Finset.mem_sdiff])).trans
          ((Finset.univ \ S).equivFinOfCardEq hScard_c)
      let eL := MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // i ∈ S} ↦ ℝ) eS.symm
      let eR := MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // ¬ i ∈ S} ↦ ℝ) eSc.symm
      have heL : MeasurePreserving eL
          (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1)
          (Measure.pi fun _ : {i : Fin n // i ∈ S} ↦ uniformMeasure 0 1) :=
        MeasureTheory.measurePreserving_piCongrLeft
          (fun _ : {i : Fin n // i ∈ S} ↦ uniformMeasure 0 1) eS.symm
      have heR : MeasurePreserving eR
          (Measure.pi fun _ : Fin (n - k) ↦ uniformMeasure 0 1)
          (Measure.pi fun _ : {i : Fin n // ¬ i ∈ S} ↦ uniformMeasure 0 1) :=
        MeasureTheory.measurePreserving_piCongrLeft
          (fun _ : {i : Fin n // ¬ i ∈ S} ↦ uniformMeasure 0 1) eSc.symm
      have heSplit_mem : ∀ u v {s : Fin n} (hs : s ∈ S),
          eSplit.symm (u, v) s = u ⟨s, hs⟩ := fun u v s hs ↦ by
        simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd, hs]
      have heSplit_notMem : ∀ u v {s : Fin n} (hs : ¬ s ∈ S),
          eSplit.symm (u, v) s = v ⟨s, hs⟩ := fun u v s hs ↦ by
        simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd, hs]
      have heL_apply : ∀ (z : Fin k → ℝ) (j : Fin k), eL z (eS.symm j) = z j := fun z j ↦
        MeasurableEquiv.piCongrLeft_apply_apply
          (β := fun _ : {i : Fin n // i ∈ S} ↦ ℝ) eS.symm z j
      have heL_apply' : ∀ (z : Fin k → ℝ) (s : {i : Fin n // i ∈ S}), eL z s = z (eS s) :=
        fun z s ↦ by simpa using heL_apply z (eS s)
      have heR_apply : ∀ (w : Fin (n - k) → ℝ) (j : Fin (n - k)), eR w (eSc.symm j) = w j :=
        fun w j ↦ MeasurableEquiv.piCongrLeft_apply_apply
          (β := fun _ : {i : Fin n // ¬ i ∈ S} ↦ ℝ) eSc.symm w j
      have heR_apply' : ∀ (w : Fin (n - k) → ℝ) (s : {i : Fin n // ¬ i ∈ S}),
          eR w s = w (eSc s) := fun w s ↦ by simpa using heR_apply w (eSc s)
      let A_k : Set (Fin k → ℝ) :=
        {z : Fin k → ℝ | (∀ j : Fin k, z j ≤ c) ∧
          ∀ i < k, i + 1 ≤ (Finset.univ.filter fun j : Fin k ↦ z j ≤ ε + (i : ℝ) / (n : ℝ)).card}
      let B_nk : Set (Fin (n - k) → ℝ) := {w : Fin (n - k) → ℝ | ∀ j : Fin (n - k), c < w j}
      have hcard_eq : ∀ (z : Fin k → ℝ) (w : Fin (n - k) → ℝ) (i : ℕ),
          (Finset.univ.filter fun j : Fin k ↦ z j ≤ ε + (i : ℝ) / (n : ℝ)).card =
          (S.filter fun s ↦ ((eSplit.symm (eL z, eR w)) s) ≤ ε + (i : ℝ) / (n : ℝ)).card :=
        fun z w i ↦ Finset.card_bij (fun j _ ↦ (eS.symm j).1)
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact ⟨(eS.symm j).2, by rwa [heSplit_mem _ _ (eS.symm j).2, heL_apply]⟩)
          (fun _ _ _ _ h ↦ eS.symm.injective (Subtype.ext h))
          (fun s hs ↦ by
            simp only [Finset.mem_filter] at hs
            rw [heSplit_mem _ _ hs.1, heL_apply'] at hs
            exact ⟨eS ⟨s, hs.1⟩, by simpa using hs.2, by simp⟩)
      have hpre_prod : ((eSplit.symm ∘ Prod.map eL eR) ⁻¹' piece S) = A_k ×ˢ B_nk := by
        ext ⟨z, w⟩
        simp only [Set.mem_preimage, Function.comp_apply, Prod.map_apply,
          Set.mem_prod, A_k, B_nk, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hle, hgt, hsub⟩
          refine ⟨⟨fun j ↦ ?_, fun i hi ↦ ?_⟩, fun j ↦ ?_⟩
          · have hj := hle (eS.symm j).1 (eS.symm j).2
            rwa [heSplit_mem _ _ (eS.symm j).2, heL_apply] at hj
          · rw [hcard_eq z w i]; exact hsub i hi
          · have hj := hgt (eSc.symm j).1 (eSc.symm j).2
            rwa [heSplit_notMem _ _ (eSc.symm j).2, heR_apply] at hj
        · rintro ⟨⟨hz_le, hz_sub⟩, hw_gt⟩
          refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun i hi ↦ ?_⟩
          · rw [heSplit_mem _ _ hs, heL_apply']; exact hz_le (eS ⟨s, hs⟩)
          · rw [heSplit_notMem _ _ hs, heR_apply']; exact hw_gt (eSc ⟨s, hs⟩)
          · rw [← hcard_eq z w i]; exact hz_sub i hi
      have hmp_full := heSplit.symm.comp (heL.prod heR)
      rw [← hmp_full.measure_preimage (hmeas_piece S hSmem).nullMeasurableSet, hpre_prod,
        Measure.prod_prod]
      have hA_val : (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) A_k =
          ENNReal.ofReal (if k = 0 then 1 else ε * (ε + (k : ℝ) / (n : ℝ)) ^ (k - 1)) := by
        rcases k with _ | m
        · have : A_k = Set.univ := by ext z; simp [A_k]
          rw [this, Measure.pi_empty_univ]; simp
        · have hle_c : ε + ((m : ℕ) : ℝ) * (1 / (n : ℝ)) ≤ c := by
            simp only [c, one_div, ← div_eq_mul_inv]
            have : (m : ℝ) / (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) hn_pos.le
            linarith
          have hae : A_k =ᵐ[Measure.pi fun _ : Fin (m + 1) ↦ uniformMeasure 0 1]
              unorderedBallotSet (m + 1) ε (1 / (n : ℝ)) := by
            filter_upwards [ae_good_uniform (m + 1) ε] with z hz
            rcases hz with ⟨hz_Ioo, _, hz_inj⟩
            simp only [A_k, unorderedBallotSet, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨_, hsub⟩
              refine ⟨fun j ↦ (hz_Ioo j).1, hz_inj, fun i ↦ ?_⟩
              rw [TauCeti.orderStatistic_le_iff]
              simpa [one_div, mul_comm, div_eq_mul_inv] using hsub i.1 i.2
            · rintro ⟨_, _, hstat⟩
              refine ⟨fun j ↦ ?_, fun i hi ↦ ?_⟩
              · have hmax : z j ≤ TauCeti.orderStatistic (Fin.last m) z := by
                  rw [TauCeti.orderStatistic_def]
                  simpa using (Tuple.monotone_sort z) (Fin.le_last ((Tuple.sort z).symm j))
                have hlast := hstat (Fin.last m)
                simp only [Fin.val_last] at hlast
                linarith
              · have := hstat ⟨i, hi⟩
                rw [TauCeti.orderStatistic_le_iff] at this
                simpa [one_div, mul_comm, div_eq_mul_inv] using this
          rw [measure_congr hae, measure_pi_uniformMeasure_unorderedBallotSet (m + 1) hε0.le
            (by positivity) (Or.inr (by simp only [Nat.succ_sub_one]; linarith))]
          simp [one_div, ← div_eq_mul_inv]
      have hB_val := measure_pi_uniformMeasure_Ioi (n - k) hc_pos.le hc_le_one
      rw [hA_val, hB_val, ← ENNReal.ofReal_mul (by rcases k with _ | m <;> [norm_num; positivity])]
      congr 1; simp only [c]; ring_nf
    rw [hpart, measure_biUnion_finset hdisj hmeas_piece, Finset.sum_congr rfl hpiece_val,
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rcases k with _ | m
    · simp [birnbaumTingeyTerm]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        birnbaumTingeyTerm_succ, one_div, ← div_eq_mul_inv]
      ring

private lemma birnbaumTingeyTerm_nonneg {n : ℕ} (hn : 0 < n) {ε : ℝ} (_hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {k : ℕ} (hk : k ≤ Nat.floor ((n : ℝ) * (1 - ε))) :
    0 ≤ birnbaumTingeyTerm n ε k := by
  have hm_le : (Nat.floor ((n : ℝ) * (1 - ε)) : ℝ) ≤ (n : ℝ) * (1 - ε) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hε1))
  have hk_le_real : (k : ℝ) ≤ (n : ℝ) * (1 - ε) := (Nat.cast_le.mpr hk).trans hm_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : 0 ≤ 1 - ε - (k : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hn_pos]
    linarith
  rcases k with _ | r
  · simp only [birnbaumTingeyTerm_zero]
    exact pow_nonneg (sub_nonneg.mpr hε1) n
  · simp only [birnbaumTingeyTerm_succ, one_div, ← div_eq_mul_inv]
    positivity

private lemma measurableSet_oneSidedUniformSup_gt (n : ℕ) [Nonempty (Fin n)] (ε : ℝ) :
    MeasurableSet {U : Fin n → ℝ |
      ∃ t : ℝ, ε < empiricalCdfOfFintype U t - cdf (uniformMeasure 0 1) t} := by
  have heq :
      {U : Fin n → ℝ | ∃ t : ℝ, ε < empiricalCdfOfFintype U t - cdf (uniformMeasure 0 1) t} =
      ⋃ q : ℚ, {U : Fin n → ℝ |
        ε < empiricalCdfOfFintype U (q : ℝ) - cdf (uniformMeasure 0 1) (q : ℝ)} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      have hright : ContinuousWithinAt
          (fun s ↦ empiricalCdfOfFintype U s - cdf (uniformMeasure 0 1) s) (Set.Ici t) t :=
        (continuousWithinAt_empiricalCdfOfFintype_Ici U t).sub
          ((cdf (uniformMeasure 0 1)).right_continuous t)
      obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t
      choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
      have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (nhdsWithin t (Set.Ici t)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
            (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le))
          (Eventually.of_forall fun k ↦ (hq1 k).le)
      obtain ⟨k, hk⟩ := ((tendsto_order.mp (hright.tendsto.comp hq_lim)).1 ε ht).exists
      exact ⟨q k, hk⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, hq⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦ measurableSet_lt measurable_const
    ((measurable_empiricalCdfOfFintype_apply (q : ℝ)).sub measurable_const)

private lemma measure_pi_oneSidedUniformSup_gt {n : ℕ} [Nonempty (Fin n)] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) {U : Fin n → ℝ |
        ∃ t : ℝ, ε < empiricalCdfOfFintype U t - cdf (uniformMeasure 0 1) t} =
      ENNReal.ofReal (birnbaumTingeySum n ε) := by
  have hn : 0 < n := by simpa using Fintype.card_pos (α := Fin n)
  let E_U : Set (Fin n → ℝ) := {U : Fin n → ℝ |
    ∃ t : ℝ, ε < empiricalCdfOfFintype U t - cdf (uniformMeasure 0 1) t}
  let E_V : Set (Fin n → ℝ) := (fun (V : Fin n → ℝ) i ↦ 1 - V i) ⁻¹' E_U
  rw [← (measurePreserving_pi_one_sub n).measure_preimage
    (measurableSet_oneSidedUniformSup_gt n ε).nullMeasurableSet]
  change (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) E_V =
    ENNReal.ofReal (birnbaumTingeySum n ε)
  let m := Nat.floor ((n : ℝ) * (1 - ε))
  have hae : E_V =ᵐ[Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1]
      ⋃ k ∈ Finset.range (m + 1), crossingEvent n ε k := by
    filter_upwards [ae_good_uniform n ε] with V hV
    rcases hV with ⟨hV_Ioo, hV_ne, _⟩
    simp only [Set.mem_ofPred_eq, E_V, Set.mem_preimage, E_U, Set.mem_iUnion, Finset.mem_range,
      exists_prop]
    rw [exists_empirical_gt_iff_exists_count_le hε0 hε1 hV_Ioo hV_ne]
    constructor
    · rintro ⟨k, hk_mem, hle⟩
      have hex : ∃ j, crossingCount n ε V j ≤ j := ⟨k, hle⟩
      classical
      let k₀ := Nat.find hex
      have hk₀_le : crossingCount n ε V k₀ ≤ k₀ := Nat.find_spec hex
      have hk₀_min : ∀ i < k₀, i + 1 ≤ crossingCount n ε V i := fun i hi ↦ by
        have := Nat.find_min hex hi; omega
      have hk₀_eq : crossingCount n ε V k₀ = k₀ := by
        rcases k₀ with _ | j
        · exact Nat.le_zero.mp hk₀_le
        · have hj := hk₀_min j (Nat.lt_succ_self j)
          have hmono := monotone_crossingCount n ε V (Nat.le_succ j)
          rw [Nat.succ_eq_add_one] at hmono
          omega
      have hk₀_lt_n : k₀ < n := (Nat.find_min' hex hle).trans_lt (Finset.mem_range.mp hk_mem)
      have hk₀_le_m : k₀ ≤ m := by
        refine Nat.le_floor ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlt1 : ε + (k₀ : ℝ) / (n : ℝ) < 1 := by
          by_contra hge
          have h1 : 1 ≤ ε + (k₀ : ℝ) / (n : ℝ) := not_lt.mp hge
          have hcount_n : crossingCount n ε V k₀ = n := by
            rw [crossingCount]
            trans (Finset.univ : Finset (Fin n)).card
            · congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact (hV_Ioo i).2.le.trans h1
            · simp
          omega
        nlinarith [div_mul_cancel₀ (k₀ : ℝ) hn_pos.ne']
      exact ⟨k₀, Nat.lt_succ_of_le hk₀_le_m, hk₀_eq, hk₀_min⟩
    · rintro ⟨k, hk_lt_m1, hk_eq, _⟩
      have hk_le_m : k ≤ m := Nat.lt_succ_iff.mp hk_lt_m1
      have hm_le_real : (m : ℝ) ≤ (n : ℝ) * (1 - ε) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hε1))
      have hk_lt_n : k < n := by
        by_contra hge
        have hn_le_k : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp hge)
        have hk_le_m' : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk_le_m
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        nlinarith
      exact ⟨k, Finset.mem_range.mpr hk_lt_n, hk_eq.le⟩
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range (m + 1)) (crossingEvent n ε) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro V hV1 hV2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := hV1.1; have h2 := hV2.2 k₁ hlt; omega
    · have h1 := hV2.1; have h2 := hV1.2 k₂ hlt; omega
  rw [measure_congr hae, measure_biUnion_finset hdisj (fun k _ ↦ measurableSet_crossingEvent n ε k)]
  have hsum : ∑ k ∈ Finset.range (m + 1),
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) (crossingEvent n ε k) =
      ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal (birnbaumTingeyTerm n ε k) :=
    Finset.sum_congr rfl fun k hk ↦
      measure_crossingEvent hn hε0 hε1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun k hk ↦
    birnbaumTingeyTerm_nonneg hn hε0.le hε1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]
  rfl

/-- **Birnbaum–Tingey (1951) / Smirnov (1944) exact finite-sample formula** (strict threshold):
for any sample size `n ≥ 1`, any `ε ∈ (0, 1]`, and i.i.d. `uniformMeasure 0 1` random variables
`X : Fin n → Ω → ℝ` on a probability space `(Ω, P)`,
`P.real {ω | ∃ t, ε < F_n(t) - t} = birnbaumTingeySum n ε`. -/
theorem measureReal_oneSidedUniformSup_gt_eq_birnbaumTingeySum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} [Nonempty (Fin n)] {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = uniformMeasure 0 1)
    (hX_indep : iIndepFun X P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    P.real {ω | ∃ t : ℝ, ε < empiricalCdfOfFintype (fun i ↦ X i ω) t -
        cdf (uniformMeasure 0 1) t} =
      birnbaumTingeySum n ε := by
  have hn : 0 < n := by simpa using Fintype.card_pos (α := Fin n)
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1 := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)] at hX_indep
    rw [hX_indep]; congr 1; exact funext hX_law
  have hpre : {ω | ∃ t : ℝ, ε < empiricalCdfOfFintype (fun i ↦ X i ω) t -
      cdf (uniformMeasure 0 1) t} = (fun ω i ↦ X i ω) ⁻¹' {U : Fin n → ℝ |
        ∃ t : ℝ, ε < empiricalCdfOfFintype U t - cdf (uniformMeasure 0 1) t} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply (Measurable.of_eval hX_meas)
    (measurableSet_oneSidedUniformSup_gt n ε), hpi,
    measure_pi_oneSidedUniformSup_gt hε0 hε1, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun k hk ↦
    birnbaumTingeyTerm_nonneg hn hε0.le hε1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private lemma exists_empirical_ge_iff_finite {n : ℕ} [Nonempty (Fin n)]
    (U : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∃ t : ℝ, ε ≤ empiricalCdfOfFintype U t - cdf (uniformMeasure 0 1) t) ↔
      (ε ≤ empiricalCdfOfFintype U 0 - cdf (uniformMeasure 0 1) 0 ∨
        ∃ i : Fin n, ε ≤ empiricalCdfOfFintype U (U i) - cdf (uniformMeasure 0 1) (U i)) := by
  refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun ⟨i, hi⟩ ↦ ⟨U i, hi⟩)⟩
  rintro ⟨t, ht⟩
  have hcdf_0 : cdf (uniformMeasure 0 1) 0 = 0 := by
    rw [cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith
  rcases le_or_gt t 0 with ht0 | ht0
  · have hcdf_t : cdf (uniformMeasure 0 1) t = 0 := by
      rw [cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith
    exact Or.inl (by linarith [monotone_empiricalCdfOfFintype U ht0])
  · rcases le_or_gt 1 t with ht1 | ht1
    · have hcdf_t : cdf (uniformMeasure 0 1) t = 1 := by
        rw [cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith
      exfalso; linarith [empiricalCdfOfFintype_le_one U t]
    · have hcdf_t : cdf (uniformMeasure 0 1) t = t := by
        rw [cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith
      let S := Finset.univ.filter fun i : Fin n ↦ U i ≤ t
      by_cases hS : S.Nonempty
      · obtain ⟨i₀, hi₀S, hi₀max⟩ := Finset.exists_max_image S U hS
        have hi₀_le : U i₀ ≤ t := (Finset.mem_filter.mp hi₀S).2
        have hemp_eq : empiricalCdfOfFintype U t = empiricalCdfOfFintype U (U i₀) := by
          simp only [empiricalCdfOfFintype_apply, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hiff : U i ≤ t ↔ U i ≤ U i₀ :=
            ⟨fun hi ↦ hi₀max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
              fun hi ↦ hi.trans hi₀_le⟩
          simp [hiff]
        rw [hemp_eq] at ht
        rcases le_or_gt (U i₀) 0 with hUi0 | hUi0
        · exact Or.inl (by linarith [monotone_empiricalCdfOfFintype U hUi0])
        · have hUi1 : U i₀ < 1 := hi₀_le.trans_lt ht1
          have hcdf_Ui : cdf (uniformMeasure 0 1) (U i₀) = U i₀ := by
            rw [cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith
          exact Or.inr ⟨i₀, by linarith⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hemp0 : empiricalCdfOfFintype U t = 0 := by
          rw [empiricalCdfOfFintype_apply]
          have hsum : ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (U i) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun hi ↦ by
              have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Set.mem_Iic.mp hi⟩
              simp [hS] at this) _
          rw [hsum, mul_zero]
        exfalso; linarith

private lemma measurableSet_oneSidedUniformSup_ge (n : ℕ) [Nonempty (Fin n)] {ε : ℝ}
    (hε : 0 < ε) :
    MeasurableSet {U : Fin n → ℝ |
      ∃ t : ℝ, ε ≤ empiricalCdfOfFintype U t - cdf (uniformMeasure 0 1) t} := by
  have heq : {U : Fin n → ℝ |
      ∃ t : ℝ, ε ≤ empiricalCdfOfFintype U t - cdf (uniformMeasure 0 1) t} =
      {U : Fin n → ℝ | ε ≤ empiricalCdfOfFintype U 0 - cdf (uniformMeasure 0 1) 0} ∪
        ⋃ i : Fin n, {U : Fin n → ℝ |
          ε ≤ empiricalCdfOfFintype U (U i) - cdf (uniformMeasure 0 1) (U i)} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    exact exists_empirical_ge_iff_finite U hε
  rw [heq]
  refine (measurableSet_le measurable_const
    ((measurable_empiricalCdfOfFintype_apply 0).sub measurable_const)).union
      (MeasurableSet.iUnion fun i ↦ measurableSet_le measurable_const ?_)
  have hmeas_eval : Measurable (fun U : Fin n → ℝ ↦ empiricalCdfOfFintype U (U i)) := by
    have hfun : (fun U : Fin n → ℝ ↦ empiricalCdfOfFintype U (U i)) =
        fun U ↦ ((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin n, if U j ≤ U i then (1 : ℝ) else 0 := by
      ext U; rw [empiricalCdfOfFintype_apply]; congr 1
    rw [hfun]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))
        measurable_const measurable_const)
  exact hmeas_eval.sub ((cdf (uniformMeasure 0 1)).mono.measurable.comp (measurable_pi_apply i))

/-- **Birnbaum–Tingey (1951) / Smirnov (1944) exact finite-sample formula** (non-strict threshold):
for any sample size `n ≥ 1`, any `ε ∈ (0, 1]`, and i.i.d. `uniformMeasure 0 1` random variables
`X : Fin n → Ω → ℝ` on a probability space `(Ω, P)`,
`P.real {ω | ∃ t, ε ≤ F_n(t) - t} = birnbaumTingeySum n ε`. -/
theorem measureReal_oneSidedUniformSup_ge_eq_birnbaumTingeySum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} [Nonempty (Fin n)] {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = uniformMeasure 0 1)
    (hX_indep : iIndepFun X P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    P.real {ω | ∃ t : ℝ, ε ≤ empiricalCdfOfFintype (fun i ↦ X i ω) t -
        cdf (uniformMeasure 0 1) t} =
      birnbaumTingeySum n ε := by
  have hn : 0 < n := by simpa using Fintype.card_pos (α := Fin n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1 := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)] at hX_indep
    rw [hX_indep]; congr 1; exact funext hX_law
  let E_ge : Set (Fin n → ℝ) := {U : Fin n → ℝ |
    ∃ t : ℝ, ε ≤ empiricalCdfOfFintype U t - cdf (uniformMeasure 0 1) t}
  let E_gt : Set (Fin n → ℝ) := {U : Fin n → ℝ |
    ∃ t : ℝ, ε < empiricalCdfOfFintype U t - cdf (uniformMeasure 0 1) t}
  have hpre : {ω | ∃ t : ℝ, ε ≤ empiricalCdfOfFintype (fun i ↦ X i ω) t -
      cdf (uniformMeasure 0 1) t} = (fun ω i ↦ X i ω) ⁻¹' E_ge := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply (Measurable.of_eval hX_meas)
    (measurableSet_oneSidedUniformSup_ge n hε0), hpi]
  have hae_Ioo : ∀ᵐ U : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1),
      ∀ i : Fin n, U i ∈ Set.Ioo (0 : ℝ) 1 := by
    have hae := (measurePreserving_pi_one_sub n).quasiMeasurePreserving.ae (ae_good_uniform n ε)
    filter_upwards [hae] with U hU i
    exact ⟨by linarith [(hU.1 i).2], by linarith [(hU.1 i).1]⟩
  have hae_grid : ∀ᵐ U : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1),
      ∀ i : Fin n, ∀ k ∈ Finset.Icc 1 n, U i ≠ (k : ℝ) / (n : ℝ) - ε := by
    rw [MeasureTheory.ae_all_iff]; intro i
    rw [MeasureTheory.ae_all_iff]; intro k
    rw [ae_iff]
    by_cases hk : k ∈ Finset.Icc 1 n
    · have : NullSingletonClass (uniformMeasure 0 1) := nullSingletonClass_uniformMeasure_zero_one
      simp only [hk, true_imp_iff, not_not]; exact Measure.pi_hyperplane _ i _
    · simp [hk]
  have hae_eq : E_ge =ᵐ[Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1] E_gt := by
    filter_upwards [hae_Ioo, hae_grid] with U hU_Ioo hU_grid
    simp only [Set.mem_ofPred_eq, E_ge, E_gt]
    refine ⟨?_, fun ⟨t, ht⟩ ↦ ⟨t, ht.le⟩⟩
    rw [exists_empirical_ge_iff_finite U hε0]
    rintro (h0 | ⟨i, hi_le⟩)
    · have hcdf_0 : cdf (uniformMeasure 0 1) 0 = 0 := by
        rw [cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith
      have hemp_0 : empiricalCdfOfFintype U 0 = 0 := by
        rw [empiricalCdfOfFintype_apply]
        have hsum : ∑ i : Fin n, (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (U i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
            (fun hi ↦ not_le.mpr (hU_Ioo i).1 (Set.mem_Iic.mp hi)) _
        rw [hsum, mul_zero]
      linarith
    · let S := Finset.univ.filter fun j : Fin n ↦ U j ≤ U i
      have hk_mem : S.card ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr
        ⟨Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩,
          by simpa using S.card_le_univ⟩
      rcases hU_Ioo i with ⟨hUi0, hUi1⟩
      have hcdf_i : cdf (uniformMeasure 0 1) (U i) = U i := by
        rw [cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith
      have hemp_i : empiricalCdfOfFintype U (U i) = (S.card : ℝ) / (n : ℝ) := by
        rw [empiricalCdfOfFintype_apply, Fintype.card_fin, inv_mul_eq_div]
        congr 1; trans ∑ _j ∈ S, (1 : ℝ)
        · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : U j ≤ U i <;> simp [hj]
        · simp
      have hne := hU_grid i S.card hk_mem
      exact ⟨U i, lt_of_le_of_ne hi_le fun heq ↦ hne (by linarith)⟩
  rw [measure_congr hae_eq, measure_pi_oneSidedUniformSup_gt hε0 hε1, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun k hk ↦
    birnbaumTingeyTerm_nonneg hn hε0.le hε1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

end BirnbaumTingeyFormula

end ProbabilityTheory
