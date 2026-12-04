module

public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Discrete Log-Concave Distributions on the Integers

This module develops discrete log-concave probability mass functions `p : ℤ → ℝ`, proving closure
operations, Keilson–Gerber unimodality and tail log-concavity, and Bobkov–Marsiglietti–Melbourne
sharp mode–variance inequalities under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.IsLogConcaveSeqOn`, `ProbabilityTheory.IsLogConcaveSeq`,
  `ProbabilityTheory.HasContiguousSupportInt`, `ProbabilityTheory.IsDiscreteLogConcaveDist`:
  discrete log-concavity on subsets of `ℤ`, contiguous support, and normalized discrete log-concave
  distributions, with closure under exponential tilting, reversal, translation, discrete concavity,
  and finite-sequence zero-extension.
- `ProbabilityTheory.upperTailInt`, `ProbabilityTheory.lowerTailInt`,
  `ProbabilityTheory.IsDiscreteLogConcaveDist.exists_mode`,
  `ProbabilityTheory.IsLogConcaveSeq.isLogConcaveSeq_upperTailInt`,
  `ProbabilityTheory.IsLogConcaveSeq.isLogConcaveSeq_lowerTailInt`:
  integer mode existence, unimodality, and Keilson–Gerber log-concavity of cumulative tails.
- `ProbabilityTheory.meanInt`, `ProbabilityTheory.varInt`,
  `ProbabilityTheory.inv_sqrt_one_add_twelve_mul_varInt_le_of_le`,
  `ProbabilityTheory.inv_sqrt_one_add_twelve_mul_varInt_le_mode`,
  `ProbabilityTheory.IsDiscreteLogConcaveDist.le_two_div_sqrt_one_add_four_mul_varInt`:
  Bobkov–Marsiglietti–Melbourne lower and upper mode–variance inequalities.
-/

public section

open Finset Set

namespace ProbabilityTheory

/-! ### 1. Definitions and Closure Operations -/

/-- A sequence $p : \mathbb{Z} \to \mathbb{R}$ is log-concave on $I \subseteq \mathbb{Z}$ if it is
nonnegative everywhere and satisfies $p_{k - 1} p_{k + 1} \le p_k^2$ for all $k \in I$. -/
def IsLogConcaveSeqOn (p : ℤ → ℝ) (I : Set ℤ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ ∀ k ∈ I, p (k - 1) * p (k + 1) ≤ p k ^ 2

lemma isLogConcaveSeqOn_def (p : ℤ → ℝ) (I : Set ℤ) :
    IsLogConcaveSeqOn p I = ((∀ k, 0 ≤ p k) ∧ ∀ k ∈ I, p (k - 1) * p (k + 1) ≤ p k ^ 2) := by
  rfl

lemma isLogConcaveSeqOn_iff {p : ℤ → ℝ} {I : Set ℤ} :
    IsLogConcaveSeqOn p I ↔ (∀ k, 0 ≤ p k) ∧ ∀ k ∈ I, p (k - 1) * p (k + 1) ≤ p k ^ 2 := by
  rfl

/-- A sequence $p : \mathbb{Z} \to \mathbb{R}$ is log-concave on $\mathbb{Z}$ if it is log-concave
on $\mathrm{univ}$. -/
def IsLogConcaveSeq (p : ℤ → ℝ) : Prop := IsLogConcaveSeqOn p Set.univ

lemma isLogConcaveSeq_def (p : ℤ → ℝ) : IsLogConcaveSeq p = IsLogConcaveSeqOn p Set.univ := by
  rfl

lemma isLogConcaveSeq_iff {p : ℤ → ℝ} :
    IsLogConcaveSeq p ↔ (∀ k, 0 ≤ p k) ∧ ∀ k, p (k - 1) * p (k + 1) ≤ p k ^ 2 := by
  simp [isLogConcaveSeq_def, isLogConcaveSeqOn_iff]

/-- A sequence $p : \mathbb{Z} \to \mathbb{R}$ has contiguous support if whenever $i \le j \le k$
satisfy $0 < p_i$ and $0 < p_k$, one also has $0 < p_j$. -/
def HasContiguousSupportInt (p : ℤ → ℝ) : Prop :=
  ∀ ⦃i j k : ℤ⦄, i ≤ j → j ≤ k → 0 < p i → 0 < p k → 0 < p j

lemma hasContiguousSupportInt_def (p : ℤ → ℝ) :
    HasContiguousSupportInt p =
      (∀ ⦃i j k : ℤ⦄, i ≤ j → j ≤ k → 0 < p i → 0 < p k → 0 < p j) := by rfl

lemma hasContiguousSupportInt_iff {p : ℤ → ℝ} :
    HasContiguousSupportInt p ↔
      ∀ ⦃i j k : ℤ⦄, i ≤ j → j ≤ k → 0 < p i → 0 < p k → 0 < p j := by rfl

/-- A function $p : \mathbb{Z} \to \mathbb{R}$ is a discrete log-concave probability distribution
if it is log-concave on $\mathbb{Z}$, has contiguous support, is summable, and sums to $1$. -/
def IsDiscreteLogConcaveDist (p : ℤ → ℝ) : Prop :=
  IsLogConcaveSeq p ∧ HasContiguousSupportInt p ∧ Summable p ∧ ∑' k, p k = 1

lemma isDiscreteLogConcaveDist_def (p : ℤ → ℝ) :
    IsDiscreteLogConcaveDist p =
      (IsLogConcaveSeq p ∧ HasContiguousSupportInt p ∧ Summable p ∧ ∑' k, p k = 1) := by rfl

lemma isDiscreteLogConcaveDist_iff {p : ℤ → ℝ} :
    IsDiscreteLogConcaveDist p ↔
      IsLogConcaveSeq p ∧ HasContiguousSupportInt p ∧ Summable p ∧ ∑' k, p k = 1 := by rfl

lemma IsLogConcaveSeqOn.nonneg {p : ℤ → ℝ} {I : Set ℤ} (hp : IsLogConcaveSeqOn p I) (k : ℤ) :
    0 ≤ p k := (isLogConcaveSeqOn_iff.mp hp).1 k

lemma IsLogConcaveSeqOn.mul_le_sq {p : ℤ → ℝ} {I : Set ℤ} (hp : IsLogConcaveSeqOn p I)
    {k : ℤ} (hk : k ∈ I) : p (k - 1) * p (k + 1) ≤ p k ^ 2 := (isLogConcaveSeqOn_iff.mp hp).2 k hk

lemma IsLogConcaveSeq.nonneg {p : ℤ → ℝ} (hp : IsLogConcaveSeq p) (k : ℤ) : 0 ≤ p k :=
  (isLogConcaveSeq_iff.mp hp).1 k

lemma IsLogConcaveSeq.mul_le_sq {p : ℤ → ℝ} (hp : IsLogConcaveSeq p) (k : ℤ) :
    p (k - 1) * p (k + 1) ≤ p k ^ 2 := (isLogConcaveSeq_iff.mp hp).2 k

lemma IsDiscreteLogConcaveDist.isLogConcaveSeq {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p) :
    IsLogConcaveSeq p := (isDiscreteLogConcaveDist_iff.mp hp).1

lemma IsDiscreteLogConcaveDist.hasContiguousSupportInt {p : ℤ → ℝ}
    (hp : IsDiscreteLogConcaveDist p) : HasContiguousSupportInt p :=
  (isDiscreteLogConcaveDist_iff.mp hp).2.1

lemma IsDiscreteLogConcaveDist.summable {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p) :
    Summable p := (isDiscreteLogConcaveDist_iff.mp hp).2.2.1

lemma IsDiscreteLogConcaveDist.tsum_eq_one {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p) :
    ∑' k, p k = 1 := (isDiscreteLogConcaveDist_iff.mp hp).2.2.2

lemma IsDiscreteLogConcaveDist.nonneg {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p) (k : ℤ) :
    0 ≤ p k := hp.isLogConcaveSeq.nonneg k

lemma IsDiscreteLogConcaveDist.le_one {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p) (k : ℤ) :
    p k ≤ 1 := hp.tsum_eq_one ▸ hp.summable.le_tsum k fun j _ ↦ hp.nonneg j

lemma IsDiscreteLogConcaveDist.exists_pos {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p) :
    ∃ k : ℤ, 0 < p k := by
  by_contra! h
  have h0 : ∀ k, p k = 0 := fun k ↦ le_antisymm (h k) (hp.nonneg k)
  have := hp.tsum_eq_one; simp [h0] at this

/-- Exponential tilting $k \mapsto c^k p_k$ with $c > 0$ preserves `IsLogConcaveSeqOn`. -/
theorem IsLogConcaveSeqOn.zpow_mul {p : ℤ → ℝ} {I : Set ℤ} (hp : IsLogConcaveSeqOn p I)
    {c : ℝ} (hc : 0 < c) : IsLogConcaveSeqOn (fun k ↦ c ^ k * p k) I := by
  refine isLogConcaveSeqOn_iff.mpr ⟨fun k ↦ mul_nonneg (zpow_nonneg hc.le k) (hp.nonneg k),
    fun k hk ↦ ?_⟩
  have hpow : c ^ (k - 1) * c ^ (k + 1) = (c ^ k) ^ 2 := by
    rw [← zpow_add₀ hc.ne', show k - 1 + (k + 1) = k + k by omega, zpow_add₀ hc.ne', sq]
  calc (c ^ (k - 1) * p (k - 1)) * (c ^ (k + 1) * p (k + 1))
      = (c ^ (k - 1) * c ^ (k + 1)) * (p (k - 1) * p (k + 1)) := by ring
    _ ≤ (c ^ k) ^ 2 * p k ^ 2 := by
        rw [hpow]; exact mul_le_mul_of_nonneg_left (hp.mul_le_sq hk) (sq_nonneg _)
    _ = (c ^ k * p k) ^ 2 := by ring

/-- Exponential tilting $k \mapsto c^k p_k$ with $c > 0$ preserves `IsLogConcaveSeq`. -/
theorem IsLogConcaveSeq.zpow_mul {p : ℤ → ℝ} (hp : IsLogConcaveSeq p) {c : ℝ} (hc : 0 < c) :
    IsLogConcaveSeq (fun k ↦ c ^ k * p k) := by
  rw [isLogConcaveSeq_def]; exact IsLogConcaveSeqOn.zpow_mul (by rwa [← isLogConcaveSeq_def]) hc

/-- Normalized exponential tilting preserves `IsDiscreteLogConcaveDist` whenever $c^k p_k$ is
summable. -/
theorem IsDiscreteLogConcaveDist.tilt {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p)
    {c : ℝ} (hc : 0 < c) (hsum : Summable (fun k : ℤ ↦ c ^ k * p k)) :
    IsDiscreteLogConcaveDist (fun k ↦ c ^ k * p k / ∑' j : ℤ, c ^ j * p j) := by
  obtain ⟨k₀, hk₀⟩ := hp.exists_pos
  have hZ : 0 < ∑' j : ℤ, c ^ j * p j := lt_of_lt_of_le (mul_pos (zpow_pos hc k₀) hk₀)
    (hsum.le_tsum k₀ fun j _ ↦ mul_nonneg (zpow_nonneg hc.le j) (hp.nonneg j))
  have hlc := hp.isLogConcaveSeq.zpow_mul hc
  refine isDiscreteLogConcaveDist_iff.mpr ⟨isLogConcaveSeq_iff.mpr
    ⟨fun k ↦ div_nonneg (hlc.nonneg k) hZ.le, fun k ↦ ?_⟩, hasContiguousSupportInt_iff.mpr
    fun i j k hij hjk hi hk ↦ div_pos (mul_pos (zpow_pos hc j) (hasContiguousSupportInt_iff.mp
      hp.hasContiguousSupportInt hij hjk
      (pos_of_mul_pos_right ((div_pos_iff_of_pos_right hZ).mp hi) (zpow_nonneg hc.le i))
      (pos_of_mul_pos_right ((div_pos_iff_of_pos_right hZ).mp hk) (zpow_nonneg hc.le k)))) hZ,
    hsum.div_const _, ?_⟩
  · rw [div_mul_div_comm, div_pow, ← sq]
    exact div_le_div_of_nonneg_right (hlc.mul_le_sq k) (sq_nonneg _)
  · rw [tsum_div_const, div_self hZ.ne']

/-- Reversal $k \mapsto p_{-k}$ preserves `IsLogConcaveSeq`. -/
theorem IsLogConcaveSeq.comp_neg {p : ℤ → ℝ} (hp : IsLogConcaveSeq p) :
    IsLogConcaveSeq (fun k ↦ p (-k)) := by
  refine isLogConcaveSeq_iff.mpr ⟨fun k ↦ hp.nonneg (-k), fun k ↦ ?_⟩
  have h := hp.mul_le_sq (-k)
  rwa [show -k - 1 = -(k + 1) by omega, show -k + 1 = -(k - 1) by omega, mul_comm] at h

/-- Reversal $k \mapsto p_{-k}$ preserves `HasContiguousSupportInt`. -/
theorem HasContiguousSupportInt.comp_neg {p : ℤ → ℝ} (hp : HasContiguousSupportInt p) :
    HasContiguousSupportInt (fun k ↦ p (-k)) :=
  hasContiguousSupportInt_iff.mpr fun _ _ _ hij hjk hi hk ↦
    hasContiguousSupportInt_iff.mp hp (neg_le_neg hjk) (neg_le_neg hij) hk hi

/-- Reversal $k \mapsto p_{-k}$ preserves `IsDiscreteLogConcaveDist`. -/
theorem IsDiscreteLogConcaveDist.comp_neg {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p) :
    IsDiscreteLogConcaveDist (fun k ↦ p (-k)) := by
  refine isDiscreteLogConcaveDist_iff.mpr ⟨hp.isLogConcaveSeq.comp_neg,
    hp.hasContiguousSupportInt.comp_neg, (Equiv.neg ℤ).summable_iff.mpr hp.summable, ?_⟩
  simpa using (Equiv.neg ℤ).tsum_eq p |>.trans hp.tsum_eq_one

/-- Translation $k \mapsto p_{k + d}$ preserves `IsLogConcaveSeq`. -/
theorem IsLogConcaveSeq.shift {p : ℤ → ℝ} (hp : IsLogConcaveSeq p) (d : ℤ) :
    IsLogConcaveSeq (fun k ↦ p (k + d)) := by
  refine isLogConcaveSeq_iff.mpr ⟨fun k ↦ hp.nonneg (k + d), fun k ↦ ?_⟩
  have h := hp.mul_le_sq (k + d)
  rwa [show k + d - 1 = k - 1 + d by omega, show k + d + 1 = k + 1 + d by omega] at h

/-- Translation $k \mapsto p_{k + d}$ preserves `HasContiguousSupportInt`. -/
theorem HasContiguousSupportInt.shift {p : ℤ → ℝ} (hp : HasContiguousSupportInt p) (d : ℤ) :
    HasContiguousSupportInt (fun k ↦ p (k + d)) :=
  hasContiguousSupportInt_iff.mpr fun _ _ _ hij hjk hi hk ↦
    hasContiguousSupportInt_iff.mp hp (by omega) (by omega) hi hk

/-- Translation $k \mapsto p_{k + d}$ preserves `IsDiscreteLogConcaveDist`. -/
theorem IsDiscreteLogConcaveDist.shift {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p) (d : ℤ) :
    IsDiscreteLogConcaveDist (fun k ↦ p (k + d)) := by
  refine isDiscreteLogConcaveDist_iff.mpr ⟨hp.isLogConcaveSeq.shift d,
    hp.hasContiguousSupportInt.shift d, (Equiv.addRight d).summable_iff.mpr hp.summable, ?_⟩
  simpa using (Equiv.addRight d).tsum_eq p |>.trans hp.tsum_eq_one

/-- Discrete concavity $p_{k - 1} + p_{k + 1} \le 2 p_k$ on $I \subseteq \mathbb{Z}$ for a
nonnegative sequence implies log-concavity on $I$. -/
theorem isLogConcaveSeqOn_of_concave {p : ℤ → ℝ} {I : Set ℤ} (hp0 : ∀ k, 0 ≤ p k)
    (hconc : ∀ k ∈ I, p (k - 1) + p (k + 1) ≤ 2 * p k) : IsLogConcaveSeqOn p I := by
  refine isLogConcaveSeqOn_iff.mpr ⟨hp0, fun k hk ↦ ?_⟩
  nlinarith [hp0 (k - 1), hp0 (k + 1), hconc k hk, sq_nonneg (p (k - 1) - p (k + 1)),
    sq_nonneg (2 * p k - (p (k - 1) + p (k + 1)))]

/-- Zero-extending a nonnegative finite log-concave sequence yields `IsLogConcaveSeq`. -/
theorem isLogConcaveSeq_zeroExtendFin {m : ℕ} {a : Fin m → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hlc : IsLogConcaveFin a) : IsLogConcaveSeq (zeroExtendFin a) := by
  refine isLogConcaveSeq_iff.mpr ⟨zeroExtendFin_nonneg ha0, fun k ↦ ?_⟩
  by_cases hk0 : k - 1 < 0
  · rw [zeroExtendFin_of_neg a hk0, zero_mul]; exact sq_nonneg _
  · by_cases hkm : (m : ℤ) ≤ k + 1
    · rw [zeroExtendFin_of_le a hkm, mul_zero]; exact sq_nonneg _
    · obtain ⟨n, hn_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
      have hn : n + 2 < m := by omega
      rw [show k = (n : ℤ) + 1 by omega, show (n : ℤ) + 1 - 1 = (n : ℤ) by omega,
        show (n : ℤ) + 1 + 1 = ((n + 2 : ℕ) : ℤ) by omega,
        show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega,
        zeroExtendFin_natCast a (by omega), zeroExtendFin_natCast a hn,
        zeroExtendFin_natCast a (by omega)]
      exact hlc n hn

/-- Zero-extending a normalized nonnegative log-concave finite sequence without internal zeros
produces a discrete log-concave distribution on $\mathbb{Z}$. -/
theorem isDiscreteLogConcaveDist_zeroExtendFin {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hlc : IsLogConcaveFin a) (hnoz : HasNoInternalZerosFin a)
    (hsum : ∑ i, a i = 1) : IsDiscreteLogConcaveDist (zeroExtendFin a) := by
  refine isDiscreteLogConcaveDist_iff.mpr ⟨isLogConcaveSeq_zeroExtendFin ha0 hlc,
    hasContiguousSupportInt_iff.mpr fun _ _ _ hij hjk hi hk ↦ hnoz.zeroExtendFin hij hjk hi hk,
    summable_of_ne_finset_zero (s := Finset.Ico 0 (n + 1 : ℤ)) fun z hz ↦ ?_, ?_⟩
  · rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hz
    exact hz.elim (zeroExtendFin_of_neg a) (zeroExtendFin_of_le a)
  · rw [tsum_eq_sum (s := (Finset.range (n + 1)).map ⟨Nat.cast, Nat.cast_injective⟩)]
    · rw [Finset.sum_map, Finset.sum_range, ← hsum]
      exact Finset.sum_congr rfl fun i _ ↦ zeroExtendFin_natCast a i.isLt
    · intro z hz
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, not_exists,
        not_and] at hz
      by_cases hz0 : z < 0
      · exact zeroExtendFin_of_neg a hz0
      · refine zeroExtendFin_of_le a (not_lt.mp fun hzm ↦ ?_)
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hz0)
        exact hz k (by omega) rfl

/-- Zero-extending a strictly positive log-concave finite sequence summing to $1$ produces a
discrete log-concave distribution on $\mathbb{Z}$. -/
theorem isDiscreteLogConcaveDist_zeroExtendFin_of_pos {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hlc : IsLogConcaveFin a) (hsum : ∑ i, a i = 1) :
    IsDiscreteLogConcaveDist (zeroExtendFin a) :=
  isDiscreteLogConcaveDist_zeroExtendFin (fun i ↦ (ha i).le) hlc
    (hasNoInternalZerosFin_of_pos ha) hsum

/-! ### 2. Keilson–Gerber Unimodality and Log-Concave Tails -/

/-- Cross-multiplied $2 \times 2$ minor inequality on $\mathbb{Z}$: if $p$ is log-concave with
contiguous support, then $p_{i - 1} p_{j + 1} \le p_i p_j$ for all $i \le j$. -/
theorem IsLogConcaveSeq.mul_sub_one_add_one_le {p : ℤ → ℝ} (hp : IsLogConcaveSeq p)
    (hcs : HasContiguousSupportInt p) {i j : ℤ} (hij : i ≤ j) :
    p (i - 1) * p (j + 1) ≤ p i * p j := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hij)
  rw [show j = i + (d : ℤ) by omega]; clear hij hd j
  induction d with
  | zero => simpa [sq] using hp.mul_le_sq i
  | succ n ih =>
    have hstep := hp.mul_le_sq (i + (n : ℤ) + 1)
    rw [show i + (n : ℤ) + 1 - 1 = i + (n : ℤ) by omega] at hstep
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, ← add_assoc]
    rcases eq_or_lt_of_le (hp.nonneg (i + (n : ℤ) + 1)) with h0 | hpos
    · rcases eq_or_lt_of_le (hp.nonneg (i + (n : ℤ) + 1 + 1)) with h2_0 | h2_pos
      · rw [← h2_0, mul_zero]; exact mul_nonneg (hp.nonneg _) (hp.nonneg _)
      · have hi0 : p (i - 1) = 0 := le_antisymm (le_of_not_gt fun hipos ↦
          ne_of_gt (hasContiguousSupportInt_iff.mp hcs (by omega : i - 1 ≤ i + (n : ℤ) + 1)
            (by omega : i + (n : ℤ) + 1 ≤ i + (n : ℤ) + 1 + 1) hipos h2_pos) h0.symm)
          (hp.nonneg _)
        rw [hi0, zero_mul]; exact mul_nonneg (hp.nonneg _) (hp.nonneg _)
    · refine le_of_mul_le_mul_left ?_ hpos
      calc p (i + (n : ℤ) + 1) * (p (i - 1) * p (i + (n : ℤ) + 1 + 1))
          = (p (i - 1) * p (i + (n : ℤ) + 1)) * p (i + (n : ℤ) + 1 + 1) := by ring
        _ ≤ (p i * p (i + (n : ℤ))) * p (i + (n : ℤ) + 1 + 1) :=
            mul_le_mul_of_nonneg_right ih (hp.nonneg _)
        _ = p i * (p (i + (n : ℤ)) * p (i + (n : ℤ) + 1 + 1)) := by ring
        _ ≤ p i * p (i + (n : ℤ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hstep (hp.nonneg _)
        _ = p (i + (n : ℤ) + 1) * (p i * p (i + (n : ℤ) + 1)) := by ring

private lemma antitoneOn_Ici_of_isMax {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p)
    {k₀ : ℤ} (hmax : ∀ k, p k ≤ p k₀) : AntitoneOn p (Set.Ici k₀) := by
  have hstep : ∀ m : ℤ, k₀ ≤ m → p (m + 1) ≤ p m := by
    intro m hm; by_contra! hlt
    have hm1_pos : 0 < p (m + 1) := lt_of_le_of_lt (hp.nonneg m) hlt
    have hk0_pos : 0 < p k₀ := lt_of_lt_of_le hm1_pos (hmax (m + 1))
    rcases eq_or_lt_of_le hm with rfl | hlt_k
    · exact lt_irrefl _ (hlt.trans_le (hmax (k₀ + 1)))
    · have hm_pos : 0 < p m := hasContiguousSupportInt_iff.mp hp.hasContiguousSupportInt
        hlt_k.le (by omega) hk0_pos hm1_pos
      have hminor := hp.isLogConcaveSeq.mul_sub_one_add_one_le hp.hasContiguousSupportInt
        (by omega : k₀ + 1 ≤ m)
      rw [show k₀ + 1 - 1 = k₀ by omega] at hminor
      linarith [mul_le_mul_of_nonneg_right (hmax (k₀ + 1)) hm_pos.le,
        mul_lt_mul_of_pos_left hlt hk0_pos]
  intro i hi j hj hij
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hij)
  rw [show j = i + (d : ℤ) by omega]; clear hij hd hj j
  induction d with
  | zero => simp
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, ← add_assoc]
    exact (hstep (i + n) (by have := mem_Ici.mp hi; omega)).trans ih

/-- Every discrete log-concave distribution attains its maximum at an integer mode $k_0$, and is
non-decreasing on $(-\infty, k_0]$ and non-increasing on $[k_0, \infty)$. -/
theorem IsDiscreteLogConcaveDist.exists_mode {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p) :
    ∃ k₀ : ℤ, (∀ k, p k ≤ p k₀) ∧ MonotoneOn p (Set.Iic k₀) ∧ AntitoneOn p (Set.Ici k₀) := by
  obtain ⟨k₁, hk₁⟩ := hp.exists_pos
  have hfin : {k : ℤ | p k₁ / 2 ≤ p k}.Finite := by
    have hmem : {x : ℝ | x < p k₁ / 2} ∈ nhds (0 : ℝ) := Iio_mem_nhds (half_pos hk₁)
    simpa [Set.compl_ofPred, not_lt] using
      Filter.mem_cofinite.mp (hp.summable.tendsto_cofinite_zero hmem)
  have hk₁_mem : k₁ ∈ hfin.toFinset := hfin.mem_toFinset.mpr (Set.mem_ofPred.mpr (by linarith))
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image hfin.toFinset p ⟨k₁, hk₁_mem⟩
  have hmax : ∀ k, p k ≤ p k₀ := fun k ↦ by
    by_cases hk : p k₁ / 2 ≤ p k
    · exact hk₀_max k (hfin.mem_toFinset.mpr (Set.mem_ofPred.mpr hk))
    · linarith [not_le.mp hk, hk₀_max k₁ hk₁_mem]
  refine ⟨k₀, hmax, fun i hi j hj hij ↦ ?_, antitoneOn_Ici_of_isMax hp hmax⟩
  simpa using antitoneOn_Ici_of_isMax hp.comp_neg (k₀ := -k₀) (fun k ↦ by simpa using hmax (-k))
    (mem_Ici.mpr (neg_le_neg (mem_Iic.mp hj))) (mem_Ici.mpr (neg_le_neg (mem_Iic.mp hi)))
    (neg_le_neg hij)

/-- Upper cumulative tail $\sum_{k \ge m} p_k$ of a function $p : \mathbb{Z} \to \mathbb{R}$. -/
noncomputable def upperTailInt (p : ℤ → ℝ) (m : ℤ) : ℝ := ∑' k : ℤ, if m ≤ k then p k else 0

lemma upperTailInt_def (p : ℤ → ℝ) :
    upperTailInt p = fun m ↦ ∑' k : ℤ, if m ≤ k then p k else 0 := by rfl

lemma upperTailInt_apply (p : ℤ → ℝ) (m : ℤ) :
    upperTailInt p m = ∑' k : ℤ, if m ≤ k then p k else 0 := by rfl

/-- Lower cumulative tail $\sum_{k \le m} p_k$ of a function $p : \mathbb{Z} \to \mathbb{R}$. -/
noncomputable def lowerTailInt (p : ℤ → ℝ) (m : ℤ) : ℝ := ∑' k : ℤ, if k ≤ m then p k else 0

lemma lowerTailInt_def (p : ℤ → ℝ) :
    lowerTailInt p = fun m ↦ ∑' k : ℤ, if k ≤ m then p k else 0 := by rfl

lemma lowerTailInt_apply (p : ℤ → ℝ) (m : ℤ) :
    lowerTailInt p m = ∑' k : ℤ, if k ≤ m then p k else 0 := by rfl

lemma upperTailInt_comp_neg (p : ℤ → ℝ) (m : ℤ) :
    upperTailInt (fun k ↦ p (-k)) m = lowerTailInt p (-m) := by
  rw [upperTailInt_apply, lowerTailInt_apply, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun k ↦ by simp only [Equiv.neg_apply, le_neg, neg_neg]

lemma upperTailInt_eq_tsum_nat (p : ℤ → ℝ) (m : ℤ) :
    upperTailInt p m = ∑' j : ℕ, p (m + j) := by
  have hinj : Function.Injective (fun j : ℕ ↦ m + (j : ℤ)) :=
    fun _ _ h ↦ Int.ofNat.inj (add_left_cancel h)
  rw [upperTailInt_apply, ← hinj.tsum_eq]
  · exact tsum_congr fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m ≤ m + j) h
  · intro k hk
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hk
    exact ⟨(k - m).toNat, by dsimp only; have := hk.1; omega⟩

private lemma summable_shift_nat {p : ℤ → ℝ} (hp : Summable p) (m : ℤ) :
    Summable (fun j : ℕ ↦ p (m + j)) :=
  hp.comp_injective fun _ _ h ↦ Int.ofNat.inj (add_left_cancel h)

private lemma upperTailInt_sub_one {p : ℤ → ℝ} (hp : Summable p) (m : ℤ) :
    upperTailInt p (m - 1) = p (m - 1) + upperTailInt p m := by
  rw [upperTailInt_eq_tsum_nat, upperTailInt_eq_tsum_nat,
    (summable_shift_nat hp (m - 1)).tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  congr 1; exact tsum_congr fun _ ↦ by ring_nf

/-- **Keilson–Gerber theorem (upper tail)**: for any summable log-concave sequence $p$ on
$\mathbb{Z}$ with contiguous support, $m \mapsto \mathrm{upperTailInt}\, p\, m$ is log-concave. -/
theorem IsLogConcaveSeq.isLogConcaveSeq_upperTailInt {p : ℤ → ℝ} (hp : IsLogConcaveSeq p)
    (hcs : HasContiguousSupportInt p) (hsum : Summable p) :
    IsLogConcaveSeq (upperTailInt p) := by
  refine isLogConcaveSeq_iff.mpr ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [upperTailInt_eq_tsum_nat]; exact tsum_nonneg fun _ ↦ hp.nonneg _
  · have h1 := upperTailInt_sub_one hsum m
    have h2 := upperTailInt_sub_one hsum (m + 1)
    rw [add_sub_cancel_right] at h2
    suffices 0 ≤ p m * upperTailInt p m - p (m - 1) * upperTailInt p (m + 1) by
      have : upperTailInt p m ^ 2 - upperTailInt p (m - 1) * upperTailInt p (m + 1) =
          p m * upperTailInt p m - p (m - 1) * upperTailInt p (m + 1) := by rw [h1, h2]; ring
      linarith
    rw [upperTailInt_eq_tsum_nat p m, upperTailInt_eq_tsum_nat p (m + 1), ← tsum_mul_left,
      ← tsum_mul_left, ← ((summable_shift_nat hsum m).mul_left (p m)).tsum_sub
        ((summable_shift_nat hsum (m + 1)).mul_left (p (m - 1)))]
    refine tsum_nonneg fun j ↦ sub_nonneg.mpr ?_
    rw [show m + 1 + (j : ℤ) = m + (j : ℤ) + 1 by omega]
    exact hp.mul_sub_one_add_one_le hcs (by omega : m ≤ m + j)

/-- **Keilson–Gerber theorem (lower tail)**: for any summable log-concave sequence $p$ on
$\mathbb{Z}$ with contiguous support, $m \mapsto \mathrm{lowerTailInt}\, p\, m$ is log-concave. -/
theorem IsLogConcaveSeq.isLogConcaveSeq_lowerTailInt {p : ℤ → ℝ} (hp : IsLogConcaveSeq p)
    (hcs : HasContiguousSupportInt p) (hsum : Summable p) :
    IsLogConcaveSeq (lowerTailInt p) := by
  have h := (hp.comp_neg.isLogConcaveSeq_upperTailInt hcs.comp_neg
    ((Equiv.neg ℤ).summable_iff.mpr hsum)).comp_neg
  have heq : (fun k ↦ upperTailInt (fun j ↦ p (-j)) (-k)) = lowerTailInt p := by
    ext m; exact (upperTailInt_comp_neg p (-m)).trans (by rw [neg_neg])
  rwa [heq] at h

/-- Upper tails of a discrete log-concave distribution form a log-concave sequence. -/
theorem IsDiscreteLogConcaveDist.isLogConcaveSeq_upperTailInt {p : ℤ → ℝ}
    (hp : IsDiscreteLogConcaveDist p) : IsLogConcaveSeq (upperTailInt p) :=
  hp.isLogConcaveSeq.isLogConcaveSeq_upperTailInt hp.hasContiguousSupportInt hp.summable

/-- Lower tails of a discrete log-concave distribution form a log-concave sequence. -/
theorem IsDiscreteLogConcaveDist.isLogConcaveSeq_lowerTailInt {p : ℤ → ℝ}
    (hp : IsDiscreteLogConcaveDist p) : IsLogConcaveSeq (lowerTailInt p) :=
  hp.isLogConcaveSeq.isLogConcaveSeq_lowerTailInt hp.hasContiguousSupportInt hp.summable

/-! ### 3. Bobkov–Marsiglietti–Melbourne Mode–Variance Inequalities -/

/-- Mean $\sum_{k \in \mathbb{Z}} k p_k$ of a mass function $p : \mathbb{Z} \to \mathbb{R}$. -/
noncomputable def meanInt (p : ℤ → ℝ) : ℝ := ∑' k : ℤ, (k : ℝ) * p k

lemma meanInt_def (p : ℤ → ℝ) : meanInt p = ∑' k : ℤ, (k : ℝ) * p k := by rfl

/-- Variance $\sum_{k \in \mathbb{Z}} (k - \mathrm{meanInt}\, p)^2 p_k$ of $p : \mathbb{Z} \to
\mathbb{R}$. -/
noncomputable def varInt (p : ℤ → ℝ) : ℝ := ∑' k : ℤ, ((k : ℝ) - meanInt p) ^ 2 * p k

lemma varInt_def (p : ℤ → ℝ) : varInt p = ∑' k : ℤ, ((k : ℝ) - meanInt p) ^ 2 * p k := by rfl

lemma varInt_nonneg {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) : 0 ≤ varInt p := by
  rw [varInt_def]; exact tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (hp0 k)

/-- Every finitely supported function $p : \mathbb{Z} \to \mathbb{R}$ has summable second
moment. -/
theorem summable_sq_mul_of_finite_support {p : ℤ → ℝ} (hfin : (Function.support p).Finite) :
    Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k) := by
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk ↦ ?_
  have hp0 : p k = 0 := by by_contra hne; exact hk (hfin.mem_toFinset.mpr hne)
  simp [hp0]

private lemma abs_intCast_le_sq (k : ℤ) : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    nlinarith [sq_abs (k : ℝ)]

private lemma summable_abs_mul_of_sq {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k)) :
    Summable (fun k : ℤ ↦ |(k : ℝ)| * p k) :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (abs_nonneg _) (hp0 k))
    (fun k ↦ mul_le_mul_of_nonneg_right (abs_intCast_le_sq k) (hp0 k)) h2

private lemma summable_mul_of_abs {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k)) :
    Summable (fun k : ℤ ↦ (k : ℝ) * p k) :=
  Summable.of_norm_bounded h1 fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 k)]

private lemma summable_sub_sq_mul {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k)) (c : ℝ) :
    Summable (fun k : ℤ ↦ ((k : ℝ) - c) ^ 2 * p k) := by
  have h1 := summable_mul_of_abs hp0 (summable_abs_mul_of_sq hp0 h2)
  have heq : (fun k : ℤ ↦ ((k : ℝ) - c) ^ 2 * p k) =
      fun k : ℤ ↦ (k : ℝ) ^ 2 * p k - 2 * c * ((k : ℝ) * p k) + c ^ 2 * p k := by ext k; ring
  rw [heq]; exact (h2.sub (h1.mul_left _)).add (hsum.mul_left _)

private lemma tsum_sub_sq_mul_eq {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (htsum : ∑' k, p k = 1) (h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k)) (c : ℝ) :
    ∑' k : ℤ, ((k : ℝ) - c) ^ 2 * p k = varInt p + (meanInt p - c) ^ 2 := by
  have hvar := summable_sub_sq_mul hp0 hsum h2 (meanInt p)
  have h1 := summable_mul_of_abs hp0 (summable_abs_mul_of_sq hp0 h2)
  have hlin : Summable (fun k : ℤ ↦ 2 * (meanInt p - c) * ((k : ℝ) * p k - meanInt p * p k)) :=
    (h1.sub (hsum.mul_left _)).mul_left _
  have heq : (fun k : ℤ ↦ ((k : ℝ) - c) ^ 2 * p k) = fun k : ℤ ↦
      ((k : ℝ) - meanInt p) ^ 2 * p k +
        2 * (meanInt p - c) * ((k : ℝ) * p k - meanInt p * p k) +
        (meanInt p - c) ^ 2 * p k := by ext k; ring
  rw [heq, (hvar.add hlin).tsum_add (hsum.mul_left _), hvar.tsum_add hlin, ← varInt_def,
    tsum_mul_left, h1.tsum_sub (hsum.mul_left _), ← meanInt_def, tsum_mul_left, htsum,
    tsum_mul_left, htsum]
  ring

private lemma sum_range_add_one_sub_sq (N : ℕ) (v : ℝ) :
    ∑ j ∈ Finset.range N, ((j + 1 : ℝ) - v) ^ 2 =
      (N : ℝ) * (N + 1) * (2 * N + 1) / 6 - (N : ℝ) * (N + 1) * v + (N : ℝ) * v ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma lower_bound_shifted {q : ℤ → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hsum : Summable q)
    (htsum : ∑' k, q k = 1) (h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * q k))
    {M : ℝ} (hM0 : 0 < M) (hM1 : M < 1) (hqM : ∀ k, q k ≤ M)
    {v : ℝ} (hv_lo : (⌊1 / M⌋₊ : ℝ) / 2 ≤ v) (hv_hi : v ≤ ((⌊1 / M⌋₊ : ℝ) + 1) / 2) :
    1 ≤ M ^ 2 * (1 + 12 * ∑' k : ℤ, ((k : ℝ) - v) ^ 2 * q k) := by
  set N : ℕ := ⌊1 / M⌋₊
  have hNM_le : (N : ℝ) * M ≤ 1 :=
    (le_div_iff₀ hM0).mp (Nat.floor_le (div_nonneg zero_le_one hM0.le))
  have hNM_gt : 1 < ((N : ℝ) + 1) * M := (div_lt_iff₀ hM0).mp (Nat.lt_floor_add_one (1 / M))
  let emb : ℕ ↪ ℤ := ⟨fun j ↦ (j : ℤ) + 1, fun _ _ h ↦ Int.ofNat.inj (add_right_cancel h)⟩
  let S : Finset ℤ := (Finset.range N).map emb
  let f : ℤ → ℝ := fun k ↦ if k ∈ S then (((k : ℝ) - v) ^ 2 - v ^ 2) * M else 0
  have hf_zero : ∀ k ∉ S, f k = 0 := fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
  have hf_sum : Summable f := summable_of_ne_finset_zero (s := S) hf_zero
  have hg_sum : Summable (fun k : ℤ ↦ (((k : ℝ) - v) ^ 2 - v ^ 2) * q k) := by
    have heq : (fun k : ℤ ↦ (((k : ℝ) - v) ^ 2 - v ^ 2) * q k) =
        fun k : ℤ ↦ ((k : ℝ) - v) ^ 2 * q k - v ^ 2 * q k := by ext k; ring
    rw [heq]; exact (summable_sub_sq_mul hq0 hsum h2 v).sub (hsum.mul_left _)
  have hle : ∀ k : ℤ, f k ≤ (((k : ℝ) - v) ^ 2 - v ^ 2) * q k := by
    intro k; dsimp only [f]; split_ifs with hk
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
      have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hj
      have hemb : (emb j : ℝ) = (j : ℝ) + 1 := by
        change (((j : ℤ) + 1 : ℤ) : ℝ) = (j : ℝ) + 1; push_cast; rfl
      have hsq : ((emb j : ℝ) - v) ^ 2 ≤ v ^ 2 := by
        rw [hemb]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      exact mul_le_mul_of_nonpos_left (hqM _) (sub_nonpos.mpr hsq)
    · have hout : k ≤ 0 ∨ (N : ℤ) + 1 ≤ k := by
        by_contra! hmid
        refine hk (Finset.mem_map.mpr ⟨(k - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩)
        change ((k - 1).toNat : ℤ) + 1 = k; omega
      have hsq : v ^ 2 ≤ ((k : ℝ) - v) ^ 2 := by
        rcases hout with hk0 | hkN
        · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
        · have : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkN
          nlinarith
      exact mul_nonneg (sub_nonneg.mpr hsq) (hq0 k)
  have htsum_le := hf_sum.tsum_le_tsum hle hg_sum
  have hf_val : ∑' k : ℤ, f k =
      M * ((N : ℝ) * (N + 1) * (2 * N + 1) / 6 - (N : ℝ) * (N + 1) * v) := by
    rw [tsum_eq_sum (s := S) hf_zero]
    simp only [f, Finset.sum_ite_mem, Finset.inter_self, S, Finset.sum_map]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hcast : ∑ x ∈ Finset.range N, ((emb x : ℝ) - v) ^ 2 =
        ∑ x ∈ Finset.range N, ((x + 1 : ℝ) - v) ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by
        have hx : (emb x : ℝ) = (x : ℝ) + 1 := by
          change (((x : ℤ) + 1 : ℤ) : ℝ) = (x : ℝ) + 1; push_cast; rfl
        rw [hx]
    rw [hcast, sum_range_add_one_sub_sq]; ring
  have hg_val : (∑' k : ℤ, (((k : ℝ) - v) ^ 2 - v ^ 2) * q k) =
      (∑' k : ℤ, ((k : ℝ) - v) ^ 2 * q k) - v ^ 2 := by
    have heq : (fun k : ℤ ↦ (((k : ℝ) - v) ^ 2 - v ^ 2) * q k) =
        fun k : ℤ ↦ ((k : ℝ) - v) ^ 2 * q k - v ^ 2 * q k := by ext k; ring
    rw [heq, (summable_sub_sq_mul hq0 hsum h2 v).tsum_sub (hsum.mul_left _), tsum_mul_left,
      htsum, mul_one]
  rw [hf_val, hg_val] at htsum_le
  set V := ∑' k : ℤ, ((k : ℝ) - v) ^ 2 * q k
  have hid : M ^ 2 * (1 + 12 * (v ^ 2 + M * ((N : ℝ) * (N + 1) * (2 * N + 1) / 6 -
      (N : ℝ) * (N + 1) * v))) - 1 =
      12 * M ^ 2 * (v - M * (N : ℝ) * (N + 1) / 2) ^ 2 +
        (1 - (N : ℝ) * M) * (((N : ℝ) + 1) * M - 1) *
          (1 + (2 * (N : ℝ) + 1) * M + 3 * (N : ℝ) * (N + 1) * M ^ 2) := by ring
  have hpos3 : 0 ≤ 1 + (2 * (N : ℝ) + 1) * M + 3 * (N : ℝ) * (N + 1) * M ^ 2 := by positivity
  have hprod : 0 ≤ (1 - (N : ℝ) * M) * (((N : ℝ) + 1) * M - 1) *
      (1 + (2 * (N : ℝ) + 1) * M + 3 * (N : ℝ) * (N + 1) * M ^ 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hpos3
  nlinarith [sq_nonneg (v - M * (N : ℝ) * (N + 1) / 2)]

/-- **Bobkov–Marsiglietti–Melbourne lower mode–variance bound**: for any probability distribution
$p$ on $\mathbb{Z}$ with finite second moment, if $p_k \le M$ for all $k \in \mathbb{Z}$, then
$1 / \sqrt{1 + 12\,\mathrm{varInt}\, p} \le M$. -/
theorem inv_sqrt_one_add_twelve_mul_varInt_le_of_le {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hsum : Summable p) (htsum : ∑' k, p k = 1) (h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k))
    {M : ℝ} (hM : ∀ k, p k ≤ M) :
    1 / Real.sqrt (1 + 12 * varInt p) ≤ M := by
  have hM0 : 0 < M := by
    by_contra! hle
    have h0 : ∀ k, p k = 0 := fun k ↦ le_antisymm ((hM k).trans hle) (hp0 k)
    simp [h0] at htsum
  have hrad : 0 < 1 + 12 * varInt p := by linarith [varInt_nonneg hp0]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hrad)]
  suffices hsq : 1 ≤ M ^ 2 * (1 + 12 * varInt p) by
    have hpos_prod : 0 < M * Real.sqrt (1 + 12 * varInt p) :=
      mul_pos hM0 (Real.sqrt_pos.mpr hrad)
    have hsq_prod : (M * Real.sqrt (1 + 12 * varInt p)) ^ 2 = M ^ 2 * (1 + 12 * varInt p) := by
      rw [mul_pow, Real.sq_sqrt hrad.le]
    nlinarith [sq_nonneg (M * Real.sqrt (1 + 12 * varInt p) - 1)]
  rcases le_or_gt 1 M with hM1 | hM1
  · nlinarith [varInt_nonneg hp0]
  · set N : ℕ := ⌊1 / M⌋₊
    set μ := meanInt p
    set d : ℤ := ⌊μ - (N : ℝ) / 2⌋
    have hd_le : (d : ℝ) ≤ μ - (N : ℝ) / 2 := Int.floor_le _
    have hd_gt : μ - (N : ℝ) / 2 < (d : ℝ) + 1 := Int.lt_floor_add_one _
    rcases le_or_gt (μ - (d : ℝ)) (((N : ℝ) + 1) / 2) with hmid | hmid
    · let q : ℤ → ℝ := fun k ↦ p (k + d)
      have hq2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * q k) := by
        have hsub := summable_sub_sq_mul hp0 hsum h2 (d : ℝ)
        have := (Equiv.addRight d).summable_iff.mpr hsub
        convert this using 1; ext k; dsimp [q]; push_cast; ring
      have hV : (∑' k : ℤ, ((k : ℝ) - (μ - d)) ^ 2 * q k) = varInt p := by
        conv_rhs => rw [varInt_def, ← (Equiv.addRight d).tsum_eq]
        exact tsum_congr fun k ↦ by
          simp only [q, μ, Equiv.coe_addRight, Int.cast_add]; ring
      rw [← hV]
      exact lower_bound_shifted (fun k ↦ hp0 _) ((Equiv.addRight d).summable_iff.mpr hsum)
        ((Equiv.addRight d).tsum_eq p |>.trans htsum) hq2 hM0 hM1 (fun k ↦ hM _)
        (by linarith) hmid
    · let e : ℤ ≃ ℤ := Equiv.subLeft (d + (N : ℤ) + 1)
      let q : ℤ → ℝ := fun k ↦ p (e k)
      have hq2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * q k) := by
        have hsub := summable_sub_sq_mul hp0 hsum h2 (d + (N : ℝ) + 1)
        have := e.summable_iff.mpr hsub
        convert this using 1; ext k; simp [q, e]
      have hV : (∑' k : ℤ, ((k : ℝ) - ((N : ℝ) + 1 - (μ - d))) ^ 2 * q k) = varInt p := by
        conv_rhs => rw [varInt_def, ← e.tsum_eq]
        exact tsum_congr fun k ↦ by
          simp only [q, e, μ, Equiv.subLeft, Equiv.coe_fn_mk, Int.cast_sub, Int.cast_add,
            Int.cast_natCast, Int.cast_one]; ring
      rw [← hV]
      exact lower_bound_shifted (fun k ↦ hp0 _) (e.summable_iff.mpr hsum)
        (e.tsum_eq p |>.trans htsum) hq2 hM0 hM1 (fun k ↦ hM _) (by linarith) (by linarith)

/-- Mode specialization of the Bobkov–Marsiglietti–Melbourne lower bound. -/
theorem inv_sqrt_one_add_twelve_mul_varInt_le_mode {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hsum : Summable p) (htsum : ∑' k, p k = 1) (h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k))
    {k₀ : ℤ} (hmode : ∀ k, p k ≤ p k₀) :
    1 / Real.sqrt (1 + 12 * varInt p) ≤ p k₀ :=
  inv_sqrt_one_add_twelve_mul_varInt_le_of_le hp0 hsum htsum h2 hmode

private lemma pow_succ_ge_mul_pow {p : ℤ → ℝ} (hp : IsLogConcaveSeq p)
    (hcs : HasContiguousSupportInt p) (hp0 : 0 < p 0) (j : ℕ) :
    p 0 * p ((j : ℤ) + 1) ^ j ≤ p (j : ℤ) ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ n ih =>
    have hlc := hp.mul_le_sq ((n : ℤ) + 1)
    rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by omega] at hlc
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    rcases eq_or_lt_of_le (hp.nonneg ((n : ℤ) + 1 + 1)) with h0 | hpos
    · rw [← h0, zero_pow (by omega), mul_zero]; exact pow_nonneg (hp.nonneg _) _
    · have hn1_pos : 0 < p ((n : ℤ) + 1) := hasContiguousSupportInt_iff.mp hcs
        (by omega : (0 : ℤ) ≤ (n : ℤ) + 1) (by omega) hp0 hpos
      have h1 := mul_le_mul_of_nonneg_right ih (pow_nonneg hpos.le (n + 1))
      have h2 := pow_le_pow_left₀ (mul_nonneg (hp.nonneg _) hpos.le) hlc (n + 1)
      rw [mul_pow, ← pow_mul] at h2
      refine le_of_mul_le_mul_left ?_ (pow_pos hn1_pos n)
      calc p ((n : ℤ) + 1) ^ n * (p 0 * p ((n : ℤ) + 1 + 1) ^ (n + 1))
          = (p 0 * p ((n : ℤ) + 1) ^ n) * p ((n : ℤ) + 1 + 1) ^ (n + 1) := by ring
        _ ≤ p (n : ℤ) ^ (n + 1) * p ((n : ℤ) + 1 + 1) ^ (n + 1) := h1
        _ ≤ p ((n : ℤ) + 1) ^ (2 * (n + 1)) := h2
        _ = p ((n : ℤ) + 1) ^ n * p ((n : ℤ) + 1) ^ (n + 2) := by
            rw [← pow_add]; congr 1; omega

private lemma lt_geom_of_le {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (hM : 0 < a 0)
    (hpow : ∀ j, a 0 * a (j + 1) ^ j ≤ a j ^ (j + 1)) {q : ℝ} (hq : 0 < q)
    {K j : ℕ} (hK : 1 ≤ K) (hlt : a K < a 0 * q ^ K) (hKj : K ≤ j) :
    a j < a 0 * q ^ j := by
  induction j, hKj using Nat.le_induction with
  | base => exact hlt
  | succ m hm ih =>
    have hm1 : 1 ≤ m := hK.trans hm
    have h1 : a m ^ (m + 1) < (a 0 * q ^ m) ^ (m + 1) := pow_lt_pow_left₀ ih (ha0 m) (by omega)
    have h2 : (a 0 * q ^ m) ^ (m + 1) = a 0 * (a 0 * q ^ (m + 1)) ^ m := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_succ' (a 0) m, mul_comm m (m + 1)]
      ring
    have h3 : a (m + 1) ^ m < (a 0 * q ^ (m + 1)) ^ m :=
      lt_of_mul_lt_mul_left (lt_of_le_of_lt (hpow m) (h2 ▸ h1)) hM.le
    by_contra! hge
    exact not_le_of_gt h3 (pow_le_pow_left₀ (mul_nonneg hM.le (pow_nonneg hq.le _)) hge m)

private lemma tsum_sq_ge_geom {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (hM : 0 < a 0)
    (hpow : ∀ j, a 0 * a (j + 1) ^ j ≤ a j ^ (j + 1)) (hsum : Summable a)
    (ha_le : ∀ j, a j ≤ 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (htail : ∑' j : ℕ, a (j + 1) = ∑' j : ℕ, a 0 * q ^ (j + 1)) :
    ∑' j : ℕ, (a 0 * q ^ (j + 1)) ^ 2 ≤ ∑' j : ℕ, a (j + 1) ^ 2 := by
  classical
  let g : ℕ → ℝ := fun j ↦ a 0 * q ^ j
  have ha1_sum : Summable (fun j ↦ a (j + 1)) := (summable_nat_add_iff 1).mpr hsum
  have ha2_sum : Summable (fun j ↦ a (j + 1) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun j ↦ by nlinarith [ha0 (j + 1), ha_le (j + 1)]) ha1_sum
  have hg1_sum : Summable (fun j ↦ g (j + 1)) :=
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left (a 0)).comp_injective
      fun _ _ h ↦ Nat.succ.inj h
  have hg2_sum : Summable (fun j ↦ g (j + 1) ^ 2) := by
    have heq : (fun j ↦ g (j + 1) ^ 2) = fun j ↦ a 0 ^ 2 * q ^ 2 * (q ^ 2) ^ j := by
      ext j; dsimp [g]; rw [pow_succ, ← mul_assoc]; ring
    rw [heq]; exact (summable_geometric_of_lt_one (sq_nonneg q)
      (by nlinarith)).mul_left _
  by_cases hex : ∃ j : ℕ, a (j + 1) < g (j + 1)
  · let K₀ := Nat.find hex
    have hK₀ : a (K₀ + 1) < g (K₀ + 1) := Nat.find_spec hex
    have hcross : ∀ j : ℕ, 0 ≤ (a (j + 1) - g (j + 1)) * (g (j + 1) - g (K₀ + 1)) := by
      intro j
      rcases lt_or_ge j K₀ with hj | hj
      · have hge : g (j + 1) ≤ a (j + 1) := not_lt.mp (Nat.find_min hex hj)
        have hgle : g (K₀ + 1) ≤ g (j + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) hM.le
        exact mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hgle)
      · have hlt : a (j + 1) < g (j + 1) :=
          lt_geom_of_le ha0 hM hpow hq0 (by omega) hK₀ (by omega)
        have hgle : g (j + 1) ≤ g (K₀ + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) hM.le
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr hgle)
    have hpt : ∀ j : ℕ, 2 * g (K₀ + 1) * (a (j + 1) - g (j + 1)) ≤
        a (j + 1) ^ 2 - g (j + 1) ^ 2 := fun j ↦ by
      nlinarith [sq_nonneg (a (j + 1) - g (j + 1)), hcross j]
    have hts := ((ha1_sum.sub hg1_sum).mul_left (2 * g (K₀ + 1))).tsum_le_tsum hpt
      (ha2_sum.sub hg2_sum)
    rw [tsum_mul_left, ha1_sum.tsum_sub hg1_sum, htail, sub_self, mul_zero,
      ha2_sum.tsum_sub hg2_sum] at hts
    linarith
  · push Not at hex
    exact hg2_sum.tsum_le_tsum (fun j ↦ pow_le_pow_left₀
      (mul_nonneg hM.le (pow_nonneg hq0.le _)) (hex j) 2) ha2_sum

private lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    ∑' k : ℤ, f k = f 0 + (∑' j : ℕ, f ((j : ℤ) + 1)) + ∑' j : ℕ, f (-((j : ℤ) + 1)) := by
  have h1 := upperTailInt_sub_one hf 1
  have h0 := upperTailInt_eq_tsum_nat f 1
  have hneg : ∑' k : ℤ, (if k ≤ -1 then f k else 0) = ∑' j : ℕ, f (-((j : ℤ) + 1)) := by
    rw [← lowerTailInt_apply, ← show -(-1 : ℤ) = 1 by omega, ← upperTailInt_comp_neg,
      upperTailInt_eq_tsum_nat]
    exact tsum_congr fun j ↦ by congr 1; omega
  have hsum_pos : Summable (fun k : ℤ ↦ if 0 ≤ k then f k else 0) :=
    Summable.of_norm_bounded hf.abs fun k ↦ by split_ifs <;> simp [Real.norm_eq_abs]
  have hsum_neg : Summable (fun k : ℤ ↦ if k ≤ -1 then f k else 0) :=
    Summable.of_norm_bounded hf.abs fun k ↦ by split_ifs <;> simp [Real.norm_eq_abs]
  have heq : f = fun k : ℤ ↦ (if 0 ≤ k then f k else 0) + (if k ≤ -1 then f k else 0) := by
    ext k; split_ifs with h_nonneg h_neg <;> [omega; ring; ring; omega]
  calc ∑' k : ℤ, f k
      = (∑' k : ℤ, if 0 ≤ k then f k else 0) + ∑' k : ℤ, if k ≤ -1 then f k else 0 := by
          conv_lhs => rw [heq]
          exact hsum_pos.tsum_add hsum_neg
    _ = upperTailInt f (1 - 1) + ∑' j : ℕ, f (-((j : ℤ) + 1)) := by
          rw [← hneg, show (1 - 1 : ℤ) = 0 by omega, upperTailInt_apply]
    _ = f 0 + (∑' j : ℕ, f ((j : ℤ) + 1)) + ∑' j : ℕ, f (-((j : ℤ) + 1)) := by
          rw [h1, h0]; simp [add_comm (1 : ℤ)]

/-- **Step A of the Bobkov–Marsiglietti–Melbourne upper bound**: for any discrete log-concave
distribution $p$ on $\mathbb{Z}$, $\sup_k p_k \le 2 \sum_{k \in \mathbb{Z}} p_k^2$. -/
theorem IsDiscreteLogConcaveDist.le_two_mul_tsum_sq {p : ℤ → ℝ}
    (hp : IsDiscreteLogConcaveDist p) (k₀ : ℤ) :
    p k₀ ≤ 2 * ∑' k : ℤ, p k ^ 2 := by
  obtain ⟨m₀, hm₀, _, _⟩ := hp.exists_mode
  suffices hm : p m₀ ≤ 2 * ∑' k : ℤ, p k ^ 2 from (hm₀ k₀).trans hm
  let q : ℤ → ℝ := fun k ↦ p (k + m₀)
  have hq : IsDiscreteLogConcaveDist q := hp.shift m₀
  have hM : 0 < q 0 := by
    obtain ⟨k₁, hk₁⟩ := hp.exists_pos; exact lt_of_lt_of_le hk₁ (by simpa [q] using hm₀ k₁)
  have hq_sq_sum : Summable (fun k : ℤ ↦ q k ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ by nlinarith [hq.nonneg k, hq.le_one k]) hq.summable
  have hp_sq_eq : (∑' k : ℤ, p k ^ 2) = ∑' k : ℤ, q k ^ 2 :=
    ((Equiv.addRight m₀).tsum_eq fun k ↦ p k ^ 2).symm
  rw [hp_sq_eq, tsum_int_split hq_sq_sum]
  set M := q 0
  have hm0_eq : p m₀ = M := by simp [M, q]
  set Spos := ∑' j : ℕ, q ((j : ℤ) + 1)
  set Sneg := ∑' j : ℕ, q (-((j : ℤ) + 1))
  have hSpos_nn : 0 ≤ Spos := tsum_nonneg fun _ ↦ hq.nonneg _
  have hSneg_nn : 0 ≤ Sneg := tsum_nonneg fun _ ↦ hq.nonneg _
  have hsplit1 : M + Spos + Sneg = 1 := by
    simpa [M, Spos, Sneg] using (tsum_int_split hq.summable).symm.trans hq.tsum_eq_one
  have hside : ∀ r : ℤ → ℝ, IsDiscreteLogConcaveDist r → r 0 = M →
      M * (∑' j : ℕ, r ((j : ℤ) + 1)) ^ 2 / (M + 2 * ∑' j : ℕ, r ((j : ℤ) + 1)) ≤
        ∑' j : ℕ, r ((j : ℤ) + 1) ^ 2 := by
    intro r hr hr0
    set S := ∑' j : ℕ, r ((j : ℤ) + 1)
    have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ hr.nonneg _
    rcases eq_or_lt_of_le hS0 with hSz | hSpos'
    · rw [← hSz]; simp [tsum_nonneg fun _ : ℕ ↦ sq_nonneg _]
    · set ρ := S / (M + S)
      have hρ0 : 0 < ρ := div_pos hSpos' (by linarith)
      have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hgtail : ∑' j : ℕ, r 0 * ρ ^ (j + 1) = S := by
        have heq : (fun j : ℕ ↦ r 0 * ρ ^ (j + 1)) = fun j ↦ (M * ρ) * ρ ^ j := by
          ext j; rw [hr0, pow_succ]; ring
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1]
        have hM_ne : M ≠ 0 := hM.ne'
        have hMS : M + S ≠ 0 := by linarith
        have h1ρ : 1 - ρ = M / (M + S) := by dsimp [ρ]; field_simp; ring
        rw [h1ρ]; dsimp [ρ]; field_simp
      have hge := tsum_sq_ge_geom (a := fun j : ℕ ↦ r j) (fun j ↦ hr.nonneg j)
        (hr0.symm ▸ hM) (pow_succ_ge_mul_pow hr.isLogConcaveSeq hr.hasContiguousSupportInt
          (hr0.symm ▸ hM)) (hr.summable.comp_injective Nat.cast_injective)
        (fun j ↦ hr.le_one j) hρ0 hρ1 hgtail.symm
      have hg2_val : ∑' j : ℕ, (r 0 * ρ ^ (j + 1)) ^ 2 = M * S ^ 2 / (M + 2 * S) := by
        have heq : (fun j : ℕ ↦ (r 0 * ρ ^ (j + 1)) ^ 2) =
            fun j ↦ (M ^ 2 * ρ ^ 2) * (ρ ^ 2) ^ j := by
          ext j; rw [hr0, pow_succ]; ring
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith)]
        have hMS : M + S ≠ 0 := by linarith
        have hM2S : M + 2 * S ≠ 0 := by linarith
        have h1ρ : 1 - ρ ^ 2 = M * (M + 2 * S) / (M + S) ^ 2 := by
          dsimp [ρ]; field_simp; ring
        rw [h1ρ]; dsimp [ρ]; field_simp
      exact hg2_val ▸ hge
  have hb_pos := hside q hq rfl
  have hb_neg := hside (fun k ↦ q (-k)) hq.comp_neg (by simp [M])
  set u := M + 2 * Spos
  set v := M + 2 * Sneg
  have hu : 0 < u := by linarith
  have hv : 0 < v := by linarith
  have huv : u + v = 2 := by linarith
  have htitu : M * (1 - M) ^ 2 / 2 ≤ M * Spos ^ 2 / u + M * Sneg ^ 2 / v := by
    rw [div_add_div _ _ hu.ne' hv.ne', div_le_div_iff₀ (by positivity) (mul_pos hu hv)]
    have : 2 * (M * Spos ^ 2 * v + u * (M * Sneg ^ 2)) -
        M * (1 - M) ^ 2 * (u * v) = M * (v * Spos - u * Sneg) ^ 2 := by
      have h1M : 1 - M = Spos + Sneg := by linarith
      rw [h1M, ← huv]; ring
    nlinarith [sq_nonneg (v * Spos - u * Sneg)]
  rw [hm0_eq]; nlinarith [sq_nonneg M]

private lemma tsum_sq_mul_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * ρ ^ (j + 1) = ρ * (1 + ρ) / (1 - ρ) ^ 3 := by
  have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0]
  have hs0 : Summable (fun j : ℕ ↦ ρ ^ j) := summable_geometric_of_lt_one hρ0 hρ1
  have hs1 : Summable (fun j : ℕ ↦ (j : ℝ) * ρ ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * ρ ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  let G : ℕ → ℝ := fun j ↦
    ρ ^ (j + 1) * ((1 - ρ) ^ 2 * (j : ℝ) ^ 2 + 2 * (1 - ρ) * (j : ℝ) + (1 + ρ)) / (1 - ρ) ^ 3
  have hG : Summable G := by
    have heq : G = fun j : ℕ ↦ (ρ * (1 - ρ) ^ 2 / (1 - ρ) ^ 3) * ((j : ℝ) ^ 2 * ρ ^ j) +
        (2 * ρ * (1 - ρ) / (1 - ρ) ^ 3) * ((j : ℝ) * ρ ^ j) +
        (ρ * (1 + ρ) / (1 - ρ) ^ 3) * ρ ^ j := by ext j; dsimp [G]; rw [pow_succ']; ring
    rw [heq]; exact ((hs2.mul_left _).add (hs1.mul_left _)).add (hs0.mul_left _)
  have hG1 : Summable (fun j ↦ G (j + 1)) := (summable_nat_add_iff 1).mpr hG
  have htele : (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * ρ ^ (j + 1)) = fun j ↦ G j - G (j + 1) := by
    ext j; dsimp [G]
    have h1ρ : 1 - ρ ≠ 0 := by linarith
    rw [pow_succ ρ (j + 1)]; field_simp; push_cast; ring
  rw [htele, hG.tsum_sub hG1, hG.tsum_eq_zero_add]
  dsimp [G]; simp

private lemma tsum_prod_mul_of_nonneg {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k) :
    ∑' x : ℤ × ℤ, f x.1 * g x.2 = (∑' a : ℤ, f a) * ∑' b : ℤ, g b := by
  have hprod : Summable (fun x : ℤ × ℤ ↦ f x.1 * g x.2) :=
    Summable.mul_of_nonneg hf hg hf0 hg0
  rw [hprod.tsum_prod' fun a ↦ hg.mul_left (f a)]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]

private lemma diffConv_isDiscreteLogConcaveDist {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p) :
    IsDiscreteLogConcaveDist (fun m : ℤ ↦ ∑' k : ℤ, p k * p (k + m)) := by
  let q : ℤ → ℝ := fun m ↦ ∑' k : ℤ, p k * p (k + m)
  have hprod : Summable (fun x : ℤ × ℤ ↦ p x.1 * p x.2) :=
    Summable.mul_of_nonneg hp.summable hp.summable (fun k ↦ hp.nonneg k) (fun k ↦ hp.nonneg k)
  let shear : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun x ↦ (x.2, x.2 + x.1)
      invFun := fun y ↦ (y.2 - y.1, y.1)
      left_inv := fun ⟨m, k⟩ ↦ by simp
      right_inv := fun ⟨k, l⟩ ↦ by simp }
  have hprod_sum : ∑' x : ℤ × ℤ, p x.1 * p x.2 = 1 := by
    rw [tsum_prod_mul_of_nonneg hp.summable hp.summable hp.nonneg hp.nonneg, hp.tsum_eq_one,
      mul_one]
  have hshear_has : HasSum (fun x : ℤ × ℤ ↦ p x.2 * p (x.2 + x.1)) 1 :=
    hprod_sum ▸ (shear.hasSum_iff.mpr hprod.hasSum)
  have hrow : ∀ m : ℤ, Summable (fun k : ℤ ↦ p k * p (k + m)) := fun m ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hp.nonneg k) (hp.nonneg _))
      (fun k ↦ mul_le_of_le_one_right (hp.nonneg k) (hp.le_one _)) hp.summable
  have hq_has : HasSum q 1 := hshear_has.prod_fiberwise fun m ↦ (hrow m).hasSum
  refine isDiscreteLogConcaveDist_iff.mpr ⟨isLogConcaveSeq_iff.mpr
    ⟨fun m ↦ tsum_nonneg fun k ↦ mul_nonneg (hp.nonneg k) (hp.nonneg _), fun m ↦ ?_⟩,
    hasContiguousSupportInt_iff.mpr fun m₁ m₂ m₃ hm12 hm23 hq1 hq3 ↦ ?_,
    hq_has.summable, hq_has.tsum_eq⟩
  · let u : ℤ → ℝ := fun k ↦ p k * p (k + m)
    let v : ℤ → ℝ := fun k ↦ p (k + 1) * p (k + m)
    let w : ℤ → ℝ := fun l ↦ p (l - 1) * p (l + m)
    have hu_sum : Summable u := hrow m
    have hv_sum : Summable v := (Equiv.addRight 1).summable_iff.mpr (hrow (m - 1)) |>.congr fun k ↦
      by simp [v, show k + 1 + (m - 1) = k + m by omega]
    have hw_sum : Summable w := (Equiv.subRight 1).summable_iff.mpr (hrow (m + 1)) |>.congr fun l ↦
      by simp [w, show l - 1 + (m + 1) = l + m by omega]
    have hqm1 : ∑' k : ℤ, v k = q (m - 1) := by
      dsimp [q]; rw [← (Equiv.addRight 1).tsum_eq (fun k ↦ p k * p (k + (m - 1)))]
      exact tsum_congr fun k ↦ by simp [v, show k + 1 + (m - 1) = k + m by omega]
    have hqp1 : ∑' l : ℤ, w l = q (m + 1) := by
      dsimp [q]; rw [← (Equiv.subRight 1).tsum_eq (fun l ↦ p l * p (l + (m + 1)))]
      exact tsum_congr fun l ↦ by simp [w, show l - 1 + (m + 1) = l + m by omega]
    have hA : Summable (fun x : ℤ × ℤ ↦ u x.1 * u x.2) :=
      Summable.mul_of_nonneg hu_sum hu_sum (fun _ ↦ mul_nonneg (hp.nonneg _) (hp.nonneg _))
        (fun _ ↦ mul_nonneg (hp.nonneg _) (hp.nonneg _))
    have hB : Summable (fun x : ℤ × ℤ ↦ v x.1 * w x.2) :=
      Summable.mul_of_nonneg hv_sum hw_sum (fun _ ↦ mul_nonneg (hp.nonneg _) (hp.nonneg _))
        (fun _ ↦ mul_nonneg (hp.nonneg _) (hp.nonneg _))
    let F : ℤ × ℤ → ℝ := fun x ↦ u x.1 * u x.2 - v x.1 * w x.2
    have hF_sum : Summable F := hA.sub hB
    have hF_tsum : ∑' x : ℤ × ℤ, F x = q m ^ 2 - q (m - 1) * q (m + 1) := by
      rw [hA.tsum_sub hB,
        tsum_prod_mul_of_nonneg hu_sum hu_sum (fun _ ↦ mul_nonneg (hp.nonneg _) (hp.nonneg _))
          (fun _ ↦ mul_nonneg (hp.nonneg _) (hp.nonneg _)),
        tsum_prod_mul_of_nonneg hv_sum hw_sum (fun _ ↦ mul_nonneg (hp.nonneg _) (hp.nonneg _))
          (fun _ ↦ mul_nonneg (hp.nonneg _) (hp.nonneg _)),
        hqm1, hqp1, sq]
    let τ : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun x ↦ (x.2 - 1, x.1 + 1)
        invFun := fun x ↦ (x.2 - 1, x.1 + 1)
        left_inv := fun ⟨k, l⟩ ↦ by simp
        right_inv := fun ⟨k, l⟩ ↦ by simp }
    have hτ_sum : Summable (F ∘ τ) := τ.summable_iff.mpr hF_sum
    have h2_eq : 2 * (q m ^ 2 - q (m - 1) * q (m + 1)) = ∑' x : ℤ × ℤ, (F x + F (τ x)) := by
      change 2 * (q m ^ 2 - q (m - 1) * q (m + 1)) = ∑' x : ℤ × ℤ, (F x + (F ∘ τ) x)
      rw [hF_sum.tsum_add hτ_sum]
      change 2 * (q m ^ 2 - q (m - 1) * q (m + 1)) = ∑' b : ℤ × ℤ, F b + ∑' c : ℤ × ℤ, F (τ c)
      rw [τ.tsum_eq F, hF_tsum]; ring
    suffices 0 ≤ ∑' x : ℤ × ℤ, (F x + F (τ x)) by linarith
    refine tsum_nonneg fun ⟨k, l⟩ ↦ ?_
    have hsym : F (k, l) + F (τ (k, l)) =
        (p k * p l - p (k + 1) * p (l - 1)) *
          (p (k + m) * p (l + m) - p (k + m + 1) * p (l + m - 1)) := by
      dsimp [F, u, v, w, τ]
      rw [show l - 1 + 1 = l by omega, show k + 1 - 1 = k by omega,
        show l - 1 + m = l + m - 1 by omega, show k + 1 + m = k + m + 1 by omega]
      ring
    rw [hsym]
    rcases le_or_gt l k with hlk | hkl
    · have h1 := hp.isLogConcaveSeq.mul_sub_one_add_one_le hp.hasContiguousSupportInt hlk
      have h2 := hp.isLogConcaveSeq.mul_sub_one_add_one_le hp.hasContiguousSupportInt
        (by omega : l + m ≤ k + m)
      exact mul_nonneg (by linarith) (by linarith)
    · rcases eq_or_lt_of_le (by omega : k + 1 ≤ l) with rfl | hkl2
      · rw [show k + 1 - 1 = k by omega]; ring_nf; exact le_rfl
      · have h1 := hp.isLogConcaveSeq.mul_sub_one_add_one_le hp.hasContiguousSupportInt
          (by omega : k + 1 ≤ l - 1)
        have h2 := hp.isLogConcaveSeq.mul_sub_one_add_one_le hp.hasContiguousSupportInt
          (by omega : k + m + 1 ≤ l + m - 1)
        rw [show k + 1 - 1 = k by omega, show l - 1 + 1 = l by omega] at h1
        rw [show k + m + 1 - 1 = k + m by omega, show l + m - 1 + 1 = l + m by omega] at h2
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℤ, 0 < p k₁ * p (k₁ + m₁) := by
      by_contra! hall
      have h0 : ∀ k, p k * p (k + m₁) = 0 := fun k ↦
        le_antisymm (hall k) (mul_nonneg (hp.nonneg k) (hp.nonneg _))
      simp [h0] at hq1
    obtain ⟨k₃, hk₃⟩ : ∃ k₃ : ℤ, 0 < p k₃ * p (k₃ + m₃) := by
      by_contra! hall
      have h0 : ∀ k, p k * p (k + m₃) = 0 := fun k ↦
        le_antisymm (hall k) (mul_nonneg (hp.nonneg k) (hp.nonneg _))
      simp [h0] at hq3
    have hp1a : 0 < p k₁ := pos_of_mul_pos_left hk₁ (hp.nonneg _)
    have hp1b : 0 < p (k₁ + m₁) := pos_of_mul_pos_right hk₁ (hp.nonneg _)
    have hp3a : 0 < p k₃ := pos_of_mul_pos_left hk₃ (hp.nonneg _)
    have hp3b : 0 < p (k₃ + m₃) := pos_of_mul_pos_right hk₃ (hp.nonneg _)
    let k₂ : ℤ := max (min k₁ k₃) (min (k₁ + m₁) (k₃ + m₃) - m₂)
    have hp2a : 0 < p k₂ := by
      rcases le_total k₁ k₃ with h | h
      · exact hasContiguousSupportInt_iff.mp hp.hasContiguousSupportInt
          (by dsimp [k₂]; omega) (by dsimp [k₂]; omega) hp1a hp3a
      · exact hasContiguousSupportInt_iff.mp hp.hasContiguousSupportInt
          (by dsimp [k₂]; omega) (by dsimp [k₂]; omega) hp3a hp1a
    have hp2b : 0 < p (k₂ + m₂) := by
      rcases le_total (k₁ + m₁) (k₃ + m₃) with h | h
      · exact hasContiguousSupportInt_iff.mp hp.hasContiguousSupportInt
          (by dsimp [k₂]; omega) (by dsimp [k₂]; omega) hp1b hp3b
      · exact hasContiguousSupportInt_iff.mp hp.hasContiguousSupportInt
          (by dsimp [k₂]; omega) (by dsimp [k₂]; omega) hp3b hp1b
    exact lt_of_lt_of_le (mul_pos hp2a hp2b)
      ((hrow m₂).le_tsum k₂ fun k _ ↦ mul_nonneg (hp.nonneg k) (hp.nonneg _))

/-- **Step B of the Bobkov–Marsiglietti–Melbourne upper bound**: for any discrete log-concave
distribution $p$ on $\mathbb{Z}$ with finite second moment,
$\sum_{k \in \mathbb{Z}} p_k^2 \le 1 / \sqrt{1 + 4\,\mathrm{varInt}\, p}$. -/
theorem IsDiscreteLogConcaveDist.tsum_sq_le_inv_sqrt_one_add_four_mul_varInt {p : ℤ → ℝ}
    (hp : IsDiscreteLogConcaveDist p) (h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k)) :
    ∑' k : ℤ, p k ^ 2 ≤ 1 / Real.sqrt (1 + 4 * varInt p) := by
  classical
  let q : ℤ → ℝ := fun m ↦ ∑' k : ℤ, p k * p (k + m)
  have hq : IsDiscreteLogConcaveDist q := diffConv_isDiscreteLogConcaveDist hp
  have hq0_eq : q 0 = ∑' k : ℤ, p k ^ 2 := by dsimp [q]; exact tsum_congr fun k ↦ by simp [sq]
  have hq0_pos : 0 < q 0 := by
    obtain ⟨k₁, hk₁⟩ := hp.exists_pos
    have hsq_sum : Summable (fun k : ℤ ↦ p k ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun k ↦ by nlinarith [hp.nonneg k, hp.le_one k]) hp.summable
    rw [hq0_eq]; exact lt_of_lt_of_le (sq_pos_of_pos hk₁) (hsq_sum.le_tsum k₁ fun _ _ ↦ sq_nonneg _)
  have hq_symm : ∀ m : ℤ, q (-m) = q m := fun m ↦ by
    dsimp [q]; rw [← (Equiv.addRight m).tsum_eq]
    exact tsum_congr fun k ↦ by simp [mul_comm]
  have hrow : ∀ m : ℤ, Summable (fun k : ℤ ↦ p k * p (k + m)) := fun m ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hp.nonneg k) (hp.nonneg _))
      (fun k ↦ mul_le_of_le_one_right (hp.nonneg k) (hp.le_one _)) hp.summable
  have hdiff_prod : Summable (fun y : ℤ × ℤ ↦ ((y.2 : ℝ) - y.1) ^ 2 * (p y.1 * p y.2)) := by
    have hb1 : Summable (fun y : ℤ × ℤ ↦ p y.1 * ((y.2 : ℝ) ^ 2 * p y.2)) :=
      Summable.mul_of_nonneg hp.summable h2 (fun k ↦ hp.nonneg k)
        (fun l ↦ mul_nonneg (sq_nonneg _) (hp.nonneg l))
    have hb2 : Summable (fun y : ℤ × ℤ ↦ ((y.1 : ℝ) ^ 2 * p y.1) * p y.2) :=
      Summable.mul_of_nonneg h2 hp.summable (fun k ↦ mul_nonneg (sq_nonneg _) (hp.nonneg k))
        (fun l ↦ hp.nonneg l)
    exact Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (sq_nonneg _) (mul_nonneg (hp.nonneg _) (hp.nonneg _)))
      (fun y ↦ by
        have h := mul_nonneg (sq_nonneg ((y.2 : ℝ) + y.1))
          (mul_nonneg (hp.nonneg y.1) (hp.nonneg y.2))
        nlinarith)
      ((hb1.mul_left 2).add (hb2.mul_left 2))
  have hdiff_val : ∑' y : ℤ × ℤ, ((y.2 : ℝ) - y.1) ^ 2 * (p y.1 * p y.2) = 2 * varInt p := by
    rw [hdiff_prod.tsum_prod' fun k ↦ ?_]
    · have hinner : ∀ k : ℤ, (∑' l : ℤ, ((l : ℝ) - k) ^ 2 * (p k * p l)) =
          p k * (varInt p + (meanInt p - k) ^ 2) := fun k ↦ by
        have heq : (fun l : ℤ ↦ ((l : ℝ) - k) ^ 2 * (p k * p l)) =
            fun l : ℤ ↦ p k * (((l : ℝ) - k) ^ 2 * p l) := by ext l; ring
        rw [heq, tsum_mul_left, tsum_sub_sq_mul_eq hp.nonneg hp.summable hp.tsum_eq_one h2]
      simp_rw [hinner]
      have hvar_s := summable_sub_sq_mul hp.nonneg hp.summable h2 (meanInt p)
      have heq2 : (fun k : ℤ ↦ p k * (varInt p + (meanInt p - k) ^ 2)) =
          fun k : ℤ ↦ varInt p * p k + ((k : ℝ) - meanInt p) ^ 2 * p k := by ext k; ring
      rw [heq2, (hp.summable.mul_left _).tsum_add hvar_s, tsum_mul_left, hp.tsum_eq_one,
        ← varInt_def]; ring
    · have heq : (fun l : ℤ ↦ ((l : ℝ) - k) ^ 2 * (p k * p l)) =
          fun l : ℤ ↦ p k * (((l : ℝ) - k) ^ 2 * p l) := by ext l; ring
      rw [heq]; exact (summable_sub_sq_mul hp.nonneg hp.summable h2 k).mul_left _
  let shear : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun x ↦ (x.2, x.2 + x.1)
      invFun := fun y ↦ (y.2 - y.1, y.1)
      left_inv := fun ⟨m, k⟩ ↦ by simp
      right_inv := fun ⟨k, l⟩ ↦ by simp }
  have hshear_has : HasSum (fun x : ℤ × ℤ ↦ (x.1 : ℝ) ^ 2 * (p x.2 * p (x.2 + x.1)))
      (2 * varInt p) := by
    have := shear.hasSum_iff.mpr (hdiff_val ▸ hdiff_prod.hasSum)
    exact this.congr_fun fun ⟨m, k⟩ ↦ by simp [shear]
  have hq2_has : HasSum (fun m : ℤ ↦ (m : ℝ) ^ 2 * q m) (2 * varInt p) :=
    hshear_has.prod_fiberwise fun m ↦ by dsimp [q]; exact (hrow m).hasSum.mul_left ((m : ℝ) ^ 2)
  have hvar_eq : varInt p = ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * q ((j : ℤ) + 1) := by
    have hsp := tsum_int_split hq2_has.summable
    rw [hq2_has.tsum_eq] at hsp
    have hsym_tail : (∑' j : ℕ, ((-((j : ℤ) + 1) : ℤ) : ℝ) ^ 2 * q (-((j : ℤ) + 1))) =
        ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * q ((j : ℤ) + 1) :=
      tsum_congr fun j ↦ by rw [hq_symm]; push_cast; ring
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add, Int.cast_add, Int.cast_natCast, Int.cast_one] at hsp
    linarith
  have htail_q : ∑' j : ℕ, q ((j : ℤ) + 1) = (1 - q 0) / 2 := by
    have hsp := (tsum_int_split hq.summable).symm.trans hq.tsum_eq_one
    have hsym1 : (∑' j : ℕ, q (-((j : ℤ) + 1))) = ∑' j : ℕ, q ((j : ℤ) + 1) :=
      tsum_congr fun j ↦ hq_symm _
    linarith
  have hrad : 0 < 1 + 4 * varInt p := by linarith [varInt_nonneg hp.nonneg]
  rw [← hq0_eq, le_div_iff₀ (Real.sqrt_pos.mpr hrad)]
  suffices hsq : q 0 ^ 2 * (1 + 4 * varInt p) ≤ 1 by
    have h1 : (q 0 * Real.sqrt (1 + 4 * varInt p)) ^ 2 ≤ 1 := by
      rwa [mul_pow, Real.sq_sqrt hrad.le]
    nlinarith [mul_pos hq0_pos (Real.sqrt_pos.mpr hrad),
      sq_nonneg (q 0 * Real.sqrt (1 + 4 * varInt p) + 1)]
  rcases eq_or_lt_of_le (hq.le_one 0) with hq0_one | hq0_lt
  · have htail0 : ∑' j : ℕ, q ((j : ℤ) + 1) = 0 := by linarith
    have hq_pos_zero : ∀ j : ℕ, q ((j : ℤ) + 1) = 0 := fun j ↦ by
      by_contra hne
      have hpos : 0 < q ((j : ℤ) + 1) := lt_of_le_of_ne (hq.nonneg _) (Ne.symm hne)
      linarith [(summable_shift_nat hq.summable 1 |>.congr fun i ↦ by ring_nf).le_tsum j
        fun i _ ↦ hq.nonneg ((i : ℤ) + 1)]
    have hvar0 : varInt p = 0 := by rw [hvar_eq]; simp [hq_pos_zero]
    rw [hq0_one, hvar0]; norm_num
  · set ρ := (1 - q 0) / (1 + q 0)
    have hρ0 : 0 < ρ := div_pos (by linarith) (by linarith)
    have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let h : ℕ → ℝ := fun j ↦ q 0 * ρ ^ j
    have h_tail : ∑' j : ℕ, h (j + 1) = ∑' j : ℕ, q ((j : ℤ) + 1) := by
      have heq : (fun j : ℕ ↦ h (j + 1)) = fun j ↦ (q 0 * ρ) * ρ ^ j := by
        ext j; dsimp [h]; rw [pow_succ]; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1, htail_q]
      have hq0_ne : q 0 ≠ 0 := hq0_pos.ne'
      have h1q : 1 + q 0 ≠ 0 := by linarith
      have h1ρ : 1 - ρ = 2 * q 0 / (1 + q 0) := by dsimp [ρ]; field_simp; ring
      rw [h1ρ]; dsimp [ρ]; field_simp
    have hq_mom_sum : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * q ((j : ℤ) + 1)) := by
      have hinj : Function.Injective (fun j : ℕ ↦ (j : ℤ) + 1) :=
        fun _ _ hab ↦ Int.ofNat.inj (add_right_cancel hab)
      exact (hq2_has.summable.comp_injective hinj).congr fun j ↦ by simp
    have hh_mom_sum : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * h (j + 1)) := by
      have hnorm : ‖ρ‖ < 1 := by rw [Real.norm_of_nonneg hρ0.le]; exact hρ1
      have hs :=
        (summable_pow_mul_geometric_of_norm_lt_one 2 hnorm).comp_injective Nat.succ_injective
      have heq : (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * h (j + 1)) =
          fun j : ℕ ↦ q 0 * (((j + 1 : ℕ) : ℝ) ^ 2 * ρ ^ (j + 1)) := by
        ext j; dsimp [h]; push_cast; ring
      rw [heq]; exact hs.mul_left (q 0)
    have hq1_sum : Summable (fun j : ℕ ↦ q ((j : ℤ) + 1)) :=
      (summable_shift_nat hq.summable 1).congr fun j ↦ by ring_nf
    have hh1_sum : Summable (fun j : ℕ ↦ h (j + 1)) :=
      ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (q 0)).comp_injective Nat.succ_injective
    have hvar_le : varInt p ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * h (j + 1) := by
      rw [hvar_eq]
      by_cases hex : ∃ j : ℕ, q ((j : ℤ) + 1) < h (j + 1)
      · let K₀ := Nat.find hex
        have hK₀ : q ((K₀ : ℤ) + 1) < h (K₀ + 1) := Nat.find_spec hex
        have hpt : ∀ j : ℕ, ((j : ℝ) + 1) ^ 2 * q ((j : ℤ) + 1) -
            ((j : ℝ) + 1) ^ 2 * h (j + 1) ≤
            ((K₀ : ℝ) + 1) ^ 2 * (q ((j : ℤ) + 1) - h (j + 1)) := by
          intro j
          suffices (((j : ℝ) + 1) ^ 2 - ((K₀ : ℝ) + 1) ^ 2) *
              (q ((j : ℤ) + 1) - h (j + 1)) ≤ 0 by linarith
          rcases lt_or_ge j K₀ with hj | hj
          · have hge : h (j + 1) ≤ q ((j : ℤ) + 1) := not_lt.mp (Nat.find_min hex hj)
            have hjK : (j : ℝ) + 1 ≤ (K₀ : ℝ) + 1 := by exact_mod_cast (by omega : j + 1 ≤ K₀ + 1)
            exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
              (sub_nonneg.mpr hge)
          · have hlt_nat := lt_geom_of_le (a := fun i : ℕ ↦ q i) (fun i ↦ hq.nonneg i) hq0_pos
              (pow_succ_ge_mul_pow hq.isLogConcaveSeq hq.hasContiguousSupportInt hq0_pos)
              hρ0 (Nat.succ_pos K₀) (by simpa [h] using hK₀) (Nat.add_le_add_right hj 1)
            have hlt : q ((j : ℤ) + 1) < h (j + 1) := by simpa [h] using hlt_nat
            have hjK : (K₀ : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : K₀ + 1 ≤ j + 1)
            exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith [Nat.cast_nonneg (α := ℝ) K₀])
              (sub_nonpos.mpr hlt.le)
        have hts := (hq_mom_sum.sub hh_mom_sum).tsum_le_tsum hpt
          ((hq1_sum.sub hh1_sum).mul_left _)
        rw [hq_mom_sum.tsum_sub hh_mom_sum, tsum_mul_left, hq1_sum.tsum_sub hh1_sum,
          h_tail, sub_self, mul_zero] at hts
        linarith
      · push Not at hex
        have heq_all : ∀ j : ℕ, q ((j : ℤ) + 1) = h (j + 1) := fun j ↦ by
          by_contra hne
          have hpos : 0 < q ((j : ℤ) + 1) - h (j + 1) :=
            lt_of_le_of_ne (sub_nonneg.mpr (hex j)) (Ne.symm (sub_ne_zero.mpr hne))
          have hle0 := (hq1_sum.sub hh1_sum).le_tsum j fun i _ ↦ sub_nonneg.mpr (hex i)
          rw [hq1_sum.tsum_sub hh1_sum, h_tail, sub_self] at hle0
          linarith
        simp_rw [heq_all]; exact le_rfl
    have hgeom_val : ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * h (j + 1) = (1 - q 0 ^ 2) / (4 * q 0 ^ 2) := by
      have heq : (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * h (j + 1)) =
          fun j : ℕ ↦ q 0 * (((j : ℝ) + 1) ^ 2 * ρ ^ (j + 1)) := by ext j; dsimp [h]; ring
      rw [heq, tsum_mul_left, tsum_sq_mul_geom hρ0.le hρ1]
      have h1q : 1 + q 0 ≠ 0 := by linarith
      have hq0_ne : q 0 ≠ 0 := hq0_pos.ne'
      have h1ρ : 1 - ρ = 2 * q 0 / (1 + q 0) := by dsimp [ρ]; field_simp; ring
      have h1pρ : 1 + ρ = 2 / (1 + q 0) := by dsimp [ρ]; field_simp; ring
      rw [h1ρ, h1pρ]; dsimp [ρ]; field_simp; ring
    rw [hgeom_val] at hvar_le
    have : 4 * q 0 ^ 2 * varInt p ≤ 1 - q 0 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hvar_le (by positivity : 0 ≤ 4 * q 0 ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    nlinarith

/-- **Bobkov–Marsiglietti–Melbourne upper mode–variance bound**: for any discrete log-concave
distribution $p$ on $\mathbb{Z}$ with finite second moment and any $k_0 \in \mathbb{Z}$,
$p_{k_0} \le 2 / \sqrt{1 + 4\,\mathrm{varInt}\, p}$. -/
theorem IsDiscreteLogConcaveDist.le_two_div_sqrt_one_add_four_mul_varInt {p : ℤ → ℝ}
    (hp : IsDiscreteLogConcaveDist p) (h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k))
    (k₀ : ℤ) :
    p k₀ ≤ 2 / Real.sqrt (1 + 4 * varInt p) := by
  calc p k₀ ≤ 2 * ∑' k : ℤ, p k ^ 2 := hp.le_two_mul_tsum_sq k₀
    _ ≤ 2 * (1 / Real.sqrt (1 + 4 * varInt p)) :=
        mul_le_mul_of_nonneg_left (hp.tsum_sq_le_inv_sqrt_one_add_four_mul_varInt h2)
          (by norm_num)
    _ = 2 / Real.sqrt (1 + 4 * varInt p) := by ring

end ProbabilityTheory

