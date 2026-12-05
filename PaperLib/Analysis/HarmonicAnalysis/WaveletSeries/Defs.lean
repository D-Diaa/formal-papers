module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.PSeries

/-!
# Wavelet-Type Systems, Weyl Multipliers, and Dyadic Level Truncations

Foundational definitions and structural API (under standard Lean axioms) for one-dimensional
wavelet-type systems on extended intervals `(A, B) ⊆ ℝ` (`A, B : EReal`, `A < B`), polynomial
decay kernels, Weyl/rearrangement/unconditional multipliers, and dyadic level truncations.

## Main definitions

* **Interval domains**: `PaperLib.MeasureTheory.openInterval`,
  `PaperLib.MeasureTheory.closedInterval`, `PaperLib.MeasureTheory.halfOpenLeft`,
  `PaperLib.MeasureTheory.intervalLength`.
* **Wavelet index sets**: `PaperLib.MeasureTheory.waveletIndexSet` and the canonical enumeration
  `PaperLib.MeasureTheory.natWaveletIndex : ℕ → ℤ × ℤ`.
* **Decay kernels**: `PaperLib.MeasureTheory.waveletDecay`.
* **Wavelet-type systems**: `PaperLib.MeasureTheory.IsWaveletDecayKernel`,
  `PaperLib.MeasureTheory.IsWaveletTypeKernel`, `PaperLib.MeasureTheory.IsL2NormalizedSystem`,
  `PaperLib.MeasureTheory.IsOrthonormalSystemSet`, `PaperLib.MeasureTheory.IsWaveletTypeSystem`.
* **Weyl multipliers**: `PaperLib.MeasureTheory.IsSeriesAEConvergent`,
  `PaperLib.MeasureTheory.IsWeylMultiplier`, `PaperLib.MeasureTheory.IsRCMultiplier`,
  `PaperLib.MeasureTheory.IsUCMultiplier`, `PaperLib.MeasureTheory.IsSRCMultiplier`.
* **Dyadic level truncations**: `PaperLib.MeasureTheory.upperTrunc`,
  `PaperLib.MeasureTheory.lowerTrunc`.

## Main results

* **Intervals and index enumeration**: `PaperLib.MeasureTheory.volume_openInterval`,
  `PaperLib.MeasureTheory.volume_closedInterval`, `PaperLib.MeasureTheory.intervalLength_pos`,
  `PaperLib.MeasureTheory.natWaveletIndex_bijOn` (mapping `ℕ` bijectively onto
  `waveletIndexSet 0 1`).
* **Decay kernel analysis**: `PaperLib.MeasureTheory.integrable_waveletDecay` (for `0 < β`),
  `PaperLib.MeasureTheory.summable_sup_waveletDecay_Ico`,
  `PaperLib.MeasureTheory.summable_waveletDecay_sub`.
* **Wavelet-type kernel regularity**: `PaperLib.MeasureTheory.IsWaveletTypeKernel.integrable`,
  `PaperLib.MeasureTheory.IsWaveletTypeKernel.memLp_two`,
  `PaperLib.MeasureTheory.IsWaveletTypeKernel.memLp_top`,
  `PaperLib.MeasureTheory.IsWaveletTypeKernel.continuousOn` (on `closedInterval A B`).
* **Multiplier hierarchy and monotonicity**:
  `PaperLib.MeasureTheory.IsRCMultiplier.isWeylMultiplier`,
  `PaperLib.MeasureTheory.IsUCMultiplier.isWeylMultiplier`,
  `PaperLib.MeasureTheory.IsSRCMultiplier.isRCMultiplier`,
  `PaperLib.MeasureTheory.IsWeylMultiplier.mono`.
* **Dyadic level truncations**: `PaperLib.MeasureTheory.upperTrunc_add_lowerTrunc`,
  `PaperLib.MeasureTheory.integrable_upperTrunc`, `PaperLib.MeasureTheory.integrable_lowerTrunc`,
  `PaperLib.MeasureTheory.memLp_upperTrunc`, `PaperLib.MeasureTheory.memLp_lowerTrunc`.

## References

* B. Kashin and A. Saakyan, *Orthogonal Series*, American Mathematical Society, 2005,
  DOI `10.1090/mmono/075`.
* Yves Meyer and D. H. Salinger, *Wavelets and Operators*, Cambridge University Press, 1989,
  DOI `10.1017/cbo9780511623820`.
* Eugenio Hernández and Guido Weiss, *A First Course on Wavelets*, CRC Press, 1996,
  DOI `10.1201/9781420049985`.
* David L. Donoho, *Unconditional Bases Are Optimal Bases for Data Compression and for Statistical
  Estimation*, Appl. Comput. Harmon. Anal. (1993), DOI `10.1006/acha.1993.1008`.
* Raphaël Salem, *A new proof of a theorem of Menchoff*, Duke Math. J. 8 (1941), no. 2, 269–272,
  DOI `10.1215/s0012-7094-41-00820-7`.
* F. Nazarov, S. Treil, and A. Volberg, *The Bellman functions and two-weight inequalities for
  Haar multipliers*, J. Amer. Math. Soc. 12 (1999), no. 4, 909–928,
  DOI `10.1090/s0894-0347-99-00310-0`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Extended Interval Domains and Lengths -/

section Intervals

/-- The open real interval `{x : ℝ | A < (x : EReal) ∧ (x : EReal) < B}` associated with
extended real endpoints `A, B : EReal`. -/
@[expose] def openInterval (A B : EReal) : Set ℝ :=
  {x : ℝ | A < (x : EReal) ∧ (x : EReal) < B}

/-- Definitional unfolding of `PaperLib.MeasureTheory.openInterval`. -/
theorem openInterval_def (A B : EReal) :
    openInterval A B = {x : ℝ | A < (x : EReal) ∧ (x : EReal) < B} := rfl

/-- Membership characterization for `PaperLib.MeasureTheory.openInterval`. -/
@[simp, grind =]
theorem mem_openInterval {A B : EReal} {x : ℝ} :
    x ∈ openInterval A B ↔ A < (x : EReal) ∧ (x : EReal) < B := Iff.rfl

/-- The closed real interval `{x : ℝ | A ≤ (x : EReal) ∧ (x : EReal) ≤ B}` associated with
extended real endpoints `A, B : EReal`. -/
@[expose] def closedInterval (A B : EReal) : Set ℝ :=
  {x : ℝ | A ≤ (x : EReal) ∧ (x : EReal) ≤ B}

/-- Definitional unfolding of `PaperLib.MeasureTheory.closedInterval`. -/
theorem closedInterval_def (A B : EReal) :
    closedInterval A B = {x : ℝ | A ≤ (x : EReal) ∧ (x : EReal) ≤ B} := rfl

/-- Membership characterization for `PaperLib.MeasureTheory.closedInterval`. -/
@[simp, grind =]
theorem mem_closedInterval {A B : EReal} {x : ℝ} :
    x ∈ closedInterval A B ↔ A ≤ (x : EReal) ∧ (x : EReal) ≤ B := Iff.rfl

/-- The left-open, right-closed real interval `{x : ℝ | A < (x : EReal) ∧ (x : EReal) ≤ B}`
associated with extended real endpoints `A, B : EReal`. -/
@[expose] def halfOpenLeft (A B : EReal) : Set ℝ :=
  {x : ℝ | A < (x : EReal) ∧ (x : EReal) ≤ B}

/-- Definitional unfolding of `PaperLib.MeasureTheory.halfOpenLeft`. -/
theorem halfOpenLeft_def (A B : EReal) :
    halfOpenLeft A B = {x : ℝ | A < (x : EReal) ∧ (x : EReal) ≤ B} := rfl

/-- Membership characterization for `PaperLib.MeasureTheory.halfOpenLeft`. -/
@[simp, grind =]
theorem mem_halfOpenLeft {A B : EReal} {x : ℝ} :
    x ∈ halfOpenLeft A B ↔ A < (x : EReal) ∧ (x : EReal) ≤ B := Iff.rfl

/-- The extended length of the interval with endpoints `A, B : EReal`, returning `⊤` whenever
`A = ⊥` or `B = ⊤` and `ENNReal.ofReal (B.toReal - A.toReal)` otherwise. -/
@[expose] def intervalLength (A B : EReal) : ℝ≥0∞ :=
  if A = ⊥ ∨ B = ⊤ then ⊤ else ENNReal.ofReal (B.toReal - A.toReal)

/-- Definitional unfolding of `PaperLib.MeasureTheory.intervalLength`. -/
theorem intervalLength_def (A B : EReal) :
    intervalLength A B = if A = ⊥ ∨ B = ⊤ then ⊤ else ENNReal.ofReal (B.toReal - A.toReal) :=
  rfl

theorem openInterval_eq_preimage (A B : EReal) :
    openInterval A B = Real.toEReal ⁻¹' Set.Ioo A B := rfl

theorem closedInterval_eq_preimage (A B : EReal) :
    closedInterval A B = Real.toEReal ⁻¹' Set.Icc A B := rfl

theorem halfOpenLeft_eq_preimage (A B : EReal) :
    halfOpenLeft A B = Real.toEReal ⁻¹' Set.Ioc A B := rfl

private lemma isOpen_setOf_lt_coe (A : EReal) : IsOpen {x : ℝ | A < (x : EReal)} := by
  induction A using EReal.rec with
  | bot => simp [isOpen_univ]
  | coe a =>
    have : {x : ℝ | (a : EReal) < (x : EReal)} = Set.Ioi a := by ext x; simp
    rw [this]; exact isOpen_Ioi
  | top => simp [isOpen_empty]

private lemma isOpen_setOf_coe_lt (B : EReal) : IsOpen {x : ℝ | (x : EReal) < B} := by
  induction B using EReal.rec with
  | bot => simp [isOpen_empty]
  | coe b =>
    have : {x : ℝ | (x : EReal) < (b : EReal)} = Set.Iio b := by ext x; simp
    rw [this]; exact isOpen_Iio
  | top => simp [isOpen_univ]

private lemma isClosed_setOf_le_coe (A : EReal) : IsClosed {x : ℝ | A ≤ (x : EReal)} := by
  induction A using EReal.rec with
  | bot => simp [isClosed_univ]
  | coe a =>
    have : {x : ℝ | (a : EReal) ≤ (x : EReal)} = Set.Ici a := by ext x; simp
    rw [this]; exact isClosed_Ici
  | top => simp

private lemma isClosed_setOf_coe_le (B : EReal) : IsClosed {x : ℝ | (x : EReal) ≤ B} := by
  induction B using EReal.rec with
  | bot => simp
  | coe b =>
    have : {x : ℝ | (x : EReal) ≤ (b : EReal)} = Set.Iic b := by ext x; simp
    rw [this]; exact isClosed_Iic
  | top => simp [isClosed_univ]

theorem isOpen_openInterval (A B : EReal) : IsOpen (openInterval A B) :=
  (isOpen_setOf_lt_coe A).inter (isOpen_setOf_coe_lt B)

@[measurability]
theorem measurableSet_openInterval (A B : EReal) : MeasurableSet (openInterval A B) :=
  (isOpen_openInterval A B).measurableSet

theorem isClosed_closedInterval (A B : EReal) : IsClosed (closedInterval A B) :=
  (isClosed_setOf_le_coe A).inter (isClosed_setOf_coe_le B)

@[measurability]
theorem measurableSet_closedInterval (A B : EReal) : MeasurableSet (closedInterval A B) :=
  (isClosed_closedInterval A B).measurableSet

@[measurability]
theorem measurableSet_halfOpenLeft (A B : EReal) : MeasurableSet (halfOpenLeft A B) :=
  (isOpen_setOf_lt_coe A).measurableSet.inter (isClosed_setOf_coe_le B).measurableSet

@[simp]
theorem openInterval_zero_one : openInterval 0 1 = Set.Ioo 0 1 := by
  rw [openInterval_eq_preimage, ← EReal.coe_zero, ← EReal.coe_one, EReal.preimage_coe_Ioo]

@[simp]
theorem closedInterval_zero_one : closedInterval 0 1 = Set.Icc 0 1 := by
  rw [closedInterval_eq_preimage, ← EReal.coe_zero, ← EReal.coe_one, EReal.preimage_coe_Icc]

@[simp]
theorem halfOpenLeft_zero_one : halfOpenLeft 0 1 = Set.Ioc 0 1 := by
  rw [halfOpenLeft_eq_preimage, ← EReal.coe_zero, ← EReal.coe_one, EReal.preimage_coe_Ioc]

@[simp]
theorem openInterval_bot_top : openInterval ⊥ ⊤ = Set.univ := by
  ext x
  simp

@[simp]
theorem closedInterval_bot_top : closedInterval ⊥ ⊤ = Set.univ := by
  ext x
  simp

@[simp]
theorem halfOpenLeft_bot_top : halfOpenLeft ⊥ ⊤ = Set.univ := by
  ext x
  simp

@[simp]
theorem intervalLength_zero_one : intervalLength 0 1 = 1 := by
  simp [intervalLength, ← EReal.coe_one]

@[simp]
theorem intervalLength_bot_top : intervalLength ⊥ ⊤ = ⊤ := by
  simp [intervalLength]

theorem intervalLength_bot (B : EReal) : intervalLength ⊥ B = ⊤ := by
  simp [intervalLength]

theorem intervalLength_top (A : EReal) : intervalLength A ⊤ = ⊤ := by
  simp [intervalLength]

theorem openInterval_subset_halfOpenLeft (A B : EReal) :
    openInterval A B ⊆ halfOpenLeft A B :=
  fun _ hx ↦ ⟨hx.1, hx.2.le⟩

theorem halfOpenLeft_subset_closedInterval (A B : EReal) :
    halfOpenLeft A B ⊆ closedInterval A B :=
  fun _ hx ↦ ⟨hx.1.le, hx.2⟩

theorem openInterval_subset_closedInterval (A B : EReal) :
    openInterval A B ⊆ closedInterval A B :=
  (openInterval_subset_halfOpenLeft A B).trans (halfOpenLeft_subset_closedInterval A B)

theorem openInterval_nonempty {A B : EReal} (hAB : A < B) : (openInterval A B).Nonempty :=
  EReal.exists_between_coe_real hAB

theorem volume_pos_openInterval {A B : EReal} (hAB : A < B) :
    0 < volume (openInterval A B) :=
  (isOpen_openInterval A B).measure_pos volume (openInterval_nonempty hAB)

theorem intervalLength_pos {A B : EReal} (hAB : A < B) : 0 < intervalLength A B := by
  induction A using EReal.rec <;> induction B using EReal.rec
  · exact (lt_irrefl _ hAB).elim
  · simp [intervalLength_bot]
  · simp [intervalLength_bot]
  · exact (not_lt_bot hAB).elim
  · rename_i a b
    have hab : a < b := EReal.coe_lt_coe_iff.mp hAB
    simp [intervalLength, sub_pos.mpr hab]
  · simp [intervalLength_top]
  · exact (not_top_lt hAB).elim
  · exact (not_top_lt hAB).elim
  · exact (lt_irrefl _ hAB).elim

theorem volume_openInterval {A B : EReal} (hAB : A < B) :
    volume (openInterval A B) = intervalLength A B := by
  induction A using EReal.rec <;> induction B using EReal.rec
  · exact (lt_irrefl _ hAB).elim
  · rename_i b
    have hset : openInterval ⊥ b = Set.Iio b := by
      ext x
      simp
    rw [hset, Real.volume_Iio, intervalLength_bot]
  · rw [openInterval_bot_top, intervalLength_bot_top]
    simp
  · exact (not_lt_bot hAB).elim
  · rename_i a b
    have hset : openInterval a b = Set.Ioo a b := by
      rw [openInterval_eq_preimage, EReal.preimage_coe_Ioo]
    rw [hset, Real.volume_Ioo, intervalLength]
    simp
  · rename_i a
    have hset : openInterval a ⊤ = Set.Ioi a := by
      ext x
      simp
    rw [hset, Real.volume_Ioi, intervalLength_top]
  · exact (not_top_lt hAB).elim
  · exact (not_top_lt hAB).elim
  · exact (lt_irrefl _ hAB).elim

theorem volume_closedInterval {A B : EReal} (hAB : A < B) :
    volume (closedInterval A B) = intervalLength A B := by
  induction A using EReal.rec <;> induction B using EReal.rec
  · exact (lt_irrefl _ hAB).elim
  · rename_i b
    have hset : closedInterval ⊥ b = Set.Iic b := by
      ext x
      simp
    rw [hset, Real.volume_Iic, intervalLength_bot]
  · rw [closedInterval_bot_top, intervalLength_bot_top]
    simp
  · exact (not_lt_bot hAB).elim
  · rename_i a b
    have hset : closedInterval a b = Set.Icc a b := by
      rw [closedInterval_eq_preimage, EReal.preimage_coe_Icc]
    rw [hset, Real.volume_Icc, intervalLength]
    simp
  · rename_i a
    have hset : closedInterval a ⊤ = Set.Ici a := by
      ext x
      simp
    rw [hset, Real.volume_Ici, intervalLength_top]
  · exact (not_top_lt hAB).elim
  · exact (not_top_lt hAB).elim
  · exact (lt_irrefl _ hAB).elim

end Intervals

/-! ### 2. Wavelet Index Set and Canonical Enumeration -/

section WaveletIndex

/-- The dyadic wavelet index set for an interval `(A, B)`: pairs `(n, j) : ℤ × ℤ` satisfying
`2 ^ (-n) ≤ |B - A|` and `A < j * 2 ^ (-n) ≤ B`. -/
@[expose] def waveletIndexSet (A B : EReal) : Set (ℤ × ℤ) :=
  {p | ENNReal.ofReal ((2 : ℝ) ^ (-p.1)) ≤ intervalLength A B ∧
    A < (((p.2 : ℝ) * (2 : ℝ) ^ (-p.1) : ℝ) : EReal) ∧
    (((p.2 : ℝ) * (2 : ℝ) ^ (-p.1) : ℝ) : EReal) ≤ B}

/-- Definitional unfolding of `PaperLib.MeasureTheory.waveletIndexSet`. -/
theorem waveletIndexSet_def (A B : EReal) :
    waveletIndexSet A B =
      {p | ENNReal.ofReal ((2 : ℝ) ^ (-p.1)) ≤ intervalLength A B ∧
        A < (((p.2 : ℝ) * (2 : ℝ) ^ (-p.1) : ℝ) : EReal) ∧
        (((p.2 : ℝ) * (2 : ℝ) ^ (-p.1) : ℝ) : EReal) ≤ B} := rfl

/-- Membership characterization for `PaperLib.MeasureTheory.waveletIndexSet`. -/
@[simp, grind =]
theorem mem_waveletIndexSet {A B : EReal} {p : ℤ × ℤ} :
    p ∈ waveletIndexSet A B ↔
      ENNReal.ofReal ((2 : ℝ) ^ (-p.1)) ≤ intervalLength A B ∧
        A < (((p.2 : ℝ) * (2 : ℝ) ^ (-p.1) : ℝ) : EReal) ∧
        (((p.2 : ℝ) * (2 : ℝ) ^ (-p.1) : ℝ) : EReal) ≤ B := Iff.rfl

theorem mem_waveletIndexSet_iff_halfOpenLeft {A B : EReal} {p : ℤ × ℤ} :
    p ∈ waveletIndexSet A B ↔
      ENNReal.ofReal ((2 : ℝ) ^ (-p.1)) ≤ intervalLength A B ∧
        (p.2 : ℝ) * (2 : ℝ) ^ (-p.1) ∈ halfOpenLeft A B := Iff.rfl

@[simp]
theorem waveletIndexSet_bot_top : waveletIndexSet ⊥ ⊤ = Set.univ := by
  ext p
  simp only [mem_waveletIndexSet, intervalLength_bot_top, le_top, true_and, Set.mem_univ,
    iff_true]
  exact ⟨EReal.bot_lt_coe _, trivial⟩

theorem mem_waveletIndexSet_zero_one_iff {n j : ℤ} :
    (n, j) ∈ waveletIndexSet 0 1 ↔ 0 ≤ n ∧ 1 ≤ j ∧ j ≤ 2 ^ n.toNat := by
  rw [mem_waveletIndexSet, intervalLength_zero_one, ENNReal.ofReal_le_one]
  have hlen : (2 : ℝ) ^ (-n) ≤ 1 ↔ 0 ≤ n := by
    calc
      (2 : ℝ) ^ (-n) ≤ 1 ↔ (2 : ℝ) ^ (-n) ≤ (2 : ℝ) ^ (0 : ℤ) := by simp
      _ ↔ -n ≤ 0 := zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)
      _ ↔ 0 ≤ n := by omega
  have hpos : ((0 : EReal) < (((j : ℝ) * (2 : ℝ) ^ (-n) : ℝ) : EReal)) ↔ 1 ≤ j := by
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff,
      mul_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-n)), Int.cast_pos]
    omega
  rw [hlen, hpos]
  refine and_congr_right fun hn ↦ and_congr_right fun _ ↦ ?_
  rw [← EReal.coe_one, EReal.coe_le_coe_iff, zpow_neg, ← div_eq_mul_inv,
    div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  have hcast : ((2 : ℝ) ^ n) = (((2 : ℤ) ^ n.toNat : ℤ) : ℝ) := by
    have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    rw [← hn_eq, zpow_natCast]
    push_cast
    rfl
  rw [hcast, Int.cast_le]

/-- Canonical bijection from `ℕ` onto `waveletIndexSet 0 1`, ordering dyadic indices `(n, j)` by
level `n = ⌊log₂(m + 1)⌋` and shift `j = m + 2 - 2^n ∈ {1, …, 2^n}`. -/
@[expose] def natWaveletIndex (m : ℕ) : ℤ × ℤ :=
  ((Nat.log 2 (m + 1) : ℤ), ((m + 2 - 2 ^ Nat.log 2 (m + 1) : ℕ) : ℤ))

/-- Definitional unfolding of `PaperLib.MeasureTheory.natWaveletIndex`. -/
theorem natWaveletIndex_def (m : ℕ) :
    natWaveletIndex m =
      ((Nat.log 2 (m + 1) : ℤ), ((m + 2 - 2 ^ Nat.log 2 (m + 1) : ℕ) : ℤ)) := rfl

@[simp]
theorem natWaveletIndex_zero : natWaveletIndex 0 = (0, 1) := by
  simp [natWaveletIndex]

theorem natWaveletIndex_mem_zero_one (m : ℕ) :
    natWaveletIndex m ∈ waveletIndexSet 0 1 := by
  rw [natWaveletIndex_def, mem_waveletIndexSet_zero_one_iff]
  set k : ℕ := Nat.log 2 (m + 1)
  have hlo : 2 ^ k ≤ m + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
  have hhi : m + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (m + 1)
  have hhi' : m + 2 ≤ 2 ^ k + 2 ^ k := by
    rw [pow_succ'] at hhi
    omega
  refine ⟨Int.natCast_nonneg k, ?_, ?_⟩
  · exact_mod_cast (by omega : 1 ≤ m + 2 - 2 ^ k)
  · simp only [Int.toNat_natCast]
    exact_mod_cast (by omega : m + 2 - 2 ^ k ≤ 2 ^ k)

theorem natWaveletIndex_injective : Function.Injective natWaveletIndex := by
  intro m₁ m₂ h
  simp only [natWaveletIndex, Prod.mk.injEq] at h
  have hk : Nat.log 2 (m₁ + 1) = Nat.log 2 (m₂ + 1) := by omega
  have hj : m₁ + 2 - 2 ^ Nat.log 2 (m₁ + 1) = m₂ + 2 - 2 ^ Nat.log 2 (m₂ + 1) := by omega
  have hlo₁ : 2 ^ Nat.log 2 (m₁ + 1) ≤ m₁ + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m₁)
  have hlo₂ : 2 ^ Nat.log 2 (m₂ + 1) ≤ m₂ + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m₂)
  rw [hk] at hj hlo₁
  omega

theorem natWaveletIndex_surjective :
    ∀ p ∈ waveletIndexSet 0 1, ∃ m : ℕ, natWaveletIndex m = p := by
  rintro ⟨n, j⟩ hp
  rw [mem_waveletIndexSet_zero_one_iff] at hp
  rcases hp with ⟨hn, hj1, hj2⟩
  set k : ℕ := n.toNat
  set j₀ : ℕ := j.toNat
  have hk_cast : (k : ℤ) = n := Int.toNat_of_nonneg hn
  have hj_cast : (j₀ : ℤ) = j := Int.toNat_of_nonneg (by omega)
  have hj₀_ge : 1 ≤ j₀ := by omega
  have hj₀_le : j₀ ≤ 2 ^ k := by
    have hpow : (j₀ : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by
      simpa [hj_cast] using hj2
    exact_mod_cast hpow
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  refine ⟨2 ^ k + j₀ - 2, ?_⟩
  have hm1 : 2 ^ k + j₀ - 2 + 1 = 2 ^ k + (j₀ - 1) := by omega
  have hm2 : 2 ^ k + j₀ - 2 + 2 = 2 ^ k + j₀ := by omega
  have hlog : Nat.log 2 (2 ^ k + j₀ - 2 + 1) = k := by
    rw [hm1]
    have h1 : k ≤ Nat.log 2 (2 ^ k + (j₀ - 1)) :=
      Nat.le_log_of_pow_le (by decide) (by omega)
    have h2 : Nat.log 2 (2 ^ k + (j₀ - 1)) < k + 1 := by
      refine Nat.log_lt_of_lt_pow (by omega) ?_
      rw [pow_succ']
      omega
    omega
  rw [natWaveletIndex_def, hlog, hk_cast, hm2]
  ext
  · rfl
  · simp [hj_cast]

theorem natWaveletIndex_bijOn :
    Set.BijOn natWaveletIndex Set.univ (waveletIndexSet 0 1) :=
  ⟨fun m _ ↦ natWaveletIndex_mem_zero_one m,
    fun m₁ _ m₂ _ h ↦ natWaveletIndex_injective h,
    fun p hp ↦ by
      obtain ⟨m, hm⟩ := natWaveletIndex_surjective p hp
      exact ⟨m, Set.mem_univ m, hm⟩⟩

end WaveletIndex

/-! ### 3. Polynomial Decay Kernel `ξ(x) = (1 + |x|)^(-(1 + β))` -/

section DecayKernel

/-- The polynomial wavelet decay kernel `ξ(x) = (1 + |x|) ^ (-(1 + β))`. -/
@[expose] def waveletDecay (β x : ℝ) : ℝ :=
  (1 + |x|) ^ (-(1 + β))

/-- Definitional unfolding of `PaperLib.MeasureTheory.waveletDecay`. -/
theorem waveletDecay_def (β x : ℝ) : waveletDecay β x = (1 + |x|) ^ (-(1 + β)) := rfl

theorem waveletDecay_pos (β x : ℝ) : 0 < waveletDecay β x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem waveletDecay_nonneg (β x : ℝ) : 0 ≤ waveletDecay β x :=
  (waveletDecay_pos β x).le

theorem waveletDecay_le_one {β : ℝ} (hβ : 0 ≤ β + 1) (x : ℝ) : waveletDecay β x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) (by linarith)

@[simp]
theorem waveletDecay_even (β x : ℝ) : waveletDecay β (-x) = waveletDecay β x := by
  simp [waveletDecay_def]

theorem waveletDecay_antitoneOn_abs {β : ℝ} (hβ : 0 ≤ β + 1) {x y : ℝ} (hxy : |x| ≤ |y|) :
    waveletDecay β y ≤ waveletDecay β x :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

@[fun_prop]
theorem continuous_waveletDecay (β : ℝ) : Continuous (waveletDecay β) :=
  (continuous_const.add continuous_abs).rpow continuous_const fun x ↦
    Or.inl (by dsimp; linarith [abs_nonneg x])

@[fun_prop]
theorem measurable_waveletDecay (β : ℝ) : Measurable (waveletDecay β) :=
  (continuous_waveletDecay β).measurable

theorem integrable_waveletDecay {β : ℝ} (hβ : 0 < β) : Integrable (waveletDecay β) := by
  have hIoi_add : IntegrableOn (fun x : ℝ ↦ (x + 1) ^ (-(1 + β))) (Set.Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)
  have hIoi : IntegrableOn (waveletDecay β) (Set.Ioi 0) := by
    refine hIoi_add.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    simp only [waveletDecay_def, abs_of_pos (Set.mem_Ioi.mp hx), add_comm]
  have hIci : IntegrableOn (waveletDecay β) (Set.Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi
  have hInd : Integrable ((Set.Ioi (0 : ℝ)).indicator (waveletDecay β)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
  have hInd_neg : Integrable ((Set.Iio (0 : ℝ)).indicator (waveletDecay β)) := by
    refine hInd.comp_neg.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x < 0
    · have hx' : 0 < -x := neg_pos.mpr hx
      simp [Set.indicator_of_mem (Set.mem_Iio.mpr hx),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hx')]
    · have hx' : ¬ (0 < -x) := by linarith
      simp [Set.indicator_of_notMem (show x ∉ Set.Iio (0 : ℝ) from hx),
        Set.indicator_of_notMem (show -x ∉ Set.Ioi (0 : ℝ) from hx')]
  have hIio : IntegrableOn (waveletDecay β) (Set.Iio 0) :=
    (integrable_indicator_iff measurableSet_Iio).mp hInd_neg
  have huniv : IntegrableOn (waveletDecay β) Set.univ := by
    rw [← Set.Iio_union_Ici (a := (0 : ℝ))]
    exact hIio.union hIci
  exact integrableOn_univ.mp huniv

theorem lintegral_waveletDecay_lt_top {β : ℝ} (hβ : 0 < β) :
    ∫⁻ x : ℝ, ENNReal.ofReal (waveletDecay β x) < ⊤ := by
  have hint : HasFiniteIntegral (waveletDecay β) := (integrable_waveletDecay hβ).hasFiniteIntegral
  simpa [HasFiniteIntegral, Real.eNorm_of_nonneg (waveletDecay_nonneg β _)] using hint

theorem waveletDecay_le_of_mem_Ico {β : ℝ} (hβ : 0 ≤ β + 1) {j : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico ((j : ℝ) - 1) j) :
    waveletDecay β x ≤ (2 : ℝ) ^ (1 + β) * (1 + |(j : ℝ)|) ^ (-(1 + β)) := by
  have hdiff : |(j : ℝ) - x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hj_le : |(j : ℝ)| ≤ 1 + |x| := by
    calc
      |(j : ℝ)| = |((j : ℝ) - x) + x| := by ring_nf
      _ ≤ |(j : ℝ) - x| + |x| := abs_add_le _ _
      _ ≤ 1 + |x| := add_le_add hdiff le_rfl
  have hbase : (1 + |(j : ℝ)|) / 2 ≤ 1 + |x| := by
    linarith [abs_nonneg x]
  have hrpow : (1 + |x|) ^ (-(1 + β)) ≤ ((1 + |(j : ℝ)|) / 2) ^ (-(1 + β)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
  have hj_nn : 0 ≤ 1 + |(j : ℝ)| := by linarith [abs_nonneg (j : ℝ)]
  refine hrpow.trans_eq ?_
  rw [Real.rpow_neg (div_nonneg hj_nn zero_le_two),
    Real.div_rpow hj_nn zero_le_two, inv_div, div_eq_mul_inv, ← Real.rpow_neg hj_nn]

theorem summable_sup_waveletDecay_Ico {β : ℝ} (hβ : 0 < β) :
    Summable fun j : ℤ ↦ sSup (waveletDecay β '' Set.Ico ((j : ℝ) - 1) j) := by
  have hdom : Summable fun j : ℤ ↦ (2 : ℝ) ^ (1 + β) * (1 + |(j : ℝ)|) ^ (-(1 + β)) :=
    (TauCeti.summable_one_add_abs_int_rpow (r := -(1 + β)) (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hdom
  · have hmem : (j : ℝ) - 1 ∈ Set.Ico ((j : ℝ) - 1) j := ⟨le_rfl, by linarith⟩
    have hbd : BddAbove (waveletDecay β '' Set.Ico ((j : ℝ) - 1) j) :=
      ⟨1, fun y ⟨x, _, hy⟩ ↦ hy ▸ waveletDecay_le_one (by linarith) x⟩
    exact (waveletDecay_nonneg β _).trans (le_csSup hbd ⟨(j : ℝ) - 1, hmem, rfl⟩)
  · have hne : (waveletDecay β '' Set.Ico ((j : ℝ) - 1) j).Nonempty :=
      ⟨waveletDecay β ((j : ℝ) - 1), (j : ℝ) - 1, ⟨le_rfl, by linarith⟩, rfl⟩
    refine csSup_le hne ?_
    rintro y ⟨x, hx, rfl⟩
    exact waveletDecay_le_of_mem_Ico (by linarith) hx

theorem summable_waveletDecay_sub {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    Summable fun j : ℤ ↦ waveletDecay β (y - (j : ℝ)) := by
  set k : ℤ := ⌊y⌋
  let shift : ℤ ≃ ℤ :=
    { toFun := fun j ↦ k - j + 1
      invFun := fun m ↦ k - m + 1
      left_inv := fun j ↦ by ring
      right_inv := fun m ↦ by ring }
  rw [← shift.summable_iff]
  refine Summable.of_nonneg_of_le (fun j ↦ waveletDecay_nonneg β _) (fun j ↦ ?_)
    (summable_sup_waveletDecay_Ico hβ)
  have hk1 : (k : ℝ) ≤ y := Int.floor_le y
  have hk2 : y < (k : ℝ) + 1 := Int.lt_floor_add_one y
  have hmem : y - ((shift j : ℤ) : ℝ) ∈ Set.Ico ((j : ℝ) - 1) j := by
    simp only [shift, Equiv.coe_fn_mk, Int.cast_add, Int.cast_sub, Int.cast_one]
    constructor <;> linarith
  have hbd : BddAbove (waveletDecay β '' Set.Ico ((j : ℝ) - 1) j) :=
    ⟨1, fun z ⟨x, _, hz⟩ ↦ hz ▸ waveletDecay_le_one (by linarith) x⟩
  exact le_csSup hbd ⟨y - ((shift j : ℤ) : ℝ), hmem, rfl⟩

end DecayKernel

/-! ### 4. Wavelet-Type Kernels, Normalization, Orthonormality, and Systems -/

section WaveletSystems

/-- A family `φ : ℤ → ℤ → ℝ → ℝ` is a **wavelet decay kernel** on `(A, B)` with parameters
`(c, β)` (`0 < c`, `0 < β ≤ 1`) if for every `(n, j) ∈ waveletIndexSet A B`, `φ n j` vanishes
outside `closedInterval A B` and satisfies the pointwise polynomial localization estimate
`|φ n j t| ≤ c * 2 ^ (n / 2) * waveletDecay β (2 ^ n * t - j)` on `closedInterval A B`. -/
@[expose] def IsWaveletDecayKernel (A B : EReal) (c β : ℝ) (φ : ℤ → ℤ → ℝ → ℝ) : Prop :=
  A < B ∧ 0 < c ∧ 0 < β ∧ β ≤ 1 ∧
    ∀ n j : ℤ, (n, j) ∈ waveletIndexSet A B →
      (∀ t ∉ closedInterval A B, φ n j t = 0) ∧
      (∀ t ∈ closedInterval A B,
        |φ n j t| ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j))

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsWaveletDecayKernel`. -/
theorem isWaveletDecayKernel_def {A B : EReal} {c β : ℝ} {φ : ℤ → ℤ → ℝ → ℝ} :
    IsWaveletDecayKernel A B c β φ ↔
      A < B ∧ 0 < c ∧ 0 < β ∧ β ≤ 1 ∧
        ∀ n j : ℤ, (n, j) ∈ waveletIndexSet A B →
          (∀ t ∉ closedInterval A B, φ n j t = 0) ∧
          (∀ t ∈ closedInterval A B,
            |φ n j t| ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j)) :=
  Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsWaveletDecayKernel`. -/
@[grind =]
theorem isWaveletDecayKernel_iff {A B : EReal} {c β : ℝ} {φ : ℤ → ℤ → ℝ → ℝ} :
    IsWaveletDecayKernel A B c β φ ↔
      A < B ∧ 0 < c ∧ 0 < β ∧ β ≤ 1 ∧
        ∀ n j : ℤ, (n, j) ∈ waveletIndexSet A B →
          (∀ t ∉ closedInterval A B, φ n j t = 0) ∧
          (∀ t ∈ closedInterval A B,
            |φ n j t| ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j)) :=
  Iff.rfl

namespace IsWaveletDecayKernel

variable {A B : EReal} {c β : ℝ} {φ : ℤ → ℤ → ℝ → ℝ}

theorem lt (h : IsWaveletDecayKernel A B c β φ) : A < B := h.1

theorem c_pos (h : IsWaveletDecayKernel A B c β φ) : 0 < c := h.2.1

theorem beta_pos (h : IsWaveletDecayKernel A B c β φ) : 0 < β := h.2.2.1

theorem beta_le_one (h : IsWaveletDecayKernel A B c β φ) : β ≤ 1 := h.2.2.2.1

theorem eq_zero_of_not_mem (h : IsWaveletDecayKernel A B c β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) {t : ℝ} (ht : t ∉ closedInterval A B) :
    φ n j t = 0 :=
  (h.2.2.2.2 n j hp).1 t ht

theorem abs_le (h : IsWaveletDecayKernel A B c β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) {t : ℝ} (ht : t ∈ closedInterval A B) :
    |φ n j t| ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j) :=
  (h.2.2.2.2 n j hp).2 t ht

theorem abs_le_all (h : IsWaveletDecayKernel A B c β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) (t : ℝ) :
    |φ n j t| ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j) := by
  by_cases ht : t ∈ closedInterval A B
  · exact h.abs_le hp ht
  · rw [h.eq_zero_of_not_mem hp ht, abs_zero]
    exact mul_nonneg (mul_nonneg h.c_pos.le (Real.rpow_nonneg (by norm_num) _))
      (waveletDecay_nonneg β _)

end IsWaveletDecayKernel

/-- A family `φ : ℤ → ℤ → ℝ → ℝ` is a **wavelet-type kernel** on `(A, B)` with parameters
`(c, α, β)` (`0 < c`, `0 < α ≤ 1`, `0 < β ≤ 1`) if for every `(n, j) ∈ waveletIndexSet A B`:
1. `φ n j` vanishes outside `closedInterval A B`;
2. `φ n j` is measurable;
3. `|φ n j t| ≤ c * 2 ^ (n / 2) * waveletDecay β (2 ^ n * t - j)` on `closedInterval A B`;
4. `|φ n j t - φ n j t'| ≤ c * 2 ^ (n / 2) * (2 ^ n * |t - t'|) ^ α *
   waveletDecay β (2 ^ n * t - j)` for `t, t' ∈ closedInterval A B` with `|t - t'| ≤ 2 ^ (-n)`. -/
@[expose] def IsWaveletTypeKernel (A B : EReal) (c α β : ℝ) (φ : ℤ → ℤ → ℝ → ℝ) : Prop :=
  A < B ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧
    ∀ n j : ℤ, (n, j) ∈ waveletIndexSet A B →
      (∀ t ∉ closedInterval A B, φ n j t = 0) ∧
      Measurable (φ n j) ∧
      (∀ t ∈ closedInterval A B,
        |φ n j t| ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j)) ∧
      (∀ t ∈ closedInterval A B, ∀ t' ∈ closedInterval A B,
        |t - t'| ≤ (2 : ℝ) ^ (-n) →
        |φ n j t - φ n j t'| ≤
          c * (2 : ℝ) ^ ((n : ℝ) / 2) * ((2 : ℝ) ^ n * |t - t'|) ^ α *
            waveletDecay β ((2 : ℝ) ^ n * t - j))

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsWaveletTypeKernel`. -/
theorem isWaveletTypeKernel_def {A B : EReal} {c α β : ℝ} {φ : ℤ → ℤ → ℝ → ℝ} :
    IsWaveletTypeKernel A B c α β φ ↔
      A < B ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧
        ∀ n j : ℤ, (n, j) ∈ waveletIndexSet A B →
          (∀ t ∉ closedInterval A B, φ n j t = 0) ∧
          Measurable (φ n j) ∧
          (∀ t ∈ closedInterval A B,
            |φ n j t| ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j)) ∧
          (∀ t ∈ closedInterval A B, ∀ t' ∈ closedInterval A B,
            |t - t'| ≤ (2 : ℝ) ^ (-n) →
            |φ n j t - φ n j t'| ≤
              c * (2 : ℝ) ^ ((n : ℝ) / 2) * ((2 : ℝ) ^ n * |t - t'|) ^ α *
                waveletDecay β ((2 : ℝ) ^ n * t - j)) := Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsWaveletTypeKernel`. -/
@[grind =]
theorem isWaveletTypeKernel_iff {A B : EReal} {c α β : ℝ} {φ : ℤ → ℤ → ℝ → ℝ} :
    IsWaveletTypeKernel A B c α β φ ↔
      A < B ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧
        ∀ n j : ℤ, (n, j) ∈ waveletIndexSet A B →
          (∀ t ∉ closedInterval A B, φ n j t = 0) ∧
          Measurable (φ n j) ∧
          (∀ t ∈ closedInterval A B,
            |φ n j t| ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j)) ∧
          (∀ t ∈ closedInterval A B, ∀ t' ∈ closedInterval A B,
            |t - t'| ≤ (2 : ℝ) ^ (-n) →
            |φ n j t - φ n j t'| ≤
              c * (2 : ℝ) ^ ((n : ℝ) / 2) * ((2 : ℝ) ^ n * |t - t'|) ^ α *
                waveletDecay β ((2 : ℝ) ^ n * t - j)) := Iff.rfl

namespace IsWaveletTypeKernel

variable {A B : EReal} {c α β : ℝ} {φ : ℤ → ℤ → ℝ → ℝ}

theorem lt (h : IsWaveletTypeKernel A B c α β φ) : A < B := h.1

theorem c_pos (h : IsWaveletTypeKernel A B c α β φ) : 0 < c := h.2.1

theorem alpha_pos (h : IsWaveletTypeKernel A B c α β φ) : 0 < α := h.2.2.1

theorem alpha_le_one (h : IsWaveletTypeKernel A B c α β φ) : α ≤ 1 := h.2.2.2.1

theorem beta_pos (h : IsWaveletTypeKernel A B c α β φ) : 0 < β := h.2.2.2.2.1

theorem beta_le_one (h : IsWaveletTypeKernel A B c α β φ) : β ≤ 1 := h.2.2.2.2.2.1

theorem eq_zero_of_not_mem (h : IsWaveletTypeKernel A B c α β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) {t : ℝ} (ht : t ∉ closedInterval A B) :
    φ n j t = 0 :=
  (h.2.2.2.2.2.2 n j hp).1 t ht

theorem measurable (h : IsWaveletTypeKernel A B c α β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) : Measurable (φ n j) :=
  (h.2.2.2.2.2.2 n j hp).2.1

theorem abs_le (h : IsWaveletTypeKernel A B c α β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) {t : ℝ} (ht : t ∈ closedInterval A B) :
    |φ n j t| ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j) :=
  (h.2.2.2.2.2.2 n j hp).2.2.1 t ht

theorem isWaveletDecayKernel (h : IsWaveletTypeKernel A B c α β φ) :
    IsWaveletDecayKernel A B c β φ :=
  ⟨h.lt, h.c_pos, h.beta_pos, h.beta_le_one, fun _ _ hp ↦
    ⟨fun _ ht ↦ h.eq_zero_of_not_mem hp ht, fun _ ht ↦ h.abs_le hp ht⟩⟩

theorem abs_sub_le (h : IsWaveletTypeKernel A B c α β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) {t t' : ℝ}
    (ht : t ∈ closedInterval A B) (ht' : t' ∈ closedInterval A B)
    (htt' : |t - t'| ≤ (2 : ℝ) ^ (-n)) :
    |φ n j t - φ n j t'| ≤
      c * (2 : ℝ) ^ ((n : ℝ) / 2) * ((2 : ℝ) ^ n * |t - t'|) ^ α *
        waveletDecay β ((2 : ℝ) ^ n * t - j) :=
  (h.2.2.2.2.2.2 n j hp).2.2.2 t ht t' ht' htt'

theorem abs_le_all (h : IsWaveletTypeKernel A B c α β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) (t : ℝ) :
    |φ n j t| ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j) := by
  by_cases ht : t ∈ closedInterval A B
  · exact h.abs_le hp ht
  · rw [h.eq_zero_of_not_mem hp ht, abs_zero]
    exact mul_nonneg (mul_nonneg h.c_pos.le (Real.rpow_nonneg (by norm_num) _))
      (waveletDecay_nonneg β _)

theorem abs_sub_le_add (h : IsWaveletTypeKernel A B c α β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) {t t' : ℝ}
    (ht : t ∈ closedInterval A B) (ht' : t' ∈ closedInterval A B) :
    |φ n j t - φ n j t'| ≤
      c * (2 : ℝ) ^ ((n : ℝ) / 2) * ((2 : ℝ) ^ n * |t - t'|) ^ α *
        (waveletDecay β ((2 : ℝ) ^ n * t - j) + waveletDecay β ((2 : ℝ) ^ n * t' - j)) := by
  have hc_pos : 0 ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) :=
    mul_nonneg h.c_pos.le (Real.rpow_nonneg (by norm_num) _)
  by_cases htt' : |t - t'| ≤ (2 : ℝ) ^ (-n)
  · refine (h.abs_sub_le hp ht ht' htt').trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc_pos (Real.rpow_nonneg (by positivity) _))
    exact le_add_of_nonneg_right (waveletDecay_nonneg β _)
  · push Not at htt'
    have h1 : 1 ≤ (2 : ℝ) ^ n * |t - t'| := by
      have htt'_le : (2 : ℝ) ^ (-n) ≤ |t - t'| := htt'.le
      calc
        1 = (2 : ℝ) ^ n * (2 : ℝ) ^ (-n) := by rw [← zpow_add₀ (by norm_num)]; simp
        _ ≤ (2 : ℝ) ^ n * |t - t'| := mul_le_mul_of_nonneg_left htt'_le (by positivity)
    have hpow : 1 ≤ ((2 : ℝ) ^ n * |t - t'|) ^ α := Real.one_le_rpow h1 h.alpha_pos.le
    calc
      |φ n j t - φ n j t'| ≤ |φ n j t| + |φ n j t'| := abs_sub _ _
      _ ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j) +
          c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t' - j) :=
        add_le_add (h.abs_le hp ht) (h.abs_le hp ht')
      _ = c * (2 : ℝ) ^ ((n : ℝ) / 2) * 1 *
          (waveletDecay β ((2 : ℝ) ^ n * t - j) + waveletDecay β ((2 : ℝ) ^ n * t' - j)) := by
        ring
      _ ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * ((2 : ℝ) ^ n * |t - t'|) ^ α *
          (waveletDecay β ((2 : ℝ) ^ n * t - j) + waveletDecay β ((2 : ℝ) ^ n * t' - j)) := by
        refine mul_le_mul_of_nonneg_right ?_
          (add_nonneg (waveletDecay_nonneg β _) (waveletDecay_nonneg β _))
        exact mul_le_mul_of_nonneg_left hpow hc_pos

theorem integrable (h : IsWaveletTypeKernel A B c α β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) : Integrable (φ n j) := by
  have hdecay : Integrable fun t : ℝ ↦
      c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j) := by
    have hsub : Integrable fun u : ℝ ↦ waveletDecay β (u - j) :=
      (integrable_waveletDecay h.beta_pos).comp_sub_right (j : ℝ)
    have hmul : Integrable fun t : ℝ ↦ waveletDecay β ((2 : ℝ) ^ n * t - j) :=
      hsub.comp_mul_left' (by positivity : (2 : ℝ) ^ n ≠ 0)
    exact hmul.const_mul _
  refine hdecay.mono' (h.measurable hp).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  simpa only [Real.norm_eq_abs] using h.abs_le_all hp t

theorem memLp_top (h : IsWaveletTypeKernel A B c α β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) : MemLp (φ n j) ∞ volume := by
  refine memLp_top_of_bound (h.measurable hp).aestronglyMeasurable
    (c * (2 : ℝ) ^ ((n : ℝ) / 2)) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  calc
    |φ n j t| ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * waveletDecay β ((2 : ℝ) ^ n * t - j) :=
      h.abs_le_all hp t
    _ ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) * 1 :=
      mul_le_mul_of_nonneg_left (waveletDecay_le_one (by linarith [h.beta_pos]) _)
        (mul_nonneg h.c_pos.le (Real.rpow_nonneg (by norm_num) _))
    _ = c * (2 : ℝ) ^ ((n : ℝ) / 2) := mul_one _

theorem memLp_two (h : IsWaveletTypeKernel A B c α β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) : MemLp (φ n j) 2 volume := by
  rw [memLp_two_iff_integrable_sq (h.measurable hp).aestronglyMeasurable]
  set M : ℝ := c * (2 : ℝ) ^ ((n : ℝ) / 2)
  have hM : 0 ≤ M := mul_nonneg h.c_pos.le (Real.rpow_nonneg (by norm_num) _)
  have hint_norm : Integrable fun t : ℝ ↦ M * |φ n j t| := (h.integrable hp).abs.const_mul M
  refine hint_norm.mono' ((h.measurable hp).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  have hbd : |φ n j t| ≤ M := by
    calc
      |φ n j t| ≤ M * waveletDecay β ((2 : ℝ) ^ n * t - j) := h.abs_le_all hp t
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (waveletDecay_le_one (by linarith [h.beta_pos]) _) hM
      _ = M := mul_one M
  rw [Real.norm_eq_abs, abs_pow, sq]
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

theorem continuousOn (h : IsWaveletTypeKernel A B c α β φ) {n j : ℤ}
    (hp : (n, j) ∈ waveletIndexSet A B) : ContinuousOn (φ n j) (closedInterval A B) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let K : ℝ := c * (2 : ℝ) ^ ((n : ℝ) / 2) * ((2 : ℝ) ^ n) ^ α *
    waveletDecay β ((2 : ℝ) ^ n * t - j)
  have hK : 0 ≤ K := by
    refine mul_nonneg (mul_nonneg (mul_nonneg h.c_pos.le ?_) ?_) (waveletDecay_nonneg β _)
    · exact Real.rpow_nonneg (by norm_num) _
    · exact Real.rpow_nonneg (by positivity) _
  have hball : closedInterval A B ∩ Metric.closedBall t ((2 : ℝ) ^ (-n)) ∈
      𝓝[closedInterval A B] t :=
    inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds t (by positivity)))
  refine squeeze_zero' (g := fun t' : ℝ ↦ K * ‖t' - t‖ ^ α)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [hball] with t' ⟨ht', htt'⟩
    rw [Metric.mem_closedBall, dist_comm, Real.dist_eq] at htt'
    rw [Real.norm_eq_abs, abs_sub_comm]
    refine (h.abs_sub_le hp ht ht' htt').trans_eq ?_
    rw [Real.norm_eq_abs, abs_sub_comm, Real.mul_rpow (by positivity) (abs_nonneg _)]
    dsimp only [K]
    ring
  · have hlim : Tendsto (fun t' : ℝ ↦ ‖t' - t‖ ^ α) (𝓝[closedInterval A B] t) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hsub : Tendsto (fun t' : ℝ ↦ ‖t' - t‖) (𝓝 t) (𝓝 0) := by
        have hcont : ContinuousAt (fun t' : ℝ ↦ ‖t' - t‖) t :=
          (continuousAt_id.sub continuousAt_const).norm
        have htend := hcont.tendsto
        rw [sub_self, norm_zero] at htend
        exact htend
      have hrpow : ContinuousAt (fun r : ℝ ↦ r ^ α) 0 :=
        (Real.continuous_rpow_const h.alpha_pos.le).continuousAt
      have hcomp : Tendsto (fun t' : ℝ ↦ ‖t' - t‖ ^ α) (𝓝 t) (𝓝 ((0 : ℝ) ^ α)) :=
        hrpow.tendsto.comp hsub
      rw [Real.zero_rpow h.alpha_pos.ne'] at hcomp
      exact hcomp
    rw [← mul_zero K]
    exact hlim.const_mul K

end IsWaveletTypeKernel

/-- A system `(φ i)_{i ∈ S}` is `L²`-normalized with respect to `μ` if `∫ (φ i t)^2 ∂μ = 1` for
all `i ∈ S`. -/
@[expose] def IsL2NormalizedSystem {ι : Type*} (S : Set ι) (μ : Measure ℝ) (φ : ι → ℝ → ℝ) :
    Prop :=
  ∀ i ∈ S, ∫ t, (φ i t) ^ 2 ∂μ = 1

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsL2NormalizedSystem`. -/
theorem isL2NormalizedSystem_def {ι : Type*} {S : Set ι} {μ : Measure ℝ} {φ : ι → ℝ → ℝ} :
    IsL2NormalizedSystem S μ φ ↔ ∀ i ∈ S, ∫ t, (φ i t) ^ 2 ∂μ = 1 := Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsL2NormalizedSystem`. -/
@[grind =]
theorem isL2NormalizedSystem_iff {ι : Type*} {S : Set ι} {μ : Measure ℝ} {φ : ι → ℝ → ℝ} :
    IsL2NormalizedSystem S μ φ ↔ ∀ i ∈ S, ∫ t, (φ i t) ^ 2 ∂μ = 1 := Iff.rfl

/-- A system `(φ i)_{i ∈ S}` is orthonormal with respect to `μ` if
`∫ φ i t * φ j t ∂μ = if i = j then 1 else 0` for all `i, j ∈ S`. -/
@[expose] def IsOrthonormalSystemSet {ι : Type*} (S : Set ι) (μ : Measure ℝ) (φ : ι → ℝ → ℝ) :
    Prop :=
  ∀ i ∈ S, ∀ j ∈ S,
    ∫ t, φ i t * φ j t ∂μ = @ite ℝ (i = j) (Classical.propDecidable (i = j)) 1 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsOrthonormalSystemSet`. -/
theorem isOrthonormalSystemSet_def {ι : Type*} {S : Set ι} {μ : Measure ℝ} {φ : ι → ℝ → ℝ} :
    IsOrthonormalSystemSet S μ φ ↔
      ∀ i ∈ S, ∀ j ∈ S,
        ∫ t, φ i t * φ j t ∂μ = @ite ℝ (i = j) (Classical.propDecidable (i = j)) 1 0 :=
  Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsOrthonormalSystemSet` using any `DecidableEq`
instance. -/
@[grind =]
theorem isOrthonormalSystemSet_iff {ι : Type*} [DecidableEq ι] {S : Set ι} {μ : Measure ℝ}
    {φ : ι → ℝ → ℝ} :
    IsOrthonormalSystemSet S μ φ ↔
      ∀ i ∈ S, ∀ j ∈ S, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0 := by
  classical
  refine forall₄_congr fun i _ j _ ↦ ?_
  split_ifs <;> rfl

theorem IsOrthonormalSystemSet.integral_mul_self {ι : Type*} {S : Set ι} {μ : Measure ℝ}
    {φ : ι → ℝ → ℝ} (hφ : IsOrthonormalSystemSet S μ φ) {i : ι} (hi : i ∈ S) :
    ∫ t, (φ i t) ^ 2 ∂μ = 1 := by
  have h := hφ i hi i hi
  simp only [ite_true] at h
  simpa only [sq] using h

theorem IsOrthonormalSystemSet.integral_mul_eq_zero {ι : Type*} {S : Set ι} {μ : Measure ℝ}
    {φ : ι → ℝ → ℝ} (hφ : IsOrthonormalSystemSet S μ φ) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hne : i ≠ j) : ∫ t, φ i t * φ j t ∂μ = 0 := by
  have h := hφ i hi j hj
  simp only [hne, ↓reduceIte] at h
  exact h

theorem IsOrthonormalSystemSet.isL2NormalizedSystem {ι : Type*} {S : Set ι} {μ : Measure ℝ}
    {φ : ι → ℝ → ℝ} (hφ : IsOrthonormalSystemSet S μ φ) :
    IsL2NormalizedSystem S μ φ :=
  fun _ hi ↦ hφ.integral_mul_self hi

/-- A family `φ : ℤ → ℤ → ℝ → ℝ` is a **wavelet-type system** on `(A, B)` with parameters
`(c, α, β)` if it is a wavelet-type kernel on `(A, B)` and every `φ p.1 p.2` for
`p ∈ waveletIndexSet A B` has vanishing integral. -/
@[expose] def IsWaveletTypeSystem (A B : EReal) (c α β : ℝ) (φ : ℤ → ℤ → ℝ → ℝ) : Prop :=
  IsWaveletTypeKernel A B c α β φ ∧ ∀ p ∈ waveletIndexSet A B, ∫ t, φ p.1 p.2 t = 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsWaveletTypeSystem`. -/
theorem isWaveletTypeSystem_def {A B : EReal} {c α β : ℝ} {φ : ℤ → ℤ → ℝ → ℝ} :
    IsWaveletTypeSystem A B c α β φ ↔
      IsWaveletTypeKernel A B c α β φ ∧ ∀ p ∈ waveletIndexSet A B, ∫ t, φ p.1 p.2 t = 0 :=
  Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsWaveletTypeSystem`. -/
@[grind =]
theorem isWaveletTypeSystem_iff {A B : EReal} {c α β : ℝ} {φ : ℤ → ℤ → ℝ → ℝ} :
    IsWaveletTypeSystem A B c α β φ ↔
      IsWaveletTypeKernel A B c α β φ ∧ ∀ p ∈ waveletIndexSet A B, ∫ t, φ p.1 p.2 t = 0 :=
  Iff.rfl

theorem IsWaveletTypeSystem.isWaveletTypeKernel {A B : EReal} {c α β : ℝ} {φ : ℤ → ℤ → ℝ → ℝ}
    (h : IsWaveletTypeSystem A B c α β φ) : IsWaveletTypeKernel A B c α β φ := h.1

theorem IsWaveletTypeSystem.integral_eq_zero {A B : EReal} {c α β : ℝ} {φ : ℤ → ℤ → ℝ → ℝ}
    (h : IsWaveletTypeSystem A B c α β φ) {n j : ℤ} (hp : (n, j) ∈ waveletIndexSet A B) :
    ∫ t, φ n j t = 0 :=
  h.2 (n, j) hp

end WaveletSystems

/-! ### 5. Weyl, Rearrangement, Unconditional, and Strong RC Multipliers -/

section Multipliers

/-- A function series `∑ n, f n x` converges `μ`-almost everywhere if its partial sums have a
finite limit `μ`-a.e. -/
@[expose] def IsSeriesAEConvergent (μ : Measure ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∃ L : ℝ, Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n x) Filter.atTop (𝓝 L)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsSeriesAEConvergent`. -/
theorem isSeriesAEConvergent_def {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} :
    IsSeriesAEConvergent μ f ↔
      ∀ᵐ x ∂μ, ∃ L : ℝ,
        Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n x) Filter.atTop (𝓝 L) := Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsSeriesAEConvergent`. -/
@[grind =]
theorem isSeriesAEConvergent_iff {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} :
    IsSeriesAEConvergent μ f ↔
      ∀ᵐ x ∂μ, ∃ L : ℝ,
        Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n x) Filter.atTop (𝓝 L) := Iff.rfl

/-- A sequence `w : ℕ → ℝ` is a **Weyl multiplier** for `φ : ℕ → ℝ → ℝ` with respect to `μ` if
`∑ n, a n ^ 2 * w n < ∞` implies `μ`-almost everywhere convergence of `∑ n, a n * φ n x`. -/
@[expose] def IsWeylMultiplier (μ : Measure ℝ) (φ : ℕ → ℝ → ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, Summable (fun n ↦ a n ^ 2 * w n) → IsSeriesAEConvergent μ (fun n x ↦ a n * φ n x)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsWeylMultiplier`. -/
theorem isWeylMultiplier_def {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ} :
    IsWeylMultiplier μ φ w ↔
      ∀ a : ℕ → ℝ, Summable (fun n ↦ a n ^ 2 * w n) →
        IsSeriesAEConvergent μ (fun n x ↦ a n * φ n x) := Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsWeylMultiplier`. -/
@[grind =]
theorem isWeylMultiplier_iff {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ} :
    IsWeylMultiplier μ φ w ↔
      ∀ a : ℕ → ℝ, Summable (fun n ↦ a n ^ 2 * w n) →
        IsSeriesAEConvergent μ (fun n x ↦ a n * φ n x) := Iff.rfl

/-- A sequence `w : ℕ → ℝ` is an **RC-multiplier** (rearrangement/subsequence convergence
multiplier) for `φ` with respect to `μ` if `w` is a Weyl multiplier for `φ ∘ σ` for every
injective map `σ : ℕ → ℕ`. -/
@[expose] def IsRCMultiplier (μ : Measure ℝ) (φ : ℕ → ℝ → ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ σ : ℕ → ℕ, Function.Injective σ → IsWeylMultiplier μ (φ ∘ σ) w

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsRCMultiplier`. -/
theorem isRCMultiplier_def {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ} :
    IsRCMultiplier μ φ w ↔
      ∀ σ : ℕ → ℕ, Function.Injective σ → IsWeylMultiplier μ (φ ∘ σ) w := Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsRCMultiplier`. -/
@[grind =]
theorem isRCMultiplier_iff {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ} :
    IsRCMultiplier μ φ w ↔
      ∀ σ : ℕ → ℕ, Function.Injective σ → IsWeylMultiplier μ (φ ∘ σ) w := Iff.rfl

/-- A sequence `w : ℕ → ℝ` is a **UC-multiplier** (unconditional convergence multiplier) for `φ`
with respect to `μ` if `∑ n, a n ^ 2 * w n < ∞` implies `μ`-a.e. convergence of
`∑ n, a (σ n) * φ (σ n) x` for every permutation `σ : Equiv.Perm ℕ`. -/
@[expose] def IsUCMultiplier (μ : Measure ℝ) (φ : ℕ → ℝ → ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, Summable (fun n ↦ a n ^ 2 * w n) →
    ∀ σ : Equiv.Perm ℕ, IsSeriesAEConvergent μ (fun n x ↦ a (σ n) * φ (σ n) x)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsUCMultiplier`. -/
theorem isUCMultiplier_def {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ} :
    IsUCMultiplier μ φ w ↔
      ∀ a : ℕ → ℝ, Summable (fun n ↦ a n ^ 2 * w n) →
        ∀ σ : Equiv.Perm ℕ, IsSeriesAEConvergent μ (fun n x ↦ a (σ n) * φ (σ n) x) := Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsUCMultiplier`. -/
@[grind =]
theorem isUCMultiplier_iff {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ} :
    IsUCMultiplier μ φ w ↔
      ∀ a : ℕ → ℝ, Summable (fun n ↦ a n ^ 2 * w n) →
        ∀ σ : Equiv.Perm ℕ, IsSeriesAEConvergent μ (fun n x ↦ a (σ n) * φ (σ n) x) := Iff.rfl

/-- A sequence `w : ℕ → ℝ` is an **SRC-multiplier** (strong rearrangement convergence multiplier)
for `φ` with respect to `μ` if `w` is an RC-multiplier for every block-orthonormal `L²(μ)` system
`f n x = ∑ k ∈ G n, a k * φ k x` built from pairwise disjoint finite blocks `G : ℕ → Finset ℕ`. -/
@[expose] def IsSRCMultiplier (μ : Measure ℝ) (φ : ℕ → ℝ → ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ (G : ℕ → Finset ℕ) (a : ℕ → ℝ),
    Pairwise (Function.onFun Disjoint G) →
    IsOrthonormalSystemSet Set.univ μ (fun n x ↦ ∑ k ∈ G n, a k * φ k x) →
    (∀ n : ℕ, MemLp (fun x ↦ ∑ k ∈ G n, a k * φ k x) 2 μ) →
    IsRCMultiplier μ (fun n x ↦ ∑ k ∈ G n, a k * φ k x) w

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsSRCMultiplier`. -/
theorem isSRCMultiplier_def {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ} :
    IsSRCMultiplier μ φ w ↔
      ∀ (G : ℕ → Finset ℕ) (a : ℕ → ℝ),
        Pairwise (Function.onFun Disjoint G) →
        IsOrthonormalSystemSet Set.univ μ (fun n x ↦ ∑ k ∈ G n, a k * φ k x) →
        (∀ n : ℕ, MemLp (fun x ↦ ∑ k ∈ G n, a k * φ k x) 2 μ) →
        IsRCMultiplier μ (fun n x ↦ ∑ k ∈ G n, a k * φ k x) w := Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsSRCMultiplier`. -/
@[grind =]
theorem isSRCMultiplier_iff {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ} :
    IsSRCMultiplier μ φ w ↔
      ∀ (G : ℕ → Finset ℕ) (a : ℕ → ℝ),
        Pairwise (Function.onFun Disjoint G) →
        IsOrthonormalSystemSet Set.univ μ (fun n x ↦ ∑ k ∈ G n, a k * φ k x) →
        (∀ n : ℕ, MemLp (fun x ↦ ∑ k ∈ G n, a k * φ k x) 2 μ) →
        IsRCMultiplier μ (fun n x ↦ ∑ k ∈ G n, a k * φ k x) w := Iff.rfl

theorem IsRCMultiplier.isWeylMultiplier {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ}
    (hw : IsRCMultiplier μ φ w) : IsWeylMultiplier μ φ w :=
  hw id Function.injective_id

theorem IsUCMultiplier.isWeylMultiplier {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ}
    (hw : IsUCMultiplier μ φ w) : IsWeylMultiplier μ φ w :=
  fun a ha ↦ hw a ha (Equiv.refl ℕ)

theorem IsSRCMultiplier.isRCMultiplier {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ}
    (hw : IsSRCMultiplier μ φ w) (hφ_orth : IsOrthonormalSystemSet Set.univ μ φ)
    (hφ_mem : ∀ n : ℕ, MemLp (φ n) 2 μ) : IsRCMultiplier μ φ w := by
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ ({n} : Finset ℕ)) :=
    fun _ _ hij ↦ Finset.disjoint_singleton.mpr hij
  have hres := hw (fun n ↦ {n}) (fun _ ↦ 1) hdisj
    (by simpa only [Finset.sum_singleton, one_mul] using hφ_orth)
    (fun n ↦ by simpa only [Finset.sum_singleton, one_mul] using hφ_mem n)
  simpa only [Finset.sum_singleton, one_mul] using hres

theorem IsSRCMultiplier.isWeylMultiplier {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ}
    (hw : IsSRCMultiplier μ φ w) (hφ_orth : IsOrthonormalSystemSet Set.univ μ φ)
    (hφ_mem : ∀ n : ℕ, MemLp (φ n) 2 μ) : IsWeylMultiplier μ φ w :=
  (hw.isRCMultiplier hφ_orth hφ_mem).isWeylMultiplier

theorem IsWeylMultiplier.mono {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w₁ w₂ : ℕ → ℝ}
    (hw : IsWeylMultiplier μ φ w₁) (hw₁ : ∀ n, 0 ≤ w₁ n) (hle : ∀ n, w₁ n ≤ w₂ n) :
    IsWeylMultiplier μ φ w₂ := by
  intro a ha
  refine hw a (Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (hw₁ n))
    (fun n ↦ mul_le_mul_of_nonneg_left (hle n) (sq_nonneg _)) ha)

theorem IsRCMultiplier.mono {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w₁ w₂ : ℕ → ℝ}
    (hw : IsRCMultiplier μ φ w₁) (hw₁ : ∀ n, 0 ≤ w₁ n) (hle : ∀ n, w₁ n ≤ w₂ n) :
    IsRCMultiplier μ φ w₂ :=
  fun σ hσ ↦ (hw σ hσ).mono hw₁ hle

theorem IsUCMultiplier.mono {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w₁ w₂ : ℕ → ℝ}
    (hw : IsUCMultiplier μ φ w₁) (hw₁ : ∀ n, 0 ≤ w₁ n) (hle : ∀ n, w₁ n ≤ w₂ n) :
    IsUCMultiplier μ φ w₂ := by
  intro a ha σ
  exact hw a (Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (hw₁ n))
    (fun n ↦ mul_le_mul_of_nonneg_left (hle n) (sq_nonneg _)) ha) σ

theorem IsSRCMultiplier.mono {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ} {w₁ w₂ : ℕ → ℝ}
    (hw : IsSRCMultiplier μ φ w₁) (hw₁ : ∀ n, 0 ≤ w₁ n) (hle : ∀ n, w₁ n ≤ w₂ n) :
    IsSRCMultiplier μ φ w₂ :=
  fun G a hdisj horth hmem ↦ (hw G a hdisj horth hmem).mono hw₁ hle

end Multipliers

/-! ### 6. Dyadic Level Truncations -/

section Truncations

/-- The upper truncation of `f : ℝ → ℝ` at level `n : ℤ` and threshold parameter `lam : ℝ`,
retaining values where `|f x| ≥ lam * 2 ^ (n / 2)`. -/
@[expose] def upperTrunc (lam : ℝ) (n : ℤ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if lam * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ |f x| then f x else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.upperTrunc`. -/
theorem upperTrunc_def (lam : ℝ) (n : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    upperTrunc lam n f x = if lam * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ |f x| then f x else 0 := rfl

/-- The lower truncation of `f : ℝ → ℝ` at level `n : ℤ` and threshold parameter `lam : ℝ`,
retaining values where `|f x| < lam * 2 ^ (n / 2)`. -/
@[expose] def lowerTrunc (lam : ℝ) (n : ℤ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if |f x| < lam * (2 : ℝ) ^ ((n : ℝ) / 2) then f x else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.lowerTrunc`. -/
theorem lowerTrunc_def (lam : ℝ) (n : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    lowerTrunc lam n f x = if |f x| < lam * (2 : ℝ) ^ ((n : ℝ) / 2) then f x else 0 := rfl

@[simp]
theorem upperTrunc_add_lowerTrunc (lam : ℝ) (n : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    upperTrunc lam n f x + lowerTrunc lam n f x = f x := by
  rw [upperTrunc_def, lowerTrunc_def]
  split_ifs with h1 h2
  · linarith
  · exact add_zero _
  · exact zero_add _
  · linarith

theorem upperTrunc_eq_self {lam : ℝ} {n : ℤ} {f : ℝ → ℝ} {x : ℝ}
    (hx : lam * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ |f x|) : upperTrunc lam n f x = f x := by
  simp [upperTrunc_def, hx]

theorem upperTrunc_eq_zero {lam : ℝ} {n : ℤ} {f : ℝ → ℝ} {x : ℝ}
    (hx : |f x| < lam * (2 : ℝ) ^ ((n : ℝ) / 2)) : upperTrunc lam n f x = 0 := by
  simp [upperTrunc_def, not_le.mpr hx]

theorem lowerTrunc_eq_self {lam : ℝ} {n : ℤ} {f : ℝ → ℝ} {x : ℝ}
    (hx : |f x| < lam * (2 : ℝ) ^ ((n : ℝ) / 2)) : lowerTrunc lam n f x = f x := by
  simp [lowerTrunc_def, hx]

theorem lowerTrunc_eq_zero {lam : ℝ} {n : ℤ} {f : ℝ → ℝ} {x : ℝ}
    (hx : lam * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ |f x|) : lowerTrunc lam n f x = 0 := by
  simp [lowerTrunc_def, not_lt.mpr hx]

theorem abs_upperTrunc_le (lam : ℝ) (n : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    |upperTrunc lam n f x| ≤ |f x| := by
  rw [upperTrunc_def]
  split_ifs
  · exact le_rfl
  · simp

theorem abs_lowerTrunc_le (lam : ℝ) (n : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    |lowerTrunc lam n f x| ≤ |f x| := by
  rw [lowerTrunc_def]
  split_ifs
  · exact le_rfl
  · simp

theorem abs_lowerTrunc_lt {lam : ℝ} (hlam : 0 < lam) (n : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    |lowerTrunc lam n f x| < lam * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [lowerTrunc_def]
  split_ifs with hx
  · exact hx
  · rw [abs_zero]
    exact mul_pos hlam (Real.rpow_pos_of_pos (by norm_num) _)

theorem abs_lowerTrunc_le_mul {lam : ℝ} (hlam : 0 ≤ lam) (n : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    |lowerTrunc lam n f x| ≤ lam * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [lowerTrunc_def]
  split_ifs with hx
  · exact hx.le
  · rw [abs_zero]
    exact mul_nonneg hlam (Real.rpow_nonneg (by norm_num) _)

@[fun_prop]
theorem measurable_upperTrunc {lam : ℝ} {n : ℤ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (upperTrunc lam n f) :=
  Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp hf))
    hf measurable_const

@[fun_prop]
theorem measurable_lowerTrunc {lam : ℝ} {n : ℤ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (lowerTrunc lam n f) :=
  Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp hf) measurable_const)
    hf measurable_const

theorem aestronglyMeasurable_upperTrunc {μ : Measure ℝ} {lam : ℝ} {n : ℤ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (upperTrunc lam n f) μ := by
  obtain ⟨g, hg, hfg⟩ := hf
  refine ⟨upperTrunc lam n g, (measurable_upperTrunc hg.measurable).stronglyMeasurable, ?_⟩
  filter_upwards [hfg] with x hx
  simp [upperTrunc_def, hx]

theorem aestronglyMeasurable_lowerTrunc {μ : Measure ℝ} {lam : ℝ} {n : ℤ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (lowerTrunc lam n f) μ := by
  obtain ⟨g, hg, hfg⟩ := hf
  refine ⟨lowerTrunc lam n g, (measurable_lowerTrunc hg.measurable).stronglyMeasurable, ?_⟩
  filter_upwards [hfg] with x hx
  simp [lowerTrunc_def, hx]

theorem integrable_upperTrunc {μ : Measure ℝ} {lam : ℝ} {n : ℤ} {f : ℝ → ℝ}
    (hf : Integrable f μ) : Integrable (upperTrunc lam n f) μ :=
  hf.mono (aestronglyMeasurable_upperTrunc hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using abs_upperTrunc_le lam n f x)

theorem integrable_lowerTrunc {μ : Measure ℝ} {lam : ℝ} {n : ℤ} {f : ℝ → ℝ}
    (hf : Integrable f μ) : Integrable (lowerTrunc lam n f) μ :=
  hf.mono (aestronglyMeasurable_lowerTrunc hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using abs_lowerTrunc_le lam n f x)

theorem memLp_upperTrunc {p : ℝ≥0∞} {μ : Measure ℝ} {lam : ℝ} {n : ℤ} {f : ℝ → ℝ}
    (hf : MemLp f p μ) : MemLp (upperTrunc lam n f) p μ :=
  hf.mono (aestronglyMeasurable_upperTrunc hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using abs_upperTrunc_le lam n f x)

theorem memLp_lowerTrunc {p : ℝ≥0∞} {μ : Measure ℝ} {lam : ℝ} {n : ℤ} {f : ℝ → ℝ}
    (hf : MemLp f p μ) : MemLp (lowerTrunc lam n f) p μ :=
  hf.mono (aestronglyMeasurable_lowerTrunc hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using abs_lowerTrunc_le lam n f x)

end Truncations

end PaperLib.MeasureTheory
