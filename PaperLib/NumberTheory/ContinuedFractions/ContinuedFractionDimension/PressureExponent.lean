module

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Wang--Wu Pressure Sums, Critical Exponents, and Exponential-Growth Dimension

Analytic and thermodynamic theory of full regular continued-fraction Wang--Wu pressure sums
`∑_{a_1, …, a_n ∈ A} (1 / (B ^ n * q_n(a_1, …, a_n) ^ 2)) ^ ρ`, stage and asymptotic critical
exponents `s_{n, B}(A)` and `s_B(A)`, and the Fang--Ma--Song exponential-growth dimension
`S(α) = s_{\exp α}(ℕ_{≥ 1})`:

1. **Alphabets & tuples** (`cfAlphabet`, `cfTruncAlphabet`, `cfTupleSet`): positive partial-quotient
   alphabets, normalized `n`-tuple sets, concatenation equivalences, and countability/finiteness.
2. **Pressure sums & partition bounds** (`wangWuPressureTerm`, `wangWuPressureSum`): scaling,
   monotonicity, lower semicontinuity, truncated exhaustion, exact unit Lebesgue measure of the
   order-`n` cylinder partition, `1 ≤ ∑ 1 / q_n(σ) ^ 2 ≤ 2`, submultiplicativity, and `4 ^ (-ρ)`
   supermultiplicativity.
3. **Critical exponents & convergence** (`wangWuStageExp`, `wangWuExp`, `wangWuTruncExp`,
   `wangWuFullExp`): infimum attainment, exact finite-alphabet unit equations, subadditive-maximum
   bounds, convergence `s_{n, B}(A) → s_B(A)` with uniform rate `|s_{p, B}(A) - s_B(A)| ≤ 5 / p`,
   and finite-alphabet truncation convergence `s_B({1, …, M}) → s_B(ℕ_{≥ 1})`.
4. **Regularity, boundary values, `(1 / 2, 1)` bounds & limits** (`expGrowthDim`): continuity and
   antitonicity on `[1, ∞)` and `(0, ∞)`, `wangWuFullExp 1 = 1` and `expGrowthDim α → 1` as
   `α → 0⁺`, `expGrowthDim α ∈ (1 / 2, 1)` for `0 < α`, and `expGrowthDim α → 1 / 2` as `α → ∞`.

## Main declarations

- `PaperLib.GenContFract.cfAlphabet`, `PaperLib.GenContFract.cfTruncAlphabet`,
  `PaperLib.GenContFract.cfTupleSet`, `PaperLib.GenContFract.cfTupleSetZeroEquiv`,
  `PaperLib.GenContFract.cfTupleSetOneEquiv`, `PaperLib.GenContFract.cfTupleSetAddEquiv`,
  `PaperLib.GenContFract.countable_cfTupleSet`, `PaperLib.GenContFract.finite_cfTupleSet`,
  `PaperLib.GenContFract.one_le_of_mem_cfTupleSet`.
- `PaperLib.GenContFract.wangWuPressureTerm`, `PaperLib.GenContFract.wangWuPressureSum`,
  `PaperLib.GenContFract.wangWuPressureSum_scale_B`,
  `PaperLib.GenContFract.lowerSemicontinuous_wangWuPressureSum`,
  `PaperLib.GenContFract.wangWuPressureSum_cfAlphabet_eq_iSup_trunc`,
  `PaperLib.GenContFract.tsum_volume_cylinder`,
  `PaperLib.GenContFract.tsum_one_div_cfDenSeq_sq_le_two`,
  `PaperLib.GenContFract.one_le_tsum_one_div_cfDenSeq_sq`,
  `PaperLib.GenContFract.wangWuPressureSum_add_le`,
  `PaperLib.GenContFract.wangWuPressureSum_add_ge_quarter`.
- `PaperLib.GenContFract.wangWuStageExp`, `PaperLib.GenContFract.wangWuExp`,
  `PaperLib.GenContFract.wangWuTruncExp`, `PaperLib.GenContFract.wangWuFullExp`,
  `PaperLib.GenContFract.expGrowthDim`,
  `PaperLib.GenContFract.wangWuPressureSum_wangWuStageExp_le_one`,
  `PaperLib.GenContFract.wangWuPressureSum_cfTruncAlphabet_eq_one`,
  `PaperLib.GenContFract.wangWuStageExp_add_le_max`,
  `PaperLib.GenContFract.tendsto_wangWuStageExp`,
  `PaperLib.GenContFract.abs_wangWuStageExp_sub_wangWuExp_le`,
  `PaperLib.GenContFract.tendsto_wangWuTruncExp`,
  `PaperLib.GenContFract.wangWuFullExp_eq_iSup_wangWuTruncExp`.
- `PaperLib.GenContFract.continuousOn_wangWuExp`,
  `PaperLib.GenContFract.continuousOn_wangWuFullExp`,
  `PaperLib.GenContFract.continuousOn_expGrowthDim`,
  `PaperLib.GenContFract.wangWuFullExp_one`,
  `PaperLib.GenContFract.tendsto_expGrowthDim_nhdsWithin_zero`,
  `PaperLib.GenContFract.one_half_lt_wangWuFullExp`,
  `PaperLib.GenContFract.wangWuFullExp_lt_one`,
  `PaperLib.GenContFract.expGrowthDim_mem_Ioo`,
  `PaperLib.GenContFract.tendsto_expGrowthDim_atTop`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.GenContFract

open _root_.GenContFract

/-! ### Digit Alphabets and Normalized Tuple Sets -/

section AlphabetsAndTuples
/-- Full positive integer continued-fraction alphabet `{m : ℕ | 1 ≤ m}`. -/
def cfAlphabet : Set ℕ := Set.Ici 1
theorem cfAlphabet_def : cfAlphabet = Set.Ici 1 := by rfl
@[simp, grind =] theorem mem_cfAlphabet_iff {m : ℕ} : m ∈ cfAlphabet ↔ 1 ≤ m := by rfl
/-- Finite truncated continued-fraction alphabet `{1, …, M}`. -/
def cfTruncAlphabet (M : ℕ) : Set ℕ := Set.Icc 1 M
theorem cfTruncAlphabet_def (M : ℕ) : cfTruncAlphabet M = Set.Icc 1 M := by rfl
@[grind =] theorem mem_cfTruncAlphabet_iff {M m : ℕ} :
    m ∈ cfTruncAlphabet M ↔ 1 ≤ m ∧ m ≤ M := by rfl
theorem finite_cfTruncAlphabet (M : ℕ) : (cfTruncAlphabet M).Finite := by
  rw [cfTruncAlphabet_def]; exact Set.finite_Icc 1 M
theorem nonempty_cfTruncAlphabet {M : ℕ} (hM : 1 ≤ M) : (cfTruncAlphabet M).Nonempty :=
  ⟨1, mem_cfTruncAlphabet_iff.mpr ⟨le_rfl, hM⟩⟩
theorem cfTruncAlphabet_subset_cfAlphabet (M : ℕ) : cfTruncAlphabet M ⊆ cfAlphabet :=
  fun _ hm ↦ (mem_cfTruncAlphabet_iff.mp hm).1
theorem cfTruncAlphabet_mono {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    cfTruncAlphabet M₁ ⊆ cfTruncAlphabet M₂ := fun _ hm ↦
  let ⟨h1, h2⟩ := mem_cfTruncAlphabet_iff.mp hm; mem_cfTruncAlphabet_iff.mpr ⟨h1, h2.trans hM⟩
/-- Canonical set of `n`-tuples of digits in `A` supported on `{1, …, n}`, normalized to `1`
for `k = 0` and `n < k`. -/
def cfTupleSet (A : Set ℕ) (n : ℕ) : Set (ℕ → ℕ) :=
  {σ : ℕ → ℕ | (∀ k, (k = 0 ∨ n < k) → σ k = 1) ∧ ∀ k ∈ Finset.Icc 1 n, σ k ∈ A}
theorem cfTupleSet_def (A : Set ℕ) (n : ℕ) :
    cfTupleSet A n =
      {σ : ℕ → ℕ | (∀ k, (k = 0 ∨ n < k) → σ k = 1) ∧ ∀ k ∈ Finset.Icc 1 n, σ k ∈ A} := by rfl
@[grind =] theorem mem_cfTupleSet_iff {A : Set ℕ} {n : ℕ} {σ : ℕ → ℕ} :
    σ ∈ cfTupleSet A n ↔
      (∀ k, (k = 0 ∨ n < k) → σ k = 1) ∧ ∀ k ∈ Finset.Icc 1 n, σ k ∈ A := by rfl
theorem cfTupleSet_mono {A₁ A₂ : Set ℕ} (hA : A₁ ⊆ A₂) (n : ℕ) :
    cfTupleSet A₁ n ⊆ cfTupleSet A₂ n := fun _ hσ ↦
  let ⟨h1, h2⟩ := mem_cfTupleSet_iff.mp hσ; mem_cfTupleSet_iff.mpr ⟨h1, fun k hk ↦ hA (h2 k hk)⟩
/-- Every coordinate of `σ ∈ cfTupleSet A n` satisfies `1 ≤ σ k` when `A ⊆ cfAlphabet`. -/
theorem one_le_of_mem_cfTupleSet {A : Set ℕ} (hA : A ⊆ cfAlphabet) {n : ℕ} {σ : ℕ → ℕ}
    (hσ : σ ∈ cfTupleSet A n) (k : ℕ) : 1 ≤ σ k := by
  have ⟨h1, h2⟩ := mem_cfTupleSet_iff.mp hσ
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · exact mem_cfAlphabet_iff.mp (hA (h2 k (Finset.mem_Icc.mpr hk)))
  · rw [h1 k (by omega)]

/-- Single-digit sequence equal to `m` at index `1` and `1` elsewhere. -/
def singleCFDigit (m i : ℕ) : ℕ := if i = 1 then m else 1
theorem singleCFDigit_def (m i : ℕ) : singleCFDigit m i = if i = 1 then m else 1 := by rfl
@[simp, grind =] theorem singleCFDigit_one (m : ℕ) : singleCFDigit m 1 = m := by rfl
theorem singleCFDigit_of_ne {m i : ℕ} (hi : i ≠ 1) : singleCFDigit m i = 1 := by
  simp [singleCFDigit_def, hi]
private lemma singleCFDigit_mem_cfTupleSet {A : Set ℕ} {m : ℕ} (hm : m ∈ A) :
    singleCFDigit m ∈ cfTupleSet A 1 :=
  mem_cfTupleSet_iff.mpr ⟨fun k hk ↦ singleCFDigit_of_ne (by omega), fun k hk ↦ by
    have hk1 : k = 1 := by rw [Finset.mem_Icc] at hk; omega
    subst hk1; simpa using hm⟩
/-- Concatenation of an `n`-tuple `σ₁` and a `k`-tuple `σ₂`, normalized to `1` outside
`{1, …, n + k}`. -/
def joinCFDigits (n k : ℕ) (σ₁ σ₂ : ℕ → ℕ) (i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ n then σ₁ i else if n + 1 ≤ i ∧ i ≤ n + k then σ₂ (i - n) else 1
/-- Left prefix of length `n` extracted from `σ`, normalized to `1` outside `{1, …, n}`. -/
def splitCFDigitsLeft (n : ℕ) (σ : ℕ → ℕ) (i : ℕ) : ℕ := if 1 ≤ i ∧ i ≤ n then σ i else 1
/-- Right suffix of length `k` after index `n`, normalized to `1` outside `{1, …, k}`. -/
def splitCFDigitsRight (n k : ℕ) (σ : ℕ → ℕ) (i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ k then σ (n + i) else 1
theorem joinCFDigits_def (n k : ℕ) (σ₁ σ₂ : ℕ → ℕ) (i : ℕ) :
    joinCFDigits n k σ₁ σ₂ i =
      if 1 ≤ i ∧ i ≤ n then σ₁ i else if n + 1 ≤ i ∧ i ≤ n + k then σ₂ (i - n) else 1 := by rfl
theorem splitCFDigitsLeft_def (n : ℕ) (σ : ℕ → ℕ) (i : ℕ) :
    splitCFDigitsLeft n σ i = if 1 ≤ i ∧ i ≤ n then σ i else 1 := by rfl
theorem splitCFDigitsRight_def (n k : ℕ) (σ : ℕ → ℕ) (i : ℕ) :
    splitCFDigitsRight n k σ i = if 1 ≤ i ∧ i ≤ k then σ (n + i) else 1 := by rfl
private lemma joinCFDigits_of_le {n k i : ℕ} (σ₁ σ₂ : ℕ → ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    joinCFDigits n k σ₁ σ₂ i = σ₁ i := by simp [joinCFDigits_def, h1, h2]
private lemma joinCFDigits_of_gt {n k i : ℕ} (σ₁ σ₂ : ℕ → ℕ) (h1 : n + 1 ≤ i) (h2 : i ≤ n + k) :
    joinCFDigits n k σ₁ σ₂ i = σ₂ (i - n) := by
  simp [joinCFDigits_def, show ¬(1 ≤ i ∧ i ≤ n) by omega, h1, h2]
private lemma joinCFDigits_mem_cfTupleSet {A : Set ℕ} {n k : ℕ} {σ₁ σ₂ : ℕ → ℕ}
    (h₁ : σ₁ ∈ cfTupleSet A n) (h₂ : σ₂ ∈ cfTupleSet A k) :
    joinCFDigits n k σ₁ σ₂ ∈ cfTupleSet A (n + k) := by
  refine mem_cfTupleSet_iff.mpr
    ⟨fun i hi ↦ by rw [joinCFDigits_def]; split_ifs <;> omega, fun i hi ↦ ?_⟩
  rw [Finset.mem_Icc] at hi
  by_cases hin : i ≤ n
  · rw [joinCFDigits_of_le _ _ hi.1 hin]
    exact (mem_cfTupleSet_iff.mp h₁).2 i (Finset.mem_Icc.mpr ⟨hi.1, hin⟩)
  · rw [joinCFDigits_of_gt _ _ (by omega) hi.2]
    exact (mem_cfTupleSet_iff.mp h₂).2 (i - n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
/-- Canonical equivalence between `0`-tuples in `cfTupleSet A 0` and `Unit`. -/
def cfTupleSetZeroEquiv (A : Set ℕ) : cfTupleSet A 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ ↦ 1, mem_cfTupleSet_iff.mpr ⟨fun _ _ ↦ rfl, fun _ hk ↦ by simp at hk⟩⟩
  left_inv σ := by
    rcases σ with ⟨σ, hσ⟩; ext i; exact ((mem_cfTupleSet_iff.mp hσ).1 i (by omega)).symm
  right_inv _ := rfl
@[simp] theorem cfTupleSetZeroEquiv_apply (A : Set ℕ) (σ : cfTupleSet A 0) :
    cfTupleSetZeroEquiv A σ = () := by rfl
@[simp] theorem cfTupleSetZeroEquiv_symm_apply (A : Set ℕ) (u : Unit) :
    ((cfTupleSetZeroEquiv A).symm u).1 = fun _ ↦ 1 := by rfl
/-- Canonical equivalence between `1`-tuples in `cfTupleSet A 1` and elements of `A`. -/
def cfTupleSetOneEquiv (A : Set ℕ) : cfTupleSet A 1 ≃ A where
  toFun σ := ⟨σ.1 1, (mem_cfTupleSet_iff.mp σ.2).2 1 (by simp)⟩
  invFun a := ⟨singleCFDigit a.1, singleCFDigit_mem_cfTupleSet a.2⟩
  left_inv σ := by
    rcases σ with ⟨σ, hσ⟩; ext i; by_cases hi : i = 1
    · subst hi; simp
    · simp [singleCFDigit_of_ne hi, ((mem_cfTupleSet_iff.mp hσ).1 i (by omega)).symm]
  right_inv a := by ext; exact singleCFDigit_one a.1
@[simp] theorem cfTupleSetOneEquiv_apply (A : Set ℕ) (σ : cfTupleSet A 1) :
    (cfTupleSetOneEquiv A σ).1 = σ.1 1 := by rfl
@[simp] theorem cfTupleSetOneEquiv_symm_apply (A : Set ℕ) (a : A) :
    ((cfTupleSetOneEquiv A).symm a).1 = singleCFDigit a.1 := by rfl

/-- Canonical bijection `cfTupleSet A (n + k) ≃ cfTupleSet A n × cfTupleSet A k`. -/
def cfTupleSetAddEquiv (A : Set ℕ) (n k : ℕ) :
    cfTupleSet A (n + k) ≃ cfTupleSet A n × cfTupleSet A k where
  toFun σ :=
    (⟨splitCFDigitsLeft n σ.1, mem_cfTupleSet_iff.mpr
        ⟨fun i hi ↦ by rw [splitCFDigitsLeft_def]; split_ifs <;> omega, fun i hi ↦ by
          rw [Finset.mem_Icc] at hi; simp only [splitCFDigitsLeft_def, hi, and_self, ↓reduceIte]
          exact (mem_cfTupleSet_iff.mp σ.2).2 i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)⟩⟩,
     ⟨splitCFDigitsRight n k σ.1, mem_cfTupleSet_iff.mpr
        ⟨fun i hi ↦ by rw [splitCFDigitsRight_def]; split_ifs <;> omega, fun i hi ↦ by
          rw [Finset.mem_Icc] at hi; simp only [splitCFDigitsRight_def, hi, and_self, ↓reduceIte]
          exact (mem_cfTupleSet_iff.mp σ.2).2 (n + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩⟩)
  invFun p := ⟨joinCFDigits n k p.1.1 p.2.1, joinCFDigits_mem_cfTupleSet p.1.2 p.2.2⟩
  left_inv σ := by
    rcases σ with ⟨σ, hσ⟩; ext i
    simp only [joinCFDigits_def, splitCFDigitsLeft_def, splitCFDigitsRight_def]
    split_ifs <;> first | rfl | exact ((mem_cfTupleSet_iff.mp hσ).1 i (by omega)).symm |
      exact congrArg σ (by omega)
  right_inv p := by
    rcases p with ⟨⟨σ₁, h₁⟩, ⟨σ₂, h₂⟩⟩; ext i
    · simp only [splitCFDigitsLeft_def]; split_ifs with hi
      · exact joinCFDigits_of_le σ₁ σ₂ hi.1 hi.2
      · exact ((mem_cfTupleSet_iff.mp h₁).1 i (by omega)).symm
    · simp only [splitCFDigitsRight_def]; split_ifs with hi
      · rw [joinCFDigits_of_gt σ₁ σ₂ (by omega) (by omega), Nat.add_sub_cancel_left]
      · exact ((mem_cfTupleSet_iff.mp h₂).1 i (by omega)).symm
@[simp] theorem cfTupleSetAddEquiv_apply_fst (A : Set ℕ) (n k : ℕ) (σ : cfTupleSet A (n + k)) :
    (cfTupleSetAddEquiv A n k σ).1.1 = splitCFDigitsLeft n σ.1 := by rfl
@[simp] theorem cfTupleSetAddEquiv_apply_snd (A : Set ℕ) (n k : ℕ) (σ : cfTupleSet A (n + k)) :
    (cfTupleSetAddEquiv A n k σ).2.1 = splitCFDigitsRight n k σ.1 := by rfl
@[simp] theorem cfTupleSetAddEquiv_symm_apply (A : Set ℕ) (n k : ℕ)
    (p : cfTupleSet A n × cfTupleSet A k) :
    ((cfTupleSetAddEquiv A n k).symm p).1 = joinCFDigits n k p.1.1 p.2.1 := by rfl

/-- For every subset `A ⊆ ℕ` and length `n`, `cfTupleSet A n` is countable. -/
theorem countable_cfTupleSet (A : Set ℕ) (n : ℕ) : (cfTupleSet A n).Countable := by
  induction n with
  | zero => rw [← Set.countable_coe_iff]; exact (cfTupleSetZeroEquiv A).symm.surjective.countable
  | succ n ih =>
    have := Set.countable_coe_iff.mpr ih
    have := (cfTupleSetOneEquiv A).symm.surjective.countable
    rw [← Set.countable_coe_iff]; exact (cfTupleSetAddEquiv A n 1).symm.surjective.countable

/-- Whenever `A` is finite, `cfTupleSet A n` is finite. -/
theorem finite_cfTupleSet {A : Set ℕ} (hA : A.Finite) (n : ℕ) : (cfTupleSet A n).Finite := by
  have : Finite A := hA
  induction n with
  | zero => exact Finite.of_equiv Unit (cfTupleSetZeroEquiv A).symm
  | succ n ih =>
    have : Finite (cfTupleSet A n) := ih
    have : Finite (cfTupleSet A 1) := Finite.of_equiv A (cfTupleSetOneEquiv A).symm
    exact Finite.of_equiv (cfTupleSet A n × cfTupleSet A 1) (cfTupleSetAddEquiv A n 1).symm

/-- Whenever `A` is nonempty, `cfTupleSet A n` is nonempty for every `n : ℕ`. -/
theorem nonempty_cfTupleSet {A : Set ℕ} (hA : A.Nonempty) (n : ℕ) : (cfTupleSet A n).Nonempty := by
  rcases hA with ⟨a, ha⟩
  exact ⟨fun i ↦ if 1 ≤ i ∧ i ≤ n then a else 1, mem_cfTupleSet_iff.mpr
    ⟨fun k hk ↦ by split_ifs <;> omega, fun k hk ↦ by rw [Finset.mem_Icc] at hk; simp [hk, ha]⟩⟩

private lemma cfDenSeq_join_bounds {n k : ℕ} {σ₁ σ₂ : ℕ → ℕ}
    (hσ₁ : ∀ i ∈ Finset.Icc 1 n, 1 ≤ σ₁ i) (hσ₂ : ∀ i ∈ Finset.Icc 1 k, 1 ≤ σ₂ i) :
    cfDenSeq σ₁ n * cfDenSeq σ₂ k ≤ cfDenSeq (joinCFDigits n k σ₁ σ₂) (n + k) ∧
      cfDenSeq (joinCFDigits n k σ₁ σ₂) (n + k) ≤ 2 * (cfDenSeq σ₁ n * cfDenSeq σ₂ k) := by
  have hL : cfDenSeq (joinCFDigits n k σ₁ σ₂) n = cfDenSeq σ₁ n :=
    cfDenSeq_congr fun _ h1 h2 ↦ joinCFDigits_of_le σ₁ σ₂ h1 h2
  have hR : cfDenSeq (fun i ↦ joinCFDigits n k σ₁ σ₂ (n + i)) k = cfDenSeq σ₂ k :=
    cfDenSeq_congr fun j h1 h2 ↦ by
      rw [joinCFDigits_of_gt σ₁ σ₂ (by omega) (by omega), Nat.add_sub_cancel_left]
  refine ⟨by have h := cfDenSeq_mul_le (joinCFDigits n k σ₁ σ₂) n k; rwa [hL, hR] at h, ?_⟩
  have h := cfDenSeq_add_le_two_mul (a := joinCFDigits n k σ₁ σ₂) (m := n) (n := k)
    fun j h1 h2 ↦ by
      by_cases hjn : j ≤ n
      · rw [joinCFDigits_of_le _ _ h1 hjn]; exact hσ₁ j (Finset.mem_Icc.mpr ⟨h1, hjn⟩)
      · rw [joinCFDigits_of_gt _ _ (by omega) h2]
        exact hσ₂ (j - n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rwa [hL, hR] at h

end AlphabetsAndTuples

/-! ### Wang--Wu Pressure Sums and Cylinder Partition Bounds -/

section PressureSum
/-- Single-tuple Wang--Wu pressure weight
`((1 / (B ^ n * (cfDenSeq σ n : ℝ) ^ 2)) ^ ρ)` in `ENNReal`. -/
noncomputable def wangWuPressureTerm (B : ℝ) (n : ℕ) (ρ : ℝ) (σ : ℕ → ℕ) : ENNReal :=
  ENNReal.ofReal ((1 / (B ^ n * (cfDenSeq σ n : ℝ) ^ 2)) ^ ρ)
/-- Stage-`n` Wang--Wu pressure sum over `σ ∈ cfTupleSet A n`. -/
noncomputable def wangWuPressureSum (A : Set ℕ) (n : ℕ) (B ρ : ℝ) : ENNReal :=
  ∑' σ : cfTupleSet A n, wangWuPressureTerm B n ρ σ.1
theorem wangWuPressureTerm_def (B : ℝ) (n : ℕ) (ρ : ℝ) (σ : ℕ → ℕ) :
    wangWuPressureTerm B n ρ σ =
      ENNReal.ofReal ((1 / (B ^ n * (cfDenSeq σ n : ℝ) ^ 2)) ^ ρ) := by rfl
theorem wangWuPressureSum_def (A : Set ℕ) (n : ℕ) (B ρ : ℝ) :
    wangWuPressureSum A n B ρ = ∑' σ : cfTupleSet A n, wangWuPressureTerm B n ρ σ.1 := by rfl
private lemma one_div_rpow_eq_rpow_neg {x : ℝ} (hx : 0 ≤ x) (ρ : ℝ) : (1 / x) ^ ρ = x ^ (-ρ) := by
  rw [one_div, Real.inv_rpow hx, Real.rpow_neg hx]
private lemma wangWuPressureTerm_eq_rpow_neg {B : ℝ} (hB : 0 ≤ B) (n : ℕ) (ρ : ℝ) (σ : ℕ → ℕ) :
    wangWuPressureTerm B n ρ σ = ENNReal.ofReal ((B ^ n * (cfDenSeq σ n : ℝ) ^ 2) ^ (-ρ)) := by
  rw [wangWuPressureTerm_def, one_div_rpow_eq_rpow_neg (mul_nonneg (pow_nonneg hB n) (sq_nonneg _))]
private lemma cfPressureBase_pos {B : ℝ} (hB : 0 < B) (n : ℕ) {σ : ℕ → ℕ}
    (hσ : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ σ j) : 0 < B ^ n * (cfDenSeq σ n : ℝ) ^ 2 := by
  have : (0 : ℝ) < cfDenSeq σ n := Nat.cast_pos.mpr (cfDenSeq_pos hσ); positivity
private lemma ofReal_rpow_neg_le {x y ρ : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hρ : 0 ≤ ρ) :
    ENNReal.ofReal (y ^ (-ρ)) ≤ ENNReal.ofReal (x ^ (-ρ)) := by
  apply ENNReal.ofReal_le_ofReal; rw [Real.rpow_neg (hx.trans_le hxy).le, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx ρ) (Real.rpow_le_rpow hx.le hxy hρ)
private lemma tsum_prod_mul {α β : Type*} (f : α → ENNReal) (g : β → ENNReal) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' a : α, f a) * (∑' b : β, g b) := by
  rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
@[simp, grind =] theorem wangWuPressureTerm_zero_rho (B : ℝ) (n : ℕ) (σ : ℕ → ℕ) :
    wangWuPressureTerm B n 0 σ = 1 := by simp [wangWuPressureTerm_def]
@[simp, grind =] theorem wangWuPressureTerm_zero_stage (B ρ : ℝ) (σ : ℕ → ℕ) :
    wangWuPressureTerm B 0 ρ σ = 1 := by simp [wangWuPressureTerm_def]
@[simp, grind =] theorem wangWuPressureSum_zero_stage (A : Set ℕ) (B ρ : ℝ) :
    wangWuPressureSum A 0 B ρ = 1 := by
  rw [wangWuPressureSum_def, ← (cfTupleSetZeroEquiv A).symm.tsum_eq]; simp

/-- Stage-`1` representation: `wangWuPressureSum A 1 B ρ = ∑' a : A, ((1 / (B * a^2)) ^ ρ)`. -/
theorem wangWuPressureSum_one_stage (A : Set ℕ) (B ρ : ℝ) :
    wangWuPressureSum A 1 B ρ = ∑' a : A, ENNReal.ofReal ((1 / (B * (a.1 : ℝ) ^ 2)) ^ ρ) := by
  rw [wangWuPressureSum_def, ← (cfTupleSetOneEquiv A).symm.tsum_eq]
  exact tsum_congr fun a ↦ by simp [wangWuPressureTerm_def]
/-- Finite-sum representation of `wangWuPressureSum` for finite alphabets `A`. -/
theorem wangWuPressureSum_eq_sum_of_finite {A : Set ℕ} (hfin : A.Finite) (n : ℕ) (B ρ : ℝ) :
    wangWuPressureSum A n B ρ =
      ∑ σ ∈ (finite_cfTupleSet hfin n).toFinset, wangWuPressureTerm B n ρ σ := by
  have : Fintype (cfTupleSet A n) := (finite_cfTupleSet hfin n).fintype
  rw [wangWuPressureSum_def, tsum_fintype]
  exact Finset.sum_nbij Subtype.val (fun σ _ ↦ (finite_cfTupleSet hfin n).mem_toFinset.mpr σ.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun σ hσ ↦ ⟨⟨σ, (finite_cfTupleSet hfin n).mem_toFinset.mp hσ⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl
/-- Scaling factorization `wangWuPressureSum A n B ρ = (B ^ n) ^ (-ρ) * wangWuPressureSum A n 1 ρ`
for `0 < B`. -/
theorem wangWuPressureSum_scale_B (A : Set ℕ) (n : ℕ) {B : ℝ} (hB : 0 < B) (ρ : ℝ) :
    wangWuPressureSum A n B ρ = ENNReal.ofReal ((B ^ n) ^ (-ρ)) * wangWuPressureSum A n 1 ρ := by
  rw [wangWuPressureSum_def, wangWuPressureSum_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun σ ↦ ?_
  rw [wangWuPressureTerm_eq_rpow_neg hB.le, wangWuPressureTerm_eq_rpow_neg zero_le_one,
    one_pow, one_mul, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (pow_nonneg hB.le n) (sq_nonneg _)]
/-- Monotonicity of `wangWuPressureSum` with respect to the digit alphabet `A`. -/
theorem wangWuPressureSum_mono_alphabet {A₁ A₂ : Set ℕ} (hA : A₁ ⊆ A₂) (n : ℕ) (B ρ : ℝ) :
    wangWuPressureSum A₁ n B ρ ≤ wangWuPressureSum A₂ n B ρ :=
  tsum_comp_le_tsum_of_injective (Set.inclusion_injective (cfTupleSet_mono hA n))
    fun σ ↦ wangWuPressureTerm B n ρ σ.1
/-- For `A ⊆ cfAlphabet` and `0 ≤ ρ`, `B ↦ wangWuPressureSum A n B ρ` is antitone on `(0, ∞)`. -/
theorem wangWuPressureSum_anti_B {A : Set ℕ} (hA : A ⊆ cfAlphabet) (n : ℕ) {B₁ B₂ ρ : ℝ}
    (hB₁ : 0 < B₁) (hB : B₁ ≤ B₂) (hρ : 0 ≤ ρ) :
    wangWuPressureSum A n B₂ ρ ≤ wangWuPressureSum A n B₁ ρ :=
  tsum_le_tsum fun σ ↦ by
    rw [wangWuPressureTerm_eq_rpow_neg (hB₁.trans_le hB).le, wangWuPressureTerm_eq_rpow_neg hB₁.le]
    exact ofReal_rpow_neg_le
      (cfPressureBase_pos hB₁ n fun j _ _ ↦ one_le_of_mem_cfTupleSet hA σ.2 j)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB₁.le hB n) (sq_nonneg _)) hρ
/-- Antitonicity of `ρ ↦ wangWuPressureSum A n B ρ` on `ℝ` when `A ⊆ cfAlphabet` and `1 ≤ B`. -/
theorem wangWuPressureSum_anti_rho {A : Set ℕ} (hA : A ⊆ cfAlphabet) (n : ℕ) {B : ℝ} (hB : 1 ≤ B)
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) : wangWuPressureSum A n B ρ₂ ≤ wangWuPressureSum A n B ρ₁ :=
  tsum_le_tsum fun σ ↦ by
    rw [wangWuPressureTerm_eq_rpow_neg (zero_le_one.trans hB),
      wangWuPressureTerm_eq_rpow_neg (zero_le_one.trans hB)]
    exact ENNReal.ofReal_le_ofReal <| Real.rpow_le_rpow_of_exponent_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (Nat.one_le_cast.mpr
        (one_le_cfDenSeq fun j _ _ ↦ one_le_of_mem_cfTupleSet hA σ.2 j)))) (neg_le_neg hρ)
private lemma continuous_wangWuPressureTerm {B : ℝ} (hB : 0 < B) {n : ℕ} {σ : ℕ → ℕ}
    (hσ : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ σ j) : Continuous (fun ρ ↦ wangWuPressureTerm B n ρ σ) := by
  have hcomp : Continuous fun ρ : ℝ ↦
      ENNReal.ofReal ((B ^ n * (cfDenSeq σ n : ℝ) ^ 2) ^ (-ρ)) :=
    ENNReal.continuous_ofReal.comp
      ((Real.continuous_const_rpow (cfPressureBase_pos hB n hσ).ne').comp continuous_neg)
  simpa only [funext fun ρ ↦ wangWuPressureTerm_eq_rpow_neg hB.le n ρ σ] using hcomp
/-- Lower semicontinuity of `ρ ↦ wangWuPressureSum A n B ρ` for `A ⊆ cfAlphabet` and `0 < B`. -/
theorem lowerSemicontinuous_wangWuPressureSum {A : Set ℕ} (hA : A ⊆ cfAlphabet) (n : ℕ)
    {B : ℝ} (hB : 0 < B) : LowerSemicontinuous (fun ρ ↦ wangWuPressureSum A n B ρ) := by
  rw [show (fun ρ ↦ wangWuPressureSum A n B ρ) =
      fun ρ ↦ ⨆ s : Finset (cfTupleSet A n), ∑ σ ∈ s, wangWuPressureTerm B n ρ σ.1 from
    funext fun _ ↦ tsum_eq_iSup_sum]
  exact lowerSemicontinuous_iSup fun s ↦
    (continuous_finsetSum s fun σ _ ↦ continuous_wangWuPressureTerm hB
      fun j _ _ ↦ one_le_of_mem_cfTupleSet hA σ.2 j).lowerSemicontinuous

/-- Monotone supremum exhaustion of the full-alphabet pressure sum by truncated alphabets. -/
theorem wangWuPressureSum_cfAlphabet_eq_iSup_trunc (n : ℕ) (B ρ : ℝ) :
    wangWuPressureSum cfAlphabet n B ρ =
      ⨆ M : ℕ, wangWuPressureSum (cfTruncAlphabet M) n B ρ := by
  classical
  refine le_antisymm ?_ (iSup_le fun M ↦
    wangWuPressureSum_mono_alphabet (cfTruncAlphabet_subset_cfAlphabet M) n B ρ)
  rw [wangWuPressureSum_def, tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
  let M : ℕ := s.sup fun σ ↦ (Finset.Icc 1 n).sup fun k ↦ σ.1 k
  have hmem : ∀ σ ∈ s, σ.1 ∈ cfTupleSet (cfTruncAlphabet M) n := fun σ hσ ↦
    mem_cfTupleSet_iff.mpr ⟨(mem_cfTupleSet_iff.mp σ.2).1, fun k hk ↦
      mem_cfTruncAlphabet_iff.mpr ⟨(mem_cfTupleSet_iff.mp σ.2).2 k hk,
        (Finset.le_sup (f := fun k ↦ σ.1 k) hk).trans
          (Finset.le_sup (f := fun τ : cfTupleSet cfAlphabet n ↦
            (Finset.Icc 1 n).sup fun j ↦ τ.1 j) hσ)⟩⟩
  let s' : Finset (cfTupleSet (cfTruncAlphabet M) n) := s.attach.image fun x ↦ ⟨x.1.1, hmem x.1 x.2⟩
  have hsum : ∑ σ ∈ s, wangWuPressureTerm B n ρ σ.1 = ∑ τ ∈ s', wangWuPressureTerm B n ρ τ.1 := by
    rw [Finset.sum_image]
    · exact (Finset.sum_attach s fun σ ↦ wangWuPressureTerm B n ρ σ.1).symm
    · intro _ _ _ _ hxy; injection hxy with h; exact Subtype.ext (Subtype.ext h)
  rw [hsum]
  exact (sum_le_tsum s').trans (le_iSup (fun K ↦ wangWuPressureSum (cfTruncAlphabet K) n B ρ) M)

/-- Exact unit Lebesgue measure of the full order-`n` cylinder partition for every `n : ℕ`. -/
theorem tsum_volume_cylinder (n : ℕ) :
    ∑' σ : cfTupleSet cfAlphabet n, volume (cylinder σ.1 n) = 1 := by
  induction n with
  | zero => rw [← (cfTupleSetZeroEquiv cfAlphabet).symm.tsum_eq]; simp
  | succ n ih =>
    rw [← (cfTupleSetAddEquiv cfAlphabet n 1).symm.tsum_eq, tsum_prod']
    have hchild : ∀ σ : cfTupleSet cfAlphabet n,
        (∑' τ : cfTupleSet cfAlphabet 1,
          volume (cylinder (joinCFDigits n 1 σ.1 τ.1) (n + 1))) = volume (cylinder σ.1 n) := by
      intro σ
      have ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ σ.1 j :=
        fun j _ _ ↦ one_le_of_mem_cfTupleSet Subset.rfl σ.2 j
      rw [← (cfTupleSetOneEquiv cfAlphabet).symm.tsum_eq]
      have hcongr : ∀ m : cfAlphabet,
          cylinder (joinCFDigits n 1 σ.1 (singleCFDigit m.1)) (n + 1) =
            cylinder (Function.update σ.1 (n + 1) m.1) (n + 1) := fun m ↦
        cylinder_congr fun j hj1 hj2 ↦ by
          rcases hj2.lt_or_eq with hjlt | rfl
          · rw [joinCFDigits_of_le _ _ hj1 (by omega), Function.update_of_ne (by omega)]
          · rw [joinCFDigits_of_gt _ _ le_rfl le_rfl, Nat.add_sub_cancel_left,
              singleCFDigit_one, Function.update_self]
      simp_rw [cfTupleSetOneEquiv_symm_apply, hcongr]
      have hunion : (⋃ m : cfAlphabet, cylinder (Function.update σ.1 (n + 1) m.1) (n + 1)) =
          cylinderTailUnion σ.1 n 1 := by
        rw [cylinderTailUnion_def]; ext x; simp [mem_cfAlphabet_iff]
      have hdisj : Pairwise
          (Disjoint on fun m : cfAlphabet ↦ cylinder (Function.update σ.1 (n + 1) m.1) (n + 1)) :=
        fun m₁ m₂ hne ↦ pairwise_disjoint_cylinder_update ha m₁.2 m₂.2 (Subtype.coe_ne_coe.mpr hne)
      rw [← measure_iUnion hdisj fun _ ↦ measurableSet_cylinder _ _, hunion,
        volume_cylinderTailUnion_one ha]
    simp_rw [cfTupleSetAddEquiv_symm_apply, hchild]; exact ih

/-- Upper partition sum bound `∑_{σ ∈ cfTupleSet cfAlphabet n} 1 / q_n(σ) ^ 2 ≤ 2`. -/
theorem tsum_one_div_cfDenSeq_sq_le_two (n : ℕ) :
    ∑' σ : cfTupleSet cfAlphabet n, ENNReal.ofReal (1 / (cfDenSeq σ.1 n : ℝ) ^ 2) ≤ 2 := by
  have hhalf_eq : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hhalf : (1 / 2 : ENNReal) *
      ∑' σ : cfTupleSet cfAlphabet n, ENNReal.ofReal (1 / (cfDenSeq σ.1 n : ℝ) ^ 2) ≤ 1 := by
    rw [← ENNReal.tsum_mul_left, hhalf_eq, ← tsum_volume_cylinder n]
    refine tsum_le_tsum fun σ ↦ ?_
    have ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ σ.1 j :=
      fun j _ _ ↦ one_le_of_mem_cfTupleSet Subset.rfl σ.2 j
    have hdiam := one_div_two_mul_sq_le_diam_cylinder ha; rw [diam_cylinder ha] at hdiam
    rw [← ENNReal.ofReal_mul (by positivity),
      show (1 / 2 : ℝ) * (1 / (cfDenSeq σ.1 n : ℝ) ^ 2) =
        1 / (2 * (cfDenSeq σ.1 n : ℝ) ^ 2) by ring, volume_cylinder ha]
    exact ENNReal.ofReal_le_ofReal hdiam
  have hcancel : (2 : ENNReal) * (1 / 2 : ENNReal) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  calc ∑' σ : cfTupleSet cfAlphabet n, ENNReal.ofReal (1 / (cfDenSeq σ.1 n : ℝ) ^ 2)
      = 2 * ((1 / 2 : ENNReal) *
          ∑' σ : cfTupleSet cfAlphabet n, ENNReal.ofReal (1 / (cfDenSeq σ.1 n : ℝ) ^ 2)) := by
            rw [← mul_assoc, hcancel, one_mul]
    _ ≤ 2 * 1 := mul_le_mul_right hhalf 2
    _ = 2 := mul_one 2

/-- Lower partition sum bound `1 ≤ ∑_{σ ∈ cfTupleSet cfAlphabet n} 1 / q_n(σ) ^ 2`. -/
theorem one_le_tsum_one_div_cfDenSeq_sq (n : ℕ) :
    1 ≤ ∑' σ : cfTupleSet cfAlphabet n, ENNReal.ofReal (1 / (cfDenSeq σ.1 n : ℝ) ^ 2) := by
  rw [← tsum_volume_cylinder n]; refine tsum_le_tsum fun σ ↦ ?_
  have ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ σ.1 j :=
    fun j _ _ ↦ one_le_of_mem_cfTupleSet Subset.rfl σ.2 j
  have hdiam := diam_cylinder_le_one_div_sq ha; rw [diam_cylinder ha] at hdiam
  rw [volume_cylinder ha]; exact ENNReal.ofReal_le_ofReal hdiam

private lemma wangWuPressureSum_cfAlphabet_one_one_bounds (n : ℕ) :
    1 ≤ wangWuPressureSum cfAlphabet n 1 1 ∧ wangWuPressureSum cfAlphabet n 1 1 ≤ 2 := by
  have heq : wangWuPressureSum cfAlphabet n 1 1 =
      ∑' σ : cfTupleSet cfAlphabet n, ENNReal.ofReal (1 / (cfDenSeq σ.1 n : ℝ) ^ 2) :=
    tsum_congr fun σ ↦ by simp [wangWuPressureTerm_def]
  rw [heq]; exact ⟨one_le_tsum_one_div_cfDenSeq_sq n, tsum_one_div_cfDenSeq_sq_le_two n⟩

private lemma wangWuPressureSum_one_le_two {A : Set ℕ} (hA : A ⊆ cfAlphabet) (n : ℕ)
    {B : ℝ} (hB : 1 ≤ B) : wangWuPressureSum A n B 1 ≤ 2 :=
  ((wangWuPressureSum_mono_alphabet hA n B 1).trans
    (wangWuPressureSum_anti_B Subset.rfl n zero_lt_one hB zero_le_one)).trans
    (wangWuPressureSum_cfAlphabet_one_one_bounds n).2

/-- Submultiplicativity: `wangWuPressureSum A (n + k) B ρ ≤
wangWuPressureSum A n B ρ * wangWuPressureSum A k B ρ` for `A ⊆ cfAlphabet`, `0 < B`, `0 ≤ ρ`. -/
theorem wangWuPressureSum_add_le {A : Set ℕ} (hA : A ⊆ cfAlphabet) (n k : ℕ)
    {B ρ : ℝ} (hB : 0 < B) (hρ : 0 ≤ ρ) :
    wangWuPressureSum A (n + k) B ρ ≤ wangWuPressureSum A n B ρ * wangWuPressureSum A k B ρ := by
  rw [wangWuPressureSum_def, ← (cfTupleSetAddEquiv A n k).symm.tsum_eq,
    wangWuPressureSum_def, wangWuPressureSum_def, ← tsum_prod_mul]
  refine tsum_le_tsum fun ⟨⟨σ₁, h₁⟩, ⟨σ₂, h₂⟩⟩ ↦ ?_
  rw [cfTupleSetAddEquiv_symm_apply, wangWuPressureTerm_eq_rpow_neg hB.le,
    wangWuPressureTerm_eq_rpow_neg hB.le, wangWuPressureTerm_eq_rpow_neg hB.le]
  have hp1 := cfPressureBase_pos hB n fun j _ _ ↦ one_le_of_mem_cfTupleSet hA h₁ j
  have hp2 := cfPressureBase_pos hB k fun j _ _ ↦ one_le_of_mem_cfTupleSet hA h₂ j
  have hq : (cfDenSeq σ₁ n : ℝ) * cfDenSeq σ₂ k ≤ cfDenSeq (joinCFDigits n k σ₁ σ₂) (n + k) := by
    exact_mod_cast (cfDenSeq_join_bounds
      (fun i hi ↦ mem_cfAlphabet_iff.mp (hA ((mem_cfTupleSet_iff.mp h₁).2 i hi)))
      (fun i hi ↦ mem_cfAlphabet_iff.mp (hA ((mem_cfTupleSet_iff.mp h₂).2 i hi)))).1
  have hbase : (B ^ n * (cfDenSeq σ₁ n : ℝ) ^ 2) * (B ^ k * (cfDenSeq σ₂ k : ℝ) ^ 2) ≤
      B ^ (n + k) * (cfDenSeq (joinCFDigits n k σ₁ σ₂) (n + k) : ℝ) ^ 2 := by
    rw [pow_add]; calc (B ^ n * (cfDenSeq σ₁ n : ℝ) ^ 2) * (B ^ k * (cfDenSeq σ₂ k : ℝ) ^ 2)
        = (B ^ n * B ^ k) * ((cfDenSeq σ₁ n : ℝ) * cfDenSeq σ₂ k) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) (by positivity)
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hp1.le hp2.le]
  exact ofReal_rpow_neg_le (mul_pos hp1 hp2) hbase hρ

private lemma wangWuPressureSum_le_pow_one {A : Set ℕ} (hA : A ⊆ cfAlphabet) (n : ℕ)
    {B ρ : ℝ} (hB : 0 < B) (hρ : 0 ≤ ρ) :
    wangWuPressureSum A n B ρ ≤ (wangWuPressureSum A 1 B ρ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]; exact (wangWuPressureSum_add_le hA n 1 hB hρ).trans (mul_le_mul_left ih _)

/-- Supermultiplicativity:
`4 ^ (-ρ) * wangWuPressureSum A n B ρ * wangWuPressureSum A k B ρ ≤ wangWuPressureSum A (n + k) B ρ`
for `A ⊆ cfAlphabet`, `0 < B`, and `0 ≤ ρ`. -/
theorem wangWuPressureSum_add_ge_four_rpow {A : Set ℕ} (hA : A ⊆ cfAlphabet) (n k : ℕ)
    {B ρ : ℝ} (hB : 0 < B) (hρ : 0 ≤ ρ) :
    ENNReal.ofReal ((4 : ℝ) ^ (-ρ)) * wangWuPressureSum A n B ρ * wangWuPressureSum A k B ρ ≤
      wangWuPressureSum A (n + k) B ρ := by
  rw [mul_assoc]
  conv_rhs => rw [wangWuPressureSum_def, ← (cfTupleSetAddEquiv A n k).symm.tsum_eq]
  rw [wangWuPressureSum_def, wangWuPressureSum_def, ← tsum_prod_mul, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun ⟨⟨σ₁, h₁⟩, ⟨σ₂, h₂⟩⟩ ↦ ?_
  rw [cfTupleSetAddEquiv_symm_apply, wangWuPressureTerm_eq_rpow_neg hB.le,
    wangWuPressureTerm_eq_rpow_neg hB.le, wangWuPressureTerm_eq_rpow_neg hB.le]
  have hp1 := cfPressureBase_pos hB n fun j _ _ ↦ one_le_of_mem_cfTupleSet hA h₁ j
  have hp2 := cfPressureBase_pos hB k fun j _ _ ↦ one_le_of_mem_cfTupleSet hA h₂ j
  have hp12 := cfPressureBase_pos hB (n + k) fun j _ _ ↦
    one_le_of_mem_cfTupleSet hA (joinCFDigits_mem_cfTupleSet h₁ h₂) j
  have hq : (cfDenSeq (joinCFDigits n k σ₁ σ₂) (n + k) : ℝ) ≤
      2 * ((cfDenSeq σ₁ n : ℝ) * cfDenSeq σ₂ k) := by
    exact_mod_cast (cfDenSeq_join_bounds
      (fun i hi ↦ mem_cfAlphabet_iff.mp (hA ((mem_cfTupleSet_iff.mp h₁).2 i hi)))
      (fun i hi ↦ mem_cfAlphabet_iff.mp (hA ((mem_cfTupleSet_iff.mp h₂).2 i hi)))).2
  have hbase : B ^ (n + k) * (cfDenSeq (joinCFDigits n k σ₁ σ₂) (n + k) : ℝ) ^ 2 ≤
      4 * ((B ^ n * (cfDenSeq σ₁ n : ℝ) ^ 2) * (B ^ k * (cfDenSeq σ₂ k : ℝ) ^ 2)) := by
    rw [pow_add]; calc B ^ n * B ^ k * (cfDenSeq (joinCFDigits n k σ₁ σ₂) (n + k) : ℝ) ^ 2
        ≤ B ^ n * B ^ k * (2 * ((cfDenSeq σ₁ n : ℝ) * cfDenSeq σ₂ k)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) (by positivity)
      _ = _ := by ring
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow hp1.le hp2.le, ← Real.mul_rpow (by norm_num) (mul_pos hp1 hp2).le]
  exact ofReal_rpow_neg_le hp12 hbase hρ

/-- Supermultiplicativity with constant `1 / 4` for `A ⊆ cfAlphabet`, `0 < B`, `0 ≤ ρ ≤ 1`. -/
theorem wangWuPressureSum_add_ge_quarter {A : Set ℕ} (hA : A ⊆ cfAlphabet) (n k : ℕ)
    {B ρ : ℝ} (hB : 0 < B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 / 4 : ENNReal) * wangWuPressureSum A n B ρ * wangWuPressureSum A k B ρ ≤
      wangWuPressureSum A (n + k) B ρ := by
  have hq : (1 / 4 : ENNReal) ≤ ENNReal.ofReal ((4 : ℝ) ^ (-ρ)) := by
    rw [show (1 / 4 : ENNReal) = ENNReal.ofReal ((4 : ℝ) ^ (-1 : ℝ)) by
      rw [Real.rpow_neg_one, ← one_div, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      norm_num]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (neg_le_neg hρ1))
  exact (mul_le_mul_left (mul_le_mul_left hq _) _).trans
    (wangWuPressureSum_add_ge_four_rpow hA n k hB hρ0)

private lemma wangWuPressureSum_add_eps_le_one_of_two_pow {A : Set ℕ} (hA : A ⊆ cfAlphabet)
    {p : ℕ} {B ρ ε : ℝ} {k : ℕ} (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hsum : wangWuPressureSum A p B ρ ≤ (2 : ENNReal) ^ k)
    (hexp : (k : ℝ) ≤ ((2 * (p / 2) : ℕ) : ℝ) * ε) :
    wangWuPressureSum A p B (ρ + ε) ≤ 1 := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hlo_pos : 0 < B ^ p * (2 : ℝ) ^ (2 * (p / 2)) := by positivity
  have hdec : wangWuPressureSum A p B (ρ + ε) ≤
      ENNReal.ofReal ((B ^ p * (2 : ℝ) ^ (2 * (p / 2))) ^ (-ε)) * wangWuPressureSum A p B ρ := by
    rw [wangWuPressureSum_def, wangWuPressureSum_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun σ ↦ ?_
    rw [wangWuPressureTerm_eq_rpow_neg hB_pos.le, wangWuPressureTerm_eq_rpow_neg hB_pos.le]
    have hq : (2 : ℝ) ^ (p / 2) ≤ cfDenSeq σ.1 p := by
      rw [cfDenSeq_def]; exact_mod_cast two_pow_half_le_cfDen (R := ℕ) fun j _ ↦
        one_le_of_mem_cfTupleSet hA σ.2 (j + 1)
    have hbase_ge : B ^ p * (2 : ℝ) ^ (2 * (p / 2)) ≤ B ^ p * (cfDenSeq σ.1 p : ℝ) ^ 2 := by
      rw [pow_mul']; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2)
        (by positivity)
    have hrpow : (B ^ p * (cfDenSeq σ.1 p : ℝ) ^ 2) ^ (-ε) ≤
        (B ^ p * (2 : ℝ) ^ (2 * (p / 2))) ^ (-ε) := by
      rw [Real.rpow_neg (hlo_pos.trans_le hbase_ge).le, Real.rpow_neg hlo_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlo_pos ε) (Real.rpow_le_rpow hlo_pos.le hbase_ge hε)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show -(ρ + ε) = -ε + -ρ by ring, Real.rpow_add (hlo_pos.trans_le hbase_ge)]
    exact mul_le_mul_of_nonneg_right hrpow (by positivity)
  have h1 : 1 ≤ B ^ p := one_le_pow₀ hB
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * (p / 2)) := by positivity
  have h2k_le : (2 : ℝ) ^ k ≤ (B ^ p * (2 : ℝ) ^ (2 * (p / 2))) ^ ε :=
    ((Real.rpow_natCast 2 k).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)).trans
      ((by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast] :
        (2 : ℝ) ^ (((2 * (p / 2) : ℕ) : ℝ) * ε) = ((2 : ℝ) ^ (2 * (p / 2))) ^ ε).le.trans
        (Real.rpow_le_rpow h2pow_pos.le (by nlinarith) hε))
  refine (hdec.trans (mul_le_mul_right hsum _)).trans ?_
  rw [show (2 : ENNReal) ^ k = ENNReal.ofReal ((2 : ℝ) ^ k) by
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_num, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_one.mpr <| by
    rwa [Real.rpow_neg hlo_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hlo_pos ε), mul_one]

end PressureSum

/-! ### Stage Critical Exponents and Exact Finite-Alphabet Equations -/

section StageExponent

/-- Stage-`n` Wang--Wu critical exponent
`s_{n, B}(A) = sInf {ρ : ℝ | 0 ≤ ρ ∧ wangWuPressureSum A n B ρ ≤ 1}`. -/
noncomputable def wangWuStageExp (A : Set ℕ) (n : ℕ) (B : ℝ) : ℝ :=
  sInf {ρ : ℝ | 0 ≤ ρ ∧ wangWuPressureSum A n B ρ ≤ 1}
theorem wangWuStageExp_def (A : Set ℕ) (n : ℕ) (B : ℝ) :
    wangWuStageExp A n B = sInf {ρ : ℝ | 0 ≤ ρ ∧ wangWuPressureSum A n B ρ ≤ 1} := by rfl

private lemma bddBelow_stageExpSet (A : Set ℕ) (n : ℕ) (B : ℝ) :
    BddBelow {ρ : ℝ | 0 ≤ ρ ∧ wangWuPressureSum A n B ρ ≤ 1} := ⟨0, fun _ hρ ↦ hρ.1⟩

private lemma nonempty_stageExpSet {A : Set ℕ} (hA : A ⊆ cfAlphabet) {n : ℕ} {B : ℝ}
    (hB : 1 ≤ B) (hnB : n ≠ 1 ∨ 1 < B) :
    {ρ : ℝ | 0 ≤ ρ ∧ wangWuPressureSum A n B ρ ≤ 1}.Nonempty := by
  rcases n with _ | _ | k
  · exact ⟨0, le_rfl, by simp⟩
  · have hB1 : 1 < B := hnB.resolve_left (by simp)
    have hlog_pos : 0 < Real.log B := Real.log_pos hB1
    let ρ : ℝ := max 1 (Real.log 2 / Real.log B); have hρ1 : 1 ≤ ρ := le_max_left _ _
    have h2_le : 2 ≤ B ^ ρ := by
      have hdiv := (div_le_iff₀ hlog_pos).mp (le_max_right 1 (Real.log 2 / Real.log B))
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hB1)]
      exact (Real.log_le_iff_le_exp (by norm_num)).mp (by linarith)
    refine ⟨ρ, zero_le_one.trans hρ1, ?_⟩
    calc wangWuPressureSum A 1 B ρ
        = ENNReal.ofReal ((B ^ 1) ^ (-ρ)) * wangWuPressureSum A 1 1 ρ :=
          wangWuPressureSum_scale_B A 1 (zero_lt_one.trans hB1) ρ
      _ ≤ ENNReal.ofReal (B ^ (-ρ)) * 2 := by
          rw [pow_one]; exact mul_le_mul_right
            ((wangWuPressureSum_anti_rho hA 1 le_rfl hρ1).trans
              (wangWuPressureSum_one_le_two hA 1 le_rfl)) _
      _ = ENNReal.ofReal (B ^ (-ρ) * 2) := by
          rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ 1 := ENNReal.ofReal_le_one.mpr <| by
          rwa [Real.rpow_neg (zero_le_one.trans hB1.le),
            inv_mul_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hB1) ρ), mul_one]
  · refine ⟨1 + 1 / 2, by norm_num, wangWuPressureSum_add_eps_le_one_of_two_pow hA (k := 1) hB
      (by norm_num) (by simpa using wangWuPressureSum_one_le_two hA (k + 2) hB) ?_⟩
    have h2 : (2 : ℝ) ≤ ((2 * ((k + 2) / 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ 2 * ((k + 2) / 2))
    rw [Nat.cast_one]; linarith

/-- Unconditional nonnegativity `0 ≤ wangWuStageExp A n B`. -/
theorem wangWuStageExp_nonneg (A : Set ℕ) (n : ℕ) (B : ℝ) : 0 ≤ wangWuStageExp A n B :=
  Real.sInf_nonneg fun _ hρ ↦ hρ.1
/-- Upper bound criterion: `0 ≤ ρ ∧ wangWuPressureSum A n B ρ ≤ 1 → wangWuStageExp A n B ≤ ρ`. -/
theorem wangWuStageExp_le_of_wangWuPressureSum_le_one {A : Set ℕ} {n : ℕ} {B ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hsum : wangWuPressureSum A n B ρ ≤ 1) : wangWuStageExp A n B ≤ ρ :=
  csInf_le (bddBelow_stageExpSet A n B) ⟨hρ0, hsum⟩

/-- Quantitative stage upper bound `wangWuStageExp A n B ≤ 1 + 1 / (n - 1)` (`2 ≤ n`, `1 ≤ B`). -/
theorem wangWuStageExp_le_one_add_inv {A : Set ℕ} (hA : A ⊆ cfAlphabet) {n : ℕ} (hn : 2 ≤ n)
    {B : ℝ} (hB : 1 ≤ B) : wangWuStageExp A n B ≤ 1 + 1 / ((n - 1 : ℕ) : ℝ) := by
  refine wangWuStageExp_le_of_wangWuPressureSum_le_one (by positivity)
    (wangWuPressureSum_add_eps_le_one_of_two_pow hA (k := 1) hB (by positivity)
      (by simpa using wangWuPressureSum_one_le_two hA n hB) ?_)
  have hpos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hle : ((n - 1 : ℕ) : ℝ) ≤ (2 * (n / 2) : ℕ) := by
    exact_mod_cast (by omega : n - 1 ≤ 2 * (n / 2))
  rw [Nat.cast_one, mul_one_div, le_div_iff₀ hpos, one_mul]; exact hle
/-- Infimum attainment: `wangWuPressureSum A n B (wangWuStageExp A n B) ≤ 1`. -/
theorem wangWuPressureSum_wangWuStageExp_le_one {A : Set ℕ} (hA : A ⊆ cfAlphabet)
    {n : ℕ} {B : ℝ} (hB : 1 ≤ B) (hnB : n ≠ 1 ∨ 1 < B) :
    wangWuPressureSum A n B (wangWuStageExp A n B) ≤ 1 := by
  have hsub : {ρ : ℝ | 0 ≤ ρ ∧ wangWuPressureSum A n B ρ ≤ 1} ⊆
      {ρ : ℝ | wangWuPressureSum A n B ρ ≤ 1} := fun _ hρ ↦ hρ.2
  exact ((lowerSemicontinuous_wangWuPressureSum hA n
    (zero_lt_one.trans_le hB)).isClosed_preimage 1).closure_subset_iff.mpr hsub
    (csInf_mem_closure (nonempty_stageExpSet hA hB hnB) (bddBelow_stageExpSet A n B))
/-- Strict lower bound criterion: `1 < wangWuPressureSum A n B ρ → ρ < wangWuStageExp A n B`. -/
theorem lt_wangWuStageExp_of_one_lt_wangWuPressureSum {A : Set ℕ} (hA : A ⊆ cfAlphabet)
    {n : ℕ} {B ρ : ℝ} (hB : 1 ≤ B) (hnB : n ≠ 1 ∨ 1 < B)
    (hgt : 1 < wangWuPressureSum A n B ρ) : ρ < wangWuStageExp A n B := by
  by_contra hle
  exact not_lt_of_ge ((wangWuPressureSum_anti_rho hA n hB (not_lt.mp hle)).trans
    (wangWuPressureSum_wangWuStageExp_le_one hA hB hnB)) hgt
theorem wangWuStageExp_mono_alphabet {A₁ A₂ : Set ℕ} (hA : A₁ ⊆ A₂) (hA₂ : A₂ ⊆ cfAlphabet)
    {n : ℕ} {B : ℝ} (hB : 1 ≤ B) (hnB : n ≠ 1 ∨ 1 < B) :
    wangWuStageExp A₁ n B ≤ wangWuStageExp A₂ n B :=
  le_csInf (nonempty_stageExpSet hA₂ hB hnB) fun ρ hρ ↦
    wangWuStageExp_le_of_wangWuPressureSum_le_one hρ.1
      ((wangWuPressureSum_mono_alphabet hA n B ρ).trans hρ.2)
theorem wangWuStageExp_anti_B {A : Set ℕ} (hA : A ⊆ cfAlphabet) {n : ℕ}
    {B₁ B₂ : ℝ} (hB₁ : 1 ≤ B₁) (hB : B₁ ≤ B₂) (hnB₁ : n ≠ 1 ∨ 1 < B₁) :
    wangWuStageExp A n B₂ ≤ wangWuStageExp A n B₁ :=
  le_csInf (nonempty_stageExpSet hA hB₁ hnB₁) fun _ hρ ↦
    wangWuStageExp_le_of_wangWuPressureSum_le_one hρ.1
      ((wangWuPressureSum_anti_B hA n (zero_lt_one.trans_le hB₁) hB hρ.1).trans hρ.2)

/-- Exact unit pressure equation `wangWuPressureSum A n B (wangWuStageExp A n B) = 1` for finite
nonempty `A ⊆ cfAlphabet`, `1 ≤ B`, and `n ≠ 1 ∨ 1 < B`. -/
theorem wangWuPressureSum_wangWuStageExp_eq_one {A : Set ℕ} (hA : A ⊆ cfAlphabet)
    (hfin : A.Finite) (hne : A.Nonempty) {n : ℕ} {B : ℝ} (hB : 1 ≤ B) (hnB : n ≠ 1 ∨ 1 < B) :
    wangWuPressureSum A n B (wangWuStageExp A n B) = 1 := by
  refine le_antisymm (wangWuPressureSum_wangWuStageExp_le_one hA hB hnB) ?_
  by_contra hlt; have hlt' : wangWuPressureSum A n B (wangWuStageExp A n B) < 1 := not_le.mp hlt
  have hzero_ge : 1 ≤ wangWuPressureSum A n B 0 := by
    obtain ⟨σ₀, hσ₀⟩ := nonempty_cfTupleSet hne n
    exact (wangWuPressureTerm_zero_rho B n σ₀).symm.trans_le
      (le_tsum (fun σ : cfTupleSet A n ↦ wangWuPressureTerm B n 0 σ.1) ⟨σ₀, hσ₀⟩)
  have hs_pos : 0 < wangWuStageExp A n B :=
    lt_of_le_of_ne (wangWuStageExp_nonneg A n B) fun h0 ↦ not_le_of_gt (h0 ▸ hlt') hzero_ge
  have hcont : Continuous (fun ρ ↦ wangWuPressureSum A n B ρ) := by
    simpa only [show (fun ρ ↦ wangWuPressureSum A n B ρ) =
        fun ρ ↦ ∑ σ ∈ (finite_cfTupleSet hfin n).toFinset, wangWuPressureTerm B n ρ σ from
      funext fun ρ ↦ wangWuPressureSum_eq_sum_of_finite hfin n B ρ] using
      continuous_finsetSum _ fun σ hσ ↦ continuous_wangWuPressureTerm (zero_lt_one.trans_le hB)
        fun j _ _ ↦ one_le_of_mem_cfTupleSet hA ((finite_cfTupleSet hfin n).mem_toFinset.mp hσ) j
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hcont)
    (wangWuStageExp A n B) hlt'
  let ρ' := max 0 (wangWuStageExp A n B - δ / 2)
  have hρ'_lt : ρ' < wangWuStageExp A n B := max_lt hs_pos (by linarith)
  have hdist : dist ρ' (wangWuStageExp A n B) < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith [le_max_right 0 (wangWuStageExp A n B - δ / 2)]⟩
  linarith [wangWuStageExp_le_of_wangWuPressureSum_le_one (le_max_left _ _) (hball hdist).le]

private lemma wangWuPressureSum_trunc_one_stage_one (B ρ : ℝ) :
    wangWuPressureSum (cfTruncAlphabet 1) 1 B ρ = wangWuPressureTerm B 1 ρ (singleCFDigit 1) := by
  rw [wangWuPressureSum_eq_sum_of_finite (finite_cfTruncAlphabet 1)]
  have hfin_eq : (finite_cfTupleSet (finite_cfTruncAlphabet 1) 1).toFinset = {singleCFDigit 1} := by
    ext σ; simp only [Set.Finite.mem_toFinset, mem_cfTupleSet_iff, Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ ↦ funext fun k ↦ ?_, fun h ↦ by
      subst h; exact mem_cfTupleSet_iff.mp
        (singleCFDigit_mem_cfTupleSet (mem_cfTruncAlphabet_iff.mpr ⟨le_rfl, le_rfl⟩))⟩
    by_cases hk : k = 1
    · subst hk; have hmem := mem_cfTruncAlphabet_iff.mp (h2 1 (by simp))
      simp only [singleCFDigit_one]; omega
    · rw [h1 k (by omega), singleCFDigit_of_ne hk]
  rw [hfin_eq, Finset.sum_singleton]

/-- Exact unit pressure equation on `cfTruncAlphabet M` for `1 ≤ M`, `1 ≤ B`, and
`M = 1 ∨ n ≠ 1 ∨ 1 < B`. -/
theorem wangWuPressureSum_cfTruncAlphabet_eq_one {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    {B : ℝ} (hB : 1 ≤ B) (h : M = 1 ∨ n ≠ 1 ∨ 1 < B) :
    wangWuPressureSum (cfTruncAlphabet M) n B (wangWuStageExp (cfTruncAlphabet M) n B) = 1 := by
  rcases h with rfl | hnB
  · rcases eq_or_ne n 1 with rfl | hn1
    · rcases eq_or_lt_of_le hB with rfl | hB1
      · rw [wangWuPressureSum_trunc_one_stage_one]; simp [wangWuPressureTerm_def]
      · exact wangWuPressureSum_wangWuStageExp_eq_one (cfTruncAlphabet_subset_cfAlphabet 1)
          (finite_cfTruncAlphabet 1) (nonempty_cfTruncAlphabet le_rfl) hB (Or.inr hB1)
    · exact wangWuPressureSum_wangWuStageExp_eq_one (cfTruncAlphabet_subset_cfAlphabet 1)
        (finite_cfTruncAlphabet 1) (nonempty_cfTruncAlphabet le_rfl) hB (Or.inl hn1)
  · exact wangWuPressureSum_wangWuStageExp_eq_one (cfTruncAlphabet_subset_cfAlphabet M)
      (finite_cfTruncAlphabet M) (nonempty_cfTruncAlphabet hM) hB hnB

end StageExponent

/-! ### Asymptotic Critical Exponents, Uniform Rate, and Truncation Convergence -/

section AsymptoticExponents
/-- Asymptotic Wang--Wu critical exponent `s_B(A) = liminf_{n → ∞} wangWuStageExp A n B`. -/
noncomputable def wangWuExp (A : Set ℕ) (B : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ wangWuStageExp A n B) Filter.atTop
/-- Truncated-alphabet Wang--Wu critical exponent `wangWuExp (cfTruncAlphabet M) B`. -/
noncomputable def wangWuTruncExp (M : ℕ) (B : ℝ) : ℝ := wangWuExp (cfTruncAlphabet M) B
/-- Full-alphabet Wang--Wu critical exponent `wangWuExp cfAlphabet B`. -/
noncomputable def wangWuFullExp (B : ℝ) : ℝ := wangWuExp cfAlphabet B
/-- Fang--Ma--Song exponential-growth dimension `S(α) = wangWuFullExp (Real.exp α)`. -/
noncomputable def expGrowthDim (α : ℝ) : ℝ := wangWuFullExp (Real.exp α)
theorem wangWuExp_def (A : Set ℕ) (B : ℝ) :
    wangWuExp A B = Filter.liminf (fun n : ℕ ↦ wangWuStageExp A n B) Filter.atTop := by rfl
theorem wangWuTruncExp_def (M : ℕ) (B : ℝ) :
    wangWuTruncExp M B = wangWuExp (cfTruncAlphabet M) B := by rfl
theorem wangWuFullExp_def (B : ℝ) : wangWuFullExp B = wangWuExp cfAlphabet B := by rfl
theorem expGrowthDim_def (α : ℝ) : expGrowthDim α = wangWuFullExp (Real.exp α) := by rfl
private lemma exists_two_le_five_div_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℕ, 2 ≤ p ∧ 5 / (p : ℝ) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (5 / δ)
  refine ⟨max n 2, le_max_right n 2, ?_⟩
  have hp : (0 : ℝ) < (max n 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h1 : 5 / δ < ((max n 2 : ℕ) : ℝ) := hn.trans_le (Nat.cast_le.mpr (le_max_left n 2))
  rw [div_lt_iff₀ hp]; linarith [(div_lt_iff₀ hδ).mp h1]
private lemma abs_sub_le_three (a b x y : ℝ) : |a - b| ≤ |x - a| + |x - y| + |y - b| := by
  have h1 := abs_sub_le a x b; have h2 := abs_sub_le x y b; rw [abs_sub_comm a x] at h1; linarith

/-- Subadditive-maximum inequality for stage critical exponents:
`wangWuStageExp A (n + k) B ≤ max (wangWuStageExp A n B) (wangWuStageExp A k B)`. -/
theorem wangWuStageExp_add_le_max {A : Set ℕ} (hA : A ⊆ cfAlphabet) {n k : ℕ}
    {B : ℝ} (hB : 1 ≤ B) (hnB : n ≠ 1 ∨ 1 < B) (hkB : k ≠ 1 ∨ 1 < B) :
    wangWuStageExp A (n + k) B ≤ max (wangWuStageExp A n B) (wangWuStageExp A k B) := by
  let m := max (wangWuStageExp A n B) (wangWuStageExp A k B)
  have hm0 : 0 ≤ m := (wangWuStageExp_nonneg A n B).trans (le_max_left _ _)
  have hfn : wangWuPressureSum A n B m ≤ 1 :=
    (wangWuPressureSum_anti_rho hA n hB (le_max_left _ _)).trans
      (wangWuPressureSum_wangWuStageExp_le_one hA hB hnB)
  have hfk : wangWuPressureSum A k B m ≤ 1 :=
    (wangWuPressureSum_anti_rho hA k hB (le_max_right _ _)).trans
      (wangWuPressureSum_wangWuStageExp_le_one hA hB hkB)
  exact wangWuStageExp_le_of_wangWuPressureSum_le_one hm0 <|
    (wangWuPressureSum_add_le hA n k (zero_lt_one.trans_le hB) hm0).trans
      ((mul_le_mul' hfn hfk).trans_eq (mul_one 1))

private lemma wangWuStageExp_mul_le {A : Set ℕ} (hA : A ⊆ cfAlphabet) {r : ℕ} (hr : 1 ≤ r)
    {n : ℕ} {B : ℝ} (hB : 1 ≤ B) (hnB : n ≠ 1 ∨ 1 < B) :
    wangWuStageExp A (r * n) B ≤ wangWuStageExp A n B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  induction m with
  | zero => simp
  | succ m ih =>
    have hrm : (m + 1) * n ≠ 1 ∨ 1 < B :=
      hnB.imp (fun hn1 hmul ↦ hn1 (Nat.eq_one_of_mul_eq_one_left hmul)) id
    rw [show (m + 1 + 1) * n = (m + 1) * n + n by ring]
    exact (wangWuStageExp_add_le_max hA hB hrm hnB).trans (max_le (ih (by omega)) le_rfl)

private lemma wangWuPressureSum_pow_le_four_rpow_mul {A : Set ℕ} (hA : A ⊆ cfAlphabet)
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {B ρ : ℝ} (hB : 0 < B) (hρ : 0 ≤ ρ) :
    (wangWuPressureSum A n B ρ) ^ r ≤
      (ENNReal.ofReal ((4 : ℝ) ^ ρ)) ^ (r - 1) * wangWuPressureSum A (r * n) B ρ := by
  have hcancel : ENNReal.ofReal ((4 : ℝ) ^ ρ) * ENNReal.ofReal ((4 : ℝ) ^ (-ρ)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' : (wangWuPressureSum A n B ρ) ^ (m + 1) ≤
        (ENNReal.ofReal ((4 : ℝ) ^ ρ)) ^ m * wangWuPressureSum A ((m + 1) * n) B ρ := by
      simpa using ih (by omega)
    rw [Nat.succ_mul (m + 1) n, Nat.succ_sub_one, pow_succ (wangWuPressureSum A n B ρ) (m + 1),
      pow_succ (ENNReal.ofReal ((4 : ℝ) ^ ρ)) m]
    calc (wangWuPressureSum A n B ρ) ^ (m + 1) * wangWuPressureSum A n B ρ
        ≤ ((ENNReal.ofReal ((4 : ℝ) ^ ρ)) ^ m * wangWuPressureSum A ((m + 1) * n) B ρ) *
            wangWuPressureSum A n B ρ := mul_le_mul_left ih' _
      _ = (ENNReal.ofReal ((4 : ℝ) ^ ρ)) ^ m *
            ((ENNReal.ofReal ((4 : ℝ) ^ ρ) * ENNReal.ofReal ((4 : ℝ) ^ (-ρ))) *
              wangWuPressureSum A ((m + 1) * n) B ρ * wangWuPressureSum A n B ρ) := by
            rw [hcancel, one_mul]; ring
      _ = (ENNReal.ofReal ((4 : ℝ) ^ ρ)) ^ m * ENNReal.ofReal ((4 : ℝ) ^ ρ) *
            (ENNReal.ofReal ((4 : ℝ) ^ (-ρ)) *
              wangWuPressureSum A ((m + 1) * n) B ρ * wangWuPressureSum A n B ρ) := by ring
      _ ≤ (ENNReal.ofReal ((4 : ℝ) ^ ρ)) ^ m * ENNReal.ofReal ((4 : ℝ) ^ ρ) *
            wangWuPressureSum A ((m + 1) * n + n) B ρ :=
          mul_le_mul_right (wangWuPressureSum_add_ge_four_rpow hA ((m + 1) * n) n hB hρ) _

private lemma wangWuStageExp_le_wangWuStageExp_mul_add {A : Set ℕ} (hA : A ⊆ cfAlphabet)
    {r p : ℕ} (hr : 1 ≤ r) (hp : 2 ≤ p) {B : ℝ} (hB : 1 ≤ B) :
    wangWuStageExp A p B ≤ wangWuStageExp A (r * p) B + 5 / (p : ℝ) := by
  have hrp2 : 2 ≤ r * p := le_trans hp (Nat.le_mul_of_pos_left p hr)
  let s := wangWuStageExp A (r * p) B; have hs0 : 0 ≤ s := wangWuStageExp_nonneg A (r * p) B
  have hs32 : s ≤ 3 / 2 := wangWuStageExp_le_of_wangWuPressureSum_le_one (by norm_num) <| by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
    refine wangWuPressureSum_add_eps_le_one_of_two_pow hA (k := 1) hB (by norm_num)
      (by simpa using wangWuPressureSum_one_le_two hA (r * p) hB) ?_
    have h2 : (2 : ℝ) ≤ ((2 * (r * p / 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ 2 * (r * p / 2))
    rw [Nat.cast_one]; linarith
  have h4s_le_8 : ENNReal.ofReal ((4 : ℝ) ^ s) ≤ (2 : ENNReal) ^ 3 := by
    have hreal : (4 : ℝ) ^ s ≤ 8 := calc
      (4 : ℝ) ^ s ≤ (4 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs32
      _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by norm_num
      _ = 8 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num]
    exact ENNReal.ofReal_le_ofReal hreal
  have hpow : (wangWuPressureSum A p B s) ^ r ≤ ((2 : ENNReal) ^ 3) ^ r := calc
    (wangWuPressureSum A p B s) ^ r
      ≤ (ENNReal.ofReal ((4 : ℝ) ^ s)) ^ (r - 1) * wangWuPressureSum A (r * p) B s :=
        wangWuPressureSum_pow_le_four_rpow_mul hA hr p (zero_lt_one.trans_le hB) hs0
    _ ≤ ((2 : ENNReal) ^ 3) ^ (r - 1) * 1 :=
        mul_le_mul' (pow_le_pow_left' h4s_le_8 (r - 1))
          (wangWuPressureSum_wangWuStageExp_le_one hA hB (Or.inl (by omega)))
    _ ≤ ((2 : ENNReal) ^ 3) ^ r := by
        rw [mul_one]; exact pow_le_pow_right' (by norm_num) (Nat.sub_le r 1)
  have hle8 : wangWuPressureSum A p B s ≤ (2 : ENNReal) ^ 3 := by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hinv := ENNReal.rpow_le_rpow hpow (inv_pos.mpr hr_pos).le
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hinv
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  refine wangWuStageExp_le_of_wangWuPressureSum_le_one (by positivity)
    (wangWuPressureSum_add_eps_le_one_of_two_pow hA (k := 3) hB (by positivity) hle8 ?_)
  rw [mul_div_assoc', le_div_iff₀ hp_pos]
  exact_mod_cast (by omega : 3 * p ≤ 2 * (p / 2) * 5)

private lemma exists_ge_and_limsup_le_stageExp {A : Set ℕ} (hA : A ⊆ cfAlphabet)
    {B : ℝ} (hB : 1 ≤ B) (N : ℕ) :
    ∃ n ≥ max N 2, limsup (fun m ↦ wangWuStageExp A m B) atTop ≤ wangWuStageExp A n B := by
  let N₀ := max N 2; have hN₀ : 2 ≤ N₀ := le_max_right N 2
  have hne : (Finset.Ico N₀ (2 * N₀)).Nonempty := Finset.nonempty_Ico.mpr (by omega)
  let M := (Finset.Ico N₀ (2 * N₀)).sup' hne fun m ↦ wangWuStageExp A m B
  have hev : ∀ᶠ n in atTop, wangWuStageExp A n B ≤ M := by
    refine eventually_atTop.mpr ⟨2 * N₀, fun n hn ↦ ?_⟩
    have hk : 2 ≤ n / N₀ := (Nat.le_div_iff_mul_le (by omega)).mpr hn
    have hn_eq : n = (n / N₀ - 1) * N₀ + 1 * (N₀ + n % N₀) := by
      have hdiv := Nat.div_add_mod n N₀
      have hk1 : (n / N₀ - 1) * N₀ + N₀ = N₀ * (n / N₀) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega), mul_comm]
      omega
    have hstep : wangWuStageExp A n B ≤
        max (wangWuStageExp A N₀ B) (wangWuStageExp A (N₀ + n % N₀) B) := by
      nth_rw 1 [hn_eq]
      exact (wangWuStageExp_add_le_max hA hB
        (Or.inl (by
          have : 2 ≤ (n / N₀ - 1) * N₀ := le_trans hN₀ (Nat.le_mul_of_pos_left N₀ (by omega))
          omega))
        (Or.inl (by omega))).trans
        (max_le_max (wangWuStageExp_mul_le hA (by omega) hB (Or.inl (by omega)))
          (wangWuStageExp_mul_le hA le_rfl hB (Or.inl (by omega))))
    exact hstep.trans (max_le
      (Finset.le_sup' (fun m ↦ wangWuStageExp A m B) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
      (Finset.le_sup' (fun m ↦ wangWuStageExp A m B)
        (Finset.mem_Ico.mpr ⟨by omega, by have := Nat.mod_lt n (by omega : 0 < N₀); omega⟩)))
  have hlimsup_le : limsup (fun m ↦ wangWuStageExp A m B) atTop ≤ M :=
    limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n ↦ wangWuStageExp_nonneg A n B) hev
  obtain ⟨n, hn_mem, hn_eq⟩ := Finset.exists_mem_eq_sup' hne fun m ↦ wangWuStageExp A m B
  exact ⟨n, (Finset.mem_Ico.mp hn_mem).1, hn_eq ▸ hlimsup_le⟩

private lemma limsup_le_wangWuStageExp {A : Set ℕ} (hA : A ⊆ cfAlphabet)
    {r : ℕ} (hr : 1 ≤ r) {B : ℝ} (hB : 1 ≤ B) (hrB : r ≠ 1 ∨ 1 < B) :
    limsup (fun m ↦ wangWuStageExp A m B) atTop ≤ wangWuStageExp A r B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨p₀, hp₀2, hp₀_lt⟩ := exists_two_le_five_div_lt hε
  obtain ⟨p, hp_ge, hp_limsup⟩ := exists_ge_and_limsup_le_stageExp hA hB p₀
  have hp2 : 2 ≤ p := le_trans (le_max_right p₀ 2) hp_ge
  have h5_le : 5 / (p : ℝ) ≤ ε :=
    (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr (le_trans (le_max_left p₀ 2) hp_ge))).trans hp₀_lt.le
  calc limsup (fun m ↦ wangWuStageExp A m B) atTop
      ≤ wangWuStageExp A p B := hp_limsup
    _ ≤ wangWuStageExp A (r * p) B + 5 / (p : ℝ) :=
        wangWuStageExp_le_wangWuStageExp_mul_add hA hr hp2 hB
    _ ≤ wangWuStageExp A r B + ε := by
        rw [mul_comm]; exact add_le_add (wangWuStageExp_mul_le hA (by omega : 1 ≤ p) hB hrB) h5_le

private lemma tendsto_wangWuStageExp_limsup {A : Set ℕ} (hA : A ⊆ cfAlphabet) {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (fun n ↦ wangWuStageExp A n B) atTop
      (𝓝 (limsup (fun m ↦ wangWuStageExp A m B) atTop)) := by
  have hbdd_up : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ wangWuStageExp A n B) :=
    isBoundedUnder_of_eventually_le (a := (2 : ℝ))
      (eventually_atTop.mpr ⟨2, fun n hn ↦ (wangWuStageExp_le_one_add_inv hA hn hB).trans <| by
        have h1 : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
        linarith [div_le_one_of_le₀ h1 (by linarith)]⟩)
  have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ wangWuStageExp A n B) :=
    isBoundedUnder_of ⟨0, fun n ↦ wangWuStageExp_nonneg A n B⟩
  exact tendsto_of_le_liminf_of_limsup_le
    (le_liminf_of_le hbdd_up.isCoboundedUnder_ge
      (eventually_atTop.mpr ⟨2, fun _ hn ↦
        limsup_le_wangWuStageExp hA (by omega) hB (Or.inl (by omega))⟩))
    le_rfl hbdd_up hbdd_lo

/-- Convergence of stage critical exponents `wangWuStageExp A n B → wangWuExp A B` as `n → ∞`
for every `A ⊆ cfAlphabet` and `1 ≤ B`. -/
theorem tendsto_wangWuStageExp {A : Set ℕ} (hA : A ⊆ cfAlphabet) {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (fun n ↦ wangWuStageExp A n B) atTop (𝓝 (wangWuExp A B)) := by
  have ht := tendsto_wangWuStageExp_limsup hA hB; rwa [wangWuExp_def, ht.liminf_eq]
/-- Every stage critical exponent (`1 ≤ r` with `r ≠ 1 ∨ 1 < B`) dominates `wangWuExp A B`. -/
theorem wangWuExp_le_wangWuStageExp {A : Set ℕ} (hA : A ⊆ cfAlphabet) {r : ℕ} (hr : 1 ≤ r)
    {B : ℝ} (hB : 1 ≤ B) (hrB : r ≠ 1 ∨ 1 < B) :
    wangWuExp A B ≤ wangWuStageExp A r B := by
  rw [wangWuExp_def, (tendsto_wangWuStageExp_limsup hA hB).liminf_eq]
  exact limsup_le_wangWuStageExp hA hr hB hrB
/-- Uniform quantitative stage error bound `|wangWuStageExp A p B - wangWuExp A B| ≤ 5 / p`
for every `A ⊆ cfAlphabet`, `2 ≤ p`, and `1 ≤ B`. -/
theorem abs_wangWuStageExp_sub_wangWuExp_le {A : Set ℕ} (hA : A ⊆ cfAlphabet)
    {p : ℕ} (hp : 2 ≤ p) {B : ℝ} (hB : 1 ≤ B) :
    |wangWuStageExp A p B - wangWuExp A B| ≤ 5 / (p : ℝ) := by
  have hmul : Tendsto (fun r : ℕ ↦ r * p) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_right p h)
      fun b ↦ ⟨b, le_mul_of_one_le_right (Nat.zero_le b) (by omega)⟩
  have hup : wangWuStageExp A p B ≤ wangWuExp A B + 5 / (p : ℝ) :=
    ge_of_tendsto (((tendsto_wangWuStageExp hA hB).comp hmul).add tendsto_const_nhds)
      (eventually_atTop.mpr ⟨1, fun _ hr ↦ wangWuStageExp_le_wangWuStageExp_mul_add hA hr hp hB⟩)
  have hlo : wangWuExp A B ≤ wangWuStageExp A p B :=
    wangWuExp_le_wangWuStageExp hA (by omega) hB (Or.inl (by omega))
  exact abs_le.mpr ⟨by linarith [(by positivity : (0 : ℝ) ≤ 5 / (p : ℝ))], by linarith⟩
/-- Nonnegativity `0 ≤ wangWuExp A B` for `A ⊆ cfAlphabet` and `1 ≤ B`. -/
theorem wangWuExp_nonneg {A : Set ℕ} (hA : A ⊆ cfAlphabet) {B : ℝ} (hB : 1 ≤ B) :
    0 ≤ wangWuExp A B :=
  ge_of_tendsto' (tendsto_wangWuStageExp hA hB) fun n ↦ wangWuStageExp_nonneg A n B
/-- Sharp upper bound `wangWuExp A B ≤ 1` for every `A ⊆ cfAlphabet` and `1 ≤ B`. -/
theorem wangWuExp_le_one {A : Set ℕ} (hA : A ⊆ cfAlphabet) {B : ℝ} (hB : 1 ≤ B) :
    wangWuExp A B ≤ 1 := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) := by
    refine tendsto_const_nhds.add ?_
    rw [← tendsto_add_atTop_iff_nat 2,
      show (fun n : ℕ ↦ 1 / ((n + 2 - 1 : ℕ) : ℝ)) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) by ext n; simp]
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  rw [add_zero] at hinv
  exact le_of_tendsto_of_tendsto (tendsto_wangWuStageExp hA hB) hinv
    (eventually_atTop.mpr ⟨2, fun _ hn ↦ wangWuStageExp_le_one_add_inv hA hn hB⟩)
/-- Monotonicity of `wangWuExp` in the digit alphabet `A`. -/
theorem wangWuExp_mono_alphabet {A₁ A₂ : Set ℕ} (hA : A₁ ⊆ A₂) (hA₂ : A₂ ⊆ cfAlphabet)
    {B : ℝ} (hB : 1 ≤ B) : wangWuExp A₁ B ≤ wangWuExp A₂ B :=
  le_of_tendsto_of_tendsto (tendsto_wangWuStageExp (hA.trans hA₂) hB)
    (tendsto_wangWuStageExp hA₂ hB)
    (eventually_atTop.mpr ⟨2, fun _ hn ↦
      wangWuStageExp_mono_alphabet hA hA₂ hB (Or.inl (by omega))⟩)
/-- Antitonicity of `B ↦ wangWuExp A B` on `[1, ∞)`. -/
theorem wangWuExp_anti_B {A : Set ℕ} (hA : A ⊆ cfAlphabet) {B₁ B₂ : ℝ}
    (hB₁ : 1 ≤ B₁) (hB : B₁ ≤ B₂) : wangWuExp A B₂ ≤ wangWuExp A B₁ :=
  le_of_tendsto_of_tendsto (tendsto_wangWuStageExp hA (hB₁.trans hB))
    (tendsto_wangWuStageExp hA hB₁)
    (eventually_atTop.mpr ⟨2, fun _ hn ↦ wangWuStageExp_anti_B hA hB₁ hB (Or.inl (by omega))⟩)
theorem wangWuTruncExp_mono {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) {B : ℝ} (hB : 1 ≤ B) :
    wangWuTruncExp M₁ B ≤ wangWuTruncExp M₂ B :=
  wangWuExp_mono_alphabet (cfTruncAlphabet_mono hM) (cfTruncAlphabet_subset_cfAlphabet M₂) hB
theorem wangWuTruncExp_le_wangWuFullExp (M : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    wangWuTruncExp M B ≤ wangWuFullExp B :=
  wangWuExp_mono_alphabet (cfTruncAlphabet_subset_cfAlphabet M) Subset.rfl hB

/-- Truncation approximation: `wangWuTruncExp M B → wangWuFullExp B` as `M → ∞` for `1 ≤ B`. -/
theorem tendsto_wangWuTruncExp {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (fun M : ℕ ↦ wangWuTruncExp M B) atTop (𝓝 (wangWuFullExp B)) := by
  have hstage : ∀ p ≥ 2, Tendsto (fun M ↦ wangWuStageExp (cfTruncAlphabet M) p B) atTop
      (𝓝 (wangWuStageExp cfAlphabet p B)) := fun p hp ↦ by
    rw [tendsto_order]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ Eventually.of_forall fun M ↦
      (wangWuStageExp_mono_alphabet (cfTruncAlphabet_subset_cfAlphabet M) Subset.rfl hB
        (Or.inl (by omega))).trans_lt hr⟩
    by_cases hr0 : r < 0
    · exact Eventually.of_forall fun M ↦ hr0.trans_le (wangWuStageExp_nonneg _ p B)
    · have hgt : 1 < wangWuPressureSum cfAlphabet p B r := by
        by_contra hle
        linarith [wangWuStageExp_le_of_wangWuPressureSum_le_one (not_lt.mp hr0) (not_lt.mp hle)]
      rw [wangWuPressureSum_cfAlphabet_eq_iSup_trunc, lt_iSup_iff] at hgt
      obtain ⟨M₀, hM₀⟩ := hgt
      exact eventually_atTop.mpr ⟨M₀, fun M hM ↦ lt_wangWuStageExp_of_one_lt_wangWuPressureSum
        (cfTruncAlphabet_subset_cfAlphabet M) hB (Or.inl (by omega))
        (hM₀.trans_le (wangWuPressureSum_mono_alphabet (cfTruncAlphabet_mono hM) p B r))⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨p₀, hp2, hp₀_lt⟩ := exists_two_le_five_div_lt (show 0 < ε / 3 by linarith)
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp (hstage p₀ hp2)) (ε / 3) (by linarith)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rw [Real.dist_eq, wangWuTruncExp_def, wangWuFullExp_def]
  have h1 := abs_wangWuStageExp_sub_wangWuExp_le (cfTruncAlphabet_subset_cfAlphabet M) hp2 hB
  have h2 : |wangWuStageExp (cfTruncAlphabet M) p₀ B - wangWuStageExp cfAlphabet p₀ B| < ε / 3 := by
    simpa [Real.dist_eq] using hM₀ M hM
  have h3 := abs_wangWuStageExp_sub_wangWuExp_le Subset.rfl hp2 hB
  linarith [abs_sub_le_three (wangWuExp (cfTruncAlphabet M) B) (wangWuExp cfAlphabet B)
    (wangWuStageExp (cfTruncAlphabet M) p₀ B) (wangWuStageExp cfAlphabet p₀ B)]

/-- Supremum formula `wangWuFullExp B = ⨆ M : ℕ, wangWuTruncExp M B` for `1 ≤ B`. -/
theorem wangWuFullExp_eq_iSup_wangWuTruncExp {B : ℝ} (hB : 1 ≤ B) :
    wangWuFullExp B = ⨆ M : ℕ, wangWuTruncExp M B :=
  tendsto_nhds_unique (tendsto_wangWuTruncExp hB)
    (tendsto_atTop_ciSup (fun _ _ h ↦ wangWuTruncExp_mono h hB)
      ⟨wangWuFullExp B, by rintro _ ⟨M, rfl⟩; exact wangWuTruncExp_le_wangWuFullExp M hB⟩)

end AsymptoticExponents

/-! ### Continuity, Exact Boundary Values, Strict `(1 / 2, 1)` Bounds, and Limits -/

section RegularityBoundsAndLimits

private lemma wangWuExp_le_add_of_pow_le {A : Set ℕ} (hA : A ⊆ cfAlphabet)
    {B₀ B ε : ℝ} (hB₀ : 1 < B₀) (hBB₀ : B₀ ≤ B) (hε : 0 ≤ ε) (hpow : B ≤ B₀ ^ (1 + ε)) :
    wangWuExp A B₀ ≤ wangWuExp A B + ε := by
  have hB₀_pos : 0 < B₀ := zero_lt_one.trans hB₀
  have hB1 : 1 < B := hB₀.trans_le hBB₀; have hB_pos : 0 < B := zero_lt_one.trans hB1
  have hstage : ∀ n : ℕ, wangWuStageExp A n B₀ ≤ (1 + ε) * wangWuStageExp A n B := fun n ↦ by
    let ρ := wangWuStageExp A n B; let ρ' := (1 + ε) * ρ
    have hρ0 : 0 ≤ ρ := wangWuStageExp_nonneg A n B
    have hpow_rho : B ^ ρ ≤ B₀ ^ ρ' :=
      (Real.rpow_le_rpow hB_pos.le hpow hρ0).trans_eq (Real.rpow_mul hB₀_pos.le (1 + ε) ρ).symm
    have hpow_n : (B ^ n) ^ ρ ≤ (B₀ ^ n) ^ ρ' := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le, mul_comm (n : ℝ) ρ,
        Real.rpow_mul hB_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hB₀_pos.le,
        mul_comm (n : ℝ) ρ', Real.rpow_mul hB₀_pos.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hpow_rho (Nat.cast_nonneg n)
    have hinv : (B₀ ^ n) ^ (-ρ') ≤ (B ^ n) ^ (-ρ) := by
      rw [Real.rpow_neg (pow_nonneg hB₀_pos.le n), Real.rpow_neg (pow_nonneg hB_pos.le n)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (pow_pos hB_pos n) ρ) hpow_n
    have hsum : wangWuPressureSum A n B₀ ρ' ≤ 1 := calc
      wangWuPressureSum A n B₀ ρ'
        = ENNReal.ofReal ((B₀ ^ n) ^ (-ρ')) * wangWuPressureSum A n 1 ρ' :=
          wangWuPressureSum_scale_B A n hB₀_pos ρ'
      _ ≤ ENNReal.ofReal ((B ^ n) ^ (-ρ)) * wangWuPressureSum A n 1 ρ :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hinv)
            (wangWuPressureSum_anti_rho hA n le_rfl (by dsimp [ρ']; nlinarith))
      _ = wangWuPressureSum A n B ρ := (wangWuPressureSum_scale_B A n hB_pos ρ).symm
      _ ≤ 1 := wangWuPressureSum_wangWuStageExp_le_one hA hB1.le (Or.inr hB1)
    exact wangWuStageExp_le_of_wangWuPressureSum_le_one (mul_nonneg (by linarith) hρ0) hsum
  have hmul : wangWuExp A B₀ ≤ (1 + ε) * wangWuExp A B :=
    le_of_tendsto_of_tendsto' (tendsto_wangWuStageExp hA hB₀.le)
      ((tendsto_wangWuStageExp hA hB1.le).const_mul (1 + ε)) hstage
  nlinarith [wangWuExp_le_one hA hB1.le]

private lemma continuousOn_Ioi_wangWuExp {A : Set ℕ} (hA : A ⊆ cfAlphabet) :
    ContinuousOn (wangWuExp A) (Set.Ioi 1) := by
  rw [Metric.continuousOn_iff]; intro B₀ hB₀ ε hε
  have h1 : B₀ < B₀ ^ (1 + ε / 2) := by
    nth_rw 1 [← Real.rpow_one B₀]; exact Real.rpow_lt_rpow_of_exponent_lt hB₀ (by linarith)
  have hopen : IsOpen {x : ℝ | 1 < x ∧ B₀ < x ^ (1 + ε / 2)} :=
    isOpen_Ioi.inter (isOpen_Ioi.preimage
      (Continuous.rpow continuous_id continuous_const fun _ ↦ Or.inr (by linarith)))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen B₀ ⟨hB₀, h1⟩
  let δ := min (r / 2) ((B₀ ^ (1 + ε / 2) - B₀) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hmem := hr_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hpow_add : B₀ + δ ≤ B₀ ^ (1 + ε / 2) := by
    linarith [min_le_right (r / 2) ((B₀ ^ (1 + ε / 2) - B₀) / 2)]
  refine ⟨δ, hδ_pos, fun B hB hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hupper : wangWuExp A B ≤ wangWuExp A B₀ + ε / 2 :=
    (wangWuExp_anti_B hA hmem.1.le (by linarith [(abs_lt.mp hdist).1])).trans
      (wangWuExp_le_add_of_pow_le hA hmem.1 (by linarith) (by linarith) hmem.2.le)
  have hlower : wangWuExp A B₀ ≤ wangWuExp A B + ε / 2 := by
    have h1' := wangWuExp_le_add_of_pow_le hA hB₀ (by linarith : B₀ ≤ B₀ + δ) (by linarith) hpow_add
    have h2' := wangWuExp_anti_B hA (Set.mem_Ioi.mp hB).le
      (by linarith [(abs_lt.mp hdist).2] : B ≤ B₀ + δ)
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma continuousWithinAt_Ici_one_wangWuExp {A : Set ℕ} (hA : A ⊆ cfAlphabet) :
    ContinuousWithinAt (wangWuExp A) (Set.Ici 1) 1 := by
  have hstage : ∀ n ≥ 2, ContinuousWithinAt (fun B ↦ wangWuStageExp A n B) (Set.Ici 1) 1 := by
    intro n hn; have hn1 : n ≠ 1 := by omega
    rw [ContinuousWithinAt, tendsto_order]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · by_cases hr0 : r < 0
      · exact Eventually.of_forall fun B ↦ hr0.trans_le (wangWuStageExp_nonneg A n B)
      · have hgt : 1 < wangWuPressureSum A n 1 r := by
          by_contra hle
          linarith [wangWuStageExp_le_of_wangWuPressureSum_le_one (not_lt.mp hr0) (not_lt.mp hle)]
        by_cases htop : wangWuPressureSum A n 1 r = ⊤
        · filter_upwards [self_mem_nhdsWithin] with B hB
          have hB_pos : 0 < B := zero_lt_one.trans_le hB
          have hsum_top : wangWuPressureSum A n B r = ⊤ := by
            rw [wangWuPressureSum_scale_B A n hB_pos r, htop,
              ENNReal.mul_top (ENNReal.ofReal_pos.mpr
                (Real.rpow_pos_of_pos (pow_pos hB_pos n) _)).ne']
          exact lt_wangWuStageExp_of_one_lt_wangWuPressureSum hA hB (Or.inl hn1)
            (by rw [hsum_top]; exact ENNReal.one_lt_top)
        · have hS_gt : 1 < (wangWuPressureSum A n 1 r).toReal := by
            simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hgt
          have hcont : Tendsto (fun B : ℝ ↦ (B ^ n) ^ (-r) * (wangWuPressureSum A n 1 r).toReal)
              (𝓝 1) (𝓝 ((1 ^ n : ℝ) ^ (-r) * (wangWuPressureSum A n 1 r).toReal)) :=
            ((continuousAt_id.pow n).rpow continuousAt_const (Or.inl (by norm_num))).mul
              tendsto_const_nhds
          simp only [one_pow, Real.one_rpow, one_mul] at hcont
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (hcont.eventually (Ioi_mem_nhds hS_gt))] with B hB hBgt
          have hB_pos : 0 < B := zero_lt_one.trans_le hB
          refine lt_wangWuStageExp_of_one_lt_wangWuPressureSum hA hB (Or.inl hn1) ?_
          rw [wangWuPressureSum_scale_B A n hB_pos r, ← ENNReal.ofReal_toReal htop,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hB_pos.le n) _)]
          simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hBgt)).mpr hBgt
    · filter_upwards [self_mem_nhdsWithin] with B hB
      exact (wangWuStageExp_anti_B hA le_rfl hB (Or.inl hn1)).trans_lt hr
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨p₀, hp2, hp₀_lt⟩ := exists_two_le_five_div_lt (show 0 < ε / 3 by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hstage p₀ hp2) (ε / 3) (by linarith)
  refine ⟨δ, hδ_pos, fun B hB hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := abs_wangWuStageExp_sub_wangWuExp_le hA hp2 hB
  have h2 : |wangWuStageExp A p₀ B - wangWuStageExp A p₀ 1| < ε / 3 := by
    simpa [Real.dist_eq] using hδ hB hdist
  have h3 := abs_wangWuStageExp_sub_wangWuExp_le hA hp2 le_rfl
  have htri := abs_sub_le_three (wangWuExp A B) (wangWuExp A 1)
    (wangWuStageExp A p₀ B) (wangWuStageExp A p₀ 1)
  linarith

/-- Continuity of `B ↦ wangWuExp A B` on `[1, ∞)` for every `A ⊆ cfAlphabet`. -/
theorem continuousOn_wangWuExp {A : Set ℕ} (hA : A ⊆ cfAlphabet) :
    ContinuousOn (wangWuExp A) (Set.Ici 1) := fun _ hx ↦ by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact continuousWithinAt_Ici_one_wangWuExp hA
  · exact ((continuousOn_Ioi_wangWuExp hA).continuousAt (Ioi_mem_nhds hlt)).continuousWithinAt
/-- Continuity of `wangWuFullExp` on `[1, ∞)`. -/
theorem continuousOn_wangWuFullExp : ContinuousOn wangWuFullExp (Set.Ici 1) :=
  continuousOn_wangWuExp Subset.rfl
/-- Continuity of `expGrowthDim` on `[0, ∞)`. -/
theorem continuousOn_expGrowthDim_Ici : ContinuousOn expGrowthDim (Set.Ici 0) :=
  continuousOn_wangWuFullExp.comp Real.continuous_exp.continuousOn fun _ hx ↦ Real.one_le_exp hx
/-- Continuity of `expGrowthDim` on `(0, ∞)`. -/
theorem continuousOn_expGrowthDim : ContinuousOn expGrowthDim (Set.Ioi 0) :=
  continuousOn_expGrowthDim_Ici.mono Set.Ioi_subset_Ici_self
/-- Antitonicity of `wangWuFullExp` on `[1, ∞)`. -/
theorem antitoneOn_wangWuFullExp : AntitoneOn wangWuFullExp (Set.Ici 1) :=
  fun _ hB₁ _ _ hle ↦ wangWuExp_anti_B Subset.rfl hB₁ hle
/-- Antitonicity of `expGrowthDim` on `[0, ∞)`. -/
theorem antitoneOn_expGrowthDim : AntitoneOn expGrowthDim (Set.Ici 0) :=
  fun _ hα₁ _ _ hle ↦ wangWuExp_anti_B Subset.rfl (Real.one_le_exp hα₁) (Real.exp_le_exp.mpr hle)

/-- Exact boundary value `wangWuFullExp 1 = 1`. -/
theorem wangWuFullExp_one : wangWuFullExp 1 = 1 := by
  refine le_antisymm (wangWuExp_le_one Subset.rfl le_rfl)
    (ge_of_tendsto (tendsto_wangWuStageExp Subset.rfl le_rfl)
      (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩))
  refine le_csInf (nonempty_stageExpSet Subset.rfl le_rfl (Or.inl (by omega))) fun ρ ⟨_, hsum⟩ ↦ ?_
  by_contra hlt; have hρ1 : ρ < 1 := not_le.mp hlt
  have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (2 * (1 - ρ)) := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [hρ1])
  have hsum_ge : ENNReal.ofReal ((2 : ℝ) ^ (2 * (1 - ρ))) ≤ wangWuPressureSum cfAlphabet n 1 ρ := by
    have hmul1 : ENNReal.ofReal ((2 : ℝ) ^ (2 * (1 - ρ))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (1 - ρ))) * wangWuPressureSum cfAlphabet n 1 1 := by
      simpa using mul_le_mul_right (wangWuPressureSum_cfAlphabet_one_one_bounds n).1
        (ENNReal.ofReal ((2 : ℝ) ^ (2 * (1 - ρ))))
    refine hmul1.trans ?_
    rw [wangWuPressureSum_def, wangWuPressureSum_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun σ ↦ ?_
    have hq2 : (2 : ℝ) ≤ cfDenSeq σ.1 n := by
      exact_mod_cast hn.trans (le_cfDenSeq fun j _ _ ↦ one_le_of_mem_cfTupleSet Subset.rfl σ.2 j)
    have hq_pos : (0 : ℝ) < cfDenSeq σ.1 n := by linarith
    rw [wangWuPressureTerm_eq_rpow_neg zero_le_one, wangWuPressureTerm_eq_rpow_neg zero_le_one,
      one_pow, one_mul, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (2 : ℝ) ^ (2 * (1 - ρ)) ≤ ((cfDenSeq σ.1 n : ℝ) ^ 2) ^ (1 - ρ) := by
      rw [← Real.rpow_natCast (cfDenSeq σ.1 n : ℝ) 2, ← Real.rpow_mul hq_pos.le]
      simpa [mul_comm] using
        Real.rpow_le_rpow (by norm_num) hq2 (by linarith [hρ1] : 0 ≤ 2 * (1 - ρ))
    refine (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (pow_pos hq_pos 2)]; congr 1; ring
  have h1_lt : (1 : ENNReal) < ENNReal.ofReal ((2 : ℝ) ^ (2 * (1 - ρ))) := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hgt1)).mpr hgt1
  exact not_lt_of_ge hsum (h1_lt.trans_le hsum_ge)
/-- Exact value `expGrowthDim 0 = 1`. -/
theorem expGrowthDim_zero : expGrowthDim 0 = 1 := by
  rw [expGrowthDim_def, Real.exp_zero, wangWuFullExp_one]
/-- Right-hand limit `expGrowthDim α → 1` as `α → 0⁺`. -/
theorem tendsto_expGrowthDim_nhdsWithin_zero :
    Tendsto expGrowthDim (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  rw [← expGrowthDim_zero]
  exact (continuousOn_expGrowthDim_Ici 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).mono_left
    (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- Strict lower bound `1 / 2 < wangWuFullExp B` for every `1 ≤ B`. -/
theorem one_half_lt_wangWuFullExp {B : ℝ} (hB : 1 ≤ B) : 1 / 2 < wangWuFullExp B := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (4 * B))
  let M := max N 2
  have hsum_half : 4 * B < ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ (-(1 : ℝ))) := by
    refine (hN M (le_max_left N 2)).trans_eq ?_
    refine Finset.sum_nbij (· + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
        by dsimp; have := Finset.mem_Icc.mp hm; omega⟩)
      fun i _ ↦ by rw [Real.rpow_neg_one, one_div, Nat.cast_add, Nat.cast_one]
  let g : ℝ → ℝ := fun ρ ↦ (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-2 * ρ)) - (4 * B) ^ ρ
  have hg_cont : Continuous g := by
    refine (continuous_finsetSum _ fun m hm ↦ ?_).sub (Real.continuous_const_rpow (by positivity))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    exact (Real.continuous_const_rpow hm_pos.ne').comp (continuous_const.mul continuous_id)
  have hg_half : 0 < g (1 / 2) := by
    dsimp only [g]
    have h4B : (4 * B) ^ (1 / 2 : ℝ) ≤ 4 * B := by
      nth_rw 2 [← Real.rpow_one (4 * B)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsum_eq : (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-2 * (1 / 2 : ℝ))) =
        ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(1 : ℝ)) := by norm_num
    linarith [hsum_eq]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hg_cont) (1 / 2) hg_half
  let ρ : ℝ := 1 / 2 + min (δ / 2) (1 / 4)
  have hmin_pos : 0 < min (δ / 2) (1 / 4) := lt_min (half_pos hδ_pos) (by norm_num)
  have hρ_gt : 1 / 2 < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := by linarith
  have hg_ρ : 0 < g ρ := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, show ρ - 1 / 2 = min (δ / 2) (1 / 4) by dsimp [ρ]; ring,
      abs_of_pos hmin_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have h1_gt : ENNReal.ofReal ((4 : ℝ) ^ ρ) < wangWuPressureSum (cfTruncAlphabet M) 1 B ρ := by
    have hreal : (4 : ℝ) ^ ρ < B ^ (-ρ) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-2 * ρ) := by
      have hsub : (4 * B) ^ ρ < ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-2 * ρ) := by
        dsimp only [g] at hg_ρ; linarith
      rw [Real.mul_rpow (by norm_num) hB_pos.le] at hsub
      rw [Real.rpow_neg hB_pos.le, lt_inv_mul_iff₀ (Real.rpow_pos_of_pos hB_pos ρ), mul_comm]
      exact hsub
    refine ((ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hreal)).mpr hreal).trans_le ?_
    rw [wangWuPressureSum_one_stage, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    have : Fintype (cfTruncAlphabet M) := (finite_cfTruncAlphabet M).fintype
    rw [tsum_fintype]
    refine le_of_eq <| (Finset.sum_nbij Subtype.val
      (fun a _ ↦ Finset.mem_Icc.mpr (mem_cfTruncAlphabet_iff.mp a.2))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun m hm ↦ ⟨⟨m, mem_cfTruncAlphabet_iff.mpr (Finset.mem_Icc.mp hm)⟩, Finset.mem_univ _, rfl⟩)
      fun a _ ↦ ?_).symm
    have ha_pos : (0 : ℝ) < a.1 := Nat.cast_pos.mpr (mem_cfTruncAlphabet_iff.mp a.2).1
    rw [one_div_rpow_eq_rpow_neg (mul_nonneg hB_pos.le (sq_nonneg _)),
      Real.mul_rpow hB_pos.le (sq_nonneg _), ← Real.rpow_natCast (a.1 : ℝ) 2,
      ← Real.rpow_mul ha_pos.le, Nat.cast_ofNat, show (2 : ℝ) * -ρ = -2 * ρ by ring]
  have hstage_ge : ∀ r : ℕ, 2 ≤ r → ρ ≤ wangWuStageExp (cfTruncAlphabet M) r B := by
    intro r hr; set C : ENNReal := ENNReal.ofReal ((4 : ℝ) ^ ρ)
    have h1_lt_C : (1 : ENNReal) < C := by
      have : (1 : ℝ) < (4 : ℝ) ^ ρ := by
        rw [← Real.rpow_zero 4]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hρ_pos
      simpa [C] using (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr this
    have hCr_ne0 : C ^ (r - 1) ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hCr_netop : C ^ (r - 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hmul_lt : C ^ (r - 1) * 1 <
        C ^ (r - 1) * wangWuPressureSum (cfTruncAlphabet M) r B ρ := calc
      C ^ (r - 1) * 1 < C ^ (r - 1) * C := ENNReal.mul_lt_mul_right hCr_ne0 hCr_netop h1_lt_C
      _ = C ^ r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ (wangWuPressureSum (cfTruncAlphabet M) 1 B ρ) ^ r := pow_le_pow_left' h1_gt.le r
      _ ≤ C ^ (r - 1) * wangWuPressureSum (cfTruncAlphabet M) r B ρ := by
          simpa only [mul_one] using
            wangWuPressureSum_pow_le_four_rpow_mul (cfTruncAlphabet_subset_cfAlphabet M)
              (by omega : 1 ≤ r) 1 hB_pos hρ_pos.le
    have hgt : 1 < wangWuPressureSum (cfTruncAlphabet M) r B ρ := by
      by_contra hle; exact not_le_of_gt hmul_lt (mul_le_mul_right (not_lt.mp hle) _)
    exact (lt_wangWuStageExp_of_one_lt_wangWuPressureSum (cfTruncAlphabet_subset_cfAlphabet M)
      hB (Or.inl (by omega)) hgt).le
  exact (hρ_gt.trans_le <| by
    rw [wangWuTruncExp_def]
    exact ge_of_tendsto (tendsto_wangWuStageExp (cfTruncAlphabet_subset_cfAlphabet M) hB)
      (eventually_atTop.mpr ⟨2, hstage_ge⟩)).trans_le (wangWuTruncExp_le_wangWuFullExp M hB)

private lemma wangWuPressureSum_cfAlphabet_one_le_pseries {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    wangWuPressureSum cfAlphabet 1 1 ρ ≤ ENNReal.ofReal (∑' m : ℕ, 1 / (m : ℝ) ^ (2 * ρ)) := by
  have hsum : Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ (2 * ρ) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  rw [wangWuPressureSum_one_stage, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  refine (tsum_le_tsum fun a : cfAlphabet ↦ ?_).trans
    (tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun m : ℕ ↦ ENNReal.ofReal (1 / (m : ℝ) ^ (2 * ρ)))
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have ha_pos : (0 : ℝ) < a.1 := Nat.cast_pos.mpr a.2
  rw [one_mul, one_div_rpow_eq_rpow_neg (sq_nonneg _), ← Real.rpow_natCast (a.1 : ℝ) 2,
    ← Real.rpow_mul ha_pos.le, Nat.cast_ofNat, show (2 : ℝ) * -ρ = -(2 * ρ) by ring,
    Real.rpow_neg ha_pos.le, one_div]

private lemma tsum_ofReal_rpow_mul_le {ι : Type*} {a b : ι → ℝ} {w₁ w₂ U V : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hU : 0 < U) (hV : 0 < V)
    (hsum_a : ∑' i, ENNReal.ofReal (a i) ≤ ENNReal.ofReal U)
    (hsum_b : ∑' i, ENNReal.ofReal (b i) ≤ ENNReal.ofReal V) :
    ∑' i, ENNReal.ofReal (a i ^ w₁ * b i ^ w₂) ≤ ENNReal.ofReal (U ^ w₁ * V ^ w₂) := by
  set C : ℝ := U ^ w₁ * V ^ w₂; have hC_pos : 0 < C := by positivity
  have hterm : ∀ i, ENNReal.ofReal (a i ^ w₁ * b i ^ w₂) ≤
      ENNReal.ofReal C * (ENNReal.ofReal (w₁ / U) * ENNReal.ofReal (a i) +
        ENNReal.ofReal (w₂ / V) * ENNReal.ofReal (b i)) := fun i ↦ by
    have hdiv : a i ^ w₁ * b i ^ w₂ = C * ((a i / U) ^ w₁ * (b i / V) ^ w₂) := by
      rw [Real.div_rpow (ha i) hU.le, Real.div_rpow (hb i) hV.le]; dsimp only [C]
      field_simp [(Real.rpow_pos_of_pos hU w₁).ne', (Real.rpow_pos_of_pos hV w₂).ne']
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (div_nonneg (ha i) hU.le) (div_nonneg (hb i) hV.le) hw
    rw [← ENNReal.ofReal_mul (div_nonneg hw₁ hU.le), ← ENNReal.ofReal_mul (div_nonneg hw₂ hV.le),
      ← ENNReal.ofReal_add (mul_nonneg (div_nonneg hw₁ hU.le) (ha i))
        (mul_nonneg (div_nonneg hw₂ hV.le) (hb i)), ← ENNReal.ofReal_mul hC_pos.le]
    exact ENNReal.ofReal_le_ofReal (hdiv.le.trans
      (mul_le_mul_of_nonneg_left (hamgm.trans_eq (by ring)) hC_pos.le))
  calc ∑' i, ENNReal.ofReal (a i ^ w₁ * b i ^ w₂)
      ≤ ENNReal.ofReal C * (ENNReal.ofReal (w₁ / U) * ∑' i, ENNReal.ofReal (a i) +
          ENNReal.ofReal (w₂ / V) * ∑' i, ENNReal.ofReal (b i)) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add, ← ENNReal.tsum_mul_left]
        exact tsum_le_tsum hterm
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (w₁ / U) * ENNReal.ofReal U +
          ENNReal.ofReal (w₂ / V) * ENNReal.ofReal V) :=
        mul_le_mul_right (add_le_add (mul_le_mul_right hsum_a _) (mul_le_mul_right hsum_b _)) _
    _ = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_mul (div_nonneg hw₁ hU.le),
          ← ENNReal.ofReal_mul (div_nonneg hw₂ hV.le), div_mul_cancel₀ _ hU.ne',
          div_mul_cancel₀ _ hV.ne', ← ENNReal.ofReal_add hw₁ hw₂, hw, ENNReal.ofReal_one, mul_one]

/-- Strict upper bound `wangWuFullExp B < 1` for every `1 < B`, proved by weighted AM--GM
interpolation between `ρ = 1` and `ρ = 3 / 4`. -/
theorem wangWuFullExp_lt_one {B : ℝ} (hB : 1 < B) : wangWuFullExp B < 1 := by
  have hB_pos : 0 < B := zero_lt_one.trans hB
  let S : ℝ := ∑' m : ℕ, 1 / (m : ℝ) ^ (2 * (3 / 4 : ℝ))
  have hS_pos : 0 < S := by
    have hsum : Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ (2 * (3 / 4 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have h1 : (1 : ℝ) ≤ S := by simpa [S, one_div] using hsum.le_tsum 1 fun m _ ↦ by positivity
    linarith
  have hcont_r : Continuous fun δ : ℝ ↦ B ^ (-(1 - δ)) * S ^ (4 * δ) :=
    ((Real.continuous_const_rpow hB_pos.ne').comp (by fun_prop)).mul
      ((Real.continuous_const_rpow hS_pos.ne').comp (by fun_prop))
  have hr0 : B ^ (-(1 - (0 : ℝ))) * S ^ (4 * (0 : ℝ)) < 1 := by
    rw [sub_zero, mul_zero, Real.rpow_zero, mul_one, Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ hB
  obtain ⟨r₀, hr₀_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hcont_r) 0 hr0
  let δ : ℝ := min (r₀ / 2) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos) (by norm_num)
  have hδ_lt : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  let q : ℝ := B ^ (-(1 - δ)) * S ^ (4 * δ); have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have htend : Tendsto (fun n : ℕ ↦ 2 * q ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).const_mul 2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
  let n : ℕ := max N 2; have hn2 : 2 ≤ n := le_max_right N 2
  have h2qn_le : 2 * q ^ n ≤ 1 := (hN n (le_max_left N 2)).le
  have hp_n_34 : wangWuPressureSum cfAlphabet n 1 (3 / 4) ≤ ENNReal.ofReal (S ^ n) :=
    (wangWuPressureSum_le_pow_one Subset.rfl n zero_lt_one (by norm_num)).trans
      ((pow_le_pow_left' (wangWuPressureSum_cfAlphabet_one_le_pseries (by norm_num)) n).trans_eq
        (ENNReal.ofReal_pow hS_pos.le n).symm)
  have hp_n_1d : wangWuPressureSum cfAlphabet n 1 (1 - δ) ≤
      ENNReal.ofReal (2 * (S ^ (4 * δ)) ^ n) := by
    have hsum_interp := tsum_ofReal_rpow_mul_le (ι := cfTupleSet cfAlphabet n)
      (a := fun σ ↦ ((cfDenSeq σ.1 n : ℝ) ^ 2) ^ (-1 : ℝ))
      (b := fun σ ↦ ((cfDenSeq σ.1 n : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)))
      (w₁ := 1 - 4 * δ) (w₂ := 4 * δ) (U := 2) (V := S ^ n)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      (by linarith) (by linarith) (by ring) (by norm_num) (pow_pos hS_pos n)
      (by convert (wangWuPressureSum_cfAlphabet_one_one_bounds n).2 using 1
          · exact tsum_congr fun σ ↦ by
              rw [wangWuPressureTerm_eq_rpow_neg zero_le_one, one_pow, one_mul]
          · norm_num)
      (by convert hp_n_34 using 1
          exact tsum_congr fun σ ↦ by
            rw [wangWuPressureTerm_eq_rpow_neg zero_le_one, one_pow, one_mul])
    have hlhs : wangWuPressureSum cfAlphabet n 1 (1 - δ) =
        ∑' σ : cfTupleSet cfAlphabet n,
          ENNReal.ofReal ((((cfDenSeq σ.1 n : ℝ) ^ 2) ^ (-1 : ℝ)) ^ (1 - 4 * δ) *
            (((cfDenSeq σ.1 n : ℝ) ^ 2) ^ (-(3 / 4 : ℝ))) ^ (4 * δ)) := by
      rw [wangWuPressureSum_def]; refine tsum_congr fun σ ↦ ?_
      have hq_pos' : 0 < (cfDenSeq σ.1 n : ℝ) ^ 2 :=
        pow_pos (Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦
          one_le_of_mem_cfTupleSet Subset.rfl σ.2 j)) 2
      rw [wangWuPressureTerm_eq_rpow_neg zero_le_one, one_pow, one_mul,
        ← Real.rpow_mul hq_pos'.le, ← Real.rpow_mul hq_pos'.le, ← Real.rpow_add hq_pos']
      congr 2; ring
    rw [hlhs]; refine hsum_interp.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2pow : (2 : ℝ) ^ (1 - 4 * δ) ≤ 2 := by
      nth_rw 2 [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [← Real.rpow_natCast S n, ← Real.rpow_mul hS_pos.le, mul_comm (n : ℝ) (4 * δ),
      Real.rpow_mul hS_pos.le, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right h2pow (by positivity)
  have hp_n_B : wangWuPressureSum cfAlphabet n B (1 - δ) ≤ 1 := by
    rw [wangWuPressureSum_scale_B cfAlphabet n hB_pos (1 - δ), ← Real.rpow_natCast B n,
      ← Real.rpow_mul hB_pos.le, mul_comm (n : ℝ) _, Real.rpow_mul hB_pos.le, Real.rpow_natCast]
    refine (mul_le_mul_right hp_n_1d _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_one.mpr <| by
      dsimp only [q] at h2qn_le; rw [mul_pow] at h2qn_le; linarith
  have hle_stage : wangWuFullExp B ≤ 1 - δ :=
    (wangWuExp_le_wangWuStageExp Subset.rfl (by omega) hB.le (Or.inl (by omega))).trans
      (wangWuStageExp_le_of_wangWuPressureSum_le_one (by linarith) hp_n_B)
  linarith
/-- For every `1 < B`, `wangWuFullExp B ∈ Set.Ioo (1 / 2) 1`. -/
theorem wangWuFullExp_mem_Ioo {B : ℝ} (hB : 1 < B) : wangWuFullExp B ∈ Set.Ioo (1 / 2) 1 :=
  ⟨one_half_lt_wangWuFullExp hB.le, wangWuFullExp_lt_one hB⟩
/-- Strict interior enclosure `expGrowthDim α ∈ Set.Ioo (1 / 2) 1` for every `0 < α`. -/
theorem expGrowthDim_mem_Ioo {α : ℝ} (hα : 0 < α) : expGrowthDim α ∈ Set.Ioo (1 / 2) 1 :=
  wangWuFullExp_mem_Ioo (Real.one_lt_exp_iff.mpr hα)
/-- Asymptotic limit `wangWuFullExp B → 1 / 2` as `B → ∞`. -/
theorem tendsto_wangWuFullExp_atTop : Tendsto wangWuFullExp atTop (𝓝 (1 / 2)) := by
  rw [tendsto_order]
  refine ⟨fun r hr ↦ eventually_atTop.mpr ⟨1, fun B hB ↦
    hr.trans (one_half_lt_wangWuFullExp hB)⟩, fun r hr ↦ ?_⟩
  let ρ : ℝ := (r + 1 / 2) / 2; have hρ_gt : 1 / 2 < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := by linarith
  let S : ℝ := ∑' m : ℕ, 1 / (m : ℝ) ^ (2 * ρ)
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine eventually_atTop.mpr ⟨max 2 ((S + 1) ^ (1 / ρ)), fun B hB ↦ ?_⟩
  have hB2 : 2 ≤ B := (le_max_left _ _).trans hB; have hB_pos : 0 < B := by linarith
  have hBρ_ge : S + 1 ≤ B ^ ρ := by
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (add_nonneg hS_nn zero_le_one) _)
      ((le_max_right _ _).trans hB) hρ_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hρ_pos.ne', Real.rpow_one] at hrpow
  have hp1_le : wangWuPressureSum cfAlphabet 1 B ρ ≤ 1 := by
    rw [wangWuPressureSum_scale_B cfAlphabet 1 hB_pos ρ, pow_one]
    refine (mul_le_mul_right (wangWuPressureSum_cfAlphabet_one_le_pseries hρ_gt) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_one.mpr <| by
      rw [Real.rpow_neg hB_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hB_pos ρ), mul_one]
      linarith
  exact ((wangWuExp_le_wangWuStageExp Subset.rfl le_rfl (by linarith) (Or.inr (by linarith))).trans
    (wangWuStageExp_le_of_wangWuPressureSum_le_one hρ_pos.le hp1_le)).trans_lt
      (by dsimp [ρ]; linarith)
/-- Asymptotic limit `expGrowthDim α → 1 / 2` as `α → ∞`. -/
theorem tendsto_expGrowthDim_atTop : Tendsto expGrowthDim atTop (𝓝 (1 / 2)) :=
  tendsto_wangWuFullExp_atTop.comp Real.tendsto_exp_atTop

end RegularityBoundsAndLimits

/-! ### Concrete Witnesses -/

section Witnesses
/-- Concrete benchmark evaluations: `wangWuTruncExp 1 B = 0` for `1 < B`, `wangWuFullExp 1 = 1`,
`expGrowthDim 0 = 1`, and `expGrowthDim 1 ∈ Set.Ioo (1 / 2) 1`. -/
private theorem wangWuPressure_witness :
    (∀ B : ℝ, 1 < B → wangWuTruncExp 1 B = 0) ∧
      wangWuFullExp 1 = 1 ∧ expGrowthDim 0 = 1 ∧ expGrowthDim 1 ∈ Set.Ioo (1 / 2) 1 := by
  refine ⟨fun B hB ↦ ?_, wangWuFullExp_one, expGrowthDim_zero, expGrowthDim_mem_Ioo one_pos⟩
  have hstage : ∀ n : ℕ, wangWuStageExp (cfTruncAlphabet 1) n B = 0 := fun n ↦ by
    have h1 : ∀ k, wangWuPressureSum (cfTruncAlphabet 1) k B 0 = 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : wangWuPressureSum (cfTruncAlphabet 1) (k + 1) B 0 =
            wangWuPressureSum (cfTruncAlphabet 1) k B 0 *
              wangWuPressureSum (cfTruncAlphabet 1) 1 B 0 := by
          rw [wangWuPressureSum_def, ← (cfTupleSetAddEquiv (cfTruncAlphabet 1) k 1).symm.tsum_eq,
            wangWuPressureSum_def, wangWuPressureSum_def, ← tsum_prod_mul]
          exact tsum_congr fun _ ↦ by simp
        rw [hstep, ih, wangWuPressureSum_trunc_one_stage_one]; simp
    exact le_antisymm (wangWuStageExp_le_of_wangWuPressureSum_le_one le_rfl (h1 n).le)
      (wangWuStageExp_nonneg _ n B)
  rw [wangWuTruncExp_def]
  exact tendsto_nhds_unique (tendsto_wangWuStageExp (cfTruncAlphabet_subset_cfAlphabet 1) hB.le)
    (by simpa only [hstage] using tendsto_const_nhds)
end Witnesses

end PaperLib.GenContFract
