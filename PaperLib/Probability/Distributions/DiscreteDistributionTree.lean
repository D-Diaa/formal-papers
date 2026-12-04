module

public import PaperLib.Analysis.Real.RadixExpansion
public import PaperLib.Probability.Percolation.BernoulliProduct
public import PaperLib.Probability.TreeMeasure
public import Mathlib.InformationTheory.Coding.PrefixFree

/-!
# Discrete Distribution Generating Trees, Fair-Coin Measures, and Level Counts

This module formalizes the core foundations of discrete distribution generating (DDG) binary trees
driven by fair coin flips on `ℕ → Bool`:

1. **Fair-coin sequence measure and Knuth–Yao binary digits**:
   `ProbabilityTheory.fairCoinSeqMeasure` (`bernoulliHomMeasure ℕ (1 / 2)` on `ℕ → Bool`) with
   cylinder probability `(2 : ℝ≥0∞)⁻¹ ^ w.length`, together with the level-$j$ binary digit
   `ProbabilityTheory.knuthYaoBit p j = (⌊2^j p⌋ - 2 ⌊2^{j-1} p⌋).toNat`, partial-sum identity
   `ProbabilityTheory.sum_knuthYaoBit_weighted`, series recovery
   `ProbabilityTheory.hasSum_knuthYaoBit`, and identification with `Real.digits p 2`.
2. **Discrete distribution generating trees (`ProbabilityTheory.DDGTree`)**:
   prefix-free binary decision trees `leaf : List Bool → Option α`, finite level sets
   `DDGTree.leafNodes`, `DDGTree.activeNodes`, and `DDGTree.levelCount`, tree recurrence
   `card_activeNodes_succ_add_card_leafNodes_succ`, stopping depth `DDGTree.flipCountENat`,
   output variable `DDGTree.output`, tail-measure identities, distribution generation
   `DDGTree.Generates`, and expected flip count `DDGTree.expectedFlips`.

## Main declarations

- `ProbabilityTheory.fairCoinSeqMeasure`, `ProbabilityTheory.fairCoinSeqMeasure_wordCylinder`,
  `ProbabilityTheory.fairCoinSeqMeasure_real_wordCylinder`.
- `ProbabilityTheory.knuthYaoBit`, `ProbabilityTheory.knuthYaoBit_le_one`,
  `ProbabilityTheory.sum_knuthYaoBit_weighted`, `ProbabilityTheory.hasSum_knuthYaoBit`,
  `ProbabilityTheory.knuthYaoBit_succ_eq_digits`.
- `ProbabilityTheory.DDGTree`, `ProbabilityTheory.DDGTree.leafNodes`,
  `ProbabilityTheory.DDGTree.activeNodes`, `ProbabilityTheory.DDGTree.levelCount`,
  `ProbabilityTheory.DDGTree.levelCount_eq_zero_iff`,
  `ProbabilityTheory.DDGTree.levelCount_eq_one_iff`,
  `ProbabilityTheory.DDGTree.levelCount_le_one_iff`,
  `ProbabilityTheory.DDGTree.flipCountENat`, `ProbabilityTheory.DDGTree.output`,
  `ProbabilityTheory.DDGTree.outputProb`, `ProbabilityTheory.DDGTree.Generates`,
  `ProbabilityTheory.DDGTree.expectedFlips`, `ProbabilityTheory.DDGTree.expectedFlips_eq_integral`.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Fair-Coin Sequence Measure and Knuth–Yao Binary Digits -/

section FairCoinAndBits

/-- The canonical fair-coin product probability measure on one-sided Boolean sequences
`ℕ → Bool`, assigning equal probability `1 / 2` to each independent coordinate. -/
noncomputable def fairCoinSeqMeasure : Measure (ℕ → Bool) :=
  bernoulliHomMeasure ℕ ⟨1 / 2, by constructor <;> norm_num⟩

/-- Definitional unfolding of `ProbabilityTheory.fairCoinSeqMeasure`. -/
lemma fairCoinSeqMeasure_def :
    fairCoinSeqMeasure = bernoulliHomMeasure ℕ ⟨1 / 2, by constructor <;> norm_num⟩ := by
  rfl

/-- `ProbabilityTheory.fairCoinSeqMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_fairCoinSeqMeasure :
    IsProbabilityMeasure fairCoinSeqMeasure := by
  rw [fairCoinSeqMeasure_def]
  infer_instance

/-- Every finite Boolean word cylinder `wordCylinder w` has `fairCoinSeqMeasure` equal to
`(2 : ℝ≥0∞)⁻¹ ^ w.length`. -/
@[simp, grind =]
theorem fairCoinSeqMeasure_wordCylinder (w : List Bool) :
    fairCoinSeqMeasure (wordCylinder w) = (2 : ℝ≥0∞)⁻¹ ^ w.length := by
  let t : ℕ → Set Bool := fun i ↦ if _ : i < w.length then {w[i]} else Set.univ
  have hpi : wordCylinder w = Set.pi (Finset.range w.length : Set ℕ) t := by
    ext ω
    simp only [mem_wordCylinder_iff_forall, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    refine ⟨fun h i hi ↦ by simp [t, hi, h i hi], fun h i hi ↦ ?_⟩
    have hi' := h i hi
    simpa [t, hi] using hi'
  have hhalf : ∀ b : Bool,
      bernoulliMeasure (true : Bool) false ⟨1 / 2, by constructor <;> norm_num⟩ {b} =
        (2 : ℝ≥0∞)⁻¹ := by
    intro b
    have hp : unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ = (2 : NNReal)⁻¹ := by
      ext; simp
    have hq : unitInterval.toNNReal
        (unitInterval.symm ⟨1 / 2, by constructor <;> norm_num⟩) = (2 : NNReal)⁻¹ := by
      ext; simp; norm_num
    cases b
    · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by decide) rfl,
        hq, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide),
        hp, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
  rw [fairCoinSeqMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def, hpi,
    Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
  have hprod : (∏ i ∈ Finset.range w.length,
      bernoulliMeasure (true : Bool) false ⟨1 / 2, by constructor <;> norm_num⟩ (t i)) =
      ∏ _i ∈ Finset.range w.length, (2 : ℝ≥0∞)⁻¹ := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp only [t, hi, ↓reduceDIte]
    exact hhalf w[i]
  rw [hprod, Finset.prod_const, Finset.card_range]

/-- Real-valued `fairCoinSeqMeasure` of `wordCylinder w` is `(2 : ℝ)⁻¹ ^ w.length`. -/
@[simp, grind =]
theorem fairCoinSeqMeasure_real_wordCylinder (w : List Bool) :
    fairCoinSeqMeasure.real (wordCylinder w) = (2 : ℝ)⁻¹ ^ w.length := by
  rw [Measure.real, fairCoinSeqMeasure_wordCylinder, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]

/-- The level-`j` Knuth–Yao binary bit $\lfloor 2^j p \rfloor - 2 \lfloor 2^{j-1} p \rfloor$ of
a real probability $p \in [0, 1]$ (using the finite binary expansion when possible). -/
noncomputable def knuthYaoBit (p : ℝ) (j : ℕ) : ℕ :=
  (⌊(2 : ℝ) ^ (j : ℤ) * p⌋ - 2 * ⌊(2 : ℝ) ^ ((j : ℤ) - 1) * p⌋).toNat

/-- Definitional unfolding of `ProbabilityTheory.knuthYaoBit`. -/
lemma knuthYaoBit_def (p : ℝ) (j : ℕ) :
    knuthYaoBit p j =
      (⌊(2 : ℝ) ^ (j : ℤ) * p⌋ - 2 * ⌊(2 : ℝ) ^ ((j : ℤ) - 1) * p⌋).toNat := by
  rfl

/-- Integer-cast identity for `ProbabilityTheory.knuthYaoBit`. -/
theorem knuthYaoBit_eq_int {p : ℝ} (j : ℕ) :
    ((knuthYaoBit p j : ℕ) : ℤ) =
      ⌊(2 : ℝ) ^ (j : ℤ) * p⌋ - 2 * ⌊(2 : ℝ) ^ ((j : ℤ) - 1) * p⌋ := by
  rw [knuthYaoBit_def, Int.toNat_of_nonneg]
  have hle : (2 : ℝ) * ⌊(2 : ℝ) ^ ((j : ℤ) - 1) * p⌋ ≤ (2 : ℝ) ^ (j : ℤ) * p := by
    have hfl : (⌊(2 : ℝ) ^ ((j : ℤ) - 1) * p⌋ : ℝ) ≤ (2 : ℝ) ^ ((j : ℤ) - 1) * p :=
      Int.floor_le _
    calc
      (2 : ℝ) * ⌊(2 : ℝ) ^ ((j : ℤ) - 1) * p⌋
          ≤ 2 * ((2 : ℝ) ^ ((j : ℤ) - 1) * p) := by linarith
      _ = (2 : ℝ) ^ (j : ℤ) * p := by
          rw [← mul_assoc, ← zpow_one_add₀ (two_ne_zero), add_sub_cancel]
  exact sub_nonneg.mpr (Int.le_floor.mpr (by exact_mod_cast hle))

/-- For any $p \in \mathbb{R}$ and $j \in \mathbb{N}$, `knuthYaoBit p j ≤ 1`. -/
theorem knuthYaoBit_le_one (p : ℝ) (j : ℕ) : knuthYaoBit p j ≤ 1 := by
  have hlt : (2 : ℝ) ^ (j : ℤ) * p < 2 * ⌊(2 : ℝ) ^ ((j : ℤ) - 1) * p⌋ + 2 := by
    have hfl : (2 : ℝ) ^ ((j : ℤ) - 1) * p < ⌊(2 : ℝ) ^ ((j : ℤ) - 1) * p⌋ + 1 :=
      Int.lt_floor_add_one _
    calc
      (2 : ℝ) ^ (j : ℤ) * p = 2 * ((2 : ℝ) ^ ((j : ℤ) - 1) * p) := by
          rw [← mul_assoc, ← zpow_one_add₀ (two_ne_zero), add_sub_cancel]
      _ < 2 * (⌊(2 : ℝ) ^ ((j : ℤ) - 1) * p⌋ + 1) := by linarith
      _ = 2 * ⌊(2 : ℝ) ^ ((j : ℤ) - 1) * p⌋ + 2 := by ring
  have hlt_int : ⌊(2 : ℝ) ^ (j : ℤ) * p⌋ < 2 * ⌊(2 : ℝ) ^ ((j : ℤ) - 1) * p⌋ + 2 :=
    Int.floor_lt.mpr (by exact_mod_cast hlt)
  have heq := knuthYaoBit_eq_int (p := p) j
  omega

/-- At probability `0`, every `knuthYaoBit 0 j` is `0`. -/
@[simp, grind =]
theorem knuthYaoBit_zero (j : ℕ) : knuthYaoBit 0 j = 0 := by
  simp [knuthYaoBit_def]

/-- For $0 \le p < 1$, `knuthYaoBit p 0 = 0`. -/
theorem knuthYaoBit_zero_of_lt_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    knuthYaoBit p 0 = 0 := by
  have heq := knuthYaoBit_eq_int (p := p) 0
  simp only [Nat.cast_zero, zpow_zero, one_mul, zero_sub] at heq
  have h0 : ⌊p⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hp0, hp1⟩
  have h1 : ⌊(2 : ℝ) ^ (-1 : ℤ) * p⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨by positivity, by norm_num; linarith⟩
  rw [h0, h1] at heq
  omega

/-- At $p = 1$, `knuthYaoBit 1 0 = 1`. -/
@[simp, grind =]
theorem knuthYaoBit_one_zero : knuthYaoBit 1 0 = 1 := by
  have heq := knuthYaoBit_eq_int (p := 1) 0
  simp only [Nat.cast_zero, zpow_zero, zero_sub, mul_one] at heq
  have h0 : ⌊(1 : ℝ)⌋ = 1 := by norm_num
  have h1 : ⌊(2 : ℝ) ^ (-1 : ℤ)⌋ = 0 := Int.floor_eq_zero_iff.mpr (by norm_num)
  rw [h0, h1] at heq
  omega

/-- At $p = 1$, `knuthYaoBit 1 (j + 1) = 0` for all $j$. -/
@[simp, grind =]
theorem knuthYaoBit_one_succ (j : ℕ) : knuthYaoBit 1 (j + 1) = 0 := by
  have heq := knuthYaoBit_eq_int (p := 1) (j + 1)
  have ha : ⌊(2 : ℝ) ^ ((j + 1 : ℕ) : ℤ) * 1⌋ = ((2 ^ (j + 1) : ℕ) : ℤ) := by
    rw [zpow_natCast, mul_one]; norm_cast; exact Int.floor_natCast _
  have hb : ⌊(2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 1) * 1⌋ = ((2 ^ j : ℕ) : ℤ) := by
    have : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by omega
    rw [this, zpow_natCast, mul_one]; norm_cast; exact Int.floor_natCast _
  rw [ha, hb, pow_succ'] at heq
  push_cast at heq
  omega

/-- Partial weighted sum identity for `knuthYaoBit`: for $0 \le p \le 1$ and $k \in \mathbb{N}$,
$\sum_{j=0}^k \mathrm{bit}_j(p) 2^{k-j} = \lfloor 2^k p \rfloor_+$. -/
theorem sum_knuthYaoBit_weighted {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), knuthYaoBit p j * 2 ^ (k - j) = ⌊(2 : ℝ) ^ k * p⌋₊ := by
  have hcast : ∀ n : ℕ, (⌊(2 : ℝ) ^ n * p⌋ : ℤ) = (⌊(2 : ℝ) ^ n * p⌋₊ : ℤ) := fun n ↦ by
    rw [Int.natCast_floor_eq_floor (by positivity)]
  have hhalf : ⌊(2 : ℝ) ^ (-1 : ℤ) * p⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨by positivity, by norm_num; linarith⟩
  suffices h : (((∑ j ∈ Finset.range (k + 1), knuthYaoBit p j * 2 ^ (k - j) : ℕ) : ℤ)) =
      ⌊(2 : ℝ) ^ (k : ℤ) * p⌋ by
    have h2 : (⌊(2 : ℝ) ^ k * p⌋₊ : ℤ) = ⌊(2 : ℝ) ^ (k : ℤ) * p⌋ := by
      simpa using (hcast k).symm
    omega
  induction k with
  | zero =>
    have h0 := knuthYaoBit_eq_int (p := p) 0
    have hsub : ((0 : ℕ) : ℤ) - 1 = -1 := by omega
    rw [hsub, hhalf] at h0
    simpa using h0
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.sub_self, pow_zero, mul_one]
    have hsplit : ∑ j ∈ Finset.range (k + 1), knuthYaoBit p j * 2 ^ (k + 1 - j) =
        2 * ∑ j ∈ Finset.range (k + 1), knuthYaoBit p j * 2 ^ (k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show k + 1 - j = k - j + 1 by omega, pow_succ']
      ring
    rw [hsplit, Nat.cast_mul, Nat.cast_ofNat, ih]
    have hbit := knuthYaoBit_eq_int (p := p) (k + 1)
    have hsub : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
    rw [hsub] at hbit
    linarith

/-- Binary expansion series identity: for $p \in [0, 1]$,
$\sum_{j=0}^\infty \mathrm{knuthYaoBit}(p, j)\,2^{-j} = p$. -/
theorem hasSum_knuthYaoBit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasSum (fun j : ℕ ↦ (knuthYaoBit p j : ℝ) * (2 : ℝ)⁻¹ ^ j) p := by
  have hsum : Summable (fun j : ℕ ↦ (knuthYaoBit p j : ℝ) * (2 : ℝ)⁻¹ ^ j) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      (by simpa only [one_div] using summable_geometric_two)
    have hle : (knuthYaoBit p j : ℝ) ≤ 1 := by exact_mod_cast knuthYaoBit_le_one p j
    calc
      (knuthYaoBit p j : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ 1 * (2 : ℝ)⁻¹ ^ j :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (2 : ℝ)⁻¹ ^ j := one_mul _
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum.abs]
  have hpart : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (knuthYaoBit p j : ℝ) * (2 : ℝ)⁻¹ ^ j =
      (⌊(2 : ℝ) ^ k * p⌋₊ : ℝ) * (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    have hmul : (2 : ℝ) ^ k * ∑ j ∈ Finset.range (k + 1), (knuthYaoBit p j : ℝ) * (2 : ℝ)⁻¹ ^ j =
        (⌊(2 : ℝ) ^ k * p⌋₊ : ℝ) := by
      rw [Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ k * ((knuthYaoBit p j : ℝ) * (2 : ℝ)⁻¹ ^ j) =
            ((knuthYaoBit p j * 2 ^ (k - j) : ℕ) : ℝ) := fun j hj ↦ by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hinv : (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjk]
        calc
          (2 : ℝ) ^ k * ((knuthYaoBit p j : ℝ) * (2 : ℝ)⁻¹ ^ j)
              = (knuthYaoBit p j : ℝ) * (2 : ℝ) ^ (k - j) * ((2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j) := by
                rw [hpow]; ring
          _ = ((knuthYaoBit p j * 2 ^ (k - j) : ℕ) : ℝ) := by
                rw [hinv, mul_one]; push_cast; rfl
      rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, sum_knuthYaoBit_weighted hp0 hp1 k]
    rw [← hmul, mul_comm ((2 : ℝ) ^ k), mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow,
      mul_one]
  have hlim : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      (knuthYaoBit p j : ℝ) * (2 : ℝ)⁻¹ ^ j) atTop (nhds p) := by
    have hlow : Tendsto (fun k : ℕ ↦ p - (2 : ℝ)⁻¹ ^ k) atTop (nhds p) := by
      simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [hpart k]
      have hfl := Nat.lt_floor_add_one ((2 : ℝ) ^ k * p)
      have h2 := mul_le_mul_of_nonneg_right
        (by linarith : (2 : ℝ) ^ k * p - 1 ≤ (⌊(2 : ℝ) ^ k * p⌋₊ : ℝ))
        (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)
      have hinv : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      calc
        p - (2 : ℝ)⁻¹ ^ k
            = p * ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) - 1 * (2 : ℝ)⁻¹ ^ k := by
              rw [hinv, mul_one, one_mul]
        _ = ((2 : ℝ) ^ k * p - 1) * (2 : ℝ)⁻¹ ^ k := by ring
        _ ≤ (⌊(2 : ℝ) ^ k * p⌋₊ : ℝ) * (2 : ℝ)⁻¹ ^ k := h2
    · rw [hpart k]
      have hfl : (⌊(2 : ℝ) ^ k * p⌋₊ : ℝ) ≤ (2 : ℝ) ^ k * p :=
        Nat.floor_le (by positivity)
      calc
        (⌊(2 : ℝ) ^ k * p⌋₊ : ℝ) * (2 : ℝ)⁻¹ ^ k
            ≤ ((2 : ℝ) ^ k * p) * (2 : ℝ)⁻¹ ^ k :=
              mul_le_mul_of_nonneg_right hfl (by positivity)
        _ = p := by
          rw [mul_comm ((2 : ℝ) ^ k) p, mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero,
            one_pow, mul_one]
  exact (tendsto_add_atTop_iff_nat 1).mp hlim

/-- For $p \in [0, 1)$ and $j \in \mathbb{N}$, `knuthYaoBit p (j + 1)` coincides with the `j`-th
binary digit `(Real.digits p 2 j : ℕ)`. -/
theorem knuthYaoBit_succ_eq_digits {p : ℝ} (hp : p ∈ Set.Ico 0 1) (j : ℕ) :
    knuthYaoBit p (j + 1) = (Real.digits p 2 j : ℕ) := by
  have heq := knuthYaoBit_eq_int (p := p) (j + 1)
  have hsub : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by omega
  rw [hsub] at heq
  have h1 : (⌊(2 : ℝ) ^ ((j + 1 : ℕ) : ℤ) * p⌋ : ℤ) = (⌊p * (2 : ℝ) ^ (j + 1)⌋₊ : ℤ) := by
    rw [zpow_natCast, Int.natCast_floor_eq_floor (by have := hp.1; positivity), mul_comm p]
  have h2 : (⌊(2 : ℝ) ^ (j : ℤ) * p⌋ : ℤ) = (⌊p * (2 : ℝ) ^ j⌋₊ : ℤ) := by
    rw [zpow_natCast, Int.natCast_floor_eq_floor (by have := hp.1; positivity), mul_comm p]
  rw [h1, h2] at heq
  have hdiv : ⌊p * (2 : ℝ) ^ (j + 1)⌋₊ / 2 = ⌊p * (2 : ℝ) ^ j⌋₊ := by
    rw [← Nat.cast_inj (R := ℤ), Int.natCast_div,
      Int.natCast_floor_eq_floor (by have := hp.1; positivity),
      Int.natCast_floor_eq_floor (by have := hp.1; positivity)]
    have hfl : (⌊p * (2 : ℝ) ^ (j + 1)⌋ / ((2 : ℕ) : ℤ)) =
        ⌊(p * (2 : ℝ) ^ (j + 1)) / (2 : ℝ)⌋ := by
      simpa using (Int.floor_div_natCast (p * (2 : ℝ) ^ (j + 1)) 2).symm
    rw [hfl]
    congr 1
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ two_ne_zero]
  have hmod := Nat.div_add_mod ⌊p * (2 : ℝ) ^ (j + 1)⌋₊ 2
  rw [hdiv] at hmod
  simp only [Real.digits, Fin.val_ofNat, Nat.cast_ofNat]
  omega

end FairCoinAndBits

/-! ### 2. Discrete Distribution Generating Trees, Level Counts, and Tail Measures -/

section DDGTreeSection

variable {α : Type*}

/-- A discrete distribution generating (DDG) binary tree with outcome labels in `α`, represented
by a prefix-free leaf assignment `leaf : List Bool → Option α` on binary coin-flip paths. -/
@[ext]
structure DDGTree (α : Type*) where
  /-- Outcome label at binary path `w`, or `none` if `w` is an internal or pruned node. -/
  leaf : List Bool → Option α
  /-- Prefix-freeness: no strict extension of a leaf is a leaf. -/
  prefixFree : InformationTheory.IsPrefixFree {w : List Bool | (leaf w).isSome}

namespace DDGTree

/-- Finite set of leaf words at depth `k` in a DDG tree `T`. -/
noncomputable def leafNodes (T : DDGTree α) (k : ℕ) : Finset (List Bool) := by
  classical
  exact ((Finset.univ : Finset {w : List Bool // w.length = k}).image Subtype.val).filter
    fun w ↦ (T.leaf w).isSome

/-- Definitional unfolding of `DDGTree.leafNodes`. -/
lemma leafNodes_def (T : DDGTree α) (k : ℕ) :
    T.leafNodes k =
      by classical
         exact ((Finset.univ : Finset {w : List Bool // w.length = k}).image Subtype.val).filter
           fun w ↦ (T.leaf w).isSome := by rfl

/-- Membership characterization for `DDGTree.leafNodes`. -/
@[simp, grind =]
theorem mem_leafNodes_iff {T : DDGTree α} {k : ℕ} {w : List Bool} :
    w ∈ T.leafNodes k ↔ w.length = k ∧ (T.leaf w).isSome := by
  classical
  simp [leafNodes_def]

/-- Finite set of active (non-terminated) internal nodes at depth `k` in a DDG tree `T`. -/
noncomputable def activeNodes (T : DDGTree α) (k : ℕ) : Finset (List Bool) := by
  classical
  exact ((Finset.univ : Finset {w : List Bool // w.length = k}).image Subtype.val).filter
    fun w ↦ ∀ j ≤ k, T.leaf (w.take j) = none

/-- Definitional unfolding of `DDGTree.activeNodes`. -/
lemma activeNodes_def (T : DDGTree α) (k : ℕ) :
    T.activeNodes k =
      by classical
         exact ((Finset.univ : Finset {w : List Bool // w.length = k}).image Subtype.val).filter
           fun w ↦ ∀ j ≤ k, T.leaf (w.take j) = none := by rfl

/-- Membership characterization for `DDGTree.activeNodes`. -/
@[simp, grind =]
theorem mem_activeNodes_iff {T : DDGTree α} {k : ℕ} {w : List Bool} :
    w ∈ T.activeNodes k ↔ w.length = k ∧ ∀ j ≤ k, T.leaf (w.take j) = none := by
  classical
  simp [activeNodes_def]

/-- Number of leaves at depth `k` labeled with outcome `a : α`. -/
noncomputable def levelCount (T : DDGTree α) (a : α) (k : ℕ) : ℕ := by
  classical exact #{w ∈ T.leafNodes k | T.leaf w = some a}

/-- Definitional unfolding of `DDGTree.levelCount`. -/
lemma levelCount_def (T : DDGTree α) (a : α) (k : ℕ) :
    T.levelCount a k = by classical exact #{w ∈ T.leafNodes k | T.leaf w = some a} := by rfl

/-- When `α` has decidable equality, `T.levelCount a k` equals the cardinality of the filtered
`leafNodes k` finset using that instance. -/
theorem levelCount_eq_card_filter [DecidableEq α] (T : DDGTree α) (a : α) (k : ℕ) :
    T.levelCount a k = ((T.leafNodes k).filter fun w ↦ T.leaf w = some a).card := by
  rw [levelCount_def]
  congr 1
  ext w
  simp

/-- `T.levelCount a k = 0` if and only if no word of length `k` has `T.leaf w = some a`. -/
theorem levelCount_eq_zero_iff {T : DDGTree α} {a : α} {k : ℕ} :
    T.levelCount a k = 0 ↔ ∀ w : List Bool, w.length = k → T.leaf w ≠ some a := by
  classical
  rw [levelCount_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h w hw hleaf
    exact h w (Finset.mem_filter.mpr ⟨mem_leafNodes_iff.mpr ⟨hw, by simp [hleaf]⟩, hleaf⟩)
  · intro h w hw
    rcases Finset.mem_filter.mp hw with ⟨hwl, hleaf⟩
    exact h w (mem_leafNodes_iff.mp hwl).1 hleaf

/-- `T.levelCount a k = 1` if and only if there is a unique word of length `k` with
`T.leaf w = some a`. -/
theorem levelCount_eq_one_iff {T : DDGTree α} {a : α} {k : ℕ} :
    T.levelCount a k = 1 ↔
      ∃ w₀ : List Bool, (w₀.length = k ∧ T.leaf w₀ = some a) ∧
        ∀ w : List Bool, w.length = k → T.leaf w = some a → w = w₀ := by
  classical
  rw [levelCount_eq_card_filter, Finset.card_eq_one]
  constructor
  · rintro ⟨w₀, hw₀⟩
    have hmem : w₀ ∈ (T.leafNodes k).filter fun w ↦ T.leaf w = some a := by simp [hw₀]
    rcases Finset.mem_filter.mp hmem with ⟨hwl, hleaf⟩
    refine ⟨w₀, ⟨(mem_leafNodes_iff.mp hwl).1, hleaf⟩, fun w hlen hw ↦ ?_⟩
    have hw_mem : w ∈ (T.leafNodes k).filter fun u ↦ T.leaf u = some a :=
      Finset.mem_filter.mpr ⟨mem_leafNodes_iff.mpr ⟨hlen, by simp [hw]⟩, hw⟩
    simpa [hw₀] using hw_mem
  · rintro ⟨w₀, ⟨hlen₀, hleaf₀⟩, huniq⟩
    refine ⟨w₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun w hw ↦ ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨mem_leafNodes_iff.mpr ⟨hlen₀, by simp [hleaf₀]⟩, hleaf₀⟩
    · rcases Finset.mem_filter.mp hw with ⟨hwl, hleaf⟩
      exact huniq w (mem_leafNodes_iff.mp hwl).1 hleaf

/-- `T.levelCount a k ≤ 1` if and only if at most one word of length `k` has
`T.leaf w = some a`. -/
theorem levelCount_le_one_iff {T : DDGTree α} {a : α} {k : ℕ} :
    T.levelCount a k ≤ 1 ↔
      ∀ w₁ w₂ : List Bool, w₁.length = k → w₂.length = k →
        T.leaf w₁ = some a → T.leaf w₂ = some a → w₁ = w₂ := by
  classical
  rw [levelCount_eq_card_filter, Finset.card_le_one_iff]
  constructor
  · intro h w₁ w₂ hl₁ hl₂ hf₁ hf₂
    exact h
      (Finset.mem_filter.mpr ⟨mem_leafNodes_iff.mpr ⟨hl₁, by simp [hf₁]⟩, hf₁⟩)
      (Finset.mem_filter.mpr ⟨mem_leafNodes_iff.mpr ⟨hl₂, by simp [hf₂]⟩, hf₂⟩)
  · intro h w₁ w₂ hw₁ hw₂
    rcases Finset.mem_filter.mp hw₁ with ⟨hl₁, hf₁⟩
    rcases Finset.mem_filter.mp hw₂ with ⟨hl₂, hf₂⟩
    exact h w₁ w₂ (mem_leafNodes_iff.mp hl₁).1 (mem_leafNodes_iff.mp hl₂).1 hf₁ hf₂

/-- At depth `0`, either `[]` is an active node or `[]` is a leaf. -/
theorem card_activeNodes_zero_add_card_leafNodes_zero (T : DDGTree α) :
    (T.activeNodes 0).card + (T.leafNodes 0).card = 1 := by
  by_cases h : (T.leaf []).isSome
  · have ha : T.activeNodes 0 = ∅ := by
      ext w
      simp only [mem_activeNodes_iff, Finset.notMem_empty, iff_false, not_and, not_forall]
      intro hw
      obtain rfl := List.length_eq_zero_iff.mp hw
      refine ⟨0, le_rfl, ?_⟩
      simpa [Option.isSome_iff_ne_none] using h
    have hl : T.leafNodes 0 = {[]} := by
      ext w
      simp only [mem_leafNodes_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, _⟩; exact List.length_eq_zero_iff.mp hw
      · rintro rfl; exact ⟨rfl, h⟩
    simp [ha, hl]
  · have hnone : T.leaf [] = none := by
      cases hval : T.leaf [] <;> simp_all
    have ha : T.activeNodes 0 = {[]} := by
      ext w
      simp only [mem_activeNodes_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, _⟩; exact List.length_eq_zero_iff.mp hw
      · rintro rfl; exact ⟨rfl, fun j hj ↦ by obtain rfl := Nat.le_zero.mp hj; simpa⟩
    have hl : T.leafNodes 0 = ∅ := by
      ext w
      simp only [mem_leafNodes_iff, Finset.notMem_empty, iff_false, not_and]
      intro hw
      obtain rfl := List.length_eq_zero_iff.mp hw
      simp [hnone]
    simp [ha, hl]

private lemma activeNodes_and_leafNodes_succ_partition (T : DDGTree α) (k : ℕ) :
    T.activeNodes (k + 1) ∪ T.leafNodes (k + 1) =
      ((T.activeNodes k) ×ˢ ({false, true} : Finset Bool)).image
        (fun p ↦ p.1 ++ [p.2]) := by
  ext u
  simp only [Finset.mem_union, mem_activeNodes_iff, mem_leafNodes_iff, Finset.mem_image,
    Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.exists]
  constructor
  · intro hu
    have hlen : u.length = k + 1 := hu.elim And.left And.left
    obtain ⟨w, b, hw_eq⟩ : ∃ w b, u = w ++ [b] := by
      refine ⟨u.dropLast, u.getLast (List.ne_nil_of_length_eq_add_one hlen), ?_⟩
      exact (List.dropLast_append_getLast (List.ne_nil_of_length_eq_add_one hlen)).symm
    have hwlen : w.length = k := by
      have : w.length + 1 = k + 1 := by simpa [hw_eq] using hlen
      omega
    refine ⟨w, b, ⟨⟨hwlen, ?_⟩, (Bool.eq_false_or_eq_true b).symm⟩, hw_eq.symm⟩
    intro j hj
    rcases hu with ⟨_, hnone⟩ | ⟨_, hsome⟩
    · have htake : (w ++ [b]).take j = w.take j := List.take_append_of_le_length (by omega)
      rw [← hw_eq] at htake
      rw [← htake]
      exact hnone j (by omega)
    · by_contra hne
      have htake_some : (T.leaf (w.take j)).isSome := Option.isSome_iff_ne_none.mpr hne
      have hpref : w.take j <+: u := by
        rw [hw_eq]
        exact (List.take_prefix j w).trans (List.prefix_append _ _)
      have heq := T.prefixFree _ htake_some u hsome hpref
      have hlen_take : (w.take j).length ≤ k := by simp [hwlen]
      rw [heq, hlen] at hlen_take
      omega
  · rintro ⟨w, b, ⟨⟨hwlen, hnone⟩, _⟩, rfl⟩
    have hlen : (w ++ [b]).length = k + 1 := by simp [hwlen]
    by_cases hleaf : (T.leaf (w ++ [b])).isSome
    · right; exact ⟨hlen, hleaf⟩
    · left
      refine ⟨hlen, fun j hj ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hj with hj_lt | rfl
      · rw [List.take_append_of_le_length (by omega)]
        exact hnone j (by omega)
      · rw [List.take_of_length_le hlen.le]
        cases hval : T.leaf (w ++ [b]) <;> simp_all

private lemma disjoint_activeNodes_leafNodes (T : DDGTree α) (k : ℕ) :
    Disjoint (T.activeNodes k) (T.leafNodes k) := by
  rw [Finset.disjoint_left]
  intro w ha hl
  rw [mem_activeNodes_iff] at ha
  rw [mem_leafNodes_iff] at hl
  have h1 := ha.2 k le_rfl
  rw [List.take_of_length_le ha.1.le] at h1
  rw [h1] at hl
  simp at hl

/-- Tree recurrence relating active nodes and leaves at consecutive depths:
`|U_{k+1}| + |L_{k+1}| = 2 |U_k|`. -/
theorem card_activeNodes_succ_add_card_leafNodes_succ (T : DDGTree α) (k : ℕ) :
    (T.activeNodes (k + 1)).card + (T.leafNodes (k + 1)).card = 2 * (T.activeNodes k).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_activeNodes_leafNodes T (k + 1)),
    activeNodes_and_leafNodes_succ_partition]
  rw [Finset.card_image_of_injOn]
  · simp [Finset.card_product, mul_comm]
  · intro p₁ _ p₂ _ heq
    rcases p₁ with ⟨w₁, b₁⟩
    rcases p₂ with ⟨w₂, b₂⟩
    dsimp only at heq
    have hlen12 : w₁.length = w₂.length := by
      have := congrArg List.length heq
      simp at this
      omega
    obtain ⟨hw, hb⟩ := List.append_inj heq hlen12
    simp only [List.cons.injEq, and_true] at hb
    ext <;> simp [hw, hb]

/-- The stopping flip count `N(T)(ω) ∈ ℕ∞` along coin-flip sequence `ω : ℕ → Bool`. -/
noncomputable def flipCountENat (T : DDGTree α) (ω : ℕ → Bool) : ℕ∞ := by
  classical
  exact if h : ∃ k : ℕ, (T.leaf (prefixList k ω)).isSome then (Nat.find h : ℕ∞) else ⊤

/-- Definitional unfolding of `DDGTree.flipCountENat`. -/
lemma flipCountENat_def (T : DDGTree α) (ω : ℕ → Bool) :
    T.flipCountENat ω =
      by classical
         exact if h : ∃ k : ℕ, (T.leaf (prefixList k ω)).isSome then (Nat.find h : ℕ∞) else ⊤ := by
  rfl

private lemma prefixList_prefix_of_le {β : Type*} (ω : ℕ → β) {j k : ℕ} (hjk : j ≤ k) :
    prefixList j ω <+: prefixList k ω := by
  rw [← take_prefixList hjk ω]
  exact List.take_prefix j _

private lemma leaf_prefixList_unique (T : DDGTree α) (ω : ℕ → Bool) {j k : ℕ}
    (hj : (T.leaf (prefixList j ω)).isSome) (hk : (T.leaf (prefixList k ω)).isSome) : j = k := by
  rcases le_total j k with hle | hle
  · have hpref := prefixList_prefix_of_le ω hle
    have heq := T.prefixFree _ hj _ hk hpref
    simpa using congrArg List.length heq
  · have hpref := prefixList_prefix_of_le ω hle
    have heq := T.prefixFree _ hk _ hj hpref
    simpa using (congrArg List.length heq).symm

/-- `flipCountENat T ω = (k : ℕ∞)` if and only if `(T.leaf (prefixList k ω)).isSome`. -/
@[simp, grind =]
theorem flipCountENat_eq_coe_iff {T : DDGTree α} {ω : ℕ → Bool} {k : ℕ} :
    T.flipCountENat ω = (k : ℕ∞) ↔ (T.leaf (prefixList k ω)).isSome := by
  classical
  rw [flipCountENat_def]
  constructor
  · intro h
    split_ifs at h with hex
    · have hfind : Nat.find hex = k := by exact_mod_cast h
      rw [← hfind]
      exact Nat.find_spec hex
    · simp at h
  · intro hk
    have hex : ∃ n, (T.leaf (prefixList n ω)).isSome := ⟨k, hk⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    exact leaf_prefixList_unique T ω (Nat.find_spec hex) hk

/-- `flipCountENat T ω > (k : ℕ∞)` if and only if `prefixList k ω ∈ T.activeNodes k`. -/
theorem flipCountENat_gt_iff {T : DDGTree α} {ω : ℕ → Bool} {k : ℕ} :
    (k : ℕ∞) < T.flipCountENat ω ↔ prefixList k ω ∈ T.activeNodes k := by
  classical
  rw [mem_activeNodes_iff, flipCountENat_def]
  constructor
  · intro hlt
    refine ⟨length_prefixList k ω, fun j hj ↦ ?_⟩
    rw [take_prefixList hj]
    split_ifs at hlt with hex
    · have hlt' : k < Nat.find hex := by exact_mod_cast hlt
      by_contra hne
      have hj_lt : j < Nat.find hex := lt_of_le_of_lt hj hlt'
      exact Nat.not_lt.mpr (Nat.find_min' hex (Option.isSome_iff_ne_none.mpr hne)) hj_lt
    · by_contra hne
      exact hex ⟨j, Option.isSome_iff_ne_none.mpr hne⟩
  · rintro ⟨_, hnone⟩
    split_ifs with hex
    · have hgt : k < Nat.find hex := by
        by_contra hle
        have hjk : Nat.find hex ≤ k := Nat.not_lt.mp hle
        have hnone' := hnone (Nat.find hex) hjk
        rw [take_prefixList hjk] at hnone'
        have hspec := Nat.find_spec hex
        rw [hnone'] at hspec
        simp at hspec
      exact_mod_cast hgt
    · exact WithTop.coe_lt_top k

/-- Tail event `{ω | (k : ℕ∞) < T.flipCountENat ω}` as a disjoint union of active word cylinders. -/
theorem setOf_flipCountENat_gt_eq_biUnion (T : DDGTree α) (k : ℕ) :
    {ω : ℕ → Bool | (k : ℕ∞) < T.flipCountENat ω} =
      ⋃ w ∈ T.activeNodes k, wordCylinder w := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_wordCylinder_iff, flipCountENat_gt_iff]
  constructor
  · intro h
    exact ⟨prefixList k ω, h, by simp⟩
  · rintro ⟨w, hw, hcyl⟩
    have hwlen := (mem_activeNodes_iff.mp hw).1
    rw [hwlen] at hcyl
    rwa [hcyl]

/-- Measurability of `DDGTree.flipCountENat`. -/
theorem measurable_flipCountENat (T : DDGTree α) : Measurable T.flipCountENat := by
  refine measurable_to_countable' fun c ↦ ?_
  induction c with
  | top =>
    have heq : T.flipCountENat ⁻¹' {⊤} = ⋂ k : ℕ, {ω | (k : ℕ∞) < T.flipCountENat ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro htop k; rw [htop]; exact WithTop.coe_lt_top k
      · intro h; by_contra hne
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
        have := h k
        rw [← hk] at this
        exact lt_irrefl _ this
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ ?_
    rw [setOf_flipCountENat_gt_eq_biUnion]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun w _ ↦ measurableSet_wordCylinder w
  | coe k =>
    have heq : T.flipCountENat ⁻¹' {(k : ℕ∞)} =
        ⋃ w ∈ T.leafNodes k, wordCylinder w := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, flipCountENat_eq_coe_iff,
        Set.mem_iUnion, mem_leafNodes_iff, mem_wordCylinder_iff]
      constructor
      · intro h
        exact ⟨prefixList k ω, ⟨length_prefixList k ω, h⟩, by simp⟩
      · rintro ⟨w, ⟨hwlen, hleaf⟩, hcyl⟩
        rw [hwlen] at hcyl
        rwa [hcyl]
    rw [heq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun w _ ↦ measurableSet_wordCylinder w

/-- Tail probability $\mathbb{P}(N(T) > k)$ in `ℝ≥0∞`. -/
theorem fairCoinSeqMeasure_flipCountENat_gt (T : DDGTree α) (k : ℕ) :
    fairCoinSeqMeasure {ω | (k : ℕ∞) < T.flipCountENat ω} =
      ((T.activeNodes k).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := by
  rw [setOf_flipCountENat_gt_eq_biUnion, measure_biUnion_finset]
  · have hterm : ∀ w ∈ T.activeNodes k, fairCoinSeqMeasure (wordCylinder w) = (2 : ℝ≥0∞)⁻¹ ^ k := by
      intro w hw
      rw [fairCoinSeqMeasure_wordCylinder, (mem_activeNodes_iff.mp hw).1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  · intro w₁ hw₁ w₂ hw₂ hne
    exact disjoint_wordCylinder_of_length_eq
      ((mem_activeNodes_iff.mp hw₁).1.trans (mem_activeNodes_iff.mp hw₂).1.symm) hne
  · intro w _; exact measurableSet_wordCylinder w

/-- Real-valued tail probability $\mathbb{P}(N(T) > k)$ equals `1` minus cumulative leaf mass. -/
theorem fairCoinSeqMeasure_real_flipCountENat_gt_eq (T : DDGTree α) (k : ℕ) :
    fairCoinSeqMeasure.real {ω | (k : ℕ∞) < T.flipCountENat ω} =
      1 - ∑ j ∈ Finset.range (k + 1), ((T.leafNodes j).card : ℝ) * (2 : ℝ)⁻¹ ^ j := by
  have hreal : fairCoinSeqMeasure.real {ω | (k : ℕ∞) < T.flipCountENat ω} =
      ((T.activeNodes k).card : ℝ) * (2 : ℝ)⁻¹ ^ k := by
    rw [Measure.real, fairCoinSeqMeasure_flipCountENat_gt, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [hreal]
  clear hreal
  induction k with
  | zero =>
    have h0' : ((T.activeNodes 0).card : ℝ) + ((T.leafNodes 0).card : ℝ) = 1 := by
      exact_mod_cast T.card_activeNodes_zero_add_card_leafNodes_zero
    simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one]
    linarith
  | succ k ih =>
    have hrec : ((T.activeNodes (k + 1)).card : ℝ) + ((T.leafNodes (k + 1)).card : ℝ) =
        2 * ((T.activeNodes k).card : ℝ) := by
      exact_mod_cast T.card_activeNodes_succ_add_card_leafNodes_succ k
    rw [Finset.sum_range_succ]
    have hpow : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k := pow_succ' _ _
    have hstep : ((T.activeNodes (k + 1)).card : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) =
        ((T.activeNodes k).card : ℝ) * (2 : ℝ)⁻¹ ^ k -
          ((T.leafNodes (k + 1)).card : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [hpow]
      calc
        ((T.activeNodes (k + 1)).card : ℝ) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k)
            = (((T.activeNodes (k + 1)).card : ℝ) * (2 : ℝ)⁻¹) * (2 : ℝ)⁻¹ ^ k := by ring
        _ = (((2 * (T.activeNodes k).card : ℝ) - (T.leafNodes (k + 1)).card) * (2 : ℝ)⁻¹) *
              (2 : ℝ)⁻¹ ^ k := by rw [← hrec]; ring_nf
        _ = ((T.activeNodes k).card : ℝ) * (2 : ℝ)⁻¹ ^ k -
              ((T.leafNodes (k + 1)).card : ℝ) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k) := by ring
    linarith

/-- The sampled outcome `T.output ω : Option α` along coin-flip sequence `ω : ℕ → Bool`. -/
noncomputable def output (T : DDGTree α) (ω : ℕ → Bool) : Option α := by
  classical
  exact if h : ∃ k : ℕ, (T.leaf (prefixList k ω)).isSome then T.leaf (prefixList (Nat.find h) ω)
    else none

/-- Definitional unfolding of `DDGTree.output`. -/
lemma output_def (T : DDGTree α) (ω : ℕ → Bool) :
    T.output ω =
      by classical
         exact if h : ∃ k : ℕ, (T.leaf (prefixList k ω)).isSome then
           T.leaf (prefixList (Nat.find h) ω)
         else none := by rfl

/-- `T.output ω = some a` if and only if there is a depth `k` with
`T.leaf (prefixList k ω) = some a`. -/
theorem output_eq_some_iff {T : DDGTree α} {ω : ℕ → Bool} {a : α} :
    T.output ω = some a ↔ ∃ k : ℕ, T.leaf (prefixList k ω) = some a := by
  classical
  rw [output_def]
  constructor
  · intro h
    split_ifs at h with hex
    exact ⟨Nat.find hex, h⟩
  · rintro ⟨k, hk⟩
    have hex : ∃ n, (T.leaf (prefixList n ω)).isSome :=
      ⟨k, Option.isSome_iff_exists.mpr ⟨a, hk⟩⟩
    simp only [hex, ↓reduceDIte]
    have huniq := leaf_prefixList_unique T ω (Nat.find_spec hex)
      (Option.isSome_iff_exists.mpr ⟨a, hk⟩)
    rw [huniq]
    exact hk

/-- Output probability of outcome `a : α` under `fairCoinSeqMeasure`. -/
noncomputable def outputProb (T : DDGTree α) (a : α) : ℝ≥0∞ :=
  fairCoinSeqMeasure {ω : ℕ → Bool | T.output ω = some a}

/-- Definitional unfolding of `DDGTree.outputProb`. -/
lemma outputProb_def (T : DDGTree α) (a : α) :
    T.outputProb a = fairCoinSeqMeasure {ω : ℕ → Bool | T.output ω = some a} := by rfl

/-- Exact series expression for `T.outputProb a` in terms of `T.levelCount a k`. -/
theorem outputProb_eq_tsum (T : DDGTree α) (a : α) :
    T.outputProb a = ∑' k : ℕ, (T.levelCount a k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := by
  classical
  let S : ℕ → Finset (List Bool) := fun k ↦ (T.leafNodes k).filter fun w ↦ T.leaf w = some a
  have hset : {ω : ℕ → Bool | T.output ω = some a} = ⋃ k : ℕ, ⋃ w ∈ S k, wordCylinder w := by
    ext ω
    simp only [Set.mem_ofPred_eq, output_eq_some_iff, Set.mem_iUnion, Finset.mem_filter,
      mem_leafNodes_iff, mem_wordCylinder_iff, S]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, prefixList k ω, ⟨⟨length_prefixList k ω, by simp [hk]⟩, hk⟩, by simp⟩
    · rintro ⟨k, w, ⟨⟨hwlen, _⟩, hwa⟩, hcyl⟩
      rw [hwlen] at hcyl
      exact ⟨k, hcyl ▸ hwa⟩
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ ⋃ w ∈ S k, wordCylinder w) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    simp only [Set.mem_iUnion, Finset.mem_filter, mem_leafNodes_iff, mem_wordCylinder_iff, S]
      at h₁ h₂
    rcases h₁ with ⟨w₁, ⟨⟨hl₁, hs₁⟩, _⟩, hw₁⟩
    rcases h₂ with ⟨w₂, ⟨⟨hl₂, hs₂⟩, _⟩, hw₂⟩
    rw [hl₁] at hw₁; rw [hl₂] at hw₂
    exact hne (leaf_prefixList_unique T ω (hw₁ ▸ hs₁) (hw₂ ▸ hs₂))
  rw [outputProb_def, hset, measure_iUnion hdisj]
  · refine tsum_congr fun k ↦ ?_
    rw [measure_biUnion_finset]
    · have hterm : ∀ w ∈ S k, fairCoinSeqMeasure (wordCylinder w) = (2 : ℝ≥0∞)⁻¹ ^ k := by
        intro w hw
        have hlen := (mem_leafNodes_iff.mp (Finset.mem_filter.mp hw).1).1
        rw [fairCoinSeqMeasure_wordCylinder, hlen]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, levelCount_def]
    · intro w₁ hw₁ w₂ hw₂ hne
      exact disjoint_wordCylinder_of_length_eq
        ((mem_leafNodes_iff.mp (Finset.mem_filter.mp hw₁).1).1.trans
          (mem_leafNodes_iff.mp (Finset.mem_filter.mp hw₂).1).1.symm) hne
    · intro w _; exact measurableSet_wordCylinder w
  · intro k
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun w _ ↦ measurableSet_wordCylinder w

/-- Real-valued series expression for `(T.outputProb a).toReal`. -/
theorem toReal_outputProb_eq_tsum (T : DDGTree α) (a : α) :
    (T.outputProb a).toReal = ∑' k : ℕ, (T.levelCount a k : ℝ) * (2 : ℝ)⁻¹ ^ k := by
  have hle : T.outputProb a ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hne : T.outputProb a ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
  rw [outputProb_eq_tsum] at hne ⊢
  rw [ENNReal.tsum_toReal_eq (fun k ↦ by
    have := ENNReal.natCast_ne_top (T.levelCount a k)
    have hpow : (2 : ℝ≥0∞)⁻¹ ^ k ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
    exact ENNReal.mul_ne_top this hpow)]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]

/-- `T.Generates p` holds when `T.outputProb a = p a` for every outcome `a : α`. -/
def Generates (T : DDGTree α) (p : PMF α) : Prop :=
  ∀ a : α, T.outputProb a = p a

/-- Definitional unfolding of `DDGTree.Generates`. -/
lemma generates_def (T : DDGTree α) (p : PMF α) :
    T.Generates p = ∀ a : α, T.outputProb a = p a := by rfl

/-- Equivalence characterization of `DDGTree.Generates`. -/
@[simp, grind =]
theorem generates_iff {T : DDGTree α} {p : PMF α} :
    T.Generates p ↔ ∀ a : α, T.outputProb a = p a := Iff.rfl

/-- Any DDG generating a probability mass function `p : PMF α` terminates
`fairCoinSeqMeasure`-almost everywhere. -/
theorem Generates.ae_flipCountENat_ne_top {T : DDGTree α} {p : PMF α} (hT : T.Generates p) :
    ∀ᵐ ω ∂fairCoinSeqMeasure, T.flipCountENat ω ≠ ⊤ := by
  have hterm : {ω : ℕ → Bool | T.flipCountENat ω ≠ ⊤} =
      ⋃ a : p.support, {ω : ℕ → Bool | T.output ω = some a.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, PMF.mem_support_iff]
    constructor
    · intro hne
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
      have hsome := flipCountENat_eq_coe_iff.mp hk.symm
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
      have hpos : p a ≠ 0 := by
        intro hp0
        have hout0 : T.outputProb a = 0 := (hT a).trans hp0
        rw [outputProb_def] at hout0
        have hcyl : wordCylinder (prefixList k ω) ⊆ {ω' | T.output ω' = some a} := by
          intro ω' hω'
          rw [mem_wordCylinder_iff, length_prefixList] at hω'
          exact output_eq_some_iff.mpr ⟨k, hω' ▸ ha⟩
        have hpos_m : 0 < fairCoinSeqMeasure (wordCylinder (prefixList k ω)) := by
          rw [fairCoinSeqMeasure_wordCylinder, length_prefixList]
          exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k
        have hle0 := (measure_mono hcyl).trans_eq hout0
        exact hpos_m.ne' (le_antisymm hle0 zero_le)
      exact ⟨a, hpos, output_eq_some_iff.mpr ⟨k, ha⟩⟩
    · rintro ⟨a, _, ha⟩
      obtain ⟨k, hk⟩ := output_eq_some_iff.mp ha
      have hcoe := flipCountENat_eq_coe_iff.mpr (Option.isSome_iff_exists.mpr ⟨a, hk⟩)
      rw [hcoe]
      exact WithTop.coe_ne_top
  have hmeas_union : fairCoinSeqMeasure {ω | T.flipCountENat ω ≠ ⊤} = 1 := by
    have : Countable p.support := p.support_countable
    have hdisj : Pairwise
        (Disjoint on fun a : p.support ↦ {ω : ℕ → Bool | T.output ω = some a.1}) := by
      intro a b hab
      rw [Function.onFun, Set.disjoint_left]
      intro ω ha hb
      rw [Set.mem_ofPred_eq] at ha hb
      exact hab (Subtype.ext (Option.some.inj (ha.symm.trans hb)))
    have hmeas_a : ∀ a : α, MeasurableSet {ω : ℕ → Bool | T.output ω = some a} := by
      intro a
      classical
      have hs : {ω : ℕ → Bool | T.output ω = some a} =
          ⋃ k : ℕ, ⋃ w ∈ (T.leafNodes k).filter (fun w ↦ T.leaf w = some a), wordCylinder w := by
        ext ω
        simp only [Set.mem_ofPred_eq, output_eq_some_iff, Set.mem_iUnion, Finset.mem_filter,
          mem_leafNodes_iff, mem_wordCylinder_iff]
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k, prefixList k ω, ⟨⟨length_prefixList k ω, by simp [hk]⟩, hk⟩, by simp⟩
        · rintro ⟨k, w, ⟨⟨hwlen, _⟩, hwa⟩, hcyl⟩
          rw [hwlen] at hcyl
          exact ⟨k, hcyl ▸ hwa⟩
      rw [hs]
      exact MeasurableSet.iUnion fun k ↦
        MeasurableSet.biUnion (Finset.countable_toSet _) fun w _ ↦ measurableSet_wordCylinder w
    rw [hterm, measure_iUnion hdisj (fun a ↦ hmeas_a a.1)]
    have hsum_eq : ∑' a : p.support, fairCoinSeqMeasure {ω | T.output ω = some a.1} =
        ∑' a : p.support, p a.1 := tsum_congr fun a ↦ hT a.1
    rw [hsum_eq, tsum_subtype p.support p]
    have hind : p.support.indicator p = p := Set.indicator_support
    rw [hind, p.tsum_coe]
  rw [ae_iff]
  have hcompl : {ω : ℕ → Bool | ¬ T.flipCountENat ω ≠ ⊤} =
      ({ω : ℕ → Bool | T.flipCountENat ω ≠ ⊤})ᶜ := by ext; simp
  have hm_ne : MeasurableSet {ω : ℕ → Bool | T.flipCountENat ω ≠ ⊤} := by
    have : {ω : ℕ → Bool | T.flipCountENat ω ≠ ⊤} =
        ({ω : ℕ → Bool | T.flipCountENat ω = ⊤})ᶜ := by ext; simp
    rw [this]
    exact (T.measurable_flipCountENat (measurableSet_singleton ⊤)).compl
  rw [hcompl, measure_compl hm_ne (measure_ne_top _ _), hmeas_union, measure_univ, tsub_self]

/-- Expected number of coin flips used by DDG tree `T`: $\mathbb{E}[N(T)] = \sum_{k=0}^\infty
\mathbb{P}(N(T) > k)$. -/
noncomputable def expectedFlips (T : DDGTree α) : ℝ :=
  ∑' k : ℕ, fairCoinSeqMeasure.real {ω : ℕ → Bool | (k : ℕ∞) < T.flipCountENat ω}

/-- Definitional unfolding of `DDGTree.expectedFlips`. -/
lemma expectedFlips_def (T : DDGTree α) :
    T.expectedFlips =
      ∑' k : ℕ, fairCoinSeqMeasure.real {ω : ℕ → Bool | (k : ℕ∞) < T.flipCountENat ω} := by rfl

/-- When the tail probabilities are summable and `T.Generates p`, `T.expectedFlips` equals the
Bochner expectation $\int (N(T)(\omega)).\mathrm{toNat}\,\mathrm{d}\mathbb{P}$. -/
theorem expectedFlips_eq_integral {T : DDGTree α} {p : PMF α} (hT : T.Generates p)
    (hsum : Summable fun k : ℕ ↦
      fairCoinSeqMeasure.real {ω : ℕ → Bool | (k : ℕ∞) < T.flipCountENat ω}) :
    T.expectedFlips = ∫ ω, ((ENat.toNat (T.flipCountENat ω) : ℕ) : ℝ) ∂fairCoinSeqMeasure := by
  let f : (ℕ → Bool) → ℝ≥0∞ := fun ω ↦ ((ENat.toNat (T.flipCountENat ω) : ℕ) : ℝ≥0∞)
  have hm_gt : ∀ k : ℕ, MeasurableSet {ω : ℕ → Bool | (k : ℕ∞) < T.flipCountENat ω} := fun k ↦ by
    rw [setOf_flipCountENat_gt_eq_biUnion]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun w _ ↦ measurableSet_wordCylinder w
  have hae_sum : (fun ω ↦ ∑' k : ℕ,
      {ω' : ℕ → Bool | (k : ℕ∞) < T.flipCountENat ω'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω) =ᵐ[fairCoinSeqMeasure] f := by
    filter_upwards [hT.ae_flipCountENat_ne_top] with ω hω
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω
    have hto : ENat.toNat (T.flipCountENat ω) = n := by rw [← hn]; rfl
    have hlt : ∀ k : ℕ, (k : ℕ∞) < T.flipCountENat ω ↔ k < n := fun k ↦ by
      rw [← hn]; exact WithTop.coe_lt_coe
    simp only [f, hto]
    have hts : (∑' k : ℕ, {ω' : ℕ → Bool | (k : ℕ∞) < T.flipCountENat ω'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω) =
        ∑ k ∈ Finset.range n, (1 : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range n)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        exact Set.indicator_of_mem ((hlt k).mpr hk) _
      · intro k hk
        rw [Finset.mem_range, not_lt] at hk
        exact Set.indicator_of_notMem (mt (hlt k).mp hk.not_gt) _
    rw [hts, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hlint : ∫⁻ ω, f ω ∂fairCoinSeqMeasure =
      ∑' k : ℕ, fairCoinSeqMeasure {ω : ℕ → Bool | (k : ℕ∞) < T.flipCountENat ω} := by
    rw [← lintegral_congr_ae hae_sum, lintegral_tsum fun k ↦
      (measurable_const.indicator (hm_gt k)).aemeasurable]
    refine tsum_congr fun k ↦ ?_
    simp [lintegral_indicator (hm_gt k)]
  have hofReal : ∑' k : ℕ, fairCoinSeqMeasure {ω : ℕ → Bool | (k : ℕ∞) < T.flipCountENat ω} =
      ENNReal.ofReal T.expectedFlips := by
    have heq := ENNReal.ofReal_tsum_of_nonneg
      (f := fun k : ℕ ↦ fairCoinSeqMeasure.real {ω : ℕ → Bool | (k : ℕ∞) < T.flipCountENat ω})
      (fun _ ↦ ENNReal.toReal_nonneg) hsum
    rw [expectedFlips_def, heq]
    exact tsum_congr fun k ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hnat_meas : Measurable (fun ω ↦ ((ENat.toNat (T.flipCountENat ω) : ℕ) : ℝ)) :=
    (measurable_from_top (α := ℕ) (β := ℝ)).comp
      ((measurable_from_top (α := ℕ∞) (β := ℕ)).comp T.measurable_flipCountENat)
  have hint_f : Integrable (fun ω ↦ ((ENat.toNat (T.flipCountENat ω) : ℕ) : ℝ))
      fairCoinSeqMeasure := by
    refine ⟨hnat_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun ω ↦ (‖((ENat.toNat (T.flipCountENat ω) : ℕ) : ℝ)‖ₑ)) = f := by
      ext ω
      simp [f]
    rw [hnorm, hlint, hofReal]
    exact ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    hint_f.aestronglyMeasurable]
  have hofReal_f : (fun ω ↦ ENNReal.ofReal ((ENat.toNat (T.flipCountENat ω) : ℕ) : ℝ)) = f := by
    ext ω
    simp [f]
  rw [hofReal_f, hlint, hofReal, ENNReal.toReal_ofReal]
  exact tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg

end DDGTree
end DDGTreeSection

end ProbabilityTheory
