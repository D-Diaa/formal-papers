module

public import PaperLib.Probability.MarkovChain.Controlled.Basic
public import TauCeti.Probability.Moments.Azuma

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.BorelCantelli

/-!
# Controlled Markov Chain Weak Mixing and Visit-Count Concentration

Weak temporal dependence (`cmcEtaBar`, `cmcDeltaNorm`, `HasBoundedEtaMixing`), Azuma–Hoeffding
concentration, and first-order consistency for empirical state-action visit counts of discrete-time
controlled Markov chains:

1. **Weak mixing coefficients and cumulative norm**: `ProbabilityTheory.cmcEtaCoeff`,
   `ProbabilityTheory.cmcEtaBar`, `ProbabilityTheory.cmcDeltaNorm`,
   `ProbabilityTheory.cmcDeltaNormOneIndexed`, and `ProbabilityTheory.HasBoundedEtaMixing`.
2. **Azuma–Hoeffding concentration and visit-count consistency**: finite-partition Doob
   martingale difference bounds on `cmcNaturalFiltration`, exponential concentration
   `ProbabilityTheory.measureReal_abs_cmcVisitCount_sub_integral_ge_le`, almost sure consistency
   `ProbabilityTheory.cmcVisitCount_div_integral_tendsto_ae`, convergence in measure
   `ProbabilityTheory.cmcVisitCount_div_integral_tendstoInMeasure`, and ergodic occupation rate
   limits `ProbabilityTheory.cmcVisitCount_div_nat_tendsto_ae` and
   `ProbabilityTheory.sqrt_nat_div_cmcVisitCount_tendsto_ae`.

## Main declarations

* `ProbabilityTheory.cmcEtaCoeff`, `ProbabilityTheory.cmcEtaBar`,
  `ProbabilityTheory.cmcEtaBar_nonneg`, `ProbabilityTheory.cmcEtaBar_le_one`,
  `ProbabilityTheory.cmcEtaCoeff_le_cmcEtaBar`
* `ProbabilityTheory.cmcDeltaNorm`, `ProbabilityTheory.cmcDeltaNormOneIndexed`,
  `ProbabilityTheory.HasBoundedEtaMixing`, `ProbabilityTheory.hasBoundedEtaMixing_def`,
  `ProbabilityTheory.hasBoundedEtaMixing_iff`
* `ProbabilityTheory.measureReal_abs_cmcVisitCount_sub_integral_ge_le`,
  `ProbabilityTheory.cmcVisitCount_div_integral_tendsto_ae`,
  `ProbabilityTheory.cmcVisitCount_div_integral_tendstoInMeasure`,
  `ProbabilityTheory.cmcVisitCount_div_nat_tendsto_ae`,
  `ProbabilityTheory.sqrt_nat_div_cmcVisitCount_tendsto_ae`
-/

@[expose] public section

open Filter Finset Function MeasureTheory MeasurableSpace Topology
open scoped ENNReal NNReal ProbabilityTheory BigOperators Matrix

namespace ProbabilityTheory

section MeasureRealHelpers

private lemma measureReal_inter_div_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Set Ω) : 0 ≤ P.real (A ∩ B) / P.real B :=
  div_nonneg measureReal_nonneg measureReal_nonneg

private lemma measureReal_inter_div_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Set Ω) : P.real (A ∩ B) / P.real B ≤ 1 := by
  by_cases hB : P.real B = 0
  · simp [hB]
  · have hB_pos : 0 < P.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hB)
    have hB_ne_top : P B ≠ ⊤ := by
      intro htop
      simp [Measure.real, htop] at hB
    exact div_le_one_of_le₀
      (measureReal_mono Set.inter_subset_right hB_ne_top) measureReal_nonneg

private lemma abs_measureReal_div_sub_div_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A₁ B₁ A₂ B₂ : Set Ω) :
    |P.real (A₁ ∩ B₁) / P.real B₁ - P.real (A₂ ∩ B₂) / P.real B₂| ≤ 1 := by
  have h1 : P.real (A₁ ∩ B₁) / P.real B₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_inter_div_nonneg P A₁ B₁, measureReal_inter_div_le_one P A₁ B₁⟩
  have h2 : P.real (A₂ ∩ B₂) / P.real B₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_inter_div_nonneg P A₂ B₂, measureReal_inter_div_le_one P A₂ B₂⟩
  exact (abs_sub_le_of_le_of_le h1.1 h1.2 h2.1 h2.2).trans_eq (sub_zero 1)

end MeasureRealHelpers

section WeakMixingDefs

/-- Pairwise weak-mixing coefficient `η_{i,j}(T, s₁, s₂, l₁, l₂, h)` measuring the absolute
difference in conditional probability of the block event `(X_j, a_j, ..., X_n, a_n) ∈ T` given
`(X_i = s₁, a_i = l₁, H_0^{i-1} = h)` versus `(X_i = s₂, a_i = l₂, H_0^{i-1} = h)`. -/
noncomputable def cmcEtaCoeff {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i j n : ℕ)
    (T : Set (Fin (n - j + 1) → S × A)) (s₁ s₂ : S) (l₁ l₂ : A) (h : Fin i → S × A) : ℝ :=
  |P.real ({ω | (fun r : Fin (n - j + 1) ↦ (X (j + r) ω, a (j + r) ω)) ∈ T} ∩
      {ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) /
    P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) -
   P.real ({ω | (fun r : Fin (n - j + 1) ↦ (X (j + r) ω, a (j + r) ω)) ∈ T} ∩
      {ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h) /
    P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)|

/-- Definitional formula for `cmcEtaCoeff`. -/
lemma cmcEtaCoeff_def {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i j n : ℕ)
    (T : Set (Fin (n - j + 1) → S × A)) (s₁ s₂ : S) (l₁ l₂ : A) (h : Fin i → S × A) :
    cmcEtaCoeff X a P i j n T s₁ s₂ l₁ l₂ h =
      |P.real ({ω | (fun r : Fin (n - j + 1) ↦ (X (j + r) ω, a (j + r) ω)) ∈ T} ∩
          {ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) /
        P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) -
       P.real ({ω | (fun r : Fin (n - j + 1) ↦ (X (j + r) ω, a (j + r) ω)) ∈ T} ∩
          {ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h) /
        P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)| :=
  rfl

/-- `cmcEtaCoeff` is nonnegative. -/
lemma cmcEtaCoeff_nonneg {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i j n : ℕ)
    (T : Set (Fin (n - j + 1) → S × A)) (s₁ s₂ : S) (l₁ l₂ : A) (h : Fin i → S × A) :
    0 ≤ cmcEtaCoeff X a P i j n T s₁ s₂ l₁ l₂ h :=
  abs_nonneg _

/-- `cmcEtaCoeff` is bounded above by `1`. -/
lemma cmcEtaCoeff_le_one {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i j n : ℕ)
    (T : Set (Fin (n - j + 1) → S × A)) (s₁ s₂ : S) (l₁ l₂ : A) (h : Fin i → S × A) :
    cmcEtaCoeff X a P i j n T s₁ s₂ l₁ l₂ h ≤ 1 := by
  rw [cmcEtaCoeff_def, Set.inter_assoc, Set.inter_assoc]
  exact abs_measureReal_div_sub_div_le_one P _ _ _ _

/-- Symmetry of `cmcEtaCoeff` in `(s₁, l₁)` and `(s₂, l₂)`. -/
lemma cmcEtaCoeff_comm {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i j n : ℕ)
    (T : Set (Fin (n - j + 1) → S × A)) (s₁ s₂ : S) (l₁ l₂ : A) (h : Fin i → S × A) :
    cmcEtaCoeff X a P i j n T s₁ s₂ l₁ l₂ h = cmcEtaCoeff X a P i j n T s₂ s₁ l₂ l₁ h :=
  abs_sub_comm _ _

/-- Uniform weak-mixing coefficient `\bar{η}_{i,j}` over horizon `n`: the supremum of
`cmcEtaCoeff X a P i j n T s₁ s₂ l₁ l₂ h` over all future events `T`, histories `h`, and
positive-probability state-action pairs `(s₁, l₁)`, `(s₂, l₂)` at time `i`. -/
noncomputable def cmcEtaBar {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i j n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (T : Set (Fin (n - j + 1) → S × A)) (s₁ s₂ : S) (l₁ l₂ : A)
    (h : Fin i → S × A),
    0 < P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) ∧
    0 < P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h) ∧
    r = cmcEtaCoeff X a P i j n T s₁ s₂ l₁ l₂ h}

/-- Definitional formula for `cmcEtaBar`. -/
lemma cmcEtaBar_def {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i j n : ℕ) :
    cmcEtaBar X a P i j n =
      sSup {r : ℝ | ∃ (T : Set (Fin (n - j + 1) → S × A)) (s₁ s₂ : S) (l₁ l₂ : A)
        (h : Fin i → S × A),
        0 < P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) ∧
        0 < P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h) ∧
        r = cmcEtaCoeff X a P i j n T s₁ s₂ l₁ l₂ h} :=
  rfl

/-- `cmcEtaBar` is nonnegative. -/
lemma cmcEtaBar_nonneg {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i j n : ℕ) :
    0 ≤ cmcEtaBar X a P i j n := by
  rw [cmcEtaBar_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨T, s₁, s₂, l₁, l₂, h, _, _, rfl⟩
  exact cmcEtaCoeff_nonneg X a P i j n T s₁ s₂ l₁ l₂ h

private lemma cmcEtaBar_set_bddAbove {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i j n : ℕ) :
    BddAbove {r : ℝ | ∃ (T : Set (Fin (n - j + 1) → S × A)) (s₁ s₂ : S) (l₁ l₂ : A)
      (h : Fin i → S × A),
      0 < P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) ∧
      0 < P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h) ∧
      r = cmcEtaCoeff X a P i j n T s₁ s₂ l₁ l₂ h} :=
  ⟨1, by
    rintro r ⟨T, s₁, s₂, l₁, l₂, h, _, _, rfl⟩
    exact cmcEtaCoeff_le_one X a P i j n T s₁ s₂ l₁ l₂ h⟩

/-- `cmcEtaBar` is bounded above by `1`. -/
lemma cmcEtaBar_le_one {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i j n : ℕ) :
    cmcEtaBar X a P i j n ≤ 1 := by
  rw [cmcEtaBar_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨T, s₁, s₂, l₁, l₂, h, _, _, rfl⟩
  exact cmcEtaCoeff_le_one X a P i j n T s₁ s₂ l₁ l₂ h

/-- Every positive-probability pairwise weak-mixing coefficient `cmcEtaCoeff` is bounded above by
`cmcEtaBar`. -/
lemma cmcEtaCoeff_le_cmcEtaBar {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i j n : ℕ)
    (T : Set (Fin (n - j + 1) → S × A)) (s₁ s₂ : S) (l₁ l₂ : A) (h : Fin i → S × A)
    (h1 : 0 < P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h))
    (h2 : 0 < P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)) :
    cmcEtaCoeff X a P i j n T s₁ s₂ l₁ l₂ h ≤ cmcEtaBar X a P i j n :=
  le_csSup (cmcEtaBar_set_bddAbove X a P i j n) ⟨T, s₁, s₂, l₁, l₂, h, h1, h2, rfl⟩

/-- Cumulative weak-mixing norm `‖Δ_n‖ = max_{0 ≤ i < n} (1 + ∑_{j = i+1}^{n-1} \bar{η}_{i,j})`
for `0 < n` (and `0` for `n = 0`). -/
noncomputable def cmcDeltaNorm {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (n : ℕ) : ℝ :=
  if hn : 0 < n then
    (Finset.univ : Finset (Fin n)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun i ↦ 1 + ∑ j ∈ Finset.Ico (i.1 + 1) n, cmcEtaBar X a P i.1 j (n - 1))
  else 0

/-- Definitional formula for `cmcDeltaNorm`. -/
lemma cmcDeltaNorm_def {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (n : ℕ) :
    cmcDeltaNorm X a P n =
      if hn : 0 < n then
        (Finset.univ : Finset (Fin n)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun i ↦ 1 + ∑ j ∈ Finset.Ico (i.1 + 1) n, cmcEtaBar X a P i.1 j (n - 1))
      else 0 :=
  rfl

/-- At horizon `0`, `cmcDeltaNorm` vanishes. -/
@[simp] lemma cmcDeltaNorm_zero {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) :
    cmcDeltaNorm X a P 0 = 0 := by
  simp [cmcDeltaNorm_def]

/-- For every `n ≥ 1`, `cmcDeltaNorm X a P n ≥ 1`. -/
lemma one_le_cmcDeltaNorm {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ cmcDeltaNorm X a P n := by
  have hn0 : 0 < n := hn
  rw [cmcDeltaNorm_def]
  split_ifs
  have h0 : (1 : ℝ) ≤ 1 + ∑ j ∈ Finset.Ico (0 + 1) n, cmcEtaBar X a P 0 j (n - 1) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ cmcEtaBar_nonneg X a P 0 j (n - 1))
  exact h0.trans (Finset.le_sup'
    (fun i : Fin n ↦ 1 + ∑ j ∈ Finset.Ico (i.1 + 1) n, cmcEtaBar X a P i.1 j (n - 1))
    (Finset.mem_univ (⟨0, hn0⟩ : Fin n)))

/-- For every `n ≥ 1`, `cmcDeltaNorm X a P n > 0`. -/
lemma cmcDeltaNorm_pos {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) {n : ℕ} (hn : 1 ≤ n) :
    0 < cmcDeltaNorm X a P n :=
  zero_lt_one.trans_le (one_le_cmcDeltaNorm X a P hn)

/-- `cmcDeltaNorm` is nonnegative for every `n : ℕ`. -/
lemma cmcDeltaNorm_nonneg {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (n : ℕ) :
    0 ≤ cmcDeltaNorm X a P n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (cmcDeltaNorm_pos X a P hn).le

/-- Each row sum `1 + ∑_{j = i+1}^{n-1} \bar{η}_{i,j}` (`i < n`) is bounded above by
`cmcDeltaNorm X a P n`. -/
lemma sum_cmcEtaBar_le_cmcDeltaNorm {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) {n i : ℕ} (hi : i < n) :
    1 + ∑ j ∈ Finset.Ico (i + 1) n, cmcEtaBar X a P i j (n - 1) ≤ cmcDeltaNorm X a P n := by
  have hn : 0 < n := by omega
  rw [cmcDeltaNorm_def, dite_eq_left hn]
  exact Finset.le_sup'
    (fun k : Fin n ↦ 1 + ∑ j ∈ Finset.Ico (k.1 + 1) n, cmcEtaBar X a P k.1 j (n - 1))
    (Finset.mem_univ (⟨i, hi⟩ : Fin n))

/-- One-indexed cumulative weak-mixing norm
`max_{1 ≤ i ≤ n} (1 + ∑_{j = i+1}^{n} \bar{η}_{i,j})` for `0 < n` (and `0` for `n = 0`). -/
noncomputable def cmcDeltaNormOneIndexed {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (n : ℕ) : ℝ :=
  if hn : 0 < n then
    (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
      (fun i ↦ 1 + ∑ j ∈ Finset.Icc (i + 1) n, cmcEtaBar X a P i j n)
  else 0

/-- Definitional formula for `cmcDeltaNormOneIndexed`. -/
lemma cmcDeltaNormOneIndexed_def {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (n : ℕ) :
    cmcDeltaNormOneIndexed X a P n =
      if hn : 0 < n then
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
          (fun i ↦ 1 + ∑ j ∈ Finset.Icc (i + 1) n, cmcEtaBar X a P i j n)
      else 0 :=
  rfl

/-- At horizon `0`, `cmcDeltaNormOneIndexed` vanishes. -/
@[simp] lemma cmcDeltaNormOneIndexed_zero {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) :
    cmcDeltaNormOneIndexed X a P 0 = 0 := by
  simp [cmcDeltaNormOneIndexed_def]

/-- For every `n ≥ 1`, `cmcDeltaNormOneIndexed X a P n ≥ 1`. -/
lemma one_le_cmcDeltaNormOneIndexed {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ cmcDeltaNormOneIndexed X a P n := by
  have hn' : 0 < n := by omega
  rw [cmcDeltaNormOneIndexed_def, dite_eq_left hn']
  have h1 : (1 : ℝ) ≤ 1 + ∑ j ∈ Finset.Icc (1 + 1) n, cmcEtaBar X a P 1 j n :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ cmcEtaBar_nonneg X a P 1 j n)
  exact h1.trans (Finset.le_sup'
    (fun i ↦ 1 + ∑ j ∈ Finset.Icc (i + 1) n, cmcEtaBar X a P i j n)
    (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))

/-- Uniform boundedness of cumulative weak-mixing norms: there exists `C_Δ > 1` such that
`cmcDeltaNorm X a P n ≤ C_Δ` for all `n ≥ 1`. -/
def HasBoundedEtaMixing {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) : Prop :=
  ∃ C_Δ > 1, ∀ n ≥ 1, cmcDeltaNorm X a P n ≤ C_Δ

/-- Definitional unfolding for `HasBoundedEtaMixing`. -/
lemma hasBoundedEtaMixing_def {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) :
    HasBoundedEtaMixing X a P ↔ ∃ C_Δ > 1, ∀ n ≥ 1, cmcDeltaNorm X a P n ≤ C_Δ :=
  Iff.rfl

/-- Characterization of `HasBoundedEtaMixing`. -/
@[simp, grind =]
lemma hasBoundedEtaMixing_iff {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) :
    HasBoundedEtaMixing X a P ↔ ∃ C_Δ > 1, ∀ n ≥ 1, cmcDeltaNorm X a P n ≤ C_Δ :=
  Iff.rfl

/-- Any uniform upper bound `B` on `cmcDeltaNorm X a P n` (`n ≥ 1`) implies
`HasBoundedEtaMixing X a P` (with constant `max B 2 > 1`). -/
lemma hasBoundedEtaMixing_of_cmcDeltaNorm_le {Ω S A : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {P : Measure Ω} {B : ℝ}
    (hB : ∀ n ≥ 1, cmcDeltaNorm X a P n ≤ B) :
    HasBoundedEtaMixing X a P :=
  ⟨max B 2, lt_of_lt_of_le (by norm_num) (le_max_right B 2),
    fun n hn ↦ (hB n hn).trans (le_max_left B 2)⟩

end WeakMixingDefs

section AzumaConcentration

private lemma cmcHistoryEvent_disjoint {Ω S A : Type*}
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (i : ℕ) :
    Pairwise (Disjoint on cmcHistoryEvent X a i) := by
  intro w₁ w₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro ω h1 h2
  exact hne (funext fun r ↦ (h1 r).symm.trans (h2 r))

private lemma cmcHistoryEvent_snoc_eq {Ω S A : Type*}
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (i : ℕ) (h : Fin i → S × A) (s : S) (l : A) :
    cmcHistoryEvent X a i (Fin.snoc h (s, l)) =
      {ω | X i ω = s ∧ a i ω = l} ∩ cmcPreHistoryEvent X a i h := by
  ext ω
  simp only [mem_cmcHistoryEvent_iff, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Set.mem_inter_iff, Set.mem_ofPred_eq, mem_cmcPreHistoryEvent_iff, Prod.ext_iff]
  tauto

private noncomputable def cmcCondStep {Ω S A : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i : ℕ) (g : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ w : Fin (i + 1) → S × A, (cmcHistoryEvent X a i w).indicator
    (fun _ ↦ (∫ ω' in cmcHistoryEvent X a i w, g ω' ∂P) / P.real (cmcHistoryEvent X a i w)) ω

private lemma cmcCondStep_eq_of_mem {Ω S A : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i : ℕ) (g : Ω → ℝ)
    {w₀ : Fin (i + 1) → S × A} {ω : Ω} (hω : ω ∈ cmcHistoryEvent X a i w₀) :
    cmcCondStep X a P i g ω =
      (∫ ω' in cmcHistoryEvent X a i w₀, g ω' ∂P) / P.real (cmcHistoryEvent X a i w₀) := by
  rw [cmcCondStep, Finset.sum_eq_single w₀]
  · exact Set.indicator_of_mem hω _
  · intro w _ hne
    exact Set.indicator_of_notMem
      (Set.disjoint_left.mp (cmcHistoryEvent_disjoint X a i hne.symm) hω) _
  · intro hmem
    exact absurd (Finset.mem_univ w₀) hmem

private lemma condExp_eq_ae_cmcCondStep {Ω S A : Type*} [MeasurableSpace Ω]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i))
    (P : Measure Ω) [IsProbabilityMeasure P] (i : ℕ) {g : Ω → ℝ} (hg : Integrable g P) :
    P[g | cmcNaturalFiltration X a hX ha i] =ᵐ[P] cmcCondStep X a P i g := by
  classical
  let ℱ := cmcNaturalFiltration X a hX ha
  have hmeas : Measurable[ℱ i] (cmcCondStep X a P i g) :=
    Finset.measurable_sum Finset.univ fun w _ ↦
      measurable_const.indicator (measurableSet_cmcHistoryEvent_cmcNaturalFiltration X a hX ha i w)
  have hint : Integrable (cmcCondStep X a P i g) P :=
    integrable_finsetSum Finset.univ fun w _ ↦
      (integrable_const _).indicator (measurableSet_cmcHistoryEvent X a hX ha i w)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) hg (fun _ _ _ ↦ hint.integrableOn)
    (fun E hE _ ↦ ?_) hmeas.stronglyMeasurable.aestronglyMeasurable).symm
  let Φ : Ω → (Fin (i + 1) → S × A) := fun ω r ↦ (X r ω, a r ω)
  have hE_comap : MeasurableSet[MeasurableSpace.comap Φ inferInstance] E :=
    (cmcNaturalFiltration_eq_comap_prefix X a hX ha i) ▸ hE
  obtain ⟨B, _, rfl⟩ := hE_comap
  let s : Finset (Fin (i + 1) → S × A) := B.toFinset
  have hpre_eq : Φ ⁻¹' B = ⋃ w ∈ s, cmcHistoryEvent X a i w := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_toFinset, s, mem_cmcHistoryEvent_iff]
    exact ⟨fun hω ↦ ⟨Φ ω, hω, fun _ ↦ rfl⟩, fun ⟨w, hwB, hωw⟩ ↦ (funext hωw : Φ ω = w) ▸ hwB⟩
  have hmw : ∀ w ∈ s, MeasurableSet (cmcHistoryEvent X a i w) :=
    fun w _ ↦ measurableSet_cmcHistoryEvent X a hX ha i w
  have hdisj : Set.Pairwise (s : Set (Fin (i + 1) → S × A)) (Disjoint on cmcHistoryEvent X a i) :=
    fun _ _ _ _ hne ↦ cmcHistoryEvent_disjoint X a i hne
  rw [hpre_eq, integral_biUnion_finset s hmw hdisj (fun _ _ ↦ hint.integrableOn),
    integral_biUnion_finset s hmw hdisj (fun _ _ ↦ hg.integrableOn)]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hcongr : ∫ ω in cmcHistoryEvent X a i w, cmcCondStep X a P i g ω ∂P =
      ∫ _ω in cmcHistoryEvent X a i w,
        (∫ ω' in cmcHistoryEvent X a i w, g ω' ∂P) / P.real (cmcHistoryEvent X a i w) ∂P :=
    setIntegral_congr_fun (hmw w hw) fun ω hω ↦ cmcCondStep_eq_of_mem X a P i g hω
  rw [hcongr, setIntegral_const, smul_eq_mul]
  by_cases hP0 : P.real (cmcHistoryEvent X a i w) = 0
  · have hP_null : P (cmcHistoryEvent X a i w) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).1 hP0
    rw [hP0, zero_mul]
    exact (setIntegral_measure_zero g hP_null).symm
  · rw [mul_div_cancel₀ _ hP0]

private lemma ae_pos_cmcHistoryEvent {Ω S A : Type*} [MeasurableSpace Ω]
    [Finite S] [Finite A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) [IsProbabilityMeasure P] (i : ℕ) :
    ∀ᵐ ω ∂P, ∀ w : Fin (i + 1) → S × A,
      ω ∈ cmcHistoryEvent X a i w → 0 < P.real (cmcHistoryEvent X a i w) := by
  let S₀ : Set (Fin (i + 1) → S × A) := {w | P.real (cmcHistoryEvent X a i w) = 0}
  have hZ : P (⋃ w ∈ S₀, cmcHistoryEvent X a i w) = 0 :=
    (measure_biUnion_null_iff (Set.toFinite S₀).countable).2 fun w hw ↦
      (measureReal_eq_zero_iff (measure_ne_top P _)).1 hw
  filter_upwards [compl_mem_ae_iff.2 hZ] with ω hω w hw
  by_contra! hle
  have h0 : P.real (cmcHistoryEvent X a i w) = 0 := le_antisymm hle measureReal_nonneg
  exact hω (Set.mem_biUnion h0 hw)

private lemma abs_sub_sum_mul_le {ι : Type*} (s : Finset ι) (w b : ι → ℝ) (a M : ℝ)
    (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (hb : ∀ x ∈ s, 0 < w x → |a - b x| ≤ M) :
    |a - ∑ x ∈ s, w x * b x| ≤ M := by
  have hdiff : a - ∑ x ∈ s, w x * b x = ∑ x ∈ s, w x * (a - b x) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  rw [hdiff]
  calc |∑ x ∈ s, w x * (a - b x)|
      ≤ ∑ x ∈ s, |w x * (a - b x)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ s, w x * |a - b x| :=
        Finset.sum_congr rfl fun x hx ↦ by rw [abs_mul, abs_of_nonneg (hw0 x hx)]
    _ ≤ ∑ x ∈ s, w x * M := Finset.sum_le_sum fun x hx ↦ by
        rcases eq_or_lt_of_le (hw0 x hx) with h0 | hpos
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left (hb x hx hpos) (hw0 x hx)
    _ = M := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma setIntegral_cmcVisitCount_div_eq {Ω S A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i))
    (P : Measure Ω) [IsProbabilityMeasure P] (s : S) (l : A) (n : ℕ) (H : Set Ω) :
    (∫ ω in H, (cmcVisitCount X a s l n ω : ℝ) ∂P) / P.real H =
      ∑ m ∈ Finset.range n, P.real (H ∩ {ω | X m ω = s ∧ a m ω = l}) / P.real H := by
  classical
  let A_m : ℕ → Set Ω := fun m ↦ {ω | X m ω = s ∧ a m ω = l}
  have hAm_meas : ∀ m, MeasurableSet (A_m m) := fun m ↦
    ((hX m) (measurableSet_singleton s)).inter ((ha m) (measurableSet_singleton l))
  have hf_eq : (fun ω ↦ (cmcVisitCount X a s l n ω : ℝ)) =
      fun ω ↦ ∑ m ∈ Finset.range n, (A_m m).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    simp only [cmcVisitCount_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : X m ω = s ∧ a m ω = l
    · have hm' : ω ∈ A_m m := hm
      simp [hm, Set.indicator_of_mem hm']
    · have hm' : ω ∉ A_m m := hm
      simp [hm, Set.indicator_of_notMem hm']
  rw [hf_eq, integral_finsetSum (Finset.range n) (fun m _ ↦
    ((integrable_const (1 : ℝ)).indicator (hAm_meas m)).integrableOn), Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [setIntegral_indicator (hAm_meas m), Set.inter_comm, setIntegral_one_eq_measureReal]

private lemma abs_atom_avg_visitCount_sub_le {Ω S A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i))
    (P : Measure Ω) [IsProbabilityMeasure P] (s : S) (l : A) (n : ℕ)
    {i : ℕ} (hi : i < n) (h : Fin i → S × A) (p₁ p₂ : S × A)
    (h1 : 0 < P.real (cmcHistoryEvent X a i (Fin.snoc h p₁)))
    (h2 : 0 < P.real (cmcHistoryEvent X a i (Fin.snoc h p₂))) :
    |(∫ ω in cmcHistoryEvent X a i (Fin.snoc h p₁), (cmcVisitCount X a s l n ω : ℝ) ∂P) /
        P.real (cmcHistoryEvent X a i (Fin.snoc h p₁)) -
     (∫ ω in cmcHistoryEvent X a i (Fin.snoc h p₂), (cmcVisitCount X a s l n ω : ℝ) ∂P) /
        P.real (cmcHistoryEvent X a i (Fin.snoc h p₂))| ≤
      1 + ∑ m ∈ Finset.Ico (i + 1) n, cmcEtaBar X a P i m (n - 1) := by
  let H₁ := cmcHistoryEvent X a i (Fin.snoc h p₁)
  let H₂ := cmcHistoryEvent X a i (Fin.snoc h p₂)
  rw [setIntegral_cmcVisitCount_div_eq X a hX ha P s l n H₁,
    setIntegral_cmcVisitCount_div_eq X a hX ha P s l n H₂, ← Finset.sum_sub_distrib]
  have hH₁_eq : H₁ = {ω | X i ω = p₁.1 ∧ a i ω = p₁.2} ∩ cmcPreHistoryEvent X a i h :=
    cmcHistoryEvent_snoc_eq X a i h p₁.1 p₁.2
  have hH₂_eq : H₂ = {ω | X i ω = p₂.1 ∧ a i ω = p₂.2} ∩ cmcPreHistoryEvent X a i h :=
    cmcHistoryEvent_snoc_eq X a i h p₂.1 p₂.2
  have h1' : 0 < P.real ({ω | X i ω = p₁.1 ∧ a i ω = p₁.2} ∩ cmcPreHistoryEvent X a i h) :=
    hH₁_eq ▸ h1
  have h2' : 0 < P.real ({ω | X i ω = p₂.1 ∧ a i ω = p₂.2} ∩ cmcPreHistoryEvent X a i h) :=
    hH₂_eq ▸ h2
  have hterm : ∀ m ∈ Finset.range n,
      |P.real (H₁ ∩ {ω | X m ω = s ∧ a m ω = l}) / P.real H₁ -
       P.real (H₂ ∩ {ω | X m ω = s ∧ a m ω = l}) / P.real H₂| ≤
      (if m = i then (1 : ℝ) else 0) +
        (if i < m then cmcEtaBar X a P i m (n - 1) else 0) := by
    intro m hm
    rw [Finset.mem_range] at hm
    rcases lt_trichotomy m i with hmi | rfl | him
    · simp only [hmi.ne, ↓reduceIte, not_lt.mpr hmi.le, add_zero]
      have hsub : H₁ ⊆ cmcPreHistoryEvent X a i h ∧ H₂ ⊆ cmcPreHistoryEvent X a i h :=
        ⟨hH₁_eq ▸ Set.inter_subset_right, hH₂_eq ▸ Set.inter_subset_right⟩
      by_cases hsl : h ⟨m, hmi⟩ = (s, l)
      · have h1_eq : H₁ ∩ {ω | X m ω = s ∧ a m ω = l} = H₁ :=
          Set.inter_eq_left.2 fun ω hω ↦ Prod.ext_iff.1 ((hsub.1 hω ⟨m, hmi⟩).trans hsl)
        have h2_eq : H₂ ∩ {ω | X m ω = s ∧ a m ω = l} = H₂ :=
          Set.inter_eq_left.2 fun ω hω ↦ Prod.ext_iff.1 ((hsub.2 hω ⟨m, hmi⟩).trans hsl)
        rw [h1_eq, h2_eq, div_self h1.ne', div_self h2.ne', sub_self, abs_zero]
      · have h1_eq : H₁ ∩ {ω | X m ω = s ∧ a m ω = l} = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]
          intro hω hx ma
          exact hsl ((hsub.1 hω ⟨m, hmi⟩).symm.trans (Prod.ext hx ma))
        have h2_eq : H₂ ∩ {ω | X m ω = s ∧ a m ω = l} = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]
          intro hω hx ma
          exact hsl ((hsub.2 hω ⟨m, hmi⟩).symm.trans (Prod.ext hx ma))
        simp [h1_eq, h2_eq]
    · simp only [↓reduceIte, lt_self_iff_false, add_zero]
      rw [Set.inter_comm H₁, Set.inter_comm H₂]
      exact abs_measureReal_div_sub_div_le_one P _ H₁ _ H₂
    · simp only [him.ne', ↓reduceIte, him, zero_add]
      let T : Set (Fin ((n - 1) - m + 1) → S × A) := {u | u ⟨0, Nat.zero_lt_succ _⟩ = (s, l)}
      have hT_eq : {ω | (fun r : Fin ((n - 1) - m + 1) ↦ (X (m + r) ω, a (m + r) ω)) ∈ T} =
          {ω | X m ω = s ∧ a m ω = l} := by
        ext ω
        simp only [T, Set.mem_ofPred_eq, add_zero, Prod.ext_iff]
      have h1_set : H₁ ∩ {ω | X m ω = s ∧ a m ω = l} =
          {ω | X m ω = s ∧ a m ω = l} ∩ {ω | X i ω = p₁.1 ∧ a i ω = p₁.2} ∩
            cmcPreHistoryEvent X a i h := by
        rw [hH₁_eq, Set.inter_comm]
        simp [Set.inter_assoc]
      have h2_set : H₂ ∩ {ω | X m ω = s ∧ a m ω = l} =
          {ω | X m ω = s ∧ a m ω = l} ∩ {ω | X i ω = p₂.1 ∧ a i ω = p₂.2} ∩
            cmcPreHistoryEvent X a i h := by
        rw [hH₂_eq, Set.inter_comm]
        simp [Set.inter_assoc]
      have hcoeff :
          |P.real (H₁ ∩ {ω | X m ω = s ∧ a m ω = l}) / P.real H₁ -
           P.real (H₂ ∩ {ω | X m ω = s ∧ a m ω = l}) / P.real H₂| =
            cmcEtaCoeff X a P i m (n - 1) T p₁.1 p₂.1 p₁.2 p₂.2 h := by
        rw [cmcEtaCoeff_def, hT_eq, h1_set, h2_set, ← hH₁_eq, ← hH₂_eq]
      rw [hcoeff]
      exact cmcEtaCoeff_le_cmcEtaBar X a P i m (n - 1) T p₁.1 p₂.1 p₁.2 p₂.2 h h1' h2'
  calc |∑ m ∈ Finset.range n,
          (P.real (H₁ ∩ {ω | X m ω = s ∧ a m ω = l}) / P.real H₁ -
           P.real (H₂ ∩ {ω | X m ω = s ∧ a m ω = l}) / P.real H₂)|
      ≤ ∑ m ∈ Finset.range n,
          |P.real (H₁ ∩ {ω | X m ω = s ∧ a m ω = l}) / P.real H₁ -
           P.real (H₂ ∩ {ω | X m ω = s ∧ a m ω = l}) / P.real H₂| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range n,
          ((if m = i then (1 : ℝ) else 0) +
            (if i < m then cmcEtaBar X a P i m (n - 1) else 0)) :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.range n, if m = i then (1 : ℝ) else 0) +
          (∑ m ∈ Finset.range n, if i < m then cmcEtaBar X a P i m (n - 1) else 0) :=
        Finset.sum_add_distrib
    _ = 1 + ∑ m ∈ Finset.Ico (i + 1) n, cmcEtaBar X a P i m (n - 1) := by
        congr 1
        · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hi)]
        · rw [← Finset.sum_filter]
          have hset : (Finset.range n).filter (fun m ↦ i < m) = Finset.Ico (i + 1) n := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            omega
          rw [hset]

/-- **Azuma–Hoeffding concentration for controlled Markov chain empirical visit counts**: for any
state `s : S`, action `l : A`, horizon `n ≥ 1`, and threshold `t ≥ 0`,
`P(|N_n(s, l) - E[N_n(s, l)]| ≥ t) ≤ 2 * exp (- t^2 / (2 * n * ‖Δ_n‖^2))`. -/
theorem measureReal_abs_cmcVisitCount_sub_integral_ge_le
    {Ω S A : Type*} [MeasurableSpace Ω]
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i))
    (P : Measure Ω) [IsProbabilityMeasure P] (s : S) (l : A) (n : ℕ) (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(cmcVisitCount X a s l n ω : ℝ) -
        ∫ ω', (cmcVisitCount X a s l n ω' : ℝ) ∂P|} ≤
      2 * Real.exp (- t ^ 2 / (2 * (n : ℝ) * (cmcDeltaNorm X a P n) ^ 2)) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have : Fintype A := Fintype.ofFinite A
  let ℱ := cmcNaturalFiltration X a hX ha
  let f : Ω → ℝ := fun ω ↦ (cmcVisitCount X a s l n ω : ℝ)
  let μf : ℝ := ∫ ω, f ω ∂P
  have hf_meas : Measurable f :=
    measurable_from_top.comp (measurable_cmcVisitCount X a hX ha s l n)
  have hf_int : Integrable f P := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable n (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (cmcVisitCount_le X a s l n ω)
  let V : ℕ → Ω → ℝ
    | 0 => fun ω ↦ P[f | ℱ 0] ω - μf
    | i + 1 => fun ω ↦ P[f | ℱ (i + 1)] ω - P[f | ℱ i] ω
  have hV_adapted : StronglyAdapted ℱ V := by
    intro i
    cases i with
    | zero => exact stronglyMeasurable_condExp.sub stronglyMeasurable_const
    | succ k =>
      exact stronglyMeasurable_condExp.sub
        (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))
  have hV_mean0 : ∫ ω, V 0 ω ∂P = 0 := by
    change ∫ ω, P[f | ℱ 0] ω - μf ∂P = 0
    rw [integral_sub integrable_condExp (integrable_const μf), integral_condExp (ℱ.le 0),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hV_mean : ∀ i < n - 1, P[V (i + 1) | ℱ i] =ᵐ[P] 0 := by
    intro i _
    have hsub : P[P[f | ℱ (i + 1)] - P[f | ℱ i] | ℱ i] =ᵐ[P]
        P[P[f | ℱ (i + 1)] | ℱ i] - P[P[f | ℱ i] | ℱ i] :=
      condExp_sub (m := ℱ i) integrable_condExp integrable_condExp
    have h1 : P[P[f | ℱ (i + 1)] | ℱ i] =ᵐ[P] P[f | ℱ i] :=
      condExp_condExp_of_le (ℱ.mono (Nat.le_succ i)) (ℱ.le (i + 1))
    have h2 : P[P[f | ℱ i] | ℱ i] = P[f | ℱ i] :=
      condExp_of_stronglyMeasurable (ℱ.le i) stronglyMeasurable_condExp integrable_condExp
    change P[fun ω ↦ P[f | ℱ (i + 1)] ω - P[f | ℱ i] ω | ℱ i] =ᵐ[P] 0
    filter_upwards [hsub, h1] with ω hω h1ω
    simp only [Pi.sub_apply, Pi.zero_apply] at hω h1ω ⊢
    change P[P[f | ℱ (i + 1)] - P[f | ℱ i] | ℱ i] ω = 0
    rw [hω, h1ω, h2, sub_self]
  have hsum_pt : ∀ m ≥ 1, ∀ ω, ∑ i ∈ Finset.range m, V i ω = P[f | ℱ (m - 1)] ω - μf := by
    intro m hm ω
    induction m with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [V]
      | succ j =>
        rw [Finset.sum_range_succ, ih (by omega)]
        change (P[f | ℱ j] ω - μf) + (P[f | ℱ (j + 1)] ω - P[f | ℱ j] ω) =
          P[f | ℱ (j + 1)] ω - μf
        ring
  have hf_meas_pred : Measurable[ℱ (n - 1)] f := by
    have heq : f = fun ω ↦ ∑ j ∈ Finset.range n,
        if X j ω = s ∧ a j ω = l then (1 : ℝ) else 0 := by
      ext ω
      simp [f, cmcVisitCount_def]
    rw [heq]
    refine Finset.measurable_sum (Finset.range n) fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hjn : j ≤ n - 1 := by omega
    exact Measurable.ite
      (((adapted_state_cmcNaturalFiltration X a hX ha).measurable_le hjn
          (measurableSet_singleton s)).inter
        ((adapted_action_cmcNaturalFiltration X a hX ha).measurable_le hjn
          (measurableSet_singleton l)))
      measurable_const measurable_const
  have hsum_ae : (fun ω ↦ ∑ i ∈ Finset.range n, V i ω) =ᵐ[P] (fun ω ↦ f ω - μf) := by
    have hce := condExp_of_stronglyMeasurable (ℱ.le (n - 1)) hf_meas_pred.stronglyMeasurable hf_int
    exact Eventually.of_forall fun ω ↦ by dsimp only; rw [hsum_pt n hn ω, hce]
  let b : ℕ → ℝ≥0 := fun _ ↦ ⟨cmcDeltaNorm X a P n, cmcDeltaNorm_nonneg X a P n⟩
  have hV_bound : ∀ i < n, ∀ᵐ ω ∂P, |V i ω| ≤ (b i : ℝ) := by
    intro i hi
    let M_i : ℝ := 1 + ∑ m ∈ Finset.Ico (i + 1) n, cmcEtaBar X a P i m (n - 1)
    have hM_i_le : M_i ≤ (b i : ℝ) := sum_cmcEtaBar_le_cmcDeltaNorm X a P hi
    cases i with
    | zero =>
      filter_upwards [condExp_eq_ae_cmcCondStep X a hX ha P 0 hf_int,
        ae_pos_cmcHistoryEvent X a P 0] with ω hce hpos
      have hV0 : V 0 ω = cmcCondStep X a P 0 f ω - μf := by
        change P[f | ℱ 0] ω - μf = _; rw [hce]
      let w₁ : Fin 1 → S × A := fun r ↦ (X r ω, a r ω)
      have hw₁_mem : ω ∈ cmcHistoryEvent X a 0 w₁ := fun _ ↦ rfl
      have hpos₁ : 0 < P.real (cmcHistoryEvent X a 0 w₁) := hpos w₁ hw₁_mem
      rw [hV0, cmcCondStep_eq_of_mem X a P 0 f hw₁_mem]
      let atomAvg : (Fin 1 → S × A) → ℝ := fun w ↦
        (∫ ω' in cmcHistoryEvent X a 0 w, f ω' ∂P) / P.real (cmcHistoryEvent X a 0 w)
      have huniv0 : (⋃ w ∈ (Finset.univ : Finset (Fin 1 → S × A)), cmcHistoryEvent X a 0 w) =
          Set.univ :=
        Set.ext fun ω' ↦ ⟨fun _ ↦ trivial,
          fun _ ↦ Set.mem_iUnion₂.2 ⟨fun r ↦ (X r ω', a r ω'), Finset.mem_univ _, fun _ ↦ rfl⟩⟩
      have hmw0 : ∀ w ∈ (Finset.univ : Finset (Fin 1 → S × A)),
          MeasurableSet (cmcHistoryEvent X a 0 w) :=
        fun w _ ↦ measurableSet_cmcHistoryEvent X a hX ha 0 w
      have hdisj0 : Set.Pairwise ((Finset.univ : Finset (Fin 1 → S × A)) : Set (Fin 1 → S × A))
          (Disjoint on cmcHistoryEvent X a 0) :=
        fun _ _ _ _ hne ↦ cmcHistoryEvent_disjoint X a 0 hne
      have hμf_eq : μf = ∑ w : Fin 1 → S × A, P.real (cmcHistoryEvent X a 0 w) * atomAvg w := by
        rw [show μf = ∫ ω' in Set.univ, f ω' ∂P from setIntegral_univ.symm, ← huniv0,
          integral_biUnion_finset Finset.univ hmw0 hdisj0 (fun _ _ ↦ hf_int.integrableOn)]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        dsimp only [atomAvg]
        by_cases hPw : P.real (cmcHistoryEvent X a 0 w) = 0
        · have hnull : P (cmcHistoryEvent X a 0 w) = 0 :=
            (measureReal_eq_zero_iff (measure_ne_top P _)).1 hPw
          rw [hPw, zero_mul, setIntegral_measure_zero f hnull]
        · rw [mul_div_cancel₀ _ hPw]
      have hw_sum : ∑ w : Fin 1 → S × A, P.real (cmcHistoryEvent X a 0 w) = 1 := by
        rw [← measureReal_biUnion_finset (μ := P) hdisj0 hmw0, huniv0, probReal_univ]
      have hw₁_snoc : w₁ = Fin.snoc Fin.elim0 (w₁ 0) := by
        ext r <;> fin_cases r <;> rfl
      rw [hμf_eq]
      refine (abs_sub_sum_mul_le Finset.univ (fun w ↦ P.real (cmcHistoryEvent X a 0 w)) atomAvg
        (atomAvg w₁) M_i (fun _ _ ↦ measureReal_nonneg) hw_sum
        fun w₂ _ hpos₂ ↦ ?_).trans hM_i_le
      have hw₂_snoc : w₂ = Fin.snoc Fin.elim0 (w₂ 0) := by
        ext r <;> fin_cases r <;> rfl
      dsimp only [atomAvg]
      rw [hw₁_snoc, hw₂_snoc]
      exact abs_atom_avg_visitCount_sub_le X a hX ha P s l n hi Fin.elim0 (w₁ 0) (w₂ 0)
        (hw₁_snoc ▸ hpos₁) (hw₂_snoc ▸ hpos₂)
    | succ k =>
      filter_upwards [condExp_eq_ae_cmcCondStep X a hX ha P (k + 1) hf_int,
        condExp_eq_ae_cmcCondStep X a hX ha P k hf_int,
        ae_pos_cmcHistoryEvent X a P (k + 1),
        ae_pos_cmcHistoryEvent X a P k] with ω hce1 hce0 hpos1 hpos0
      have hVk : V (k + 1) ω = cmcCondStep X a P (k + 1) f ω - cmcCondStep X a P k f ω := by
        change P[f | ℱ (k + 1)] ω - P[f | ℱ k] ω = _; rw [hce1, hce0]
      let w₁ : Fin (k + 2) → S × A := fun r ↦ (X r ω, a r ω)
      let h_pref : Fin (k + 1) → S × A := Fin.init w₁
      have hw₁_mem : ω ∈ cmcHistoryEvent X a (k + 1) w₁ := fun _ ↦ rfl
      have hpref_mem : ω ∈ cmcHistoryEvent X a k h_pref := fun r ↦ rfl
      have hpos₁ : 0 < P.real (cmcHistoryEvent X a (k + 1) w₁) := hpos1 w₁ hw₁_mem
      have hpos_pref : 0 < P.real (cmcHistoryEvent X a k h_pref) := hpos0 h_pref hpref_mem
      rw [hVk, cmcCondStep_eq_of_mem X a P (k + 1) f hw₁_mem,
        cmcCondStep_eq_of_mem X a P k f hpref_mem]
      let wt : S × A → ℝ := fun p ↦
        P.real (cmcHistoryEvent X a (k + 1) (Fin.snoc h_pref p)) /
          P.real (cmcHistoryEvent X a k h_pref)
      let atomAvg : S × A → ℝ := fun p ↦
        (∫ ω' in cmcHistoryEvent X a (k + 1) (Fin.snoc h_pref p), f ω' ∂P) /
          P.real (cmcHistoryEvent X a (k + 1) (Fin.snoc h_pref p))
      have hmp : ∀ p ∈ (Finset.univ : Finset (S × A)),
          MeasurableSet (cmcHistoryEvent X a (k + 1) (Fin.snoc h_pref p)) :=
        fun p _ ↦ measurableSet_cmcHistoryEvent X a hX ha (k + 1) _
      have hdisj : Set.Pairwise ((Finset.univ : Finset (S × A)) : Set (S × A))
          (Disjoint on fun p ↦ cmcHistoryEvent X a (k + 1) (Fin.snoc h_pref p)) := by
        intro p₁ _ p₂ _ hne
        exact cmcHistoryEvent_disjoint X a (k + 1) (fun h_eq ↦
          hne (by simpa using congrArg (fun u ↦ u (Fin.last (k + 1))) h_eq))
      have hunion : (⋃ p ∈ (Finset.univ : Finset (S × A)),
          cmcHistoryEvent X a (k + 1) (Fin.snoc h_pref p)) = cmcHistoryEvent X a k h_pref :=
        Set.ext fun ω' ↦ ⟨fun hω' ↦ let ⟨_, _, hp⟩ := Set.mem_iUnion₂.1 hω'; fun r ↦ by
            simpa using hp r.castSucc,
          fun hω' ↦ Set.mem_iUnion₂.2 ⟨(X (k + 1) ω', a (k + 1) ω'), Finset.mem_univ _, fun r ↦ by
            refine Fin.lastCases ?_ (fun j ↦ ?_) r
            · simp
            · simpa using hω' j⟩⟩
      have hwt_sum : ∑ p : S × A, wt p = 1 := by
        simp_rw [wt, ← Finset.sum_div,
          ← measureReal_biUnion_finset (μ := P) hdisj hmp, hunion, div_self hpos_pref.ne']
      have hpref_avg_eq :
          (∫ ω' in cmcHistoryEvent X a k h_pref, f ω' ∂P) /
              P.real (cmcHistoryEvent X a k h_pref) =
            ∑ p : S × A, wt p * atomAvg p := by
        conv_lhs => rw [← hunion]
        rw [integral_biUnion_finset Finset.univ hmp hdisj
          (fun _ _ ↦ hf_int.integrableOn), Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [wt, atomAvg]
        by_cases hPp : P.real (cmcHistoryEvent X a (k + 1) (Fin.snoc h_pref p)) = 0
        · have hnull : P (cmcHistoryEvent X a (k + 1) (Fin.snoc h_pref p)) = 0 :=
            (measureReal_eq_zero_iff (measure_ne_top P _)).1 hPp
          rw [hPp, zero_div, zero_mul, setIntegral_measure_zero f hnull, zero_div]
        · rw [hunion]
          field_simp [hPp, hpos_pref.ne']
      have hw₁_snoc : w₁ = Fin.snoc h_pref (w₁ (Fin.last (k + 1))) :=
        (Fin.snoc_init_self w₁).symm
      rw [hpref_avg_eq]
      refine (abs_sub_sum_mul_le Finset.univ wt atomAvg
        ((∫ ω' in cmcHistoryEvent X a (k + 1) w₁, f ω' ∂P) /
          P.real (cmcHistoryEvent X a (k + 1) w₁))
        M_i (fun p _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) hwt_sum
        fun p₂ _ hpos_wt ↦ ?_).trans hM_i_le
      have hpos₂ : 0 < P.real (cmcHistoryEvent X a (k + 1) (Fin.snoc h_pref p₂)) := by
        by_contra! hle
        have h0 : P.real (cmcHistoryEvent X a (k + 1) (Fin.snoc h_pref p₂)) = 0 :=
          le_antisymm hle measureReal_nonneg
        simp [wt, h0] at hpos_wt
      dsimp only [atomAvg]
      rw [hw₁_snoc]
      exact abs_atom_avg_visitCount_sub_le X a hX ha P s l n hi h_pref
        (w₁ (Fin.last (k + 1))) p₂ (hw₁_snoc ▸ hpos₁) hpos₂
  have hazuma :=
    TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
      hV_adapted n hV_bound hV_mean0 hV_mean ht
  have hset_ae : ({ω | t ≤ |∑ i ∈ Finset.range n, V i ω|} : Set Ω) =ᵐ[P]
      ({ω | t ≤ |f ω - μf|} : Set Ω) :=
    hsum_ae.mono fun ω hω ↦ by dsimp only at hω; simp only [Set.mem_ofPred_eq]; rw [hω]
  rw [← measureReal_congr hset_ae]
  refine hazuma.trans (le_of_eq ?_)
  dsimp only [b]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change 2 * Real.exp (-t ^ 2 / (2 * ((n : ℝ) * (cmcDeltaNorm X a P n) ^ 2))) =
    2 * Real.exp (-t ^ 2 / (2 * (n : ℝ) * (cmcDeltaNorm X a P n) ^ 2))
  congr 2; ring

end AzumaConcentration

section VisitCountConsistency

private lemma summable_exp_neg_mul_rpow {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    Summable (fun n : ℕ ↦ Real.exp (- K * (n : ℝ) ^ p)) := by
  let m : ℕ := Nat.ceil (2 / p) + 1
  have h2_le : (2 : ℝ) ≤ p * (m : ℝ) := by
    have h1 : 2 / p ≤ (m : ℝ) :=
      (Nat.le_ceil (2 / p)).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (2 / p)))
    simpa [mul_comm] using (div_le_iff₀ hp).1 h1
  have hbase : Summable (fun n : ℕ ↦
      ((Nat.factorial m : ℝ) / K ^ m) * ((1 : ℝ) / (n : ℝ) ^ 2) +
        if n = 0 then (1 : ℝ) else 0) :=
    ((Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left ((Nat.factorial m : ℝ) / K ^ m)).add
      (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun n ↦ (Real.exp_pos _).le) (fun n ↦ ?_) hbase
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hp.ne']
  · simp only [hn.ne', ↓reduceIte, add_zero]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
    have hx_pos : 0 < K * (n : ℝ) ^ p := mul_pos hK (Real.rpow_pos_of_pos hn_pos p)
    have hexp_le : Real.exp (- K * (n : ℝ) ^ p) ≤
        (Nat.factorial m : ℝ) / (K * (n : ℝ) ^ p) ^ m := by
      rw [show - K * (n : ℝ) ^ p = -(K * (n : ℝ) ^ p) by ring, Real.exp_neg]
      have hpow := Real.pow_div_factorial_le_exp (K * (n : ℝ) ^ p) hx_pos.le m
      have hdiv_pos : 0 < (K * (n : ℝ) ^ p) ^ m / (Nat.factorial m : ℝ) := by positivity
      simpa [inv_div] using inv_anti₀ hdiv_pos hpow
    have hpow_ge : K ^ m * (n : ℝ) ^ 2 ≤ (K * (n : ℝ) ^ p) ^ m := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ p) m, ← Real.rpow_mul hn_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK.le m)
      rw [← Real.rpow_two (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 h2_le
    calc Real.exp (- K * (n : ℝ) ^ p)
        ≤ (Nat.factorial m : ℝ) / (K * (n : ℝ) ^ p) ^ m := hexp_le
      _ ≤ (Nat.factorial m : ℝ) / (K ^ m * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow_ge
      _ = ((Nat.factorial m : ℝ) / K ^ m) * ((1 : ℝ) / (n : ℝ) ^ 2) := by ring

/-- **First-order almost sure consistency of empirical state-action visit counts**: under bounded
weak mixing (`HasBoundedEtaMixing`) and sublinear expected visit growth
`E[N_n(s, l)] ≥ c * n^{1 / (1 + α)}` (`α ∈ (0, 1)`, `c > 0`), `N_n(s, l) / E[N_n(s, l)] → 1`
almost surely as `n → ∞`. -/
theorem cmcVisitCount_div_integral_tendsto_ae
    {Ω S A : Type*} [MeasurableSpace Ω]
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i))
    (P : Measure Ω) [IsProbabilityMeasure P] (s : S) (l : A)
    (hmix : HasBoundedEtaMixing X a P)
    (hlb : ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0,
      ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ) ^ (1 / (1 + α)) ≤ ∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (cmcVisitCount X a s l n ω : ℝ) / ∫ ω', (cmcVisitCount X a s l n ω' : ℝ) ∂P)
      atTop (𝓝 1) := by
  obtain ⟨C_Δ, hC_gt, hC⟩ := hmix
  have hC_pos : 0 < C_Δ := zero_lt_one.trans hC_gt
  obtain ⟨α, ⟨hα0, hα1⟩, c, hc_pos, hE_lb⟩ := hlb
  let E : ℕ → ℝ := fun n ↦ ∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P
  have h_rat : ∀ q : {q : ℚ // 0 < q},
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        ¬ ((q.1 : ℝ) ≤ |(cmcVisitCount X a s l n ω : ℝ) / E n - 1|) := by
    rintro ⟨q, hq⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.2 hq
    let A : ℕ → Set Ω := fun n ↦ {ω | (q : ℝ) ≤ |(cmcVisitCount X a s l n ω : ℝ) / E n - 1|}
    let K : ℝ := (q : ℝ) ^ 2 * c ^ 2 / (2 * C_Δ ^ 2)
    let p : ℝ := (1 - α) / (1 + α)
    have hK_pos : 0 < K := by positivity
    have hp_pos : 0 < p := div_pos (sub_pos.2 hα1) (by linarith)
    have hev_le : ∀ᶠ n : ℕ in atTop, P.real (A n) ≤ 2 * Real.exp (- K * (n : ℝ) ^ p) := by
      filter_upwards [eventually_ge_atTop 1, hE_lb] with n hn hEn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have hEn_pos : 0 < E n :=
        lt_of_lt_of_le (mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)) hEn
      have hA_eq : A n = {ω | (q : ℝ) * E n ≤ |(cmcVisitCount X a s l n ω : ℝ) - E n|} := by
        ext ω
        simp only [A, Set.mem_ofPred_eq]
        rw [div_sub_one hEn_pos.ne', abs_div, abs_of_pos hEn_pos, le_div_iff₀ hEn_pos]
      rw [hA_eq]
      refine (measureReal_abs_cmcVisitCount_sub_integral_ge_le X a hX ha P s l n hn
        (mul_nonneg hq_pos.le hEn_pos.le)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      rw [neg_div, neg_mul, neg_le_neg_iff]
      have hΔ_pos : 0 < cmcDeltaNorm X a P n := cmcDeltaNorm_pos X a P hn
      have hΔ_le : cmcDeltaNorm X a P n ≤ C_Δ := hC n hn
      have hnum : (q : ℝ) ^ 2 * (c * (n : ℝ) ^ (1 / (1 + α))) ^ 2 ≤ ((q : ℝ) * E n) ^ 2 := by
        calc (q : ℝ) ^ 2 * (c * (n : ℝ) ^ (1 / (1 + α))) ^ 2
            ≤ (q : ℝ) ^ 2 * E n ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hEn 2) (sq_nonneg _)
          _ = ((q : ℝ) * E n) ^ 2 := by ring
      have hden : 2 * (n : ℝ) * (cmcDeltaNorm X a P n) ^ 2 ≤ 2 * (n : ℝ) * C_Δ ^ 2 := by
        gcongr
      have hrpow_eq : ((n : ℝ) ^ (1 / (1 + α))) ^ 2 / (n : ℝ) = (n : ℝ) ^ p := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (1 + α))) 2,
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_sub_one hn_pos.ne']
        congr 1
        dsimp only [p]
        field_simp
        ring
      calc K * (n : ℝ) ^ p
          = ((q : ℝ) ^ 2 * (c * (n : ℝ) ^ (1 / (1 + α))) ^ 2) / (2 * (n : ℝ) * C_Δ ^ 2) := by
              dsimp only [K]
              rw [← hrpow_eq]
              ring
        _ ≤ ((q : ℝ) * E n) ^ 2 / (2 * (n : ℝ) * (cmcDeltaNorm X a P n) ^ 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
    have hsum_real : Summable (fun n ↦ P.real (A n)) := by
      rw [Filter.eventually_atTop] at hev_le
      obtain ⟨N, hN⟩ := hev_le
      rw [← summable_nat_add_iff N]
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ hN (k + N) (by omega))
        (((summable_exp_neg_mul_rpow hK_pos hp_pos).mul_left 2).comp_injective
          (fun _ _ h ↦ Nat.add_right_cancel h))
    have htsum_ne : (∑' n, P (A n)) ≠ ⊤ := by
      have h_eq : (fun n ↦ P (A n)) = fun n ↦ ENNReal.ofReal (P.real (A n)) :=
        funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P (A n))).symm
      rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
      exact ENNReal.ofReal_ne_top
    exact ae_eventually_notMem htsum_ne
  rw [← ae_all_iff] at h_rat
  filter_upwards [h_rat] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hω ⟨q, Rat.cast_pos.1 hq_pos⟩)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact (lt_of_not_ge (hN n hn)).trans hq_lt

/-- **Convergence in measure of normalized empirical visit counts**: under the hypotheses of
`cmcVisitCount_div_integral_tendsto_ae`, `N_n(s, l) / E[N_n(s, l)] → 1` in `P`-measure as
`n → ∞`. -/
theorem cmcVisitCount_div_integral_tendstoInMeasure
    {Ω S A : Type*} [MeasurableSpace Ω]
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i))
    (P : Measure Ω) [IsProbabilityMeasure P] (s : S) (l : A)
    (hmix : HasBoundedEtaMixing X a P)
    (hlb : ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0,
      ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ) ^ (1 / (1 + α)) ≤ ∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P) :
    TendstoInMeasure P
      (fun n ω ↦ (cmcVisitCount X a s l n ω : ℝ) / ∫ ω', (cmcVisitCount X a s l n ω' : ℝ) ∂P)
      atTop (fun _ ↦ 1) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((measurable_from_top.comp (measurable_cmcVisitCount X a hX ha s l n)).div_const
      _).aestronglyMeasurable)
    (cmcVisitCount_div_integral_tendsto_ae X a hX ha P s l hmix hlb)

private lemma exists_rpow_le_integral_of_div_nat_tendsto
    {Ω S A : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω)
    (s : S) (l : A) {p_sl : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P) / (n : ℝ)) atTop (𝓝 p_sl))
    (hp_pos : 0 < p_sl) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0,
      ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ) ^ (1 / (1 + α)) ≤ ∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, p_sl / 2, half_pos hp_pos, ?_⟩
  have hge : ∀ᶠ n : ℕ in atTop, p_sl / 2 ≤ (∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P) / (n : ℝ) :=
    hp.eventually (le_mem_nhds (half_lt_self hp_pos))
  filter_upwards [eventually_ge_atTop 1, hge] with n hn hdiv
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / (1 + 1 / 2)) ≤ (n : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 : ℝ) / (1 + 1 / 2) ≤ 1)
  calc (p_sl / 2) * (n : ℝ) ^ ((1 : ℝ) / (1 + 1 / 2))
      ≤ (p_sl / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hrpow_le (half_pos hp_pos).le
    _ ≤ ∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P := (le_div_iff₀ hn_pos).1 hdiv

/-- **Ergodic empirical frequency convergence**: if `HasBoundedEtaMixing X a P` and
`E[N_n(s, l)] / n → p_sl > 0`, then `N_n(s, l) / n → p_sl` almost surely as `n → ∞`. -/
theorem cmcVisitCount_div_nat_tendsto_ae
    {Ω S A : Type*} [MeasurableSpace Ω]
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i))
    (P : Measure Ω) [IsProbabilityMeasure P] (s : S) (l : A)
    (hmix : HasBoundedEtaMixing X a P) {p_sl : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P) / (n : ℝ)) atTop (𝓝 p_sl))
    (hp_pos : 0 < p_sl) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (cmcVisitCount X a s l n ω : ℝ) / (n : ℝ)) atTop (𝓝 p_sl) := by
  let E : ℕ → ℝ := fun n ↦ ∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P
  have hlb := exists_rpow_le_integral_of_div_nat_tendsto X a P s l hp hp_pos
  have hae := cmcVisitCount_div_integral_tendsto_ae X a hX ha P s l hmix hlb
  have hE_ne : ∀ᶠ n : ℕ in atTop, E n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1,
      hp.eventually (lt_mem_nhds (half_lt_self hp_pos))] with n hn hdiv
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    exact ((div_pos_iff_of_pos_right hn_pos).1 ((half_pos hp_pos).trans hdiv)).ne'
  filter_upwards [hae] with ω hω
  have hmul : Tendsto (fun n : ℕ ↦ ((cmcVisitCount X a s l n ω : ℝ) / E n) * (E n / (n : ℝ)))
      atTop (𝓝 (1 * p_sl)) := hω.mul hp
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [hE_ne] with n hn
  exact div_mul_div_cancel₀ hn

/-- **Asymptotic inverse square-root scaling convergence**: if `HasBoundedEtaMixing X a P` and
`E[N_n(s, l)] / n → p_sl > 0`, then `√(n / N_n(s, l)) → 1 / √p_sl` almost surely as `n → ∞`. -/
theorem sqrt_nat_div_cmcVisitCount_tendsto_ae
    {Ω S A : Type*} [MeasurableSpace Ω]
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i))
    (P : Measure Ω) [IsProbabilityMeasure P] (s : S) (l : A)
    (hmix : HasBoundedEtaMixing X a P) {p_sl : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P) / (n : ℝ)) atTop (𝓝 p_sl))
    (hp_pos : 0 < p_sl) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / (cmcVisitCount X a s l n ω : ℝ)))
      atTop (𝓝 (1 / Real.sqrt p_sl)) := by
  filter_upwards [cmcVisitCount_div_nat_tendsto_ae X a hX ha P s l hmix hp hp_pos] with ω hω
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (cmcVisitCount X a s l n ω : ℝ)) atTop (𝓝 p_sl⁻¹) := by
    simpa only [inv_div] using hω.inv₀ hp_pos.ne'
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hinv
  simpa only [Function.comp_def, Real.sqrt_inv, one_div] using hsqrt

end VisitCountConsistency

end ProbabilityTheory

