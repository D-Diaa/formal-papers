module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.Entropy.MixedConditional

/-!
# Two-User Multiple-Access Channels, Block Codes, and Dominant Face Geometry

This module defines $n$-fold memoryless two-user multiple-access channel extensions (`macExtend`),
operational deterministic block codes (`TwoUserBlockCode`), message-pair and average decoding error
probabilities (`macCodeWordError`, `macAvgBlockError`), operational achievable rate pairs with and
without per-block input cost constraints (`IsAchievableMACRatePair`,
`IsAchievableMACRatePairWithCost`), the single-letter mutual-information MAC rate region
(`macSingleLetterRegion`), successive-cancellation corner points (`macCornerA`, `macCornerB`),
and the dominant-face segment characterization (`IsOnMACDominantFace`,
`isOnMACDominantFace_iff_segment`).

## Main declarations

- `InformationTheory.macExtend`, `InformationTheory.TwoUserBlockCode`,
  `InformationTheory.macCodeWordError`, `InformationTheory.macAvgBlockError`,
  `InformationTheory.IsAchievableMACRatePair`, `InformationTheory.IsAchievableMACRatePairWithCost`:
  operational two-user memoryless MAC block-coding framework.
- `InformationTheory.macSingleLetterRegion`, `InformationTheory.macCornerA`,
  `InformationTheory.macCornerB`, `InformationTheory.IsOnMACDominantFace`,
  `InformationTheory.macCornerA_mem_macSingleLetterRegion`,
  `InformationTheory.macCornerB_mem_macSingleLetterRegion`,
  `InformationTheory.macCornerA_isOnMACDominantFace`,
  `InformationTheory.macCornerB_isOnMACDominantFace`,
  `InformationTheory.isOnMACDominantFace_iff_segment`,
  `InformationTheory.macSingleLetterRegion_eq_of_map_eq`: single-letter MAC region, corner points,
  dominant-face segment characterization, and joint-law invariance.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Two-user memoryless multiple-access channels and operational block codes -/

section OperationalMAC

variable {X₁ X₂ Y : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y]

/-- $n$-fold memoryless product extension of a two-user Markov channel kernel
`W : Kernel (X₁ × X₂) Y`. -/
def macExtend (n : ℕ) (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] :
    Kernel ((Fin n → X₁) × (Fin n → X₂)) (Fin n → Y) where
  toFun x := Measure.pi fun i : Fin n ↦ W (x.1 i, x.2 i)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    refine MeasurableSpace.induction_on_inter (m := MeasurableSpace.pi)
      (C := fun t _ ↦ Measurable fun x : (Fin n → X₁) × (Fin n → X₂) ↦
        (Measure.pi fun i : Fin n ↦ W (x.1 i, x.2 i)) t)
      generateFrom_pi.symm isPiSystem_pi
      (by simp) ?_ ?_ ?_ s hs
    · rintro t ⟨S, hS, rfl⟩
      simp_rw [Measure.pi_pi]
      refine Finset.measurable_prod _ fun i _ ↦ ?_
      have hW := (Measure.measurable_coe (hS i trivial)).comp W.measurable
      exact hW.comp ((measurable_pi_apply i).comp measurable_fst |>.prodMk
        ((measurable_pi_apply i).comp measurable_snd))
    · intro t ht ih
      simp_rw [measure_compl ht (measure_ne_top _ _), measure_univ]
      exact measurable_const.sub ih
    · intro f hdisj hf ih
      simp_rw [measure_iUnion hdisj hf]
      exact Measurable.tsum ih

/-- Definitional unfolding of `macExtend`. -/
lemma macExtend_def (n : ℕ) (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] :
    (macExtend n W : ((Fin n → X₁) × (Fin n → X₂)) → Measure (Fin n → Y)) =
      fun x ↦ Measure.pi fun i : Fin n ↦ W (x.1 i, x.2 i) := rfl

/-- Pointwise evaluation of `macExtend n W` at codeword pair `(x₁, x₂)`. -/
@[simp, grind =] theorem macExtend_apply (n : ℕ) (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W]
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) :
    macExtend n W (x₁, x₂) = Measure.pi fun i : Fin n ↦ W (x₁ i, x₂ i) := rfl

instance instIsMarkovKernelMacExtend (n : ℕ) (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] :
    IsMarkovKernel (macExtend n W) :=
  ⟨fun x ↦ by dsimp [macExtend]; infer_instance⟩

/-- Deterministic `(n, M₁, M₂)` two-user multiple-access block code consisting of encoders
`encoder₁ : Fin M₁ → (Fin n → X₁)`, `encoder₂ : Fin M₂ → (Fin n → X₂)`, and a joint decoder
`decoder : (Fin n → Y) → Fin M₁ × Fin M₂`. -/
@[ext]
structure TwoUserBlockCode (X₁ X₂ Y : Type*) (n M₁ M₂ : ℕ) where
  /-- User 1 encoder mapping messages `Fin M₁` to length-`n` codewords. -/
  encoder₁ : Fin M₁ → (Fin n → X₁)
  /-- User 2 encoder mapping messages `Fin M₂` to length-`n` codewords. -/
  encoder₂ : Fin M₂ → (Fin n → X₂)
  /-- Joint decoder recovering an estimate of `(m₁, m₂)` from received word `y`. -/
  decoder : (Fin n → Y) → Fin M₁ × Fin M₂

/-- Message-pair decoding error probability for a two-user block code across `macExtend n W`. -/
def macCodeWordError (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode X₁ X₂ Y n M₁ M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) : ℝ :=
  (macExtend n W (C.encoder₁ m₁, C.encoder₂ m₂)).real {y | C.decoder y ≠ (m₁, m₂)}

/-- Definitional unfolding of `macCodeWordError`. -/
lemma macCodeWordError_def (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode X₁ X₂ Y n M₁ M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    macCodeWordError W C m₁ m₂ =
      (macExtend n W (C.encoder₁ m₁, C.encoder₂ m₂)).real {y | C.decoder y ≠ (m₁, m₂)} := rfl

/-- Every message-pair error probability is nonnegative. -/
theorem macCodeWordError_nonneg (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode X₁ X₂ Y n M₁ M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    0 ≤ macCodeWordError W C m₁ m₂ :=
  measureReal_nonneg

/-- For a Markov channel kernel `W`, every message-pair error probability is at most `1`. -/
theorem macCodeWordError_le_one (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode X₁ X₂ Y n M₁ M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    macCodeWordError W C m₁ m₂ ≤ 1 := by
  rw [macCodeWordError_def]
  exact measureReal_le_one

/-- Uniform-message average block error probability of a two-user block code `C` on `W`. -/
def macAvgBlockError (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode X₁ X₂ Y n M₁ M₂) : ℝ :=
  (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, macCodeWordError W C m₁ m₂) / ((M₁ : ℝ) * (M₂ : ℝ))

/-- Definitional unfolding of `macAvgBlockError`. -/
lemma macAvgBlockError_def (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode X₁ X₂ Y n M₁ M₂) :
    macAvgBlockError W C =
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, macCodeWordError W C m₁ m₂) / ((M₁ : ℝ) * (M₂ : ℝ)) := rfl

/-- Average MAC block error probability is nonnegative. -/
theorem macAvgBlockError_nonneg (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode X₁ X₂ Y n M₁ M₂) :
    0 ≤ macAvgBlockError W C :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    macCodeWordError_nonneg W C _ _) (by positivity)

/-- For a Markov channel kernel `W` and positive message counts `M₁, M₂ > 0`, `macAvgBlockError`
is at most `1`. -/
theorem macAvgBlockError_le_one (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] {n M₁ M₂ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (C : TwoUserBlockCode X₁ X₂ Y n M₁ M₂) :
    macAvgBlockError W C ≤ 1 := by
  rw [macAvgBlockError_def, div_le_one (by positivity)]
  calc ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, macCodeWordError W C m₁ m₂
    _ ≤ ∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, (1 : ℝ) :=
        Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦
          macCodeWordError_le_one W C m₁ m₂
    _ = (M₁ : ℝ) * (M₂ : ℝ) := by simp

/-- Operational achievability of a rate pair `(R₁, R₂)` (in bits per channel use) on a two-user
memoryless Markov channel kernel `W` under average block error. -/
def IsAchievableMACRatePair (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] (R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∃ (M₁ M₂ : ℕ → ℕ) (C : ∀ n, TwoUserBlockCode X₁ X₂ Y n (M₁ n) (M₂ n)),
    (∀ n, Measurable (C n).decoder) ∧
    (∀ n, 1 ≤ n → 1 ≤ M₁ n ∧ 1 ≤ M₂ n ∧
      R₁ ≤ Real.logb 2 (M₁ n) / (n : ℝ) ∧ R₂ ≤ Real.logb 2 (M₂ n) / (n : ℝ)) ∧
    Tendsto (fun n ↦ macAvgBlockError W (C n)) atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableMACRatePair`. -/
lemma isAchievableMACRatePair_def (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W] (R₁ R₂ : ℝ) :
    IsAchievableMACRatePair W R₁ R₂ =
      (0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∃ (M₁ M₂ : ℕ → ℕ) (C : ∀ n, TwoUserBlockCode X₁ X₂ Y n (M₁ n) (M₂ n)),
        (∀ n, Measurable (C n).decoder) ∧
        (∀ n, 1 ≤ n → 1 ≤ M₁ n ∧ 1 ≤ M₂ n ∧
          R₁ ≤ Real.logb 2 (M₁ n) / (n : ℝ) ∧ R₂ ≤ Real.logb 2 (M₂ n) / (n : ℝ)) ∧
        Tendsto (fun n ↦ macAvgBlockError W (C n)) atTop (nhds 0)) := rfl

/-- Equivalence characterization of `IsAchievableMACRatePair`. -/
@[simp, grind =] theorem isAchievableMACRatePair_iff {W : Kernel (X₁ × X₂) Y} [IsMarkovKernel W]
    {R₁ R₂ : ℝ} :
    IsAchievableMACRatePair W R₁ R₂ ↔
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∃ (M₁ M₂ : ℕ → ℕ) (C : ∀ n, TwoUserBlockCode X₁ X₂ Y n (M₁ n) (M₂ n)),
        (∀ n, Measurable (C n).decoder) ∧
        (∀ n, 1 ≤ n → 1 ≤ M₁ n ∧ 1 ≤ M₂ n ∧
          R₁ ≤ Real.logb 2 (M₁ n) / (n : ℝ) ∧ R₂ ≤ Real.logb 2 (M₂ n) / (n : ℝ)) ∧
        Tendsto (fun n ↦ macAvgBlockError W (C n)) atTop (nhds 0) := Iff.rfl

/-- Operational achievability of a rate pair `(R₁, R₂)` on `W` subject to per-block average input
cost constraints `∑ i, c_k (encoder_k m i) ≤ n * P_k`. -/
def IsAchievableMACRatePairWithCost (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W]
    (c₁ : X₁ → ℝ) (c₂ : X₂ → ℝ) (P₁ P₂ R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∃ (M₁ M₂ : ℕ → ℕ) (C : ∀ n, TwoUserBlockCode X₁ X₂ Y n (M₁ n) (M₂ n)),
    (∀ n, Measurable (C n).decoder) ∧
    (∀ n m₁, ∑ i : Fin n, c₁ ((C n).encoder₁ m₁ i) ≤ (n : ℝ) * P₁) ∧
    (∀ n m₂, ∑ i : Fin n, c₂ ((C n).encoder₂ m₂ i) ≤ (n : ℝ) * P₂) ∧
    (∀ n, 1 ≤ n → 1 ≤ M₁ n ∧ 1 ≤ M₂ n ∧
      R₁ ≤ Real.logb 2 (M₁ n) / (n : ℝ) ∧ R₂ ≤ Real.logb 2 (M₂ n) / (n : ℝ)) ∧
    Tendsto (fun n ↦ macAvgBlockError W (C n)) atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableMACRatePairWithCost`. -/
lemma isAchievableMACRatePairWithCost_def (W : Kernel (X₁ × X₂) Y) [IsMarkovKernel W]
    (c₁ : X₁ → ℝ) (c₂ : X₂ → ℝ) (P₁ P₂ R₁ R₂ : ℝ) :
    IsAchievableMACRatePairWithCost W c₁ c₂ P₁ P₂ R₁ R₂ =
      (0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∃ (M₁ M₂ : ℕ → ℕ) (C : ∀ n, TwoUserBlockCode X₁ X₂ Y n (M₁ n) (M₂ n)),
        (∀ n, Measurable (C n).decoder) ∧
        (∀ n m₁, ∑ i : Fin n, c₁ ((C n).encoder₁ m₁ i) ≤ (n : ℝ) * P₁) ∧
        (∀ n m₂, ∑ i : Fin n, c₂ ((C n).encoder₂ m₂ i) ≤ (n : ℝ) * P₂) ∧
        (∀ n, 1 ≤ n → 1 ≤ M₁ n ∧ 1 ≤ M₂ n ∧
          R₁ ≤ Real.logb 2 (M₁ n) / (n : ℝ) ∧ R₂ ≤ Real.logb 2 (M₂ n) / (n : ℝ)) ∧
        Tendsto (fun n ↦ macAvgBlockError W (C n)) atTop (nhds 0)) := rfl

/-- Equivalence characterization of `IsAchievableMACRatePairWithCost`. -/
@[simp, grind =] theorem isAchievableMACRatePairWithCost_iff {W : Kernel (X₁ × X₂) Y}
    [IsMarkovKernel W] {c₁ : X₁ → ℝ} {c₂ : X₂ → ℝ} {P₁ P₂ R₁ R₂ : ℝ} :
    IsAchievableMACRatePairWithCost W c₁ c₂ P₁ P₂ R₁ R₂ ↔
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∃ (M₁ M₂ : ℕ → ℕ) (C : ∀ n, TwoUserBlockCode X₁ X₂ Y n (M₁ n) (M₂ n)),
        (∀ n, Measurable (C n).decoder) ∧
        (∀ n m₁, ∑ i : Fin n, c₁ ((C n).encoder₁ m₁ i) ≤ (n : ℝ) * P₁) ∧
        (∀ n m₂, ∑ i : Fin n, c₂ ((C n).encoder₂ m₂ i) ≤ (n : ℝ) * P₂) ∧
        (∀ n, 1 ≤ n → 1 ≤ M₁ n ∧ 1 ≤ M₂ n ∧
          R₁ ≤ Real.logb 2 (M₁ n) / (n : ℝ) ∧ R₂ ≤ Real.logb 2 (M₂ n) / (n : ℝ)) ∧
        Tendsto (fun n ↦ macAvgBlockError W (C n)) atTop (nhds 0) := Iff.rfl

/-- Cost-constrained MAC achievability implies unconstrained MAC achievability. -/
theorem IsAchievableMACRatePairWithCost.isAchievableMACRatePair {W : Kernel (X₁ × X₂) Y}
    [IsMarkovKernel W] {c₁ : X₁ → ℝ} {c₂ : X₂ → ℝ} {P₁ P₂ R₁ R₂ : ℝ}
    (h : IsAchievableMACRatePairWithCost W c₁ c₂ P₁ P₂ R₁ R₂) :
    IsAchievableMACRatePair W R₁ R₂ := by
  rcases h with ⟨hR₁, hR₂, M₁, M₂, C, hdec, _, _, hrate, herr⟩
  exact ⟨hR₁, hR₂, M₁, M₂, C, hdec, hrate, herr⟩

/-- If every alphabet symbol satisfies the single-letter cost bound `c_k x ≤ P_k`, any achievable
unconstrained MAC rate pair is automatically achievable under the per-block cost constraint. -/
theorem IsAchievableMACRatePair.isAchievableMACRatePairWithCost_of_forall_le
    {W : Kernel (X₁ × X₂) Y} [IsMarkovKernel W] {c₁ : X₁ → ℝ} {c₂ : X₂ → ℝ} {P₁ P₂ R₁ R₂ : ℝ}
    (h : IsAchievableMACRatePair W R₁ R₂) (hc₁ : ∀ x₁, c₁ x₁ ≤ P₁) (hc₂ : ∀ x₂, c₂ x₂ ≤ P₂) :
    IsAchievableMACRatePairWithCost W c₁ c₂ P₁ P₂ R₁ R₂ := by
  rcases h with ⟨hR₁, hR₂, M₁, M₂, C, hdec, hrate, herr⟩
  refine ⟨hR₁, hR₂, M₁, M₂, C, hdec, ?_, ?_, hrate, herr⟩
  · intro n m₁
    calc ∑ i : Fin n, c₁ ((C n).encoder₁ m₁ i)
      _ ≤ ∑ _i : Fin n, P₁ := Finset.sum_le_sum fun i _ ↦ hc₁ _
      _ = (n : ℝ) * P₁ := by simp
  · intro n m₂
    calc ∑ i : Fin n, c₂ ((C n).encoder₂ m₂ i)
      _ ≤ ∑ _i : Fin n, P₂ := Finset.sum_le_sum fun i _ ↦ hc₂ _
      _ = (n : ℝ) * P₂ := by simp

/-- The zero rate pair `(0, 0)` is operationally achievable on any Markov MAC with nonempty input
alphabets. -/
theorem isAchievableMACRatePair_zero [Nonempty X₁] [Nonempty X₂] (W : Kernel (X₁ × X₂) Y)
    [IsMarkovKernel W] :
    IsAchievableMACRatePair W 0 0 := by
  obtain ⟨x₁⟩ := ‹Nonempty X₁›
  obtain ⟨x₂⟩ := ‹Nonempty X₂›
  let C : ∀ n, TwoUserBlockCode X₁ X₂ Y n 1 1 := fun n ↦
    { encoder₁ := fun _ _ ↦ x₁
      encoder₂ := fun _ _ ↦ x₂
      decoder := fun _ ↦ (0, 0) }
  refine ⟨le_rfl, le_rfl, fun _ ↦ 1, fun _ ↦ 1, C, fun _ ↦ measurable_const,
    fun n _ ↦ ⟨le_rfl, le_rfl, by simp, by simp⟩, ?_⟩
  have herr0 : ∀ n, macAvgBlockError W (C n) = 0 := fun n ↦ by
    rw [macAvgBlockError_def, Fin.sum_univ_one, Fin.sum_univ_one, macCodeWordError_def]
    simp [C]
  simp_rw [herr0]
  exact tendsto_const_nhds

end OperationalMAC

/-! ### Single-letter MAC rate region and dominant face geometry -/

section MACSingleLetterRegion

variable {Ω α₁ α₂ β : Type*} [MeasurableSpace Ω]

/-- Single-letter two-user MAC rate region (in bits) for random variables `(X₁, X₂, Y)` under
measure `P`: `R₁ ≤ I(X₁; Y | X₂)`, `R₂ ≤ I(X₂; Y | X₁)`, and `R₁ + R₂ ≤ I(X₁, X₂; Y)`. -/
def macSingleLetterRegion [MeasurableSpace α₁] [StandardBorelSpace α₁] [Nonempty α₁]
    [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] :
    Set (ℝ × ℝ) :=
  {R | R.1 ≤ (condMutualInfoRV X₁ Y X₂ P).toReal / Real.log 2 ∧
       R.2 ≤ (condMutualInfoRV X₂ Y X₁ P).toReal / Real.log 2 ∧
       R.1 + R.2 ≤ (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal / Real.log 2}

/-- Membership characterization for `macSingleLetterRegion`. -/
@[simp, grind =]
theorem mem_macSingleLetterRegion_iff [MeasurableSpace α₁] [StandardBorelSpace α₁] [Nonempty α₁]
    [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    {R : ℝ × ℝ} :
    R ∈ macSingleLetterRegion X₁ X₂ Y P ↔
      R.1 ≤ (condMutualInfoRV X₁ Y X₂ P).toReal / Real.log 2 ∧
      R.2 ≤ (condMutualInfoRV X₂ Y X₁ P).toReal / Real.log 2 ∧
      R.1 + R.2 ≤ (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal / Real.log 2 := Iff.rfl

/-- Downward closure of `macSingleLetterRegion`: any rate pair dominated componentwise by a point
in `macSingleLetterRegion` also lies in `macSingleLetterRegion`. -/
theorem mem_macSingleLetterRegion_of_le [MeasurableSpace α₁] [StandardBorelSpace α₁] [Nonempty α₁]
    [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    {R R' : ℝ × ℝ} (h1 : R.1 ≤ R'.1) (h2 : R.2 ≤ R'.2)
    (hmem : R' ∈ macSingleLetterRegion X₁ X₂ Y P) :
    R ∈ macSingleLetterRegion X₁ X₂ Y P := by
  rw [mem_macSingleLetterRegion_iff] at hmem ⊢
  exact ⟨h1.trans hmem.1, h2.trans hmem.2.1, (add_le_add h1 h2).trans hmem.2.2⟩

/-- Successive-cancellation corner point `A = (I(X₁; Y), I(X₂; Y | X₁))` (when `X₁ ⟂ᵢ[P] X₂`,
maximizing `R₂` on the dominant face). -/
def macCornerA [MeasurableSpace α₁]
    [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] : ℝ × ℝ :=
  ((mutualInfoRV X₁ Y P).toReal / Real.log 2, (condMutualInfoRV X₂ Y X₁ P).toReal / Real.log 2)

/-- Definitional unfolding of `macCornerA`. -/
lemma macCornerA_def [MeasurableSpace α₁]
    [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] :
    macCornerA X₁ X₂ Y P =
      ((mutualInfoRV X₁ Y P).toReal / Real.log 2,
        (condMutualInfoRV X₂ Y X₁ P).toReal / Real.log 2) := rfl

/-- First coordinate of `macCornerA`. -/
@[simp, grind =]
theorem macCornerA_fst [MeasurableSpace α₁]
    [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] :
    (macCornerA X₁ X₂ Y P).1 = (mutualInfoRV X₁ Y P).toReal / Real.log 2 := rfl

/-- Second coordinate of `macCornerA`. -/
@[simp, grind =]
theorem macCornerA_snd [MeasurableSpace α₁]
    [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] :
    (macCornerA X₁ X₂ Y P).2 = (condMutualInfoRV X₂ Y X₁ P).toReal / Real.log 2 := rfl

/-- Successive-cancellation corner point `B = (I(X₁; Y | X₂), I(X₂; Y))` (when `X₁ ⟂ᵢ[P] X₂`,
maximizing `R₁` on the dominant face). -/
def macCornerB [MeasurableSpace α₁] [StandardBorelSpace α₁] [Nonempty α₁]
    [MeasurableSpace α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] : ℝ × ℝ :=
  ((condMutualInfoRV X₁ Y X₂ P).toReal / Real.log 2, (mutualInfoRV X₂ Y P).toReal / Real.log 2)

/-- Definitional unfolding of `macCornerB`. -/
lemma macCornerB_def [MeasurableSpace α₁] [StandardBorelSpace α₁] [Nonempty α₁]
    [MeasurableSpace α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] :
    macCornerB X₁ X₂ Y P =
      ((condMutualInfoRV X₁ Y X₂ P).toReal / Real.log 2,
        (mutualInfoRV X₂ Y P).toReal / Real.log 2) := rfl

/-- First coordinate of `macCornerB`. -/
@[simp, grind =]
theorem macCornerB_fst [MeasurableSpace α₁] [StandardBorelSpace α₁] [Nonempty α₁]
    [MeasurableSpace α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] :
    (macCornerB X₁ X₂ Y P).1 = (condMutualInfoRV X₁ Y X₂ P).toReal / Real.log 2 := rfl

/-- Second coordinate of `macCornerB`. -/
@[simp, grind =]
theorem macCornerB_snd [MeasurableSpace α₁] [StandardBorelSpace α₁] [Nonempty α₁]
    [MeasurableSpace α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] :
    (macCornerB X₁ X₂ Y P).2 = (mutualInfoRV X₂ Y P).toReal / Real.log 2 := rfl

/-- Predicate asserting that rate pair `R` lies on the dominant face of `macSingleLetterRegion`
(i.e. satisfies all three MAC inequalities and attains the sum-rate bound `I(X₁, X₂; Y)`). -/
def IsOnMACDominantFace [MeasurableSpace α₁] [StandardBorelSpace α₁] [Nonempty α₁]
    [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (R : ℝ × ℝ) : Prop :=
  R ∈ macSingleLetterRegion X₁ X₂ Y P ∧
    R.1 + R.2 = (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal / Real.log 2

/-- Characterization of `IsOnMACDominantFace`. -/
@[simp, grind =]
theorem isOnMACDominantFace_iff [MeasurableSpace α₁] [StandardBorelSpace α₁] [Nonempty α₁]
    [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    {R : ℝ × ℝ} :
    IsOnMACDominantFace X₁ X₂ Y P R ↔
      R ∈ macSingleLetterRegion X₁ X₂ Y P ∧
        R.1 + R.2 = (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal / Real.log 2 := Iff.rfl

private lemma mutualInfoRV_indep_chain [Finite α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Finite α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hY : AEMeasurable Y P) (hind : X₁ ⟂ᵢ[P] X₂) :
    (mutualInfoRV X₁ Y P).toReal + (condMutualInfoRV X₂ Y X₁ P).toReal =
      (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal ∧
    (condMutualInfoRV X₁ Y X₂ P).toReal + (mutualInfoRV X₂ Y P).toReal =
      (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal ∧
    (mutualInfoRV X₁ Y P).toReal ≤ (condMutualInfoRV X₁ Y X₂ P).toReal ∧
    (mutualInfoRV X₂ Y P).toReal ≤ (condMutualInfoRV X₂ Y X₁ P).toReal := by
  have _ : Fintype α₁ := Fintype.ofFinite α₁
  have _ : Fintype α₂ := Fintype.ofFinite α₂
  have hfin1 : mutualInfoRV X₁ Y P ≠ ∞ := mutualInfoRV_ne_top_of_finite_left hX₁ hY
  have hfin2 : mutualInfoRV X₂ Y P ≠ ∞ := mutualInfoRV_ne_top_of_finite_left hX₂ hY
  have hfin_c2 : condMutualInfoRV X₂ Y X₁ P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (condMutualInfoRV_le_ofReal_shannonEntropyRVReal hX₂ hY hX₁)
  have hfin_c1 : condMutualInfoRV X₁ Y X₂ P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (condMutualInfoRV_le_ofReal_shannonEntropyRVReal hX₁ hY hX₂)
  have hcomp_swap :
      (⇑(MeasurableEquiv.prodComm : α₂ × α₁ ≃ᵐ α₁ × α₂) ∘ fun ω ↦ (X₂ ω, X₁ ω)) =
        fun ω ↦ (X₁ ω, X₂ ω) := by
    funext ω; rfl
  have hswap :
      mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P = mutualInfoRV (fun ω ↦ (X₂ ω, X₁ ω)) Y P := by
    rw [← hcomp_swap]
    exact mutualInfoRV_comp_equiv_left MeasurableEquiv.prodComm (hX₂.prodMk hX₁) hY
  have hA :
      mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P =
        mutualInfoRV X₁ Y P + condMutualInfoRV X₂ Y X₁ P := by
    rw [hswap]
    exact mutualInfoRV_prod_left_eq_add hX₂ hY hX₁
  have hB :
      mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P =
        mutualInfoRV X₂ Y P + condMutualInfoRV X₁ Y X₂ P :=
    mutualInfoRV_prod_left_eq_add hX₁ hY hX₂
  have hc1 : mutualInfoRV X₁ Y P ≤ condMutualInfoRV X₁ Y X₂ P :=
    mutualInfoRV_le_condMutualInfoRV_of_indepFun hX₁ hY hX₂ hind
  have hc2 : mutualInfoRV X₂ Y P ≤ condMutualInfoRV X₂ Y X₁ P :=
    mutualInfoRV_le_condMutualInfoRV_of_indepFun hX₂ hY hX₁ hind.symm
  refine ⟨?_, ?_, ENNReal.toReal_mono hfin_c1 hc1, ENNReal.toReal_mono hfin_c2 hc2⟩
  · have := congrArg ENNReal.toReal hA
    rwa [ENNReal.toReal_add hfin1 hfin_c2, eq_comm] at this
  · have := congrArg ENNReal.toReal hB
    rw [ENNReal.toReal_add hfin2 hfin_c1] at this
    linarith

/-- When `X₁` and `X₂` are independent discrete variables, `macCornerA` lies in
`macSingleLetterRegion`. -/
theorem macCornerA_mem_macSingleLetterRegion [Finite α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Finite α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hY : AEMeasurable Y P) (hind : X₁ ⟂ᵢ[P] X₂) :
    macCornerA X₁ X₂ Y P ∈ macSingleLetterRegion X₁ X₂ Y P := by
  obtain ⟨hsumA, _, hc1, _⟩ := mutualInfoRV_indep_chain hX₁ hX₂ hY hind
  refine ⟨div_le_div_of_nonneg_right hc1 log_two_pos.le, le_rfl, ?_⟩
  rw [macCornerA_fst, macCornerA_snd, ← add_div, hsumA]

/-- When `X₁` and `X₂` are independent discrete variables, `macCornerB` lies in
`macSingleLetterRegion`. -/
theorem macCornerB_mem_macSingleLetterRegion [Finite α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Finite α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hY : AEMeasurable Y P) (hind : X₁ ⟂ᵢ[P] X₂) :
    macCornerB X₁ X₂ Y P ∈ macSingleLetterRegion X₁ X₂ Y P := by
  obtain ⟨_, hsumB, _, hc2⟩ := mutualInfoRV_indep_chain hX₁ hX₂ hY hind
  refine ⟨le_rfl, div_le_div_of_nonneg_right hc2 log_two_pos.le, ?_⟩
  rw [macCornerB_fst, macCornerB_snd, ← add_div, hsumB]

/-- `macCornerA` lies on the dominant face whenever `X₁ ⟂ᵢ[P] X₂`. -/
theorem macCornerA_isOnMACDominantFace [Finite α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Finite α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hY : AEMeasurable Y P) (hind : X₁ ⟂ᵢ[P] X₂) :
    IsOnMACDominantFace X₁ X₂ Y P (macCornerA X₁ X₂ Y P) := by
  obtain ⟨hsumA, _⟩ := mutualInfoRV_indep_chain hX₁ hX₂ hY hind
  exact ⟨macCornerA_mem_macSingleLetterRegion hX₁ hX₂ hY hind,
    by rw [macCornerA_fst, macCornerA_snd, ← add_div, hsumA]⟩

/-- `macCornerB` lies on the dominant face whenever `X₁ ⟂ᵢ[P] X₂`. -/
theorem macCornerB_isOnMACDominantFace [Finite α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Finite α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hY : AEMeasurable Y P) (hind : X₁ ⟂ᵢ[P] X₂) :
    IsOnMACDominantFace X₁ X₂ Y P (macCornerB X₁ X₂ Y P) := by
  obtain ⟨_, hsumB, _⟩ := mutualInfoRV_indep_chain hX₁ hX₂ hY hind
  exact ⟨macCornerB_mem_macSingleLetterRegion hX₁ hX₂ hY hind,
    by rw [macCornerB_fst, macCornerB_snd, ← add_div, hsumB]⟩

/-- Segment characterization of the MAC dominant face: `R` lies on the dominant face iff `R`
lies on the line segment connecting `macCornerA` and `macCornerB`. -/
theorem isOnMACDominantFace_iff_segment [Finite α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Finite α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hY : AEMeasurable Y P) (hind : X₁ ⟂ᵢ[P] X₂) (R : ℝ × ℝ) :
    IsOnMACDominantFace X₁ X₂ Y P R ↔
      R.1 + R.2 = (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal / Real.log 2 ∧
      (macCornerA X₁ X₂ Y P).1 ≤ R.1 ∧ R.1 ≤ (macCornerB X₁ X₂ Y P).1 := by
  obtain ⟨hsumA, _⟩ := mutualInfoRV_indep_chain hX₁ hX₂ hY hind
  simp only [isOnMACDominantFace_iff, mem_macSingleLetterRegion_iff, macCornerA_fst,
    macCornerB_fst]
  have hsum_div : (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal / Real.log 2 =
      (mutualInfoRV X₁ Y P).toReal / Real.log 2 +
        (condMutualInfoRV X₂ Y X₁ P).toReal / Real.log 2 := by
    rw [← add_div, hsumA]
  constructor
  · rintro ⟨⟨h1, h2, _⟩, hsum⟩
    exact ⟨hsum, by linarith, h1⟩
  · rintro ⟨hsum, hlow, hhigh⟩
    exact ⟨⟨hhigh, by linarith, le_of_eq hsum⟩, hsum⟩

end MACSingleLetterRegion

private lemma map_comp_eq_of_map_eq {Ω Ω' α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace γ] {P : Measure Ω} {P' : Measure Ω'}
    {Z : Ω → α} {Z' : Ω' → α} (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' P')
    (hmap : P.map Z = P'.map Z') {f : α → γ} (hf : Measurable f) :
    P.map (f ∘ Z) = P'.map (f ∘ Z') := by
  rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hZ, hmap,
    AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hZ']

private lemma integral_mutualInfo_condKernel_congr {γ α β : Type*} [MeasurableSpace γ]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {ρ₁ ρ₂ : Measure (γ × (α × β))} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ρ₁ = ρ₂) :
    (∫⁻ z, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst) =
      ∫⁻ z, mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst := by
  subst h
  rfl

/-- `macSingleLetterRegion` depends only on the joint law of `((X₁, X₂), Y)`. -/
theorem macSingleLetterRegion_eq_of_map_eq {Ω Ω' α₁ α₂ β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α₁] [StandardBorelSpace α₁] [Nonempty α₁]
    [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    {X₁' : Ω' → α₁} {X₂' : Ω' → α₂} {Y' : Ω' → β} {P' : Measure Ω'} [IsFiniteMeasure P']
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P)
    (hX₁' : AEMeasurable X₁' P') (hX₂' : AEMeasurable X₂' P') (hY' : AEMeasurable Y' P')
    (hmap : P.map (fun ω ↦ ((X₁ ω, X₂ ω), Y ω)) = P'.map (fun ω' ↦ ((X₁' ω', X₂' ω'), Y' ω'))) :
    macSingleLetterRegion X₁ X₂ Y P = macSingleLetterRegion X₁' X₂' Y' P' := by
  have hmZ : AEMeasurable (fun ω ↦ ((X₁ ω, X₂ ω), Y ω)) P := (hX₁.prodMk hX₂).prodMk hY
  have hmZ' : AEMeasurable (fun ω' ↦ ((X₁' ω', X₂' ω'), Y' ω')) P' :=
    (hX₁'.prodMk hX₂').prodMk hY'
  have hc1 : condMutualInfoRV X₁ Y X₂ P = condMutualInfoRV X₁' Y' X₂' P' := by
    rw [condMutualInfoRV_def, condMutualInfoRV_def]
    have hm : P.map (fun ω ↦ (X₂ ω, (X₁ ω, Y ω))) =
        P'.map (fun ω' ↦ (X₂' ω', (X₁' ω', Y' ω'))) :=
      map_comp_eq_of_map_eq hmZ hmZ' hmap
        ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact integral_mutualInfo_condKernel_congr hm
  have hc2 : condMutualInfoRV X₂ Y X₁ P = condMutualInfoRV X₂' Y' X₁' P' := by
    rw [condMutualInfoRV_def, condMutualInfoRV_def]
    have hm : P.map (fun ω ↦ (X₁ ω, (X₂ ω, Y ω))) =
        P'.map (fun ω' ↦ (X₁' ω', (X₂' ω', Y' ω'))) :=
      map_comp_eq_of_map_eq hmZ hmZ' hmap
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact integral_mutualInfo_condKernel_congr hm
  have hm12 : mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P =
      mutualInfoRV (fun ω' ↦ (X₁' ω', X₂' ω')) Y' P' := by
    rw [mutualInfoRV_def, mutualInfoRV_def, hmap]
  ext R
  simp only [mem_macSingleLetterRegion_iff, hc1, hc2, hm12]

end InformationTheory
end
