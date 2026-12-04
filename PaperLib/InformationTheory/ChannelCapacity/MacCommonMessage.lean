module

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Two-User Multiple-Access Channel with Common Message: Block Codes and Superposition Laws

Operational `(n, M₀, M₁, M₂)` block codes, codeword and uniform-message average decoding error
probabilities, achievable rate triples `(R₀, R₁, R₂)` in nats and bits, topological closedness of
the achievable rate region in `ℝ × ℝ × ℝ`, and the single-letter superposition joint distribution
`p₀(v) p₁(x₁ | v) p₂(x₂ | v) W(y | x₁, x₂)` for a two-user discrete memoryless multiple-access
channel (DM-MAC) with a common message (under standard Lean axioms).

## Main declarations

- `InformationTheory.MacCommonBlockCode`, `InformationTheory.macCommonCodeWordError`,
  `InformationTheory.macCommonAvgBlockError`.
- `InformationTheory.IsAchievableMacCommonRateTriple`,
  `InformationTheory.IsAchievableMacCommonRateTripleBits`,
  `InformationTheory.isAchievableMacCommonRateTripleBits_iff`,
  `InformationTheory.isClosed_setOf_isAchievableMacCommonRateTriple`.
- `InformationTheory.macCommonJointPMF`, `InformationTheory.macCommonJointPMF_apply`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set

namespace InformationTheory

/-! ### Block codes, error probabilities, and achievable rate triples -/

section Definitions

/-- Deterministic `(n, M₀, M₁, M₂)` block code for a two-user discrete memoryless multiple-access
channel with common message set `Fin M₀` and private message sets `Fin M₁`, `Fin M₂`. -/
@[ext]
structure MacCommonBlockCode (X₁ X₂ Y : Type*) (n M₀ M₁ M₂ : ℕ) where
  /-- Encoder for transmitter 1 mapping `(m₀, m₁)` to a length-`n` input word in `X₁^n`. -/
  enc₁ : Fin M₀ → Fin M₁ → (Fin n → X₁)
  /-- Encoder for transmitter 2 mapping `(m₀, m₂)` to a length-`n` input word in `X₂^n`. -/
  enc₂ : Fin M₀ → Fin M₂ → (Fin n → X₂)
  /-- Joint decoder mapping a received word in `Y^n` to a triple `(m₀, m₁, m₂)`. -/
  dec : (Fin n → Y) → Fin M₀ × Fin M₁ × Fin M₂

section ErrorAndRates

variable {X₁ X₂ Y : Type*} [Fintype Y]

/-- Probability of block decoding error when message triple `(m₀, m₁, m₂)` is transmitted across
`dmcExtend n W` using `C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂`. -/
@[expose] def macCommonCodeWordError (W : DiscreteChannel (X₁ × X₂) Y) {n M₀ M₁ M₂ : ℕ}
    (C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂)
    (m₀ : Fin M₀) (m₁ : Fin M₁) (m₂ : Fin M₂) : ℝ :=
  ∑ y : Fin n → Y,
    if C.dec y ≠ (m₀, m₁, m₂) then
      (dmcExtend n W (fun i ↦ (C.enc₁ m₀ m₁ i, C.enc₂ m₀ m₂ i)) y).toReal
    else 0

/-- Definitional unfolding of `macCommonCodeWordError`. -/
lemma macCommonCodeWordError_def (W : DiscreteChannel (X₁ × X₂) Y)
    {n M₀ M₁ M₂ : ℕ} (C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂)
    (m₀ : Fin M₀) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    macCommonCodeWordError W C m₀ m₁ m₂ =
      ∑ y : Fin n → Y,
        if C.dec y ≠ (m₀, m₁, m₂) then
          (dmcExtend n W (fun i ↦ (C.enc₁ m₀ m₁ i, C.enc₂ m₀ m₂ i)) y).toReal
        else 0 := rfl

/-- Every codeword decoding error probability is nonnegative. -/
theorem macCommonCodeWordError_nonneg (W : DiscreteChannel (X₁ × X₂) Y) {n M₀ M₁ M₂ : ℕ}
    (C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂)
    (m₀ : Fin M₀) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    0 ≤ macCommonCodeWordError W C m₀ m₁ m₂ :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Every codeword decoding error probability is at most `1`. -/
theorem macCommonCodeWordError_le_one (W : DiscreteChannel (X₁ × X₂) Y) {n M₀ M₁ M₂ : ℕ}
    (C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂)
    (m₀ : Fin M₀) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    macCommonCodeWordError W C m₀ m₁ m₂ ≤ 1 := by
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq
    (dmcExtend n W (fun i ↦ (C.enc₁ m₀ m₁ i, C.enc₂ m₀ m₂ i))).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Uniform-message average block decoding error probability over `Fin M₀ × Fin M₁ × Fin M₂`. -/
@[expose] def macCommonAvgBlockError (W : DiscreteChannel (X₁ × X₂) Y) {n M₀ M₁ M₂ : ℕ}
    (C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂) : ℝ :=
  (∑ m₀ : Fin M₀, ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
    macCommonCodeWordError W C m₀ m₁ m₂) / ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))

/-- Definitional unfolding of `macCommonAvgBlockError`. -/
lemma macCommonAvgBlockError_def (W : DiscreteChannel (X₁ × X₂) Y)
    {n M₀ M₁ M₂ : ℕ} (C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂) :
    macCommonAvgBlockError W C =
      (∑ m₀ : Fin M₀, ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        macCommonCodeWordError W C m₀ m₁ m₂) / ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) := rfl

/-- Average block decoding error probability is nonnegative. -/
theorem macCommonAvgBlockError_nonneg (W : DiscreteChannel (X₁ × X₂) Y) {n M₀ M₁ M₂ : ℕ}
    (C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂) :
    0 ≤ macCommonAvgBlockError W C :=
  div_nonneg
    (Finset.sum_nonneg fun m₀ _ ↦ Finset.sum_nonneg fun m₁ _ ↦ Finset.sum_nonneg fun m₂ _ ↦
      macCommonCodeWordError_nonneg W C m₀ m₁ m₂)
    (by positivity)

/-- Average block decoding error probability is at most `1` when `0 < M₀`, `0 < M₁`, `0 < M₂`. -/
theorem macCommonAvgBlockError_le_one (W : DiscreteChannel (X₁ × X₂) Y) {n M₀ M₁ M₂ : ℕ}
    (C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    macCommonAvgBlockError W C ≤ 1 := by
  have hden : (0 : ℝ) < (M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by positivity
  rw [macCommonAvgBlockError_def, div_le_one hden]
  calc ∑ m₀ : Fin M₀, ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, macCommonCodeWordError W C m₀ m₁ m₂
      ≤ ∑ _m₀ : Fin M₀, ∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, (1 : ℝ) :=
        Finset.sum_le_sum fun m₀ _ ↦ Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦
          macCommonCodeWordError_le_one W C m₀ m₁ m₂
    _ = (M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by simp [mul_assoc]

/-- Operational achievability (in nats per channel use) of a rate triple `(R₀, R₁, R₂)` on a
two-user DM-MAC `W` with common message. -/
@[expose] def IsAchievableMacCommonRateTriple (W : DiscreteChannel (X₁ × X₂) Y)
    (R₀ R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₀ ∧ 0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
    ∃ (M₀ M₁ M₂ : ℕ) (C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂),
      1 ≤ M₀ ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧
      R₀ - ε ≤ Real.log M₀ / n ∧
      R₁ - ε ≤ Real.log M₁ / n ∧
      R₂ - ε ≤ Real.log M₂ / n ∧
      macCommonAvgBlockError W C ≤ ε

/-- Definitional unfolding of `IsAchievableMacCommonRateTriple`. -/
lemma isAchievableMacCommonRateTriple_def (W : DiscreteChannel (X₁ × X₂) Y)
    (R₀ R₁ R₂ : ℝ) :
    IsAchievableMacCommonRateTriple W R₀ R₁ R₂ =
      (0 ≤ R₀ ∧ 0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
        ∃ (M₀ M₁ M₂ : ℕ) (C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂),
          1 ≤ M₀ ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧
          R₀ - ε ≤ Real.log M₀ / n ∧
          R₁ - ε ≤ Real.log M₁ / n ∧
          R₂ - ε ≤ Real.log M₂ / n ∧
          macCommonAvgBlockError W C ≤ ε) := rfl

/-- Operational achievability (in bits per channel use) of a rate triple `(R₀, R₁, R₂)` on a
two-user DM-MAC `W` with common message. -/
@[expose] def IsAchievableMacCommonRateTripleBits (W : DiscreteChannel (X₁ × X₂) Y)
    (R₀ R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₀ ∧ 0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
    ∃ (M₀ M₁ M₂ : ℕ) (C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂),
      1 ≤ M₀ ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧
      R₀ - ε ≤ Real.logb 2 M₀ / n ∧
      R₁ - ε ≤ Real.logb 2 M₁ / n ∧
      R₂ - ε ≤ Real.logb 2 M₂ / n ∧
      macCommonAvgBlockError W C ≤ ε

/-- Definitional unfolding of `IsAchievableMacCommonRateTripleBits`. -/
lemma isAchievableMacCommonRateTripleBits_def (W : DiscreteChannel (X₁ × X₂) Y)
    (R₀ R₁ R₂ : ℝ) :
    IsAchievableMacCommonRateTripleBits W R₀ R₁ R₂ =
      (0 ≤ R₀ ∧ 0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
        ∃ (M₀ M₁ M₂ : ℕ) (C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂),
          1 ≤ M₀ ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧
          R₀ - ε ≤ Real.logb 2 M₀ / n ∧
          R₁ - ε ≤ Real.logb 2 M₁ / n ∧
          R₂ - ε ≤ Real.logb 2 M₂ / n ∧
          macCommonAvgBlockError W C ≤ ε) := rfl

/-- Unit conversion between achievability in bits and achievability in nats. -/
@[simp, grind =] theorem isAchievableMacCommonRateTripleBits_iff
    (W : DiscreteChannel (X₁ × X₂) Y) (R₀ R₁ R₂ : ℝ) :
    IsAchievableMacCommonRateTripleBits W R₀ R₁ R₂ ↔
      IsAchievableMacCommonRateTriple W (R₀ * Real.log 2) (R₁ * Real.log 2) (R₂ * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rintro ⟨hR₀, hR₁, hR₂, hach⟩
    refine ⟨mul_nonneg hR₀ hlog2.le, mul_nonneg hR₁ hlog2.le, mul_nonneg hR₂ hlog2.le,
      fun ε hε ↦ ?_⟩
    obtain ⟨N₀, hN₀, hcode⟩ := hach (min ε (ε / Real.log 2)) (lt_min hε (div_pos hε hlog2))
    refine ⟨N₀, hN₀, fun n hn ↦ ?_⟩
    obtain ⟨M₀, M₁, M₂, C, hM₀, hM₁, hM₂, hr₀, hr₁, hr₂, herr⟩ := hcode n hn
    have hconv : ∀ (R : ℝ) (M : ℕ),
        R - min ε (ε / Real.log 2) ≤ Real.logb 2 M / n → R * Real.log 2 - ε ≤ Real.log M / n :=
      fun R M hR ↦ by
        have h1 : R - ε / Real.log 2 ≤ Real.log M / Real.log 2 / n :=
          (sub_le_sub_left (min_le_right _ _) R).trans (by simpa [Real.logb] using hR)
        have h2 := mul_le_mul_of_nonneg_right h1 hlog2.le
        rwa [sub_mul, div_mul_cancel₀ _ hlog2.ne', div_right_comm,
          div_mul_cancel₀ _ hlog2.ne'] at h2
    exact ⟨M₀, M₁, M₂, C, hM₀, hM₁, hM₂, hconv R₀ M₀ hr₀, hconv R₁ M₁ hr₁, hconv R₂ M₂ hr₂,
      herr.trans (min_le_left _ _)⟩
  · rintro ⟨hR₀, hR₁, hR₂, hach⟩
    refine ⟨nonneg_of_mul_nonneg_left hR₀ hlog2, nonneg_of_mul_nonneg_left hR₁ hlog2,
      nonneg_of_mul_nonneg_left hR₂ hlog2, fun ε hε ↦ ?_⟩
    obtain ⟨N₀, hN₀, hcode⟩ := hach (min ε (ε * Real.log 2)) (lt_min hε (mul_pos hε hlog2))
    refine ⟨N₀, hN₀, fun n hn ↦ ?_⟩
    obtain ⟨M₀, M₁, M₂, C, hM₀, hM₁, hM₂, hr₀, hr₁, hr₂, herr⟩ := hcode n hn
    have hconv : ∀ (R : ℝ) (M : ℕ),
        R * Real.log 2 - min ε (ε * Real.log 2) ≤ Real.log M / n → R - ε ≤ Real.logb 2 M / n :=
      fun R M hR ↦ by
        have h1 : (R - ε) * Real.log 2 ≤ Real.log M / n := by
          rw [sub_mul]; exact (sub_le_sub_left (min_le_right _ _) _).trans hR
        rw [Real.logb, div_right_comm]
        exact (le_div_iff₀ hlog2).mpr h1
    exact ⟨M₀, M₁, M₂, C, hM₀, hM₁, hM₂, hconv R₀ M₀ hr₀, hconv R₁ M₁ hr₁, hconv R₂ M₂ hr₂,
      herr.trans (min_le_left _ _)⟩

/-- The set of achievable rate triples in nats is topologically closed in `ℝ × ℝ × ℝ`. -/
theorem isClosed_setOf_isAchievableMacCommonRateTriple (W : DiscreteChannel (X₁ × X₂) Y) :
    IsClosed {r : ℝ × ℝ × ℝ | IsAchievableMacCommonRateTriple W r.1 r.2.1 r.2.2} := by
  refine isClosed_iff_frequently.mpr fun r hfreq ↦ ?_
  refine ⟨?_, ?_, ?_, fun ε hε ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨x, hx1, hx2⟩ :=
      (((continuous_fst.tendsto r).eventually (Iio_mem_nhds hlt)).and_frequently hfreq).exists
    linarith [hx2.1]
  · by_contra hlt; push Not at hlt
    obtain ⟨x, hx1, hx2⟩ :=
      ((((continuous_fst.comp continuous_snd).tendsto r).eventually
        (Iio_mem_nhds hlt)).and_frequently hfreq).exists
    dsimp at hx1; linarith [hx2.2.1]
  · by_contra hlt; push Not at hlt
    obtain ⟨x, hx1, hx2⟩ :=
      ((((continuous_snd.comp continuous_snd).tendsto r).eventually
        (Iio_mem_nhds hlt)).and_frequently hfreq).exists
    dsimp at hx1; linarith [hx2.2.2.1]
  · have hball : ∀ᶠ x in nhds r,
        r.1 - ε / 2 ≤ x.1 ∧ r.2.1 - ε / 2 ≤ x.2.1 ∧ r.2.2 - ε / 2 ≤ x.2.2 := by
      have h1 : ∀ᶠ x : ℝ × ℝ × ℝ in nhds r, r.1 - ε / 2 < x.1 :=
        (continuous_fst.tendsto r).eventually (Ioi_mem_nhds (by linarith))
      have h2 : ∀ᶠ x : ℝ × ℝ × ℝ in nhds r, r.2.1 - ε / 2 < x.2.1 :=
        ((continuous_fst.comp continuous_snd).tendsto r).eventually
          (Ioi_mem_nhds (by simp; linarith))
      have h3 : ∀ᶠ x : ℝ × ℝ × ℝ in nhds r, r.2.2 - ε / 2 < x.2.2 :=
        ((continuous_snd.comp continuous_snd).tendsto r).eventually
          (Ioi_mem_nhds (by simp; linarith))
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      exact ⟨hx1.le, hx2.le, hx3.le⟩
    obtain ⟨x, ⟨hx1, hx2, hx3⟩, hach⟩ := (hball.and_frequently hfreq).exists
    obtain ⟨N₀, hN₀, hcode⟩ := hach.2.2.2 (ε / 2) (half_pos hε)
    refine ⟨N₀, hN₀, fun n hn ↦ ?_⟩
    obtain ⟨M₀, M₁, M₂, C, hM₀, hM₁, hM₂, hr₀, hr₁, hr₂, herr⟩ := hcode n hn
    exact ⟨M₀, M₁, M₂, C, hM₀, hM₁, hM₂, by linarith, by linarith, by linarith, by linarith⟩

end ErrorAndRates

end Definitions

/-! ### Superposition joint distribution -/

section JointPMF

/-- Superposition joint probability mass function `p₀(v) p₁(x₁ | v) p₂(x₂ | v) W(y | x₁, x₂)` on
`V₀ × X₁ × X₂ × Y`. -/
@[expose] def macCommonJointPMF {V₀ X₁ X₂ Y : Type*} (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) : PMF (V₀ × X₁ × X₂ × Y) :=
  p₀.bind fun v ↦
    (p₁ v).bind fun x₁ ↦
      (p₂ v).bind fun x₂ ↦
        (W (x₁, x₂)).map fun y ↦ (v, x₁, x₂, y)

/-- Definitional unfolding of `macCommonJointPMF`. -/
lemma macCommonJointPMF_def {V₀ X₁ X₂ Y : Type*} (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    macCommonJointPMF p₀ p₁ p₂ W =
      p₀.bind fun v ↦
        (p₁ v).bind fun x₁ ↦
          (p₂ v).bind fun x₂ ↦
            (W (x₁, x₂)).map fun y ↦ (v, x₁, x₂, y) := rfl

/-- Pointwise evaluation of `macCommonJointPMF p₀ p₁ p₂ W` at `(v, x₁, x₂, y)`. -/
@[simp, grind =] theorem macCommonJointPMF_apply {V₀ X₁ X₂ Y : Type*} (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (v : V₀) (x₁ : X₁) (x₂ : X₂) (y : Y) :
    macCommonJointPMF p₀ p₁ p₂ W (v, x₁, x₂, y) =
      p₀ v * p₁ v x₁ * p₂ v x₂ * W (x₁, x₂) y := by
  classical
  rw [macCommonJointPMF_def, PMF.bind_apply, tsum_eq_single v]
  · rw [PMF.bind_apply, tsum_eq_single x₁]
    · rw [PMF.bind_apply, tsum_eq_single x₂]
      · rw [PMF.map_apply, tsum_eq_single y]
        · simp [mul_assoc]
        · intro y' hy'; simp [hy'.symm]
      · intro x₂' hx₂'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hx₂'.symm], mul_zero]
    · intro x₁' hx₁'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x₂' ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hx₁'.symm], mul_zero], mul_zero]
  · intro v' hv'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x₁' ↦ by
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x₂' ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hv'.symm], mul_zero], mul_zero],
      mul_zero]

end JointPMF

end InformationTheory

end
