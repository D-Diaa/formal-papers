module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information-Spectrum Channel Coding: Feinstein's Lemma and Verdú–Han Capacity

Single-shot information density and its lower tail probability for discrete channels, Feinstein's
random-coding threshold achievability lemma (1954), Verdú–Han's general threshold converse lemma
(1994), and Verdú–Han's general channel capacity theorem (1994, Theorem 1) equating the operational
capacity of an arbitrary sequence of finite discrete channels to the supremum over input sequences
of the spectral inf-information rate, together with exact evaluations for the noiseless and
constant binary channel sequences. All proofs are carried out under standard Lean axioms.

## Main declarations

- `InformationTheory.infoDensity`, `InformationTheory.infoDensity_def`,
  `InformationTheory.infoDensity_pure`, `InformationTheory.infoDensity_eq_log_joint_sub_of_pos`.
- `InformationTheory.infoTailProb`, `InformationTheory.infoTailProb_def`,
  `InformationTheory.infoTailProb_nonneg`, `InformationTheory.infoTailProb_le_one`,
  `InformationTheory.infoTailProb_mono`, `InformationTheory.infoTailProb_eq_sum_infoDensity_le`,
  `InformationTheory.infoTailProb_le_exp`,
  `InformationTheory.one_sub_card_left_mul_exp_neg_le_infoTailProb`,
  `InformationTheory.one_sub_card_right_mul_exp_neg_le_infoTailProb`,
  `InformationTheory.infoTailProb_uniformFintype_map_eq_one_of_le_exp`.
- `InformationTheory.exists_code_avgDecoderErrProb_le` (Feinstein's random-coding achievability).
- `InformationTheory.infoTailProb_le_avgDecoderErrProb_add` (Verdú–Han threshold converse).
- `InformationTheory.seqPlimInfInfoRate`, `InformationTheory.IsAchievableSeqRate`,
  `InformationTheory.seqOperationalCapacity`,
  `InformationTheory.exists_codes_supp_of_lt_seqPlimInfInfoRate`,
  `InformationTheory.isAchievableSeqRate_of_lt_seqPlimInfInfoRate`,
  `InformationTheory.IsAchievableSeqRate.tendsto_infoTailProb_of_codes`,
  `InformationTheory.IsAchievableSeqRate.le_seqPlimInfInfoRate_of_codes`,
  `InformationTheory.IsAchievableSeqRate.exists_le_seqPlimInfInfoRate`,
  `InformationTheory.seqPlimInfInfoRate_le_log_of_card_le`,
  `InformationTheory.bddAbove_range_seqPlimInfInfoRate_of_card_le`,
  `InformationTheory.bddAbove_isAchievableSeqRate_iff_bddAbove_range_seqPlimInfInfoRate`,
  `InformationTheory.seqPlimInfInfoRate_le_seqOperationalCapacity`,
  `InformationTheory.seqOperationalCapacity_eq_sSup_seqPlimInfInfoRate`.
- `InformationTheory.seqOperationalCapacity_pure_bool`,
  `InformationTheory.seqOperationalCapacity_const_uniform_bool`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set

namespace InformationTheory

/-! ### Single-shot information density and tail probability -/

section SingleShot

variable {X Y : Type*}

/-- Single-shot information density (in nats)
`i(x; y) = log (W(y | x) / (p W)(y))` of input `x` and output `y` under input law `p` and
discrete channel `W`. -/
def infoDensity (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y) : ℝ :=
  Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal)

/-- Definitional unfolding of `infoDensity`. -/
theorem infoDensity_def (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y) :
    infoDensity p W x y = Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal) := by
  rfl

/-- Under a Dirac input `PMF.pure x`, the information density at `(x, y)` vanishes identically. -/
@[simp]
theorem infoDensity_pure (x : X) (W : DiscreteChannel X Y) (y : Y) :
    infoDensity (PMF.pure x) W x y = 0 := by
  rw [infoDensity_def, channelOutputPMF_pure]
  by_cases h : (W x y).toReal = 0
  · simp [h]
  · simp [div_self h]

private lemma channelOutputPMF_ne_zero_of_ne_zero {p : PMF X} {W : DiscreteChannel X Y}
    {x : X} {y : Y} (hpx : p x ≠ 0) (hWxy : W x y ≠ 0) :
    channelOutputPMF p W y ≠ 0 := by
  rw [channelOutputPMF_def, PMF.bind_apply]
  have hterm : 0 < p x * W x y := pos_iff_ne_zero.mpr (mul_ne_zero hpx hWxy)
  exact ne_of_gt (lt_of_lt_of_le hterm (le_tsum (f := fun x' : X ↦ p x' * W x' y) x))

/-- On the support `p x ≠ 0` and `W x y ≠ 0`, the information density equals
`log (p ⋉ W)(x, y) - log p(x) - log (p W)(y)`. -/
theorem infoDensity_eq_log_joint_sub_of_pos (p : PMF X) (W : DiscreteChannel X Y) {x : X} {y : Y}
    (hpx : p x ≠ 0) (hWxy : W x y ≠ 0) :
    infoDensity p W x y =
      Real.log (channelJointPMF p W (x, y)).toReal - Real.log (p x).toReal -
        Real.log (channelOutputPMF p W y).toReal := by
  have hqy : channelOutputPMF p W y ≠ 0 := channelOutputPMF_ne_zero_of_ne_zero hpx hWxy
  have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
  have hWxy_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hWxy ((W x).apply_ne_top y)
  have hqy_pos : 0 < (channelOutputPMF p W y).toReal :=
    ENNReal.toReal_pos hqy ((channelOutputPMF p W).apply_ne_top y)
  rw [infoDensity_def, channelJointPMF_apply, ENNReal.toReal_mul,
    Real.log_div (ne_of_gt hWxy_pos) (ne_of_gt hqy_pos),
    Real.log_mul (ne_of_gt hpx_pos) (ne_of_gt hWxy_pos)]
  ring

/-- Lower tail probability of the information density at threshold `θ` (in nats),
`ℙ_{(X, Y) ~ p ⋉ W}[W(Y | X) ≤ exp(θ) (p W)(Y)]`. -/
def infoTailProb [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) (θ : ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y,
    if (W x y).toReal ≤ Real.exp θ * (channelOutputPMF p W y).toReal then (p x * W x y).toReal
    else 0

/-- Definitional unfolding of `infoTailProb`. -/
theorem infoTailProb_def [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) (θ : ℝ) :
    infoTailProb p W θ =
      ∑ x : X, ∑ y : Y,
        if (W x y).toReal ≤ Real.exp θ * (channelOutputPMF p W y).toReal then (p x * W x y).toReal
        else 0 := by
  rfl

private lemma sum_joint_toReal_eq_one [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    ∑ x : X, ∑ y : Y, (p x * W x y).toReal = 1 := by
  calc
    (∑ x : X, ∑ y : Y, (p x * W x y).toReal)
      = ∑ x : X, (p x).toReal * ∑ y : Y, (W x y).toReal := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul
    _ = ∑ x : X, (p x).toReal :=
        Finset.sum_congr rfl fun x _ ↦ by rw [PMF.sum_toReal_eq_one, mul_one]
    _ = 1 := PMF.sum_toReal_eq_one p

/-- The information-density tail probability is nonnegative. -/
theorem infoTailProb_nonneg [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y)
    (θ : ℝ) : 0 ≤ infoTailProb p W θ := by
  rw [infoTailProb_def]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- The information-density tail probability is at most `1`. -/
theorem infoTailProb_le_one [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y)
    (θ : ℝ) : infoTailProb p W θ ≤ 1 := by
  rw [infoTailProb_def, ← sum_joint_toReal_eq_one p W]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- The information-density tail probability is monotone in the threshold `θ`. -/
theorem infoTailProb_mono [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    Monotone (infoTailProb p W) := by
  intro θ₁ θ₂ hθ
  rw [infoTailProb_def, infoTailProb_def]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exfalso
    have hle : Real.exp θ₁ * (channelOutputPMF p W y).toReal ≤
        Real.exp θ₂ * (channelOutputPMF p W y).toReal :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hθ) ENNReal.toReal_nonneg
    exact h₂ (h₁.trans hle)
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Representation of `infoTailProb p W θ` via the logarithmic inequality
`infoDensity p W x y ≤ θ`. -/
theorem infoTailProb_eq_sum_infoDensity_le [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) (θ : ℝ) :
    infoTailProb p W θ =
      ∑ x : X, ∑ y : Y, if infoDensity p W x y ≤ θ then (p x * W x y).toReal else 0 := by
  rw [infoTailProb_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · by_cases hWxy : W x y = 0
    · simp [hWxy]
    · have hqy : channelOutputPMF p W y ≠ 0 := channelOutputPMF_ne_zero_of_ne_zero hpx hWxy
      have hWxy_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hWxy ((W x).apply_ne_top y)
      have hqy_pos : 0 < (channelOutputPMF p W y).toReal :=
        ENNReal.toReal_pos hqy ((channelOutputPMF p W).apply_ne_top y)
      have hiff :
          ((W x y).toReal ≤ Real.exp θ * (channelOutputPMF p W y).toReal) ↔
            infoDensity p W x y ≤ θ := by
        rw [infoDensity_def, Real.log_le_iff_le_exp (div_pos hWxy_pos hqy_pos),
          div_le_iff₀ hqy_pos]
      simp only [hiff]

/-- Universal negative-threshold upper bound `infoTailProb p W θ ≤ exp(θ)`. -/
theorem infoTailProb_le_exp [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y)
    (θ : ℝ) : infoTailProb p W θ ≤ Real.exp θ := by
  rw [infoTailProb_def]
  calc
    (∑ x : X, ∑ y : Y,
        if (W x y).toReal ≤ Real.exp θ * (channelOutputPMF p W y).toReal then (p x * W x y).toReal
        else 0)
      ≤ ∑ x : X, ∑ y : Y,
          (p x).toReal * (Real.exp θ * (channelOutputPMF p W y).toReal) := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        split_ifs with h
        · rw [ENNReal.toReal_mul]
          exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
        · positivity
    _ = ∑ x : X, (p x).toReal * (Real.exp θ * ∑ y : Y, (channelOutputPMF p W y).toReal) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = Real.exp θ := by
        simp_rw [PMF.sum_toReal_eq_one (channelOutputPMF p W), mul_one, ← Finset.sum_mul,
          PMF.sum_toReal_eq_one p, one_mul]

private lemma one_sub_infoTailProb_eq [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) (θ : ℝ) :
    1 - infoTailProb p W θ =
      ∑ x : X, ∑ y : Y,
        if Real.exp θ * (channelOutputPMF p W y).toReal < (W x y).toReal then (p x * W x y).toReal
        else 0 := by
  rw [← sum_joint_toReal_eq_one p W, infoTailProb_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with h₁ h₂ <;> linarith

/-- Input-alphabet tail lower bound `1 - |X| exp(-θ) ≤ infoTailProb p W θ`. -/
theorem one_sub_card_left_mul_exp_neg_le_infoTailProb [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) (θ : ℝ) :
    1 - (Fintype.card X : ℝ) * Real.exp (-θ) ≤ infoTailProb p W θ := by
  have hsub : 1 - infoTailProb p W θ ≤ (Fintype.card X : ℝ) * Real.exp (-θ) := by
    rw [one_sub_infoTailProb_eq]
    calc
      (∑ x : X, ∑ y : Y,
          if Real.exp θ * (channelOutputPMF p W y).toReal < (W x y).toReal then (p x * W x y).toReal
          else 0)
        ≤ ∑ _x : X, Real.exp (-θ) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hpx : (p x).toReal < Real.exp (-θ)
          · calc
              (∑ y : Y,
                  if Real.exp θ * (channelOutputPMF p W y).toReal < (W x y).toReal then
                    (p x * W x y).toReal
                  else 0)
                ≤ ∑ y : Y, (p x * W x y).toReal :=
                  Finset.sum_le_sum fun y _ ↦ by
                    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
              _ = (p x).toReal := by
                  have hmul :
                      (∑ y : Y, (p x * W x y).toReal) = (p x).toReal * ∑ y : Y, (W x y).toReal := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul
                  rw [hmul, PMF.sum_toReal_eq_one, mul_one]
              _ ≤ Real.exp (-θ) := le_of_lt hpx
          · push Not at hpx
            have hzero :
                (∑ y : Y,
                  if Real.exp θ * (channelOutputPMF p W y).toReal < (W x y).toReal then
                    (p x * W x y).toReal
                  else 0) = 0 := by
              refine Finset.sum_eq_zero fun y _ ↦ ?_
              split_ifs with hlt
              · exfalso
                have hq_ge : (p x).toReal * (W x y).toReal ≤ (channelOutputPMF p W y).toReal := by
                  rw [toReal_channelOutputPMF_apply]
                  exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
                    (fun _ _ ↦ by positivity) (Finset.mem_univ x)
                have h1 : (W x y).toReal ≤ Real.exp θ * (channelOutputPMF p W y).toReal := by
                  calc
                    (W x y).toReal = Real.exp θ * Real.exp (-θ) * (W x y).toReal := by
                      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
                    _ ≤ Real.exp θ * (p x).toReal * (W x y).toReal := by
                      have := mul_le_mul_of_nonneg_left hpx (le_of_lt (Real.exp_pos θ))
                      exact mul_le_mul_of_nonneg_right this ENNReal.toReal_nonneg
                    _ = Real.exp θ * ((p x).toReal * (W x y).toReal) := by ring
                    _ ≤ Real.exp θ * (channelOutputPMF p W y).toReal :=
                      mul_le_mul_of_nonneg_left hq_ge (le_of_lt (Real.exp_pos θ))
                linarith
              · rfl
            rw [hzero]
            exact le_of_lt (Real.exp_pos (-θ))
      _ = (Fintype.card X : ℝ) * Real.exp (-θ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- Output-alphabet tail lower bound `1 - |Y| exp(-θ) ≤ infoTailProb p W θ`. -/
theorem one_sub_card_right_mul_exp_neg_le_infoTailProb [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) (θ : ℝ) :
    1 - (Fintype.card Y : ℝ) * Real.exp (-θ) ≤ infoTailProb p W θ := by
  have hsub : 1 - infoTailProb p W θ ≤ (Fintype.card Y : ℝ) * Real.exp (-θ) := by
    rw [one_sub_infoTailProb_eq, Finset.sum_comm]
    calc
      (∑ y : Y, ∑ x : X,
          if Real.exp θ * (channelOutputPMF p W y).toReal < (W x y).toReal then (p x * W x y).toReal
          else 0)
        ≤ ∑ _y : Y, Real.exp (-θ) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hqy : (channelOutputPMF p W y).toReal < Real.exp (-θ)
          · calc
              (∑ x : X,
                  if Real.exp θ * (channelOutputPMF p W y).toReal < (W x y).toReal then
                    (p x * W x y).toReal
                  else 0)
                ≤ ∑ x : X, (p x * W x y).toReal :=
                  Finset.sum_le_sum fun x _ ↦ by
                    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
              _ = (channelOutputPMF p W y).toReal := by
                  rw [toReal_channelOutputPMF_apply]
                  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul
              _ ≤ Real.exp (-θ) := le_of_lt hqy
          · push Not at hqy
            have hzero :
                (∑ x : X,
                  if Real.exp θ * (channelOutputPMF p W y).toReal < (W x y).toReal then
                    (p x * W x y).toReal
                  else 0) = 0 := by
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              split_ifs with hlt
              · exfalso
                have hW_le_one : (W x y).toReal ≤ 1 := by
                  simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((W x).coe_le_one y)
                have h1 : (1 : ℝ) ≤ Real.exp θ * (channelOutputPMF p W y).toReal := by
                  calc
                    (1 : ℝ) = Real.exp θ * Real.exp (-θ) := by
                      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
                    _ ≤ Real.exp θ * (channelOutputPMF p W y).toReal :=
                      mul_le_mul_of_nonneg_left hqy (le_of_lt (Real.exp_pos θ))
                linarith
              · rfl
            rw [hzero]
            exact le_of_lt (Real.exp_pos (-θ))
      _ = (Fintype.card Y : ℝ) * Real.exp (-θ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

private lemma toReal_uniformFintype_map_apply {X : Type*} [DecidableEq X] {M : ℕ}
    [Nonempty (Fin M)] (c : Fin M → X) (x : X) :
    (((PMF.uniformFintype (Fin M)).map c) x).toReal =
      ∑ j : Fin M, if c j = x then (M : ℝ)⁻¹ else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun j _ ↦ by
      split_ifs
      · exact (PMF.uniformFintype (Fin M)).apply_ne_top j
      · exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : c j = x
  · simp [h, PMF.uniformFintype_apply]
  · simp [Ne.symm h, h]

/-- If `p = (uniformFintype (Fin M)).map c` is the empirical distribution of a codebook of size `M`
and `M ≤ exp(θ)`, then `infoTailProb p W θ = 1`. -/
theorem infoTailProb_uniformFintype_map_eq_one_of_le_exp [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {M : ℕ} [Nonempty (Fin M)] (c : Fin M → X) {θ : ℝ}
    (hM : (M : ℝ) ≤ Real.exp θ) :
    infoTailProb ((PMF.uniformFintype (Fin M)).map c) W θ = 1 := by
  classical
  set p := (PMF.uniformFintype (Fin M)).map c
  have hM_pos_nat : 0 < M := by simpa using Fintype.card_pos (α := Fin M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hsub : 1 - infoTailProb p W θ = 0 := by
    rw [one_sub_infoTailProb_eq]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with hlt
    · by_cases hpx : p x = 0
      · simp [hpx]
      · exfalso
        have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
        have hex : ∃ j : Fin M, c j = x := by
          by_contra hall
          push Not at hall
          have h0 : (p x).toReal = 0 := by
            rw [toReal_uniformFintype_map_apply]
            exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
          linarith
        rcases hex with ⟨j, hj⟩
        have hpx_ge : (M : ℝ)⁻¹ ≤ (p x).toReal := by
          rw [toReal_uniformFintype_map_apply]
          calc
            (M : ℝ)⁻¹ = (if c j = x then (M : ℝ)⁻¹ else 0) := by simp [hj]
            _ ≤ ∑ k : Fin M, if c k = x then (M : ℝ)⁻¹ else 0 :=
              Finset.single_le_sum (f := fun k : Fin M ↦ if c k = x then (M : ℝ)⁻¹ else 0)
                (fun k _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j)
        have hq_ge : (p x).toReal * (W x y).toReal ≤ (channelOutputPMF p W y).toReal := by
          rw [toReal_channelOutputPMF_apply]
          exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
            (fun _ _ ↦ by positivity) (Finset.mem_univ x)
        have h1 : (W x y).toReal ≤ Real.exp θ * (channelOutputPMF p W y).toReal := by
          calc
            (W x y).toReal = (M : ℝ) * (M : ℝ)⁻¹ * (W x y).toReal := by
              rw [mul_inv_cancel₀ (ne_of_gt hM_pos), one_mul]
            _ ≤ Real.exp θ * (p x).toReal * (W x y).toReal := by
              have hprod : (M : ℝ) * (M : ℝ)⁻¹ ≤ Real.exp θ * (p x).toReal :=
                mul_le_mul hM hpx_ge (by positivity) (le_of_lt (Real.exp_pos θ))
              exact mul_le_mul_of_nonneg_right hprod ENNReal.toReal_nonneg
            _ = Real.exp θ * ((p x).toReal * (W x y).toReal) := by ring
            _ ≤ Real.exp θ * (channelOutputPMF p W y).toReal :=
              mul_le_mul_of_nonneg_left hq_ge (le_of_lt (Real.exp_pos θ))
        linarith
    · rfl
  linarith

end SingleShot

/-! ### Feinstein's random-coding achievability lemma (1954) -/

section Feinstein

variable {X Y : Type*}

private lemma toReal_pi_apply {ι : Type*} [Fintype ι] (p : PMF X) (c : ι → X) :
    (PMF.pi (fun _ : ι ↦ p) c).toReal = ∏ i : ι, (p (c i)).toReal := by
  rw [PMF.pi_apply, ENNReal.toReal_prod]

private lemma sum_pi_single_coord [Fintype X] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF X) (j : ι) (f : X → ℝ) :
    ∑ c : ι → X, (PMF.pi (fun _ : ι ↦ p) c).toReal * f (c j) =
      ∑ x : X, (p x).toReal * f x := by
  have hterm : ∀ c : ι → X,
      (PMF.pi (fun _ : ι ↦ p) c).toReal * f (c j) =
        ∏ i : ι, if i = j then (p (c i)).toReal * f (c i) else (p (c i)).toReal := by
    intro c
    rw [toReal_pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrest :
        ∏ i ∈ Finset.univ.erase j,
            (if i = j then (p (c i)).toReal * f (c i) else (p (c i)).toReal) =
          ∏ i ∈ Finset.univ.erase j, (p (c i)).toReal :=
      Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [hrest]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i x ↦ if i = j then (p x).toReal * f x else (p x).toReal),
    Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp only [hij, ↓reduceIte, PMF.sum_toReal_eq_one]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma sum_pi_two_coords [Fintype X] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF X) {j k : ι} (hkj : k ≠ j) (f₁ f₂ : X → ℝ) :
    ∑ c : ι → X, (PMF.pi (fun _ : ι ↦ p) c).toReal * (f₁ (c j) * f₂ (c k)) =
      (∑ x : X, (p x).toReal * f₁ x) * (∑ x' : X, (p x').toReal * f₂ x') := by
  have hk_mem : k ∈ (Finset.univ : Finset ι).erase j :=
    Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
  have hterm : ∀ c : ι → X,
      (PMF.pi (fun _ : ι ↦ p) c).toReal * (f₁ (c j) * f₂ (c k)) =
        ∏ i : ι,
          if i = j then (p (c i)).toReal * f₁ (c i)
          else if i = k then (p (c i)).toReal * f₂ (c i)
          else (p (c i)).toReal := by
    intro c
    rw [toReal_pi_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
    simp only [↓reduceIte, hkj]
    have hrest :
        ∏ i ∈ (Finset.univ.erase j).erase k,
            (if i = j then (p (c i)).toReal * f₁ (c i)
             else if i = k then (p (c i)).toReal * f₂ (c i)
             else (p (c i)).toReal) =
          ∏ i ∈ (Finset.univ.erase j).erase k, (p (c i)).toReal := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hij, hik]
    rw [hrest]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun i x ↦ if i = j then (p x).toReal * f₁ x
               else if i = k then (p x).toReal * f₂ x
               else (p x).toReal),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
  have hrest_one :
      ∏ i ∈ (Finset.univ.erase j).erase k,
          ∑ x : X, (if i = j then (p x).toReal * f₁ x
                    else if i = k then (p x).toReal * f₂ x
                    else (p x).toReal) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp only [hij, hik, ↓reduceIte, PMF.sum_toReal_eq_one]
  rw [hrest_one, mul_one]
  simp [hkj]

/-- **Feinstein's random-coding threshold achievability lemma (1954)**: for any discrete channel
`W : DiscreteChannel X Y`, input distribution `p : PMF X`, message count `M ≥ 1`, and threshold
`θ : ℝ`, there exist a codebook `c : Fin M → X` supported in `supp(p)` and a decoder
`g : Y → Fin M` whose average decoding error probability satisfies
`avgDecoderErrProb W c g ≤ infoTailProb p W θ + (M - 1) exp(-θ)`. -/
theorem exists_code_avgDecoderErrProb_le [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) {M : ℕ} (hM : 1 ≤ M) (θ : ℝ) :
    ∃ (c : Fin M → X) (g : Y → Fin M),
      (∀ j : Fin M, p (c j) ≠ 0) ∧
      avgDecoderErrProb W c g ≤ infoTailProb p W θ + ((M - 1 : ℕ) : ℝ) * Real.exp (-θ) := by
  classical
  set q := channelOutputPMF p W
  set T : X → Y → Prop := fun x y ↦ Real.exp θ * (q y).toReal < (W x y).toReal
  let g : (Fin M → X) → Y → Fin M := fun c y ↦
    if h : ∃ j : Fin M, T (c j) y then h.choose else ⟨0, by omega⟩
  set μ : PMF (Fin M → X) := PMF.pi (fun _ : Fin M ↦ p)
  set B : ℝ := infoTailProb p W θ + ((M - 1 : ℕ) : ℝ) * Real.exp (-θ)
  have hpoint : ∀ (c : Fin M → X) (j : Fin M) (y : Y),
      (if g c y = j then (0 : ℝ) else (W (c j) y).toReal) ≤
        (if (W (c j) y).toReal ≤ Real.exp θ * (q y).toReal then (W (c j) y).toReal else 0) +
          ∑ k ∈ Finset.univ.erase j, if T (c k) y then (W (c j) y).toReal else 0 := by
    intro c j y
    by_cases hgj : g c y = j
    · simp only [hgj, ↓reduceIte]
      refine add_nonneg (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    · simp only [hgj, ↓reduceIte]
      by_cases hTj : T (c j) y
      · have hex0 : ∃ i : Fin M, T (c i) y := ⟨j, hTj⟩
        have hchoose : g c y = hex0.choose := by simp only [g, hex0, ↓reduceDIte]
        have hk_ne : hex0.choose ≠ j := fun heq ↦ hgj (hchoose.trans heq)
        have hk_mem : hex0.choose ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ _⟩
        have h1 : (0 : ℝ) ≤
            if (W (c j) y).toReal ≤ Real.exp θ * (q y).toReal then (W (c j) y).toReal else 0 := by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        have h2 : (W (c j) y).toReal ≤
            ∑ k' ∈ Finset.univ.erase j, if T (c k') y then (W (c j) y).toReal else 0 := by
          calc
            (W (c j) y).toReal = (if T (c hex0.choose) y then (W (c j) y).toReal else 0) := by
              simp only [hex0.choose_spec, ↓reduceIte]
            _ ≤ ∑ k' ∈ Finset.univ.erase j, if T (c k') y then (W (c j) y).toReal else 0 :=
              Finset.single_le_sum
                (f := fun k' ↦ if T (c k') y then (W (c j) y).toReal else 0)
                (fun k' _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hk_mem
        linarith
      · have hle : (W (c j) y).toReal ≤ Real.exp θ * (q y).toReal := not_lt.mp hTj
        have h2 : 0 ≤ ∑ k' ∈ Finset.univ.erase j,
            if T (c k') y then (W (c j) y).toReal else 0 :=
          Finset.sum_nonneg fun k' _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        simp only [hle, ↓reduceIte]
        linarith
  have hj_bound : ∀ j : Fin M,
      ∑ c : Fin M → X, (μ c).toReal * decoderErrProb W c (g c) j ≤ B := by
    intro j
    have herr_le : ∀ c : Fin M → X,
        decoderErrProb W c (g c) j ≤
          (∑ y : Y,
            if (W (c j) y).toReal ≤ Real.exp θ * (q y).toReal then (W (c j) y).toReal else 0) +
          ∑ k ∈ Finset.univ.erase j,
            ∑ y : Y, if T (c k) y then (W (c j) y).toReal else 0 := by
      intro c
      rw [decoderErrProb_def]
      calc
        (∑ y : Y, if g c y = j then (0 : ℝ) else (W (c j) y).toReal)
          ≤ ∑ y : Y,
              ((if (W (c j) y).toReal ≤ Real.exp θ * (q y).toReal then (W (c j) y).toReal else 0) +
                ∑ k ∈ Finset.univ.erase j, if T (c k) y then (W (c j) y).toReal else 0) :=
            Finset.sum_le_sum fun y _ ↦ hpoint c j y
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hterm1 :
        ∑ c : Fin M → X, (μ c).toReal *
          (∑ y : Y,
            if (W (c j) y).toReal ≤ Real.exp θ * (q y).toReal then (W (c j) y).toReal else 0) =
          infoTailProb p W θ := by
      dsimp only [μ]
      rw [sum_pi_single_coord p j (fun x ↦
        ∑ y : Y, if (W x y).toReal ≤ Real.exp θ * (q y).toReal then (W x y).toReal else 0),
        infoTailProb_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> [exact ENNReal.toReal_mul.symm; simp]
    have hterm2_single : ∀ k ∈ Finset.univ.erase j,
        ∑ c : Fin M → X, (μ c).toReal *
            (∑ y : Y, if T (c k) y then (W (c j) y).toReal else 0) ≤
          Real.exp (-θ) := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      calc
        (∑ c : Fin M → X, (μ c).toReal *
            (∑ y : Y, if T (c k) y then (W (c j) y).toReal else 0))
          = ∑ y : Y, ∑ c : Fin M → X,
              (μ c).toReal * ((W (c j) y).toReal * (if T (c k) y then (1 : ℝ) else 0)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            split_ifs <;> ring
        _ = ∑ y : Y,
              (∑ x : X, (p x).toReal * (W x y).toReal) *
                (∑ x' : X, (p x').toReal * (if T x' y then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun y _ ↦ sum_pi_two_coords p hkj
              (fun x ↦ (W x y).toReal) (fun x' ↦ if T x' y then (1 : ℝ) else 0)
        _ = ∑ y : Y, ∑ x' : X, if T x' y then (p x').toReal * (q y).toReal else 0 := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← toReal_channelOutputPMF_apply p W y, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ ↦ by split_ifs <;> ring
        _ ≤ ∑ y : Y, ∑ x' : X, Real.exp (-θ) * (p x' * W x' y).toReal := by
            refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x' _ ↦ ?_
            split_ifs with hT
            · have hq_le : (q y).toReal ≤ Real.exp (-θ) * (W x' y).toReal := by
                have h1 : Real.exp (-θ) * (Real.exp θ * (q y).toReal) ≤
                    Real.exp (-θ) * (W x' y).toReal :=
                  mul_le_mul_of_nonneg_left (le_of_lt hT) (le_of_lt (Real.exp_pos (-θ)))
                rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
              rw [ENNReal.toReal_mul]
              have := mul_le_mul_of_nonneg_left hq_le (ENNReal.toReal_nonneg (a := p x'))
              linarith
            · positivity
        _ = Real.exp (-θ) * ∑ x' : X, ∑ y : Y, (p x' * W x' y).toReal := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
        _ = Real.exp (-θ) := by rw [sum_joint_toReal_eq_one p W, mul_one]
    calc
      (∑ c : Fin M → X, (μ c).toReal * decoderErrProb W c (g c) j)
        ≤ ∑ c : Fin M → X, (μ c).toReal *
            ((∑ y : Y,
                if (W (c j) y).toReal ≤ Real.exp θ * (q y).toReal then (W (c j) y).toReal else 0) +
              ∑ k ∈ Finset.univ.erase j,
                ∑ y : Y, if T (c k) y then (W (c j) y).toReal else 0) :=
          Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left (herr_le c) ENNReal.toReal_nonneg
      _ = (∑ c : Fin M → X, (μ c).toReal *
            (∑ y : Y,
              if (W (c j) y).toReal ≤ Real.exp θ * (q y).toReal then (W (c j) y).toReal else 0)) +
          ∑ k ∈ Finset.univ.erase j,
            ∑ c : Fin M → X, (μ c).toReal *
              (∑ y : Y, if T (c k) y then (W (c j) y).toReal else 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_comm
      _ ≤ infoTailProb p W θ + ∑ _k ∈ Finset.univ.erase j, Real.exp (-θ) := by
          rw [hterm1]
          have := Finset.sum_le_sum hterm2_single
          linarith
      _ = B := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  have havg_bound : ∑ c : Fin M → X, (μ c).toReal * avgDecoderErrProb W c (g c) ≤ B := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    calc
      (∑ c : Fin M → X, (μ c).toReal * avgDecoderErrProb W c (g c))
        = (∑ j : Fin M, ∑ c : Fin M → X, (μ c).toReal * decoderErrProb W c (g c) j) / (M : ℝ) := by
          simp_rw [avgDecoderErrProb_def, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ (∑ _j : Fin M, B) / (M : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hj_bound j) (le_of_lt hM_pos)
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel_left₀ B (ne_of_gt hM_pos)]
  have hex_c : ∃ c : Fin M → X, μ c ≠ 0 ∧ avgDecoderErrProb W c (g c) ≤ B := by
    by_contra hall
    push Not at hall
    have hsum1 : ∑ c : Fin M → X, (μ c).toReal = 1 := PMF.sum_toReal_eq_one μ
    have hex_pos : ∃ c₀ : Fin M → X, μ c₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      have hzero : ∑ c : Fin M → X, (μ c).toReal = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by simp [h0 c]
      linarith
    rcases hex_pos with ⟨c₀, hc₀⟩
    have hlt :
        ∑ c : Fin M → X, (μ c).toReal * B <
          ∑ c : Fin M → X, (μ c).toReal * avgDecoderErrProb W c (g c) :=
      Finset.sum_lt_sum (fun c _ ↦ by
        by_cases hc : μ c = 0
        · simp [hc]
        · exact mul_le_mul_of_nonneg_left (le_of_lt (hall c hc)) ENNReal.toReal_nonneg)
        ⟨c₀, Finset.mem_univ c₀,
          mul_lt_mul_of_pos_left (hall c₀ hc₀) (ENNReal.toReal_pos hc₀ (μ.apply_ne_top c₀))⟩
    have hLHS : ∑ c : Fin M → X, (μ c).toReal * B = B := by rw [← Finset.sum_mul, hsum1, one_mul]
    linarith
  rcases hex_c with ⟨c, hμc, hle⟩
  refine ⟨c, g c, ?_, hle⟩
  intro j
  rw [show μ c = ∏ i : Fin M, p (c i) from PMF.pi_apply _ c] at hμc
  exact (Finset.prod_ne_zero_iff.mp hμc) j (Finset.mem_univ j)

end Feinstein

/-! ### Verdú–Han general threshold converse lemma (1994) -/

section VerduHanConverse

variable {X Y : Type*}

/-- **Verdú–Han (1994) general threshold converse lemma**: for any discrete channel
`W : DiscreteChannel X Y`, codebook `c : Fin M → X` (`M ≥ 1`), decoder `g : Y → Fin M`, and
threshold `θ : ℝ`, letting `p_c = (uniformFintype (Fin M)).map c` be the induced codebook input
distribution,
`infoTailProb p_c W θ ≤ avgDecoderErrProb W c g + exp(θ) / M`. -/
theorem infoTailProb_le_avgDecoderErrProb_add [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {M : ℕ} [Nonempty (Fin M)]
    (c : Fin M → X) (g : Y → Fin M) (θ : ℝ) :
    infoTailProb ((PMF.uniformFintype (Fin M)).map c) W θ ≤
      avgDecoderErrProb W c g + Real.exp θ / (M : ℝ) := by
  classical
  set p := (PMF.uniformFintype (Fin M)).map c
  set q := channelOutputPMF p W
  have hM_pos_nat : 0 < M := by simpa using Fintype.card_pos (α := Fin M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hexpand :
      infoTailProb p W θ =
        (∑ j : Fin M, ∑ y : Y,
          if (W (c j) y).toReal ≤ Real.exp θ * (q y).toReal then (W (c j) y).toReal else 0) /
            (M : ℝ) := by
    rw [infoTailProb_def]
    calc
      (∑ x : X, ∑ y : Y,
          if (W x y).toReal ≤ Real.exp θ * (q y).toReal then (p x * W x y).toReal else 0)
        = ∑ x : X, (p x).toReal *
            (∑ y : Y,
              if (W x y).toReal ≤ Real.exp θ * (q y).toReal then (W x y).toReal else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> [exact ENNReal.toReal_mul; simp]
      _ = ∑ j : Fin M, ∑ x : X,
            (if c j = x then (M : ℝ)⁻¹ else 0) *
              (∑ y : Y,
                if (W x y).toReal ≤ Real.exp θ * (q y).toReal then (W x y).toReal else 0) := by
          dsimp only [p]
          simp_rw [toReal_uniformFintype_map_apply, Finset.sum_mul]
          exact Finset.sum_comm
      _ = ∑ j : Fin M, (M : ℝ)⁻¹ *
            (∑ y : Y,
              if (W (c j) y).toReal ≤ Real.exp θ * (q y).toReal then
                (W (c j) y).toReal
              else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single (c j)]
          · simp
          · intro x _ hxj
            simp [Ne.symm hxj]
          · intro hmem
            exact absurd (Finset.mem_univ (c j)) hmem
      _ = _ := by rw [← Finset.mul_sum, inv_mul_eq_div]
  rw [hexpand, avgDecoderErrProb_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hM_pos)
  have hterm_le : ∀ (j : Fin M) (y : Y),
      (if (W (c j) y).toReal ≤ Real.exp θ * (q y).toReal then (W (c j) y).toReal else 0) ≤
        (if g y = j then (0 : ℝ) else (W (c j) y).toReal) +
          (if g y = j then Real.exp θ * (q y).toReal else 0) := by
    intro j y
    by_cases hgy : g y = j
    · simp only [hgy, ↓reduceIte, zero_add]
      split_ifs with h <;> [exact h; positivity]
    · simp only [hgy, ↓reduceIte, add_zero]
      split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  calc
    (∑ j : Fin M, ∑ y : Y,
        if (W (c j) y).toReal ≤ Real.exp θ * (q y).toReal then (W (c j) y).toReal else 0)
      ≤ ∑ j : Fin M, ∑ y : Y,
          ((if g y = j then (0 : ℝ) else (W (c j) y).toReal) +
            (if g y = j then Real.exp θ * (q y).toReal else 0)) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun y _ ↦ hterm_le j y
    _ = (∑ j : Fin M, decoderErrProb W c g j) +
          ∑ y : Y, ∑ j : Fin M, if g y = j then Real.exp θ * (q y).toReal else 0 := by
        simp_rw [Finset.sum_add_distrib, ← decoderErrProb_def]
        congr 1
        exact Finset.sum_comm
    _ = (∑ j : Fin M, decoderErrProb W c g j) + Real.exp θ := by
        congr 1
        calc
          (∑ y : Y, ∑ j : Fin M, if g y = j then Real.exp θ * (q y).toReal else 0)
            = ∑ y : Y, Real.exp θ * (q y).toReal := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.sum_eq_single (g y)]
              · simp
              · intro j _ hj; simp [Ne.symm hj]
              · intro hmem; exact absurd (Finset.mem_univ (g y)) hmem
          _ = Real.exp θ * ∑ y : Y, (q y).toReal := by rw [← Finset.mul_sum]
          _ = Real.exp θ := by rw [PMF.sum_toReal_eq_one q, mul_one]

end VerduHanConverse

/-! ### General channel sequence operational capacity and Verdú–Han Theorem 1 (1994) -/

section GeneralCapacity

variable {X Y : ℕ → Type*}

/-- Spectral inf-information rate (in nats per channel use) of an input sequence `P` across a
channel sequence `W`:
`I̲(P; W) = sup { r ∈ ℝ | infoTailProb (P m) (W m) (m * r) → 0 }`.
By the convention of `Real.sSup`, this evaluates to `0` if the rate set is unbounded above. -/
def seqPlimInfInfoRate [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)]
    (P : ∀ m, PMF (X m)) (W : ∀ m, DiscreteChannel (X m) (Y m)) : ℝ :=
  sSup {r : ℝ |
    Filter.Tendsto (fun m : ℕ ↦ infoTailProb (P m) (W m) ((m : ℝ) * r))
      Filter.atTop (nhds 0)}

/-- Definitional unfolding of `seqPlimInfInfoRate`. -/
theorem seqPlimInfInfoRate_def [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)]
    (P : ∀ m, PMF (X m)) (W : ∀ m, DiscreteChannel (X m) (Y m)) :
    seqPlimInfInfoRate P W =
      sSup {r : ℝ |
        Filter.Tendsto (fun m : ℕ ↦ infoTailProb (P m) (W m) ((m : ℝ) * r))
          Filter.atTop (nhds 0)} := by
  rfl

/-- Operational achievability of a rate `R` (in nats per channel use) for a general sequence of
discrete channels `W`: there exist codebooks of sizes `M m` with `M m ≥ 1` and
`R ≤ log(M m) / m` eventually, whose average decoding error probability vanishes as `m → ∞`. -/
def IsAchievableSeqRate [∀ m, Fintype (Y m)]
    (W : ∀ m, DiscreteChannel (X m) (Y m)) (R : ℝ) : Prop :=
  ∃ (M : ℕ → ℕ) (c : ∀ m, Fin (M m) → X m) (g : ∀ m, Y m → Fin (M m)),
    (∀ᶠ m in Filter.atTop, 1 ≤ M m ∧ R ≤ Real.log (M m : ℝ) / (m : ℝ)) ∧
    Filter.Tendsto (fun m ↦ avgDecoderErrProb (W m) (c m) (g m)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableSeqRate`. -/
theorem isAchievableSeqRate_def [∀ m, Fintype (Y m)]
    (W : ∀ m, DiscreteChannel (X m) (Y m)) (R : ℝ) :
    IsAchievableSeqRate W R =
      (∃ (M : ℕ → ℕ) (c : ∀ m, Fin (M m) → X m) (g : ∀ m, Y m → Fin (M m)),
        (∀ᶠ m in Filter.atTop, 1 ≤ M m ∧ R ≤ Real.log (M m : ℝ) / (m : ℝ)) ∧
        Filter.Tendsto (fun m ↦ avgDecoderErrProb (W m) (c m) (g m)) Filter.atTop (nhds 0)) := by
  rfl

/-- Characterization of `IsAchievableSeqRate W R`. -/
theorem isAchievableSeqRate_iff [∀ m, Fintype (Y m)]
    (W : ∀ m, DiscreteChannel (X m) (Y m)) (R : ℝ) :
    IsAchievableSeqRate W R ↔
      ∃ (M : ℕ → ℕ) (c : ∀ m, Fin (M m) → X m) (g : ∀ m, Y m → Fin (M m)),
        (∀ᶠ m in Filter.atTop, 1 ≤ M m ∧ R ≤ Real.log (M m : ℝ) / (m : ℝ)) ∧
        Filter.Tendsto (fun m ↦ avgDecoderErrProb (W m) (c m) (g m)) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Operational capacity (in nats per channel use) of a general sequence of discrete channels
`W`, defined as the supremum of all operationally achievable rates.
By the convention of `Real.sSup`, this evaluates to `0` if achievable rates are unbounded above. -/
def seqOperationalCapacity [∀ m, Fintype (Y m)]
    (W : ∀ m, DiscreteChannel (X m) (Y m)) : ℝ :=
  sSup {R : ℝ | IsAchievableSeqRate W R}

/-- Definitional unfolding of `seqOperationalCapacity`. -/
theorem seqOperationalCapacity_def [∀ m, Fintype (Y m)]
    (W : ∀ m, DiscreteChannel (X m) (Y m)) :
    seqOperationalCapacity W = sSup {R : ℝ | IsAchievableSeqRate W R} := by
  rfl

private lemma tendsto_exp_mul_neg {a : ℝ} (ha : a < 0) :
    Filter.Tendsto (fun m : ℕ ↦ Real.exp ((m : ℝ) * a)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.atTop_mul_const_of_neg ha tendsto_natCast_atTop_atTop)

private lemma mem_tailRateSet_of_neg [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)]
    (P : ∀ m, PMF (X m)) (W : ∀ m, DiscreteChannel (X m) (Y m)) {r : ℝ} (hr : r < 0) :
    Filter.Tendsto (fun m : ℕ ↦ infoTailProb (P m) (W m) ((m : ℝ) * r))
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun m ↦ infoTailProb_nonneg (P m) (W m) _)
    (fun m ↦ infoTailProb_le_exp (P m) (W m) _) (tendsto_exp_mul_neg hr)

private lemma avgDecoderErrProb_fin_one {A B : Type*} [Fintype B] (W : DiscreteChannel A B)
    (x₀ : A) : avgDecoderErrProb W (fun _ : Fin 1 ↦ x₀) (fun _ ↦ 0) = 0 := by
  rw [avgDecoderErrProb_def]
  have h1 : ∀ j : Fin 1, decoderErrProb W (fun _ : Fin 1 ↦ x₀) (fun _ ↦ 0) j = 0 := by
    intro j
    have hj : (0 : Fin 1) = j := Subsingleton.elim _ _
    rw [decoderErrProb_def]
    exact Finset.sum_eq_zero fun y _ ↦ by simp [hj]
  simp [h1]

/-- The spectral inf-information rate `seqPlimInfInfoRate P W` is always nonnegative. -/
theorem seqPlimInfInfoRate_nonneg [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)]
    (P : ∀ m, PMF (X m)) (W : ∀ m, DiscreteChannel (X m) (Y m)) :
    0 ≤ seqPlimInfInfoRate P W := by
  rw [seqPlimInfInfoRate_def]
  set S : Set ℝ :=
    {r : ℝ | Filter.Tendsto (fun m : ℕ ↦ infoTailProb (P m) (W m) ((m : ℝ) * r))
      Filter.atTop (nhds 0)}
  by_cases hbdd : BddAbove S
  · refine le_of_forall_lt fun r hr ↦ ?_
    exact lt_of_lt_of_le (by linarith : r < r / 2)
      (le_csSup hbdd (mem_tailRateSet_of_neg P W (by linarith)))
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Rate `0` is operationally achievable for every channel sequence with nonempty input
alphabets. -/
theorem isAchievableSeqRate_zero [∀ m, Nonempty (X m)] [∀ m, Fintype (Y m)]
    (W : ∀ m, DiscreteChannel (X m) (Y m)) : IsAchievableSeqRate W 0 := by
  refine ⟨fun _ ↦ 1, fun m _ ↦ Classical.arbitrary (X m), fun _ _ ↦ 0, ?_, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with m _
    simp
  · simp_rw [avgDecoderErrProb_fin_one]
    exact tendsto_const_nhds

/-- Achievable sequence rates are downward-closed. -/
theorem isAchievableSeqRate_of_le [∀ m, Fintype (Y m)]
    {W : ∀ m, DiscreteChannel (X m) (Y m)} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (h2 : IsAchievableSeqRate W R₂) : IsAchievableSeqRate W R₁ := by
  rcases h2 with ⟨M, c, g, hrate, herr⟩
  exact ⟨M, c, g, hrate.mono fun _ hm ↦ ⟨hm.1, hR.trans hm.2⟩, herr⟩

/-- Operational capacity is always nonnegative when input alphabets are nonempty. -/
theorem seqOperationalCapacity_nonneg [∀ m, Nonempty (X m)] [∀ m, Fintype (Y m)]
    (W : ∀ m, DiscreteChannel (X m) (Y m)) : 0 ≤ seqOperationalCapacity W := by
  rw [seqOperationalCapacity_def]
  by_cases hbdd : BddAbove {R : ℝ | IsAchievableSeqRate W R}
  · exact le_csSup hbdd (isAchievableSeqRate_zero W)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Achievability with support constraint: every rate `R < seqPlimInfInfoRate P W` is achieved
by codebooks whose codewords lie in the support of `P m`. -/
theorem exists_codes_supp_of_lt_seqPlimInfInfoRate [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)]
    (P : ∀ m, PMF (X m)) (W : ∀ m, DiscreteChannel (X m) (Y m)) {R : ℝ}
    (hR : R < seqPlimInfInfoRate P W) :
    ∃ (M : ℕ → ℕ) (c : ∀ m, Fin (M m) → X m) (g : ∀ m, Y m → Fin (M m)),
      (∀ m, ∀ j : Fin (M m), P m (c m j) ≠ 0) ∧
      (∀ᶠ m in Filter.atTop, 1 ≤ M m ∧ R ≤ Real.log (M m : ℝ) / (m : ℝ)) ∧
      Filter.Tendsto (fun m ↦ avgDecoderErrProb (W m) (c m) (g m)) Filter.atTop (nhds 0) := by
  by_cases hR0 : R ≤ 0
  · have hex_supp : ∀ m, ∃ x : X m, P m x ≠ 0 := by
      intro m
      by_contra hall
      push Not at hall
      have h1 : ∑ x : X m, (P m x).toReal = 1 := PMF.sum_toReal_eq_one (P m)
      have h0 : ∑ x : X m, (P m x).toReal = 0 := Finset.sum_eq_zero fun x _ ↦ by simp [hall x]
      linarith
    choose x₀ hx₀ using hex_supp
    refine ⟨fun _ ↦ 1, fun m _ ↦ x₀ m, fun _ _ ↦ 0, fun m _ ↦ hx₀ m, ?_, ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop 1] with m _
      simp [hR0]
    · simp_rw [avgDecoderErrProb_fin_one]
      exact tendsto_const_nhds
  · push Not at hR0
    set S : Set ℝ :=
      {r : ℝ | Filter.Tendsto (fun m : ℕ ↦ infoTailProb (P m) (W m) ((m : ℝ) * r))
        Filter.atTop (nhds 0)}
    have hS_pos : 0 < sSup S := by
      rw [← seqPlimInfInfoRate_def]
      exact lt_trans hR0 hR
    have hbdd : BddAbove S := by
      by_contra hnot
      rw [Real.sSup_of_not_bddAbove hnot] at hS_pos
      linarith
    have hne : S.Nonempty := ⟨-1, mem_tailRateSet_of_neg P W (by norm_num)⟩
    have hlt_sSup : R < sSup S := by rwa [← seqPlimInfInfoRate_def]
    rcases (lt_csSup_iff hbdd hne).mp hlt_sSup with ⟨r, hr_mem, hRr⟩
    let M : ℕ → ℕ := fun m ↦ Nat.ceil (Real.exp ((m : ℝ) * R))
    have hM_ge : ∀ m, 1 ≤ M m := fun m ↦ Nat.one_le_iff_ne_zero.mpr <|
      ne_of_gt (Nat.ceil_pos.mpr (Real.exp_pos _))
    choose c g hsupp herr_le using
      fun m ↦ exists_code_avgDecoderErrProb_le (P m) (W m) (hM_ge m) ((m : ℝ) * r)
    refine ⟨M, c, g, hsupp, ?_, ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      refine ⟨hM_ge m, ?_⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlog : (m : ℝ) * R ≤ Real.log (M m : ℝ) := by
        calc
          (m : ℝ) * R = Real.log (Real.exp ((m : ℝ) * R)) := (Real.log_exp _).symm
          _ ≤ Real.log (M m : ℝ) := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)
      exact (le_div_iff₀ hm_pos).mpr (by linarith)
    · have hupper_le : ∀ m,
          avgDecoderErrProb (W m) (c m) (g m) ≤
            infoTailProb (P m) (W m) ((m : ℝ) * r) + Real.exp ((m : ℝ) * (R - r)) := by
        intro m
        have hM1 : ((M m - 1 : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) * R) := by
          have hlt1 : (M m : ℝ) < Real.exp ((m : ℝ) * R) + 1 :=
            Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos _))
          have hcast : ((M m - 1 : ℕ) : ℝ) = (M m : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) (hM_ge m)
          linarith
        have hprod : ((M m - 1 : ℕ) : ℝ) * Real.exp (-((m : ℝ) * r)) ≤
            Real.exp ((m : ℝ) * (R - r)) := by
          calc
            ((M m - 1 : ℕ) : ℝ) * Real.exp (-((m : ℝ) * r))
              ≤ Real.exp ((m : ℝ) * R) * Real.exp (-((m : ℝ) * r)) :=
                mul_le_mul_of_nonneg_right hM1 (le_of_lt (Real.exp_pos _))
            _ = Real.exp ((m : ℝ) * (R - r)) := by rw [← Real.exp_add]; congr 1; ring
        have := herr_le m
        linarith
      exact squeeze_zero (fun m ↦ avgDecoderErrProb_nonneg (W m) (c m) (g m)) hupper_le
        (by simpa only [add_zero] using hr_mem.add (tendsto_exp_mul_neg (sub_neg.mpr hRr)))

/-- **Verdú–Han achievability**: every rate strictly below `seqPlimInfInfoRate P W` is
operationally achievable. -/
theorem isAchievableSeqRate_of_lt_seqPlimInfInfoRate [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)]
    (P : ∀ m, PMF (X m)) (W : ∀ m, DiscreteChannel (X m) (Y m)) {R : ℝ}
    (hR : R < seqPlimInfInfoRate P W) : IsAchievableSeqRate W R := by
  rcases exists_codes_supp_of_lt_seqPlimInfInfoRate P W hR with ⟨M, c, g, _, hrate, herr⟩
  exact ⟨M, c, g, hrate, herr⟩

/-- Converse tail vanishing for any code sequence achieving rate `R`: for every `r < R`, the
information-density tail probability at threshold `m * r` vanishes under the induced codebook
input distributions. -/
theorem IsAchievableSeqRate.tendsto_infoTailProb_of_codes
    [∀ m, Fintype (X m)] [∀ m, Nonempty (X m)] [∀ m, Fintype (Y m)]
    {W : ∀ m, DiscreteChannel (X m) (Y m)} {R : ℝ}
    {M : ℕ → ℕ} {c : ∀ m, Fin (M m) → X m} {g : ∀ m, Y m → Fin (M m)}
    (hrate : ∀ᶠ m in Filter.atTop, 1 ≤ M m ∧ R ≤ Real.log (M m : ℝ) / (m : ℝ))
    (herr : Filter.Tendsto (fun m ↦ avgDecoderErrProb (W m) (c m) (g m)) Filter.atTop (nhds 0))
    {r : ℝ} (hr : r < R) :
    Filter.Tendsto
      (fun m : ℕ ↦
        let P : PMF (X m) :=
          if h : 1 ≤ M m then
            have : Nonempty (Fin (M m)) := ⟨⟨0, by omega⟩⟩
            (PMF.uniformFintype (Fin (M m))).map (c m)
          else PMF.pure (Classical.arbitrary (X m))
        infoTailProb P (W m) ((m : ℝ) * r))
      Filter.atTop (nhds 0) := by
  let P : ∀ m, PMF (X m) := fun m ↦
    if h : 1 ≤ M m then
      have : Nonempty (Fin (M m)) := ⟨⟨0, by omega⟩⟩
      (PMF.uniformFintype (Fin (M m))).map (c m)
    else PMF.pure (Classical.arbitrary (X m))
  have hle_ev : ∀ᶠ m in Filter.atTop,
      infoTailProb (P m) (W m) ((m : ℝ) * r) ≤
        avgDecoderErrProb (W m) (c m) (g m) + Real.exp ((m : ℝ) * (r - R)) := by
    filter_upwards [hrate, Filter.eventually_ge_atTop 1] with m hm hm1
    have hM1 : 1 ≤ M m := hm.1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hM_pos : (0 : ℝ) < (M m : ℝ) := by positivity
    have hlog : (m : ℝ) * R ≤ Real.log (M m : ℝ) := by
      have := (le_div_iff₀ hm_pos).mp hm.2
      linarith
    have hexp_le : Real.exp ((m : ℝ) * R) ≤ (M m : ℝ) := by
      calc
        Real.exp ((m : ℝ) * R) ≤ Real.exp (Real.log (M m : ℝ)) := Real.exp_le_exp.mpr hlog
        _ = (M m : ℝ) := Real.exp_log hM_pos
    have hdiv : Real.exp ((m : ℝ) * r) / (M m : ℝ) ≤ Real.exp ((m : ℝ) * (r - R)) := by
      calc
        Real.exp ((m : ℝ) * r) / (M m : ℝ)
          ≤ Real.exp ((m : ℝ) * r) / Real.exp ((m : ℝ) * R) :=
            div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (Real.exp_pos _) hexp_le
        _ = Real.exp ((m : ℝ) * (r - R)) := by rw [← Real.exp_sub]; congr 1; ring
    have : Nonempty (Fin (M m)) := ⟨⟨0, by omega⟩⟩
    have hconv := infoTailProb_le_avgDecoderErrProb_add (W m) (c m) (g m) ((m : ℝ) * r)
    have hP : P m = (PMF.uniformFintype (Fin (M m))).map (c m) := by simp only [P, hM1, ↓reduceDIte]
    rw [hP]
    linarith
  exact squeeze_zero'
    (Filter.Eventually.of_forall fun m ↦ infoTailProb_nonneg (P m) (W m) _) hle_ev
    (by simpa using herr.add (tendsto_exp_mul_neg (sub_neg.mpr hr)))

/-- Converse rate bound for a specific code sequence whose induced vanishing-tail set is bounded
above: `R ≤ seqPlimInfInfoRate P W`. -/
theorem IsAchievableSeqRate.le_seqPlimInfInfoRate_of_codes
    [∀ m, Fintype (X m)] [∀ m, Nonempty (X m)] [∀ m, Fintype (Y m)]
    {W : ∀ m, DiscreteChannel (X m) (Y m)} {R : ℝ}
    {M : ℕ → ℕ} {c : ∀ m, Fin (M m) → X m} {g : ∀ m, Y m → Fin (M m)}
    (hrate : ∀ᶠ m in Filter.atTop, 1 ≤ M m ∧ R ≤ Real.log (M m : ℝ) / (m : ℝ))
    (herr : Filter.Tendsto (fun m ↦ avgDecoderErrProb (W m) (c m) (g m)) Filter.atTop (nhds 0))
    (hbdd : BddAbove {r : ℝ |
      Filter.Tendsto
        (fun m : ℕ ↦
          let P : PMF (X m) :=
            if h : 1 ≤ M m then
              have : Nonempty (Fin (M m)) := ⟨⟨0, by omega⟩⟩
              (PMF.uniformFintype (Fin (M m))).map (c m)
            else PMF.pure (Classical.arbitrary (X m))
          infoTailProb P (W m) ((m : ℝ) * r))
        Filter.atTop (nhds 0)}) :
    R ≤ seqPlimInfInfoRate
      (fun m ↦
        if h : 1 ≤ M m then
          have : Nonempty (Fin (M m)) := ⟨⟨0, by omega⟩⟩
          (PMF.uniformFintype (Fin (M m))).map (c m)
        else PMF.pure (Classical.arbitrary (X m))) W := by
  rw [seqPlimInfInfoRate_def]
  refine le_of_forall_lt fun r hr ↦ ?_
  have hmem := IsAchievableSeqRate.tendsto_infoTailProb_of_codes hrate herr
    (r := (r + R) / 2) (by linarith)
  exact lt_of_lt_of_le (by linarith : r < (r + R) / 2) (le_csSup hbdd hmem)

private lemma exists_subcode_avgDecoderErrProb_le {A B : Type*} [Fintype B]
    (W : DiscreteChannel A B) {M M' : ℕ} (hM' : 1 ≤ M') (hM : M' ≤ M)
    (c : Fin M → A) (g : B → Fin M) :
    ∃ (c' : Fin M' → A) (g' : B → Fin M'),
      avgDecoderErrProb W c' g' ≤ avgDecoderErrProb W c g := by
  classical
  let f : Fin M → ℝ := decoderErrProb W c g
  let σ : Equiv.Perm (Fin M) := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  let ι : Fin M' → Fin M := fun i ↦ σ ⟨i.1, lt_of_lt_of_le i.2 hM⟩
  have hι_inj : Function.Injective ι := fun i₁ i₂ heq ↦
    Fin.ext (by simpa using congrArg Fin.val (σ.injective heq))
  let c' : Fin M' → A := fun i ↦ c (ι i)
  let g' : B → Fin M' := fun y ↦
    if h : ∃ i : Fin M', ι i = g y then h.choose else ⟨0, by omega⟩
  refine ⟨c', g', ?_⟩
  have hdec_le : ∀ i : Fin M', decoderErrProb W c' g' i ≤ f (ι i) := by
    intro i
    dsimp only [f]
    rw [decoderErrProb_def, decoderErrProb_def]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hgy : g y = ι i
    · have hex : ∃ k : Fin M', ι k = g y := ⟨i, hgy.symm⟩
      have hg' : g' y = i := by
        have h1 : g' y = hex.choose := by simp only [g', hex, ↓reduceDIte]
        exact h1.trans (hι_inj (hex.choose_spec.trans hgy))
      simp [hg', hgy]
    · by_cases hg' : g' y = i
      · simp [hg', hgy, ENNReal.toReal_nonneg]
      · simp [hg', hgy, c']
  have hsum_avg :
      (∑ i : Fin M', f (ι i)) / (M' : ℝ) ≤ (∑ j : Fin M, f j) / (M : ℝ) := by
    have hM1 : 1 ≤ M := hM'.trans hM
    have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    rw [div_le_div_iff₀ hM'_pos hM_pos]
    let S₁ : Finset (Fin M) := Finset.univ.filter (fun k : Fin M ↦ k.1 < M')
    let S₂ : Finset (Fin M) := Finset.univ.filter (fun k : Fin M ↦ M' ≤ k.1)
    have hS₁_sum : ∑ k ∈ S₁, (f ∘ σ) k = ∑ i : Fin M', f (ι i) := by
      refine (Finset.sum_nbij (fun i : Fin M' ↦ (⟨i.1, lt_of_lt_of_le i.2 hM⟩ : Fin M))
        (fun i _ ↦ by simp [S₁, i.2])
        (fun i₁ _ i₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
        (fun k hk ↦ by
          simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨k.1, hk⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    have hS₁_card : S₁.card = M' := by
      rw [← Fintype.card_fin M']
      refine (Finset.card_nbij (fun i : Fin M' ↦ (⟨i.1, lt_of_lt_of_le i.2 hM⟩ : Fin M))
        (fun i _ ↦ by simp [S₁, i.2])
        (fun i₁ _ i₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
        (fun k hk ↦ by
          simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨k.1, hk⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)).symm
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext k
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hS₂_card : S₂.card = M - M' := by
      have htot : S₁.card + S₂.card = M := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    have hcross : (S₂.card : ℝ) * ∑ k ∈ S₁, (f ∘ σ) k ≤
        (S₁.card : ℝ) * ∑ k ∈ S₂, (f ∘ σ) k := by
      calc
        (S₂.card : ℝ) * ∑ k ∈ S₁, (f ∘ σ) k
          = ∑ _k₂ ∈ S₂, ∑ k₁ ∈ S₁, (f ∘ σ) k₁ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k₂ ∈ S₂, ∑ _k₁ ∈ S₁, (f ∘ σ) k₂ := by
            refine Finset.sum_le_sum fun k₂ hk₂ ↦ Finset.sum_le_sum fun k₁ hk₁ ↦ ?_
            simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
            exact hmono (Fin.le_def.mpr (by omega))
        _ = (S₁.card : ℝ) * ∑ k₂ ∈ S₂, (f ∘ σ) k₂ := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum_all : ∑ k ∈ S₁, (f ∘ σ) k + ∑ k ∈ S₂, (f ∘ σ) k = ∑ j : Fin M, f j := by
      rw [← Finset.sum_union hdisj, hunion]
      exact Equiv.sum_comp σ f
    have hcast : (S₁.card : ℝ) + (S₂.card : ℝ) = (M : ℝ) := by
      rw [hS₁_card, hS₂_card]
      exact_mod_cast Nat.add_sub_of_le hM
    rw [← hS₁_sum, ← hsum_all, ← hcast, hS₁_card] at *
    nlinarith
  calc
    avgDecoderErrProb W c' g' = (∑ i : Fin M', decoderErrProb W c' g' i) / (M' : ℝ) :=
      avgDecoderErrProb_def W c' g'
    _ ≤ (∑ i : Fin M', f (ι i)) / (M' : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hdec_le i) (by positivity)
    _ ≤ avgDecoderErrProb W c g := by rw [avgDecoderErrProb_def]; exact hsum_avg

/-- **Verdú–Han unconditional converse**: for every operationally achievable rate `R`, there exists
an input sequence `P` with `R ≤ seqPlimInfInfoRate P W` (constructed by trimming the codebook
sizes to `⌈exp(m R)⌉` so that the induced spectral inf-information rate equals `R` when `R > 0`). -/
theorem IsAchievableSeqRate.exists_le_seqPlimInfInfoRate
    [∀ m, Fintype (X m)] [∀ m, Nonempty (X m)] [∀ m, Fintype (Y m)]
    {W : ∀ m, DiscreteChannel (X m) (Y m)} {R : ℝ} (hR : IsAchievableSeqRate W R) :
    ∃ P : ∀ m, PMF (X m), R ≤ seqPlimInfInfoRate P W := by
  by_cases hR0 : R ≤ 0
  · exact ⟨fun m ↦ PMF.uniformFintype (X m), hR0.trans (seqPlimInfInfoRate_nonneg _ W)⟩
  · push Not at hR0
    rcases hR with ⟨M, c, g, hrate, herr⟩
    let M' : ℕ → ℕ := fun m ↦ Nat.ceil (Real.exp ((m : ℝ) * R))
    have hM'_ge : ∀ m, 1 ≤ M' m := fun m ↦ Nat.one_le_iff_ne_zero.mpr <|
      ne_of_gt (Nat.ceil_pos.mpr (Real.exp_pos _))
    have hsub_ex : ∀ m, ∃ (c' : Fin (M' m) → X m) (g' : Y m → Fin (M' m)),
        M' m ≤ M m → avgDecoderErrProb (W m) c' g' ≤ avgDecoderErrProb (W m) (c m) (g m) := by
      intro m
      by_cases hle : M' m ≤ M m
      · rcases exists_subcode_avgDecoderErrProb_le (W m) (hM'_ge m) hle (c m) (g m) with
          ⟨c', g', havg⟩
        exact ⟨c', g', fun _ ↦ havg⟩
      · exact ⟨fun _ ↦ Classical.arbitrary (X m), fun _ ↦ ⟨0, by have := hM'_ge m; omega⟩,
          fun h ↦ absurd h hle⟩
    choose c' g' hsub_le using hsub_ex
    have hM'_le_ev : ∀ᶠ m in Filter.atTop, M' m ≤ M m := by
      filter_upwards [hrate, Filter.eventually_ge_atTop 1] with m hm hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hM_pos : (0 : ℝ) < (M m : ℝ) := by have := hm.1; positivity
      have hlog : (m : ℝ) * R ≤ Real.log (M m : ℝ) := by
        have := (le_div_iff₀ hm_pos).mp hm.2; linarith
      exact Nat.ceil_le.mpr <|
        (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hM_pos)
    have hrate' : ∀ᶠ m in Filter.atTop, 1 ≤ M' m ∧ R ≤ Real.log (M' m : ℝ) / (m : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
      refine ⟨hM'_ge m, ?_⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlog : (m : ℝ) * R ≤ Real.log (M' m : ℝ) := by
        calc
          (m : ℝ) * R = Real.log (Real.exp ((m : ℝ) * R)) := (Real.log_exp _).symm
          _ ≤ Real.log (M' m : ℝ) := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)
      exact (le_div_iff₀ hm_pos).mpr (by linarith)
    have herr' : Filter.Tendsto (fun m ↦ avgDecoderErrProb (W m) (c' m) (g' m))
        Filter.atTop (nhds 0) :=
      squeeze_zero'
        (Filter.Eventually.of_forall fun m ↦ avgDecoderErrProb_nonneg (W m) (c' m) (g' m))
        (hM'_le_ev.mono fun m hm ↦ hsub_le m hm) herr
    let P : ∀ m, PMF (X m) := fun m ↦
      if h : 1 ≤ M' m then
        have : Nonempty (Fin (M' m)) := ⟨⟨0, by omega⟩⟩
        (PMF.uniformFintype (Fin (M' m))).map (c' m)
      else PMF.pure (Classical.arbitrary (X m))
    have hbdd : BddAbove {r : ℝ |
        Filter.Tendsto (fun m : ℕ ↦ infoTailProb (P m) (W m) ((m : ℝ) * r))
          Filter.atTop (nhds 0)} := by
      refine ⟨R, fun r hr ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      have h1_ev : ∀ᶠ m : ℕ in Filter.atTop, infoTailProb (P m) (W m) ((m : ℝ) * r) = 1 := by
        have htend0 :
            Filter.Tendsto (fun m : ℕ ↦ 2 * Real.exp ((m : ℝ) * (R - r)))
              Filter.atTop (nhds 0) := by
          simpa using (tendsto_exp_mul_neg (sub_neg.mpr hgt)).const_mul 2
        have hlt1 : ∀ᶠ m : ℕ in Filter.atTop, 2 * Real.exp ((m : ℝ) * (R - r)) < 1 :=
          (tendsto_order.mp htend0).2 1 zero_lt_one
        filter_upwards [hlt1] with m hm
        have hM'_lt : (M' m : ℝ) < Real.exp ((m : ℝ) * R) + 1 :=
          Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos _))
        have hone_le : (1 : ℝ) ≤ Real.exp ((m : ℝ) * R) := Real.one_le_exp (by positivity)
        have hM'_le : (M' m : ℝ) ≤ Real.exp ((m : ℝ) * r) := by
          have hmul : 2 * Real.exp ((m : ℝ) * (R - r)) * Real.exp ((m : ℝ) * r) <
              1 * Real.exp ((m : ℝ) * r) := mul_lt_mul_of_pos_right hm (Real.exp_pos _)
          have hsimp : 2 * Real.exp ((m : ℝ) * (R - r)) * Real.exp ((m : ℝ) * r) =
              2 * Real.exp ((m : ℝ) * R) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          linarith
        have hM1 : 1 ≤ M' m := hM'_ge m
        have : Nonempty (Fin (M' m)) := ⟨⟨0, by omega⟩⟩
        have hPm : P m = (PMF.uniformFintype (Fin (M' m))).map (c' m) := by
          simp only [P, hM1, ↓reduceDIte]
        rw [hPm]
        exact infoTailProb_uniformFintype_map_eq_one_of_le_exp (W m) (c' m) hM'_le
      have htend1 : Filter.Tendsto (fun m : ℕ ↦ infoTailProb (P m) (W m) ((m : ℝ) * r))
          Filter.atTop (nhds 1) := tendsto_const_nhds.congr' (h1_ev.mono fun _ h ↦ h.symm)
      have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hr htend1
      norm_num at h01
    exact ⟨P, IsAchievableSeqRate.le_seqPlimInfInfoRate_of_codes hrate' herr' hbdd⟩

private lemma bddAbove_tailRateSet_of_card_le [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)]
    (P : ∀ m, PMF (X m)) (W : ∀ m, DiscreteChannel (X m) (Y m))
    {C : ℝ} (hC : 1 ≤ C) (hcard : ∀ m, (Fintype.card (X m) : ℝ) ≤ C ^ m) :
    ∀ r ∈ {r : ℝ |
      Filter.Tendsto (fun m : ℕ ↦ infoTailProb (P m) (W m) ((m : ℝ) * r))
        Filter.atTop (nhds 0)}, r ≤ Real.log C := by
  intro r hr
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  by_contra hgt
  push Not at hgt
  have hlt_half : ∀ᶠ m : ℕ in Filter.atTop, Real.exp ((m : ℝ) * (Real.log C - r)) < 1 / 2 :=
    (tendsto_order.mp (tendsto_exp_mul_neg (sub_neg.mpr hgt))).2 (1 / 2) (by norm_num)
  have hlt_tail : ∀ᶠ m : ℕ in Filter.atTop, infoTailProb (P m) (W m) ((m : ℝ) * r) < 1 / 2 :=
    (tendsto_order.mp hr).2 (1 / 2) (by norm_num)
  rcases (hlt_half.and hlt_tail).exists with ⟨m, hm1, hm2⟩
  have hlb := one_sub_card_left_mul_exp_neg_le_infoTailProb (P m) (W m) ((m : ℝ) * r)
  have hCpow : C ^ m * Real.exp (-((m : ℝ) * r)) = Real.exp ((m : ℝ) * (Real.log C - r)) := by
    rw [show C ^ m = Real.exp ((m : ℝ) * Real.log C) by
      rw [mul_comm, Real.exp_mul, Real.exp_log hC_pos, Real.rpow_natCast],
      ← Real.exp_add]
    congr 1; ring
  have hprod : (Fintype.card (X m) : ℝ) * Real.exp (-((m : ℝ) * r)) ≤
      Real.exp ((m : ℝ) * (Real.log C - r)) :=
    (mul_le_mul_of_nonneg_right (hcard m) (le_of_lt (Real.exp_pos _))).trans_eq hCpow
  linarith

/-- Upper bound `seqPlimInfInfoRate P W ≤ log C` when the input alphabet cardinalities satisfy
`|X m| ≤ C^m` for `C ≥ 1`. -/
theorem seqPlimInfInfoRate_le_log_of_card_le [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)]
    (P : ∀ m, PMF (X m)) (W : ∀ m, DiscreteChannel (X m) (Y m))
    {C : ℝ} (hC : 1 ≤ C) (hcard : ∀ m, (Fintype.card (X m) : ℝ) ≤ C ^ m) :
    seqPlimInfInfoRate P W ≤ Real.log C := by
  rw [seqPlimInfInfoRate_def]
  exact csSup_le ⟨-1, mem_tailRateSet_of_neg P W (by norm_num)⟩
    (bddAbove_tailRateSet_of_card_le P W hC hcard)

/-- Exponential input-alphabet growth guarantees boundedness of the range of spectral
inf-information rates. -/
theorem bddAbove_range_seqPlimInfInfoRate_of_card_le [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)]
    (W : ∀ m, DiscreteChannel (X m) (Y m))
    (hcard : ∃ C : ℝ, 1 ≤ C ∧ ∀ m, (Fintype.card (X m) : ℝ) ≤ C ^ m) :
    BddAbove (Set.range fun P : ∀ m, PMF (X m) ↦ seqPlimInfInfoRate P W) := by
  rcases hcard with ⟨C, hC, hle⟩
  exact ⟨Real.log C, by rintro _ ⟨P, rfl⟩; exact seqPlimInfInfoRate_le_log_of_card_le P W hC hle⟩

/-- The set of achievable rates is bounded above if and only if the range of spectral
inf-information rates is bounded above. -/
theorem bddAbove_isAchievableSeqRate_iff_bddAbove_range_seqPlimInfInfoRate
    [∀ m, Fintype (X m)] [∀ m, Nonempty (X m)] [∀ m, Fintype (Y m)]
    (W : ∀ m, DiscreteChannel (X m) (Y m)) :
    BddAbove {R : ℝ | IsAchievableSeqRate W R} ↔
      BddAbove (Set.range fun P : ∀ m, PMF (X m) ↦ seqPlimInfInfoRate P W) := by
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨U, ?_⟩
    rintro _ ⟨P, rfl⟩
    refine le_of_forall_lt fun r hr ↦ ?_
    exact lt_of_lt_of_le (by linarith : r < (r + seqPlimInfInfoRate P W) / 2)
      (hU (isAchievableSeqRate_of_lt_seqPlimInfInfoRate P W (by linarith)))
  · rintro ⟨U, hU⟩
    refine ⟨U, fun R hR ↦ ?_⟩
    rcases hR.exists_le_seqPlimInfInfoRate with ⟨P, hP⟩
    exact hP.trans (hU ⟨P, rfl⟩)

/-- Every spectral inf-information rate is bounded above by the operational capacity whenever the
range of spectral inf-information rates is bounded above. -/
theorem seqPlimInfInfoRate_le_seqOperationalCapacity
    [∀ m, Fintype (X m)] [∀ m, Nonempty (X m)] [∀ m, Fintype (Y m)]
    (P : ∀ m, PMF (X m)) (W : ∀ m, DiscreteChannel (X m) (Y m))
    (hbdd : BddAbove (Set.range fun P' : ∀ m, PMF (X m) ↦ seqPlimInfInfoRate P' W)) :
    seqPlimInfInfoRate P W ≤ seqOperationalCapacity W := by
  have hbddA : BddAbove {R : ℝ | IsAchievableSeqRate W R} :=
    (bddAbove_isAchievableSeqRate_iff_bddAbove_range_seqPlimInfInfoRate W).mpr hbdd
  rw [seqOperationalCapacity_def]
  refine le_of_forall_lt fun r hr ↦ ?_
  exact lt_of_lt_of_le (by linarith : r < (r + seqPlimInfInfoRate P W) / 2)
    (le_csSup hbddA (isAchievableSeqRate_of_lt_seqPlimInfInfoRate P W (by linarith)))

/-- **Verdú–Han General Channel Capacity Theorem (1994, Theorem 1)**: for any sequence of finite
discrete channels `W`, the operational capacity equals the supremum over input sequences `P` of
the spectral inf-information rate `seqPlimInfInfoRate P W`. -/
theorem seqOperationalCapacity_eq_sSup_seqPlimInfInfoRate
    [∀ m, Fintype (X m)] [∀ m, Nonempty (X m)] [∀ m, Fintype (Y m)]
    (W : ∀ m, DiscreteChannel (X m) (Y m)) :
    seqOperationalCapacity W =
      sSup (Set.range fun P : ∀ m, PMF (X m) ↦ seqPlimInfInfoRate P W) := by
  set A : Set ℝ := {R : ℝ | IsAchievableSeqRate W R}
  set B : Set ℝ := Set.range fun P : ∀ m, PMF (X m) ↦ seqPlimInfInfoRate P W
  rw [seqOperationalCapacity_def]
  by_cases hbddB : BddAbove B
  · have hneA : A.Nonempty := ⟨0, isAchievableSeqRate_zero W⟩
    have hneB : B.Nonempty := ⟨_, ⟨fun m ↦ PMF.uniformFintype (X m), rfl⟩⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le hneA fun R hR ↦ ?_
      rcases hR.exists_le_seqPlimInfInfoRate with ⟨P, hP⟩
      exact hP.trans (le_csSup hbddB ⟨P, rfl⟩)
    · refine csSup_le hneB ?_
      rintro _ ⟨P, rfl⟩
      exact seqPlimInfInfoRate_le_seqOperationalCapacity P W hbddB
  · have hnotA : ¬ BddAbove A := fun hA ↦
      hbddB ((bddAbove_isAchievableSeqRate_iff_bddAbove_range_seqPlimInfInfoRate W).mp hA)
    rw [Real.sSup_of_not_bddAbove hnotA, Real.sSup_of_not_bddAbove hbddB]

end GeneralCapacity

/-! ### Base cases and sharpness benchmarks -/

section Benchmarks

/-- Benchmark 1: the noiseless binary channel sequence `W m = PMF.pure` on `Fin m → Bool` has
operational capacity `log 2` nats per channel use. -/
theorem seqOperationalCapacity_pure_bool :
    seqOperationalCapacity
      (fun m ↦ (PMF.pure : DiscreteChannel (Fin m → Bool) (Fin m → Bool))) = Real.log 2 := by
  let W : ∀ m, DiscreteChannel (Fin m → Bool) (Fin m → Bool) := fun _ ↦ PMF.pure
  have hcard : ∀ m, (Fintype.card (Fin m → Bool) : ℝ) ≤ (2 : ℝ) ^ m := fun m ↦ by simp
  have hbdd : BddAbove (Set.range fun P : ∀ m, PMF (Fin m → Bool) ↦ seqPlimInfInfoRate P W) :=
    bddAbove_range_seqPlimInfInfoRate_of_card_le W ⟨2, by norm_num, hcard⟩
  rw [seqOperationalCapacity_eq_sSup_seqPlimInfInfoRate]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨fun m ↦ PMF.uniformFintype (Fin m → Bool), rfl⟩⟩ ?_
    rintro _ ⟨P, rfl⟩
    exact seqPlimInfInfoRate_le_log_of_card_le P W (by norm_num) hcard
  · let P₀ : ∀ m, PMF (Fin m → Bool) := fun m ↦ PMF.uniformFintype (Fin m → Bool)
    have hbdd_P₀ : BddAbove {r : ℝ |
        Filter.Tendsto (fun m : ℕ ↦ infoTailProb (P₀ m) (W m) ((m : ℝ) * r))
          Filter.atTop (nhds 0)} :=
      ⟨Real.log 2, bddAbove_tailRateSet_of_card_le P₀ W (by norm_num) hcard⟩
    have hP₀_ge : Real.log 2 ≤ seqPlimInfInfoRate P₀ W := by
      rw [seqPlimInfInfoRate_def]
      refine le_of_forall_lt fun r hr ↦ ?_
      let r₁ : ℝ := (r + Real.log 2) / 2
      have hr₁_lt : r₁ < Real.log 2 := by dsimp only [r₁]; linarith
      have hzero : ∀ m : ℕ, 1 ≤ m → infoTailProb (P₀ m) (W m) ((m : ℝ) * r₁) = 0 := by
        intro m hm1
        rw [infoTailProb_def]
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hxy : y = x
        · rcases hxy with rfl
          have hWxx : (W m y y).toReal = 1 := by simp [W]
          have hq : channelOutputPMF (P₀ m) (W m) = P₀ m := by
            ext z; simp [W, channelOutputPMF_def]
          have hqx : (channelOutputPMF (P₀ m) (W m) y).toReal = ((2 : ℝ) ^ m)⁻¹ := by
            rw [hq]; simp [P₀, PMF.uniformFintype_apply]
          have hlt : Real.exp ((m : ℝ) * r₁) * ((2 : ℝ) ^ m)⁻¹ < 1 := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
            have h2 : Real.exp ((m : ℝ) * r₁) < (2 : ℝ) ^ m := by
              calc
                Real.exp ((m : ℝ) * r₁) < Real.exp ((m : ℝ) * Real.log 2) :=
                  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hr₁_lt hm_pos)
                _ = (2 : ℝ) ^ m := by
                  rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
            calc
              Real.exp ((m : ℝ) * r₁) * ((2 : ℝ) ^ m)⁻¹
                < (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ :=
                  mul_lt_mul_of_pos_right h2 (inv_pos.mpr hpow_pos)
              _ = 1 := mul_inv_cancel₀ (ne_of_gt hpow_pos)
          have hnotle : ¬ ((1 : ℝ) ≤ Real.exp ((m : ℝ) * r₁) * ((2 : ℝ) ^ m)⁻¹) := not_le.mpr hlt
          simp only [hWxx, hqx, hnotle, ↓reduceIte]
        · have hWxy : W m x y = 0 := by simp [W, PMF.pure_apply, hxy]
          simp [hWxy]
      have hmem : Filter.Tendsto (fun m : ℕ ↦ infoTailProb (P₀ m) (W m) ((m : ℝ) * r₁))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.congr' <|
          (Filter.eventually_ge_atTop 1).mono fun m hm ↦ (hzero m hm).symm
      exact lt_of_lt_of_le (by dsimp only [r₁]; linarith) (le_csSup hbdd_P₀ hmem)
    exact hP₀_ge.trans (le_csSup hbdd ⟨P₀, rfl⟩)

/-- Benchmark 2: the constant/useless binary channel sequence
`W m _ = PMF.uniformFintype (Fin m → Bool)` has operational capacity `0`. -/
theorem seqOperationalCapacity_const_uniform_bool :
    seqOperationalCapacity
      (fun m (_ : Fin m → Bool) ↦ PMF.uniformFintype (Fin m → Bool)) = 0 := by
  let W : ∀ m, DiscreteChannel (Fin m → Bool) (Fin m → Bool) :=
    fun m _ ↦ PMF.uniformFintype (Fin m → Bool)
  have hrate_zero : ∀ P : ∀ m, PMF (Fin m → Bool), seqPlimInfInfoRate P W = 0 := by
    intro P
    refine le_antisymm ?_ (seqPlimInfInfoRate_nonneg P W)
    rw [seqPlimInfInfoRate_def]
    refine csSup_le ⟨-1, mem_tailRateSet_of_neg P W (by norm_num)⟩ fun r hr ↦ ?_
    by_contra hpos
    push Not at hpos
    have h1_ev : ∀ m : ℕ, infoTailProb (P m) (W m) ((m : ℝ) * r) = 1 := by
      intro m
      have hq : channelOutputPMF (P m) (W m) = PMF.uniformFintype (Fin m → Bool) := by
        rw [channelOutputPMF_def]; exact PMF.bind_const (P m) (PMF.uniformFintype (Fin m → Bool))
      have hone : (1 : ℝ) ≤ Real.exp ((m : ℝ) * r) := Real.one_le_exp (by positivity)
      rw [infoTailProb_def, ← sum_joint_toReal_eq_one (P m) (W m)]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hle : (W m x y).toReal ≤
          Real.exp ((m : ℝ) * r) * (channelOutputPMF (P m) (W m) y).toReal := by
        rw [hq]
        calc
          (W m x y).toReal = 1 * (PMF.uniformFintype (Fin m → Bool) y).toReal := by simp [W]
          _ ≤ Real.exp ((m : ℝ) * r) * (PMF.uniformFintype (Fin m → Bool) y).toReal :=
            mul_le_mul_of_nonneg_right hone ENNReal.toReal_nonneg
      simp only [hle, ↓reduceIte]
    have htend1 : Filter.Tendsto (fun m : ℕ ↦ infoTailProb (P m) (W m) ((m : ℝ) * r))
        Filter.atTop (nhds 1) := by
      simp_rw [h1_ev]; exact tendsto_const_nhds
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hr htend1
    norm_num at h01
  rw [seqOperationalCapacity_eq_sSup_seqPlimInfInfoRate]
  have hrange : (Set.range fun P : ∀ m, PMF (Fin m → Bool) ↦ seqPlimInfInfoRate P W) = {0} := by
    ext x; simp [hrate_zero]
  rw [hrange, csSup_singleton]

end Benchmarks

end InformationTheory
