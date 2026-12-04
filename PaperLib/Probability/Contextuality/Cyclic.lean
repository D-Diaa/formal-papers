module

public import PaperLib.Probability.Contextuality.Basic
public import PaperLib.Probability.Contextuality.Deterministic
public import Mathlib.Data.ZMod.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# CbD Cyclic Binary Systems, Kujala--Dzhafarov Parity Criterion, and Sharp Bounds

This module develops the Contextuality-by-Default (CbD) theory of cyclic binary systems of
arbitrary rank `n ≥ 2` on `ZMod n`, where each context `j : ZMod n` jointly measures the pair of
dichotomous (`Bool`) contents `(j, j + 1)` with numeric values `true ↦ +1` and `false ↦ -1`.

## Main declarations

* `ProbabilityTheory.cyclicInc`, `ProbabilityTheory.cyclicSystem`,
  `ProbabilityTheory.cyclicCanonicalPairs`: cyclic binary content-context families of rank `n` on
  `ZMod n` and their canonical connection pairs `(i, i - 1)` for each shared content `i`.
* `ProbabilityTheory.cyclicSign`, `ProbabilityTheory.cyclicMarginalExp`,
  `ProbabilityTheory.cyclicPairCorr`, `ProbabilityTheory.cyclicShiftIndex`,
  `ProbabilityTheory.cyclicShiftIndex_eq_two_mul_sumIsolatedDist`: `±1` spin coding, marginal
  expectations, pairwise within-context correlations, and the expectation-shift index `s₀`, proved
  equal to `2 * sumIsolatedDist`.
* `ProbabilityTheory.IsOddParitySign`, `ProbabilityTheory.oddParitySignedSum`,
  `ProbabilityTheory.cyclic_parity_bound`,
  `ProbabilityTheory.two_mul_contextualityDegree_cyclic_ge`,
  `ProbabilityTheory.cyclic_noncontextual_parity_ineq`: the Kujala--Dzhafarov odd-parity
  correlation inequality, lower bound on twice the contextuality degree, and necessary
  noncontextuality criterion.
* `ProbabilityTheory.cyclic_isNoncontextual_iff_contextualityDegree_eq_zero`,
  `ProbabilityTheory.cyclic_isContextual_iff_contextualityDegree_pos`: exact characterization of
  noncontextuality and contextuality on cyclic binary systems via `contextualityDegree`.
* `ProbabilityTheory.cyclicRankTwo_minTotalDisagreement_eq`,
  `ProbabilityTheory.cyclicRankTwo_contextualityDegree_eq`,
  `ProbabilityTheory.cyclicRankTwo_isContextual_iff`: closed-form rank-2 (`ZMod 2`) characterization
  of minimum total disagreement, contextuality degree, and contextuality.
* `ProbabilityTheory.cyclic_contextualityDegree_le`,
  `ProbabilityTheory.cyclic_contextualityDegree_le_one`,
  `ProbabilityTheory.cyclicPRBox`, `ProbabilityTheory.cyclicPRBox_contextualityDegree_eq`:
  Markov-gluing upper bound `contextualityDegree ≤ 1 - couplingDist` (`≤ 1`) for every cyclic
  binary system of rank `n ≥ 2`, and exact saturation `contextualityDegree = 1` by the canonical
  anti-periodic Popescu--Rohrlich / Liar cycle `cyclicPRBox`.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Cyclic Binary Systems, Expectations, Correlations, and Shift Index -/

section CyclicDefinitions

/-- Cyclic incidence relation on `ZMod n`: content `i` is measured in context `j` if and only if
`i = j` or `i = j + 1`. -/
@[expose] def cyclicInc (n : ℕ) (i j : ZMod n) : Prop :=
  i = j ∨ i = j + 1

/-- Unfolding formula for `ProbabilityTheory.cyclicInc`. -/
theorem cyclicInc_def (n : ℕ) (i j : ZMod n) :
    cyclicInc n i j = (i = j ∨ i = j + 1) := by
  rfl

/-- Defining characterization of `ProbabilityTheory.cyclicInc`. -/
@[simp, grind =]
theorem cyclicInc_iff (n : ℕ) (i j : ZMod n) :
    cyclicInc n i j ↔ i = j ∨ i = j + 1 := by
  rfl

/-- Every content `j` is incident to context `j`. -/
theorem cyclicInc_self (n : ℕ) (j : ZMod n) : cyclicInc n j j :=
  Or.inl rfl

/-- Content `j + 1` is incident to context `j`. -/
theorem cyclicInc_succ_self (n : ℕ) (j : ZMod n) : cyclicInc n (j + 1) j :=
  Or.inr rfl

/-- Content `i` is incident to context `i - 1`. -/
theorem cyclicInc_self_sub_one (n : ℕ) (i : ZMod n) : cyclicInc n i (i - 1) :=
  Or.inr (sub_add_cancel i 1).symm

/-- Cyclic binary content-context family of rank `n` on `ZMod n`, where each context `j : ZMod n`
jointly measures the dichotomous (`Bool`) contents `j` and `j + 1` with distribution `laws j`. -/
@[expose] def cyclicSystem {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool)) :
    ContentContextFamily (ZMod n) (ZMod n) (fun _ ↦ Bool) where
  inc := cyclicInc n
  law := laws

/-- Incidence relation of `cyclicSystem`. -/
@[simp, grind =]
theorem cyclicSystem_inc {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (i j : ZMod n) :
    (cyclicSystem laws).inc i j ↔ cyclicInc n i j := by
  rfl

/-- Within-context joint law of `cyclicSystem`. -/
theorem cyclicSystem_law {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (j : ZMod n) :
    (cyclicSystem laws).law j = laws j := by
  rfl

/-- Canonical connection pairs of the cyclic binary system of rank `n`: for each shared content
`i : ZMod n`, pairing its measurement in context `i` with its measurement in context `i - 1`. -/
def cyclicCanonicalPairs {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (i : ZMod n) : ContentContextFamily.ContentPair (cyclicSystem laws) where
  content := i
  fstContext := i
  sndContext := i - 1
  fstInc := cyclicInc_self n i
  sndInc := cyclicInc_self_sub_one n i

/-- Shared content of `cyclicCanonicalPairs laws i`. -/
@[simp]
theorem cyclicCanonicalPairs_content {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (i : ZMod n) :
    (cyclicCanonicalPairs laws i).content = i := by
  rfl

/-- First context of `cyclicCanonicalPairs laws i`. -/
@[simp]
theorem cyclicCanonicalPairs_fstContext {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (i : ZMod n) :
    (cyclicCanonicalPairs laws i).fstContext = i := by
  rfl

/-- Second context of `cyclicCanonicalPairs laws i`. -/
@[simp]
theorem cyclicCanonicalPairs_sndContext {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (i : ZMod n) :
    (cyclicCanonicalPairs laws i).sndContext = i - 1 := by
  rfl

/-- Numeric spin value in `{-1, +1}` assigned to a `Bool` outcome (`true ↦ 1`, `false ↦ -1`). -/
def cyclicSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Spin value of `true` is `1`. -/
@[simp] theorem cyclicSign_true : cyclicSign true = 1 := by rfl

/-- Spin value of `false` is `-1`. -/
@[simp] theorem cyclicSign_false : cyclicSign false = -1 := by rfl

/-- Square of `cyclicSign b` is always `1`. -/
@[simp] theorem cyclicSign_sq (b : Bool) : cyclicSign b ^ 2 = 1 := by
  cases b <;> norm_num [cyclicSign]

/-- Product of `cyclicSign b` with itself is `1`. -/
@[simp] theorem cyclicSign_mul_self (b : Bool) : cyclicSign b * cyclicSign b = 1 := by
  cases b <;> norm_num [cyclicSign]

/-- Absolute value of `cyclicSign b` is `1`. -/
@[simp] theorem abs_cyclicSign (b : Bool) : |cyclicSign b| = 1 := by
  cases b <;> norm_num [cyclicSign]

/-- Lower bound `-1 ≤ cyclicSign b`. -/
theorem neg_one_le_cyclicSign (b : Bool) : -1 ≤ cyclicSign b := by
  cases b <;> norm_num [cyclicSign]

/-- Upper bound `cyclicSign b ≤ 1`. -/
theorem cyclicSign_le_one (b : Bool) : cyclicSign b ≤ 1 := by
  cases b <;> norm_num [cyclicSign]

/-- Disagreement indicator identity `1 - cyclicSign a * cyclicSign b = if a = b then 0 else 2`. -/
theorem one_sub_cyclicSign_mul (a b : Bool) :
    1 - cyclicSign a * cyclicSign b = if a = b then 0 else 2 := by
  cases a <;> cases b <;> norm_num [cyclicSign]

/-- Marginal expectation `⟨R_i^j⟩ ∈ [-1, 1]` of content `i` in context `j` under
`cyclicSystem laws`. -/
def cyclicMarginalExp {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (i j : ZMod n) (h : cyclicInc n i j) : ℝ :=
  2 * (((cyclicSystem laws).marginal i j h : Measure Bool).real {true}) - 1

/-- Unfolding formula for `ProbabilityTheory.cyclicMarginalExp`. -/
theorem cyclicMarginalExp_def {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (i j : ZMod n) (h : cyclicInc n i j) :
    cyclicMarginalExp laws i j h =
      2 * (((cyclicSystem laws).marginal i j h : Measure Bool).real {true}) - 1 := by rfl

private lemma bool_integral_cyclicSign (μ : ProbabilityMeasure Bool) :
    ∫ b : Bool, cyclicSign b ∂(μ : Measure Bool) = 2 * (μ : Measure Bool).real {true} - 1 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul, cyclicSign_true, mul_one, cyclicSign_false, mul_neg_one]
  have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
  have hsum : (μ : Measure Bool).real {true} + (μ : Measure Bool).real {false} = 1 := by
    rw [← measureReal_union (by simp) (.singleton _), huniv, probReal_univ]
  linarith

/-- `cyclicMarginalExp` equals the expectation of `cyclicSign` under the single-content marginal
distribution. -/
theorem cyclicMarginalExp_eq_integral {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (i j : ZMod n) (h : cyclicInc n i j) :
    cyclicMarginalExp laws i j h =
      ∫ b : Bool, cyclicSign b ∂(((cyclicSystem laws).marginal i j h : Measure Bool)) := by
  rw [cyclicMarginalExp_def, bool_integral_cyclicSign]

/-- Lower bound `-1 ≤ cyclicMarginalExp laws i j h`. -/
theorem neg_one_le_cyclicMarginalExp {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (i j : ZMod n) (h : cyclicInc n i j) :
    -1 ≤ cyclicMarginalExp laws i j h := by
  have h0 : (0 : ℝ) ≤ (((cyclicSystem laws).marginal i j h : Measure Bool).real {true}) :=
    measureReal_nonneg
  rw [cyclicMarginalExp_def]; linarith

/-- Upper bound `cyclicMarginalExp laws i j h ≤ 1`. -/
theorem cyclicMarginalExp_le_one {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (i j : ZMod n) (h : cyclicInc n i j) :
    cyclicMarginalExp laws i j h ≤ 1 := by
  have h1 : (((cyclicSystem laws).marginal i j h : Measure Bool).real {true}) ≤ 1 :=
    measureReal_le_one
  rw [cyclicMarginalExp_def]; linarith

/-- Twice the isolated pairwise coupling distance between two `Bool` marginals of content `i`
equals the absolute difference of their marginal expectations. -/
theorem abs_cyclicMarginalExp_sub_eq_two_mul_couplingDist {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (i c₁ c₂ : ZMod n) (h₁ : cyclicInc n i c₁) (h₂ : cyclicInc n i c₂) :
    |cyclicMarginalExp laws i c₁ h₁ - cyclicMarginalExp laws i c₂ h₂| =
      2 * couplingDist ((cyclicSystem laws).marginal i c₁ h₁)
        ((cyclicSystem laws).marginal i c₂ h₂) := by
  rw [cyclicMarginalExp_def, cyclicMarginalExp_def, couplingDist_bool_eq_abs]
  have hsub :
      (2 * (((cyclicSystem laws).marginal i c₁ h₁ : Measure Bool).real {true}) - 1) -
        (2 * (((cyclicSystem laws).marginal i c₂ h₂ : Measure Bool).real {true}) - 1) =
      2 * ((((cyclicSystem laws).marginal i c₁ h₁ : Measure Bool).real {true}) -
        (((cyclicSystem laws).marginal i c₂ h₂ : Measure Bool).real {true})) := by ring
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Within-context pairwise correlation `⟨R_j^j R_{j+1}^j⟩ ∈ [-1, 1]` in context `j : ZMod n`. -/
def cyclicPairCorr {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (j : ZMod n) : ℝ :=
  ∫ y : ∀ _ : {i : ZMod n // cyclicInc n i j}, Bool,
    cyclicSign (y ⟨j, cyclicInc_self n j⟩) * cyclicSign (y ⟨j + 1, cyclicInc_succ_self n j⟩)
      ∂(laws j : Measure _)

/-- Unfolding formula for `ProbabilityTheory.cyclicPairCorr`. -/
theorem cyclicPairCorr_def {n : ℕ}
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (j : ZMod n) :
    cyclicPairCorr laws j =
      ∫ y : ∀ _ : {i : ZMod n // cyclicInc n i j}, Bool,
        cyclicSign (y ⟨j, cyclicInc_self n j⟩) * cyclicSign (y ⟨j + 1, cyclicInc_succ_self n j⟩)
          ∂(laws j : Measure _) := by rfl

/-- Lower bound `-1 ≤ cyclicPairCorr laws j`. -/
theorem neg_one_le_cyclicPairCorr {n : ℕ} [NeZero n]
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (j : ZMod n) :
    -1 ≤ cyclicPairCorr laws j := by
  rw [cyclicPairCorr_def]
  have hle :
      ∫ _ : ∀ _ : {i : ZMod n // cyclicInc n i j}, Bool, (-1 : ℝ) ∂(laws j : Measure _) ≤
      ∫ y : ∀ _ : {i : ZMod n // cyclicInc n i j}, Bool,
        cyclicSign (y ⟨j, cyclicInc_self n j⟩) * cyclicSign (y ⟨j + 1, cyclicInc_succ_self n j⟩)
          ∂(laws j : Measure _) := by
    refine integral_mono (integrable_const _) Integrable.of_finite fun y ↦ ?_
    cases y ⟨j, cyclicInc_self n j⟩ <;> cases y ⟨j + 1, cyclicInc_succ_self n j⟩ <;>
      norm_num [cyclicSign]
  simpa using hle

/-- Upper bound `cyclicPairCorr laws j ≤ 1`. -/
theorem cyclicPairCorr_le_one {n : ℕ} [NeZero n]
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (j : ZMod n) :
    cyclicPairCorr laws j ≤ 1 := by
  rw [cyclicPairCorr_def]
  have hle :
      ∫ y : ∀ _ : {i : ZMod n // cyclicInc n i j}, Bool,
        cyclicSign (y ⟨j, cyclicInc_self n j⟩) * cyclicSign (y ⟨j + 1, cyclicInc_succ_self n j⟩)
          ∂(laws j : Measure _) ≤
      ∫ _ : ∀ _ : {i : ZMod n // cyclicInc n i j}, Bool, (1 : ℝ) ∂(laws j : Measure _) := by
    refine integral_mono Integrable.of_finite (integrable_const _) fun y ↦ ?_
    cases y ⟨j, cyclicInc_self n j⟩ <;> cases y ⟨j + 1, cyclicInc_succ_self n j⟩ <;>
      norm_num [cyclicSign]
  simpa using hle

/-- Expectation-shift index `∑ i : ZMod n, |⟨R_i^i⟩ - ⟨R_i^{i-1}⟩|` measuring total marginal
inconsistency around the cycle. -/
def cyclicShiftIndex {n : ℕ} [NeZero n]
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool)) : ℝ :=
  ∑ i : ZMod n,
    |cyclicMarginalExp laws i i (cyclicInc_self n i) -
      cyclicMarginalExp laws i (i - 1) (cyclicInc_self_sub_one n i)|

/-- Unfolding formula for `ProbabilityTheory.cyclicShiftIndex`. -/
theorem cyclicShiftIndex_def {n : ℕ} [NeZero n]
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool)) :
    cyclicShiftIndex laws =
      ∑ i : ZMod n,
        |cyclicMarginalExp laws i i (cyclicInc_self n i) -
          cyclicMarginalExp laws i (i - 1) (cyclicInc_self_sub_one n i)| := by rfl

/-- `cyclicShiftIndex laws` is nonnegative. -/
theorem cyclicShiftIndex_nonneg {n : ℕ} [NeZero n]
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool)) :
    0 ≤ cyclicShiftIndex laws :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The expectation-shift index equals twice the sum of isolated pairwise coupling distances
along the canonical connection pairs of the cyclic system. -/
theorem cyclicShiftIndex_eq_two_mul_sumIsolatedDist {n : ℕ} [NeZero n]
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool)) :
    cyclicShiftIndex laws =
      2 * (cyclicSystem laws).sumIsolatedDist (cyclicCanonicalPairs laws) := by
  rw [cyclicShiftIndex_def, ContentContextFamily.sumIsolatedDist_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    abs_cyclicMarginalExp_sub_eq_two_mul_couplingDist laws i i (i - 1)
      (cyclicInc_self n i) (cyclicInc_self_sub_one n i)

/-- A sign vector `γ : ZMod n → ℤ` has **odd parity** if every entry lies in `{-1, 1}` and the
product `∏ i : ZMod n, γ i` equals `-1`. -/
def IsOddParitySign {n : ℕ} [NeZero n] (γ : ZMod n → ℤ) : Prop :=
  (∀ i : ZMod n, γ i = 1 ∨ γ i = -1) ∧ ∏ i : ZMod n, γ i = -1

/-- Unfolding formula for `ProbabilityTheory.IsOddParitySign`. -/
theorem isOddParitySign_def {n : ℕ} [NeZero n] (γ : ZMod n → ℤ) :
    IsOddParitySign γ = ((∀ i : ZMod n, γ i = 1 ∨ γ i = -1) ∧ ∏ i : ZMod n, γ i = -1) := by rfl

/-- Defining characterization of `ProbabilityTheory.IsOddParitySign`. -/
@[simp, grind =]
theorem isOddParitySign_iff {n : ℕ} [NeZero n] (γ : ZMod n → ℤ) :
    IsOddParitySign γ ↔ (∀ i : ZMod n, γ i = 1 ∨ γ i = -1) ∧ ∏ i : ZMod n, γ i = -1 := by rfl

/-- For every nonzero rank `n`, there exists an odd-parity sign vector on `ZMod n` (namely `-1` at
`0` and `+1` elsewhere). -/
theorem exists_isOddParitySign (n : ℕ) [NeZero n] :
    ∃ γ : ZMod n → ℤ, IsOddParitySign γ := by
  refine ⟨fun i ↦ if i = 0 then -1 else 1, fun i ↦ ?_, by simp⟩
  dsimp only; split_ifs <;> simp

/-- Odd-parity signed correlation sum `∑ i : ZMod n, (γ i : ℝ) * cyclicPairCorr laws i`. -/
def oddParitySignedSum {n : ℕ} [NeZero n]
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (γ : ZMod n → ℤ) : ℝ :=
  ∑ i : ZMod n, (γ i : ℝ) * cyclicPairCorr laws i

/-- Unfolding formula for `ProbabilityTheory.oddParitySignedSum`. -/
theorem oddParitySignedSum_def {n : ℕ} [NeZero n]
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (γ : ZMod n → ℤ) :
    oddParitySignedSum laws γ = ∑ i : ZMod n, (γ i : ℝ) * cyclicPairCorr laws i := by rfl

end CyclicDefinitions

/-! ### Kujala--Dzhafarov Parity Bound and Noncontextuality Characterization -/

section ParityInequality

private lemma one_ne_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h; have hv := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one'' (by omega : n ≠ 1)] at hv; exact one_ne_zero hv

private lemma pointwise_cyclic_parity_bound {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (γ : ZMod n → ℤ) (hγ : IsOddParitySign γ)
    (x : ∀ _ : (cyclicSystem laws).VarIndex, Bool) :
    ∑ j : ZMod n,
      (γ j : ℝ) *
        (cyclicSign (x ⟨(j, j), cyclicInc_self n j⟩) *
          cyclicSign (x ⟨(j + 1, j), cyclicInc_succ_self n j⟩)) ≤
    (n : ℝ) - 2 +
      2 * ∑ i : ZMod n,
        ({z : ∀ _ : (cyclicSystem laws).VarIndex, Bool |
            z ⟨(i, i), cyclicInc_self n i⟩ ≠
              z ⟨(i, i - 1), cyclicInc_self_sub_one n i⟩}.indicator (fun _ ↦ (1 : ℝ)) x) := by
  let u : ZMod n → ℝ := fun j ↦
    (γ j : ℝ) *
      (cyclicSign (x ⟨(j, j), cyclicInc_self n j⟩) *
        cyclicSign (x ⟨(j + 1, j), cyclicInc_succ_self n j⟩))
  have hu_pm : ∀ j : ZMod n, u j = 1 ∨ u j = -1 := fun j ↦ by
    rcases hγ.1 j with hj | hj <;>
      cases h1 : x ⟨(j, j), cyclicInc_self n j⟩ <;>
      cases h2 : x ⟨(j + 1, j), cyclicInc_succ_self n j⟩ <;> simp [u, hj, h1, h2, cyclicSign]
  have hu_le_one : ∀ j : ZMod n, u j ≤ 1 := fun j ↦ by rcases hu_pm j with h1 | hm1 <;> linarith
  by_cases hdis : ∃ i₀ : ZMod n,
      x ⟨(i₀, i₀), cyclicInc_self n i₀⟩ ≠ x ⟨(i₀, i₀ - 1), cyclicInc_self_sub_one n i₀⟩
  · obtain ⟨i₀, hi₀⟩ := hdis
    have hsum_u : ∑ j : ZMod n, u j ≤ (n : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ hu_le_one j).trans_eq (by simp [ZMod.card])
    let f : ZMod n → ℝ := fun i ↦
      ({z : ∀ _ : (cyclicSystem laws).VarIndex, Bool |
          z ⟨(i, i), cyclicInc_self n i⟩ ≠
            z ⟨(i, i - 1), cyclicInc_self_sub_one n i⟩}.indicator (fun _ ↦ (1 : ℝ)) x)
    have hsum_d : (1 : ℝ) ≤ ∑ i : ZMod n, f i := by
      rw [show (1 : ℝ) = f i₀ by simp [f, Set.indicator_of_mem, hi₀]]
      exact Finset.single_le_sum (f := f)
        (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) x)
        (Finset.mem_univ i₀)
    linarith
  · push Not at hdis
    have hprod_eq :
        ∏ j : ZMod n,
          (cyclicSign (x ⟨(j, j), cyclicInc_self n j⟩) *
            cyclicSign (x ⟨(j + 1, j), cyclicInc_succ_self n j⟩)) = 1 := by
      rw [Finset.prod_mul_distrib]
      have hshift :
          ∏ j : ZMod n, cyclicSign (x ⟨(j + 1, j), cyclicInc_succ_self n j⟩) =
          ∏ i : ZMod n, cyclicSign (x ⟨(i, i - 1), cyclicInc_self_sub_one n i⟩) :=
        Fintype.prod_bijective (Equiv.addRight (1 : ZMod n)) (Equiv.bijective _) _ _ fun j ↦ by
          have hidx : (⟨(j + 1, j), cyclicInc_succ_self n j⟩ : (cyclicSystem laws).VarIndex) =
              ⟨(j + 1, (j + 1) - 1), cyclicInc_self_sub_one n (j + 1)⟩ := by ext <;> simp
          rw [hidx]; rfl
      rw [hshift, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have heq : (⟨(i, i), cyclicInc_self n i⟩ : (cyclicSystem laws).VarIndex) ≠
          ⟨(i, i - 1), cyclicInc_self_sub_one n i⟩ := fun h ↦
        one_ne_zero_of_two_le hn (sub_eq_self.mp (congrArg (fun p ↦ p.1.2) h).symm)
      have _ := heq; rw [hdis i, cyclicSign_mul_self]
    have hprod_u : ∏ j : ZMod n, u j = -1 := by
      change ∏ j : ZMod n, (γ j : ℝ) * _ = -1
      rw [Finset.prod_mul_distrib]
      have hcast : ∏ j : ZMod n, (γ j : ℝ) = ((∏ j : ZMod n, γ j : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, hγ.2, Int.cast_neg, Int.cast_one, hprod_eq, neg_one_mul]
    have hex_neg : ∃ j₀ : ZMod n, u j₀ = -1 := by
      by_contra hall; push Not at hall
      have h1 : ∏ j : ZMod n, u j = 1 :=
        Finset.prod_eq_one fun j _ ↦ (hu_pm j).resolve_right (hall j)
      linarith
    obtain ⟨j₀, hj₀⟩ := hex_neg
    have hsplit := Finset.add_sum_erase Finset.univ u (Finset.mem_univ j₀)
    have herase : ∑ j ∈ Finset.univ.erase j₀, u j ≤ (n : ℝ) - 1 := by
      refine (Finset.sum_le_sum fun j _ ↦ hu_le_one j).trans_eq ?_
      simp [Finset.card_erase_of_mem (Finset.mem_univ j₀), ZMod.card,
        Nat.cast_sub (by omega : 1 ≤ n)]
    have hsum_d : (0 : ℝ) ≤ ∑ i : ZMod n,
        ({z : ∀ _ : (cyclicSystem laws).VarIndex, Bool |
            z ⟨(i, i), cyclicInc_self n i⟩ ≠
              z ⟨(i, i - 1), cyclicInc_self_sub_one n i⟩}.indicator (fun _ ↦ (1 : ℝ)) x) :=
      Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    linarith

/-- **Kujala--Dzhafarov parity bound**: for any cyclic binary system of rank `n ≥ 2`, any family
coupling `π`, and any odd-parity sign vector `γ`, the `γ`-signed correlation sum is bounded above by
`(n - 2) + 2 * totalPairDisagreement`. -/
theorem cyclic_parity_bound {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (π : (cyclicSystem laws).FamilyCoupling) (γ : ZMod n → ℤ) (hγ : IsOddParitySign γ) :
    oddParitySignedSum laws γ ≤
      (n : ℝ) - 2 +
        2 * (cyclicSystem laws).totalPairDisagreement (cyclicCanonicalPairs laws) π := by
  classical
  let Ω := ∀ _ : (cyclicSystem laws).VarIndex, Bool
  have := Fintype.ofFinite Ω
  let μ : Measure Ω := (π.1 : Measure Ω)
  have hLHS : oddParitySignedSum laws γ =
      ∫ x : Ω, ∑ j : ZMod n,
        (γ j : ℝ) *
          (cyclicSign (x ⟨(j, j), cyclicInc_self n j⟩) *
            cyclicSign (x ⟨(j + 1, j), cyclicInc_succ_self n j⟩)) ∂μ := by
    rw [oddParitySignedSum_def, integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← smul_eq_mul]; rw [← integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]
    have hlaw := (ContentContextFamily.isFamilyCoupling_iff (cyclicSystem laws) π.1).mp π.2 j
    change Measure.map ((cyclicSystem laws).contextProj j) ↑↑π =
      (laws j : Measure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool)) at hlaw
    rw [integral_const_mul, cyclicPairCorr_def]; congr 1
    have hmap := integral_map ((cyclicSystem laws).measurable_contextProj j).aemeasurable
      (Integrable.of_finite (β := ℝ)).aestronglyMeasurable
      (f := fun y : ∀ _ : {i : ZMod n // cyclicInc n i j}, Bool ↦
        cyclicSign (y ⟨j, cyclicInc_self n j⟩) *
          cyclicSign (y ⟨j + 1, cyclicInc_succ_self n j⟩)) (μ := μ)
    refine (congrArg (fun m : Measure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool) ↦
      ∫ y, cyclicSign (y ⟨j, cyclicInc_self n j⟩) *
        cyclicSign (y ⟨j + 1, cyclicInc_succ_self n j⟩) ∂m) hlaw.symm).trans
      (hmap.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)))
    exact congrArg₂ (fun a b ↦ cyclicSign a * cyclicSign b)
      (ContentContextFamily.contextProj_apply (cyclicSystem laws) j x ⟨j, cyclicInc_self n j⟩)
      (ContentContextFamily.contextProj_apply (cyclicSystem laws) j x
        ⟨j + 1, cyclicInc_succ_self n j⟩)
  have hRHS :
      (n : ℝ) - 2 + 2 * (cyclicSystem laws).totalPairDisagreement (cyclicCanonicalPairs laws) π =
      ∫ x : Ω,
        ((n : ℝ) - 2 +
          2 * ∑ i : ZMod n,
            ({z : Ω | z ⟨(i, i), cyclicInc_self n i⟩ ≠
                z ⟨(i, i - 1), cyclicInc_self_sub_one n i⟩}.indicator (fun _ ↦ (1 : ℝ)) x)) ∂μ := by
    rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_fintype Integrable.of_finite,
      ContentContextFamily.totalPairDisagreement_def]
    simp_rw [smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.mul_sum, ← smul_eq_mul]; rw [← integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
    rw [integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _), setIntegral_const,
      smul_eq_mul, mul_one, ContentContextFamily.pairDisagreement_def]; rfl
  rw [hLHS, hRHS]
  exact integral_mono Integrable.of_finite Integrable.of_finite
    (pointwise_cyclic_parity_bound hn laws γ hγ)

/-- **Kujala--Dzhafarov contextuality degree lower bound**: for any cyclic binary system of rank
`n ≥ 2` and any odd-parity sign vector `γ`,
`oddParitySignedSum laws γ - cyclicShiftIndex laws - (n - 2) ≤ 2 * contextualityDegree`. -/
theorem two_mul_contextualityDegree_cyclic_ge {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (γ : ZMod n → ℤ) (hγ : IsOddParitySign γ) :
    oddParitySignedSum laws γ - cyclicShiftIndex laws - ((n : ℝ) - 2) ≤
      2 * (cyclicSystem laws).contextualityDegree (cyclicCanonicalPairs laws) := by
  have hinf : (oddParitySignedSum laws γ - ((n : ℝ) - 2)) / 2 ≤
      (cyclicSystem laws).minTotalDisagreement (cyclicCanonicalPairs laws) := by
    rw [ContentContextFamily.minTotalDisagreement_def]
    exact le_ciInf fun π ↦ by linarith [cyclic_parity_bound hn laws π γ hγ]
  rw [ContentContextFamily.contextualityDegree_def,
    cyclicShiftIndex_eq_two_mul_sumIsolatedDist laws]
  linarith

/-- **Kujala--Dzhafarov noncontextuality inequality**: if a cyclic binary system of rank `n ≥ 2` is
noncontextual, then every odd-parity signed correlation sum satisfies
`oddParitySignedSum laws γ ≤ (n - 2) + cyclicShiftIndex laws`. -/
theorem cyclic_noncontextual_parity_ineq {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (hnc : (cyclicSystem laws).IsNoncontextual)
    (γ : ZMod n → ℤ) (hγ : IsOddParitySign γ) :
    oddParitySignedSum laws γ ≤ (n : ℝ) - 2 + cyclicShiftIndex laws := by
  have hdeg := (cyclicSystem laws).contextualityDegree_eq_zero_of_isNoncontextual
    (cyclicCanonicalPairs laws) hnc
  linarith [two_mul_contextualityDegree_cyclic_ge hn laws γ hγ]

/-- A cyclic binary system of rank `n ≥ 2` is noncontextual if and only if its contextuality degree
relative to `cyclicCanonicalPairs laws` vanishes. -/
theorem cyclic_isNoncontextual_iff_contextualityDegree_eq_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool)) :
    (cyclicSystem laws).IsNoncontextual ↔
      (cyclicSystem laws).contextualityDegree (cyclicCanonicalPairs laws) = 0 := by
  refine ⟨(cyclicSystem laws).contextualityDegree_eq_zero_of_isNoncontextual
    (cyclicCanonicalPairs laws), fun hzero ↦ ?_⟩
  obtain ⟨π₀, hπ₀, _⟩ :=
    (cyclicSystem laws).exists_minimizer_totalPairDisagreement (cyclicCanonicalPairs laws)
  have heq : (cyclicSystem laws).totalPairDisagreement (cyclicCanonicalPairs laws) π₀ =
      (cyclicSystem laws).sumIsolatedDist (cyclicCanonicalPairs laws) := by
    rw [hπ₀]; linarith [(cyclicSystem laws).contextualityDegree_def (cyclicCanonicalPairs laws)]
  have hall :=
    ((cyclicSystem laws).totalPairDisagreement_eq_sumIsolatedDist_iff
      (cyclicCanonicalPairs laws) π₀).mp heq
  simp only [ContentContextFamily.isNoncontextual_iff,
    ContentContextFamily.isPairwiseMaximalCoupling_iff]
  refine ⟨π₀, fun q c₁ c₂ h₁ h₂ ↦ ?_⟩
  by_cases hc : c₁ = c₂
  · subst hc; rw [(cyclicSystem laws).pairDisagreement_self π₀ q c₁ h₁, couplingDist_self]
  · have hq1 : c₁ = q ∨ c₁ = q - 1 := by
      rcases h₁ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (add_sub_cancel_right c₁ 1).symm
    have hq2 : c₂ = q ∨ c₂ = q - 1 := by
      rcases h₂ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (add_sub_cancel_right c₂ 1).symm
    have _ := one_ne_zero_of_two_le hn
    rcases hq1 with hc1 | hc1 <;> rcases hq2 with hc2 | hc2 <;> subst c₁ c₂
    · exact absurd rfl hc
    · exact hall q
    · rw [(cyclicSystem laws).pairDisagreement_symm π₀ q (q - 1) q h₁ h₂, couplingDist_symm]
      exact hall q
    · exact absurd rfl hc

/-- A cyclic binary system of rank `n ≥ 2` is contextual if and only if its contextuality degree
relative to `cyclicCanonicalPairs laws` is strictly positive. -/
theorem cyclic_isContextual_iff_contextualityDegree_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool)) :
    (cyclicSystem laws).IsContextual ↔
      0 < (cyclicSystem laws).contextualityDegree (cyclicCanonicalPairs laws) := by
  rw [ContentContextFamily.isContextual_iff,
    cyclic_isNoncontextual_iff_contextualityDegree_eq_zero hn laws]
  exact ⟨fun hne ↦ lt_of_le_of_ne
      ((cyclicSystem laws).contextualityDegree_nonneg (cyclicCanonicalPairs laws))
      (Ne.symm hne), ne_of_gt⟩

end ParityInequality

/-! ### Finite-Support Probability Measures and Cyclic Cell Coordinates -/

section CyclicCellHelpers

private abbrev CyclicCtxSpace (n : ℕ) (j : ZMod n) :=
  ∀ _ : {i : ZMod n // cyclicInc n i j}, Bool

private def finProbMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    ProbabilityMeasure Ω :=
  ⟨Measure.sum fun x ↦ ENNReal.ofReal (w x) • Measure.dirac x, ⟨by
    simp only [Measure.sum_apply _ .univ, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ .univ, indicator_univ, Pi.one_apply, mul_one, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw0 x), hsum, ENNReal.ofReal_one]⟩⟩

private lemma finProbMeasure_real_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (x : Ω) :
    (finProbMeasure w hw0 hsum : Measure Ω).real {x} = w x := by
  rw [measureReal_def]
  simp only [finProbMeasure, ProbabilityMeasure.coe_mk, Measure.sum_apply _ (.singleton x),
    _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (.singleton x), tsum_fintype]
  rw [Finset.sum_eq_single x]
  · simp [ENNReal.toReal_ofReal (hw0 x)]
  · intro x' _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ x) hmem

private lemma finProbMeasure_map_real_set {Ω β : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (f : Ω → β) (s : Set β) [DecidablePred (fun x ↦ f x ∈ s)] :
    ((finProbMeasure w hw0 hsum).map f : Measure β).real s =
      ∑ x : Ω, w x * (if f x ∈ s then (1 : ℝ) else 0) := by
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply Measurable.of_discrete (DiscreteMeasurableSpace.forall_measurableSet s),
    ← measureReal_def]
  have hpre : (f ⁻¹' s) =
      ⋃ x ∈ (Finset.univ : Finset Ω).filter (fun x ↦ f x ∈ s), ({x} : Set Ω) := by
    ext x; simp
  rw [hpre, measureReal_biUnion_finset
    (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun _ _ ↦ .singleton _),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [finProbMeasure_real_singleton]; split_ifs <;> ring

private lemma finProbMeasure_map_real_singleton {Ω β : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace β] [DiscreteMeasurableSpace β] [DecidableEq β]
    (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) (f : Ω → β) (y : β) :
    ((finProbMeasure w hw0 hsum).map f : Measure β).real {y} =
      ∑ x : Ω, w x * (if f x = y then (1 : ℝ) else 0) := by
  simpa using finProbMeasure_map_real_set w hw0 hsum f {y}

private lemma probMeasure_eq_of_real_singleton {β : Type*} [MeasurableSpace β]
    [Countable β] (μ ν : ProbabilityMeasure β)
    (h : ∀ y : β, (μ : Measure β).real {y} = (ν : Measure β).real {y}) :
    (μ : Measure β) = (ν : Measure β) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure β) {y}),
    ← ENNReal.ofReal_toReal (measure_ne_top (ν : Measure β) {y}),
    ← measureReal_def, ← measureReal_def, h y]

private def cyclicCtxEmbed {n : ℕ} (hn : 2 ≤ n) (c : ZMod n) (s : Bool × Bool) :
    CyclicCtxSpace n c :=
  have _ := hn
  fun q ↦ if q.1 = c then s.1 else s.2

private lemma cyclicCtxEmbed_self {n : ℕ} (hn : 2 ≤ n) (c : ZMod n) (s : Bool × Bool) :
    cyclicCtxEmbed hn c s ⟨c, cyclicInc_self n c⟩ = s.1 := by
  simp [cyclicCtxEmbed]

private lemma cyclicCtxEmbed_succ {n : ℕ} (hn : 2 ≤ n) (c : ZMod n) (s : Bool × Bool) :
    cyclicCtxEmbed hn c s ⟨c + 1, cyclicInc_succ_self n c⟩ = s.2 := by
  have hne : c + 1 ≠ c := fun h ↦
    one_ne_zero_of_two_le hn (add_left_cancel (h.trans (add_zero c).symm))
  simp [cyclicCtxEmbed, hne]

private lemma cyclicCtxEmbed_surj {n : ℕ} (hn : 2 ≤ n) (c : ZMod n)
    (y : CyclicCtxSpace n c) :
    cyclicCtxEmbed hn c (y ⟨c, cyclicInc_self n c⟩, y ⟨c + 1, cyclicInc_succ_self n c⟩) = y := by
  have hne : c + 1 ≠ c := fun h ↦
    one_ne_zero_of_two_le hn (add_left_cancel (h.trans (add_zero c).symm))
  ext ⟨i, hi⟩; rcases hi with rfl | rfl <;> simp [cyclicCtxEmbed, hne]

private lemma cyclicCtxEmbed_bijective {n : ℕ} (hn : 2 ≤ n) (c : ZMod n) :
    Function.Bijective (cyclicCtxEmbed hn c) :=
  ⟨fun s t h ↦ Prod.ext
      (by simpa [cyclicCtxEmbed_self] using congrFun h ⟨c, cyclicInc_self n c⟩)
      (by simpa [cyclicCtxEmbed_succ] using congrFun h ⟨c + 1, cyclicInc_succ_self n c⟩),
    fun y ↦ ⟨_, cyclicCtxEmbed_surj hn c y⟩⟩

private def cyclicCell {n : ℕ} (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j))
    (c : ZMod n) (s : Bool × Bool) : ℝ :=
  (laws c : Measure _).real {cyclicCtxEmbed hn c s}

private lemma sum_cyclicCell {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j)) (c : ZMod n) :
    ∑ s : Bool × Bool, cyclicCell hn laws c s = 1 := by
  classical
  have := Fintype.ofFinite (CyclicCtxSpace n c)
  have hsum : ∑ s : Bool × Bool, (laws c : Measure (CyclicCtxSpace n c)).real
      {cyclicCtxEmbed hn c s} = ∑ y : CyclicCtxSpace n c, (laws c : Measure _).real {y} :=
    Fintype.sum_bijective (cyclicCtxEmbed hn c) (cyclicCtxEmbed_bijective hn c) _ _ fun _ ↦ rfl
  simp only [cyclicCell]
  change ∑ s : Bool × Bool,
    (laws c : Measure (CyclicCtxSpace n c)).real {cyclicCtxEmbed hn c s} = 1
  rw [hsum, ← measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun _ _ ↦ .singleton _)]
  have huniv : (⋃ y ∈ (Finset.univ : Finset (CyclicCtxSpace n c)),
      ({y} : Set (CyclicCtxSpace n c))) = Set.univ := by ext y; simp
  rw [huniv, probReal_univ]

private lemma cyclicCell_coord_sum {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j))
    (c i : ZMod n) (hi : cyclicInc n i c) (b : Bool) :
    (∑ s : Bool × Bool, if (if i = c then s.1 else s.2) = b then cyclicCell hn laws c s else 0) =
      (((cyclicSystem laws).marginal i c hi : Measure Bool).real {b}) := by
  have hcoe : (((cyclicSystem laws).marginal i c hi : Measure Bool)) =
      (laws c : Measure (CyclicCtxSpace n c)).map (fun y ↦ y ⟨i, hi⟩) :=
    ContentContextFamily.coe_marginal (cyclicSystem laws) i c hi
  rw [hcoe, measureReal_def, Measure.map_apply Measurable.of_discrete (.singleton b),
    ← measureReal_def]
  have hne : c + 1 ≠ c := fun h ↦
    one_ne_zero_of_two_le hn (add_left_cancel (h.trans (add_zero c).symm))
  have hpre : ((fun y : CyclicCtxSpace n c ↦ y ⟨i, hi⟩) ⁻¹' {b}) =
      ⋃ s ∈ (Finset.univ : Finset (Bool × Bool)).filter
        (fun s ↦ (if i = c then s.1 else s.2) = b),
        ({cyclicCtxEmbed hn c s} : Set (CyclicCtxSpace n c)) := by
    ext y; constructor
    · intro hy; rw [← cyclicCtxEmbed_surj hn c y] at hy ⊢
      simp only [Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_prop]
      refine ⟨(y ⟨c, cyclicInc_self n c⟩, y ⟨c + 1, cyclicInc_succ_self n c⟩), ?_, rfl⟩
      rcases hi with rfl | rfl
      · simpa [cyclicCtxEmbed_self] using hy
      · simpa [hne, cyclicCtxEmbed_succ] using hy
    · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
        Set.mem_singleton_iff, Set.mem_preimage]
      rintro ⟨s, hs, rfl⟩
      rcases hi with rfl | rfl
      · simpa [cyclicCtxEmbed_self] using hs
      · simpa [hne, cyclicCtxEmbed_succ] using hs
  rw [hpre, measureReal_biUnion_finset
    (fun s _ t _ hst ↦ Set.disjoint_singleton.mpr
      (fun heq ↦ hst ((cyclicCtxEmbed_bijective hn c).1 heq)))
    (fun _ _ ↦ .singleton _), Finset.sum_filter]
  simp only [cyclicCell]

private lemma cyclicCell_col_sum {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j)) (c : ZMod n) (x : Bool) :
    ∑ u : Bool, cyclicCell hn laws c (u, x) =
      (((cyclicSystem laws).marginal (c + 1) c
        (cyclicInc_succ_self n c) : Measure Bool).real {x}) := by
  have hne : c + 1 ≠ c := fun h ↦
    one_ne_zero_of_two_le hn (add_left_cancel (h.trans (add_zero c).symm))
  have h := cyclicCell_coord_sum hn laws c (c + 1) (cyclicInc_succ_self n c) x
  cases x <;> simp [hne, Fintype.sum_prod_type, add_comm] at h ⊢ <;> linarith

private lemma cyclicCell_row_sum {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j)) (c : ZMod n) (y : Bool) :
    ∑ v : Bool, cyclicCell hn laws c (y, v) =
      (((cyclicSystem laws).marginal c c (cyclicInc_self n c) : Measure Bool).real {y}) := by
  have h := cyclicCell_coord_sum hn laws c c (cyclicInc_self n c) y
  cases y <;> simp [Fintype.sum_prod_type] at h ⊢ <;> linarith

private def cyclic_familyCoupling_of_fin {n : ℕ} [NeZero n]
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j))
    {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μz : ProbabilityMeasure Ω) (toVar : Ω → ∀ _ : (cyclicSystem laws).VarIndex, Bool)
    (hmarg : ∀ (c : ZMod n) (y : CyclicCtxSpace n c),
      (μz.map (((cyclicSystem laws).contextProj c) ∘ toVar)).toMeasure.real {y} =
        (laws c : Measure _).real {y}) :
    (cyclicSystem laws).FamilyCoupling := by
  classical
  refine ⟨μz.map toVar, ?_⟩
  rw [ContentContextFamily.isFamilyCoupling_iff]
  intro c
  refine probMeasure_eq_of_real_singleton
    ((μz.map toVar).map ((cyclicSystem laws).contextProj c)) (laws c) fun y ↦ ?_
  have hcomp : ((μz.map toVar).map ((cyclicSystem laws).contextProj c)) =
      μz.map (((cyclicSystem laws).contextProj c) ∘ toVar) :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        Measure.map_map ((cyclicSystem laws).measurable_contextProj c) Measurable.of_discrete])
  rw [hcomp]; exact hmarg c y

private lemma cyclic_pairDisagreement_of_fin {n : ℕ} [NeZero n]
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j))
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (toVar : Ω → ∀ _ : (cyclicSystem laws).VarIndex, Bool)
    (hmarg : ∀ (c : ZMod n) (y : CyclicCtxSpace n c),
      ((finProbMeasure w hw0 hsum).map (((cyclicSystem laws).contextProj c) ∘ toVar)).toMeasure.real
        {y} = (laws c : Measure _).real {y})
    (q c₁ c₂ : ZMod n) (h₁ : cyclicInc n q c₁) (h₂ : cyclicInc n q c₂) :
    (cyclicSystem laws).pairDisagreement
      (cyclic_familyCoupling_of_fin laws (finProbMeasure w hw0 hsum) toVar hmarg)
      q c₁ c₂ h₁ h₂ =
      ∑ x : Ω, w x * (if toVar x ⟨(q, c₁), h₁⟩ ≠ toVar x ⟨(q, c₂), h₂⟩ then (1 : ℝ) else 0) := by
  classical
  exact (ContentContextFamily.pairDisagreement_def (F := cyclicSystem laws) _ q c₁ c₂ h₁ h₂).trans
    (finProbMeasure_map_real_set w hw0 hsum toVar
      {z : ∀ _ : (cyclicSystem laws).VarIndex, Bool | z ⟨(q, c₁), h₁⟩ ≠ z ⟨(q, c₂), h₂⟩})

end CyclicCellHelpers

/-! ### Exact Rank-2 Cyclic Characterization (`ZMod 2`) -/

section RankTwoExact

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  revert x hx; decide

private lemma zmod_two_sum (f : ZMod 2 → ℝ) : ∑ i : ZMod 2, f i = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma rankTwo_marginal_true
    (laws : ∀ j : ZMod 2, ProbabilityMeasure (CyclicCtxSpace 2 j))
    (i j : ZMod 2) (h : cyclicInc 2 i j) :
    (((cyclicSystem laws).marginal i j h : Measure Bool).real {true}) =
      if i = j then cyclicCell le_rfl laws j (true, true) + cyclicCell le_rfl laws j (true, false)
      else cyclicCell le_rfl laws j (true, true) + cyclicCell le_rfl laws j (false, true) := by
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte, ← cyclicCell_row_sum le_rfl laws i true, Fintype.sum_bool]
  · simp only [hij, ↓reduceIte]
    obtain rfl := h.resolve_left hij
    simp only [← cyclicCell_col_sum le_rfl laws j true, Fintype.sum_bool]

private lemma rankTwo_sumIsolatedDist_eq
    (laws : ∀ j : ZMod 2, ProbabilityMeasure (CyclicCtxSpace 2 j)) :
    (cyclicSystem laws).sumIsolatedDist (cyclicCanonicalPairs laws) =
      |(cyclicCell le_rfl laws 0 (true, true) + cyclicCell le_rfl laws 0 (true, false)) -
        (cyclicCell le_rfl laws 1 (true, true) + cyclicCell le_rfl laws 1 (false, true))| +
      |(cyclicCell le_rfl laws 1 (true, true) + cyclicCell le_rfl laws 1 (true, false)) -
        (cyclicCell le_rfl laws 0 (true, true) + cyclicCell le_rfl laws 0 (false, true))| := by
  rw [ContentContextFamily.sumIsolatedDist_def, zmod_two_sum]
  dsimp only [cyclicCanonicalPairs]
  rw [couplingDist_bool_eq_abs, couplingDist_bool_eq_abs]
  change |(((cyclicSystem laws).marginal 0 0 (cyclicInc_self 2 0) : Measure Bool).real {true}) -
      (((cyclicSystem laws).marginal 0 (0 - 1) (cyclicInc_self_sub_one 2 0) : Measure Bool).real
        {true})| +
    |(((cyclicSystem laws).marginal 1 1 (cyclicInc_self 2 1) : Measure Bool).real {true}) -
      (((cyclicSystem laws).marginal 1 (1 - 1) (cyclicInc_self_sub_one 2 1) : Measure Bool).real
        {true})| = _
  rw [rankTwo_marginal_true, rankTwo_marginal_true, rankTwo_marginal_true, rankTwo_marginal_true]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hm0 : (0 : ZMod 2) - 1 = 1 := by decide
  have hm1 : (1 : ZMod 2) - 1 = 0 := by decide
  simp only [hm0, hm1, h10, h01, ↓reduceIte]

private lemma rankTwo_pairCorr_eq
    (laws : ∀ j : ZMod 2, ProbabilityMeasure (CyclicCtxSpace 2 j)) (c : ZMod 2) :
    cyclicPairCorr laws c =
      cyclicCell le_rfl laws c (true, true) + cyclicCell le_rfl laws c (false, false) -
      cyclicCell le_rfl laws c (true, false) - cyclicCell le_rfl laws c (false, true) := by
  classical
  have := Fintype.ofFinite (CyclicCtxSpace 2 c)
  rw [cyclicPairCorr_def, integral_fintype Integrable.of_finite,
    ← Fintype.sum_bijective (cyclicCtxEmbed le_rfl c) (cyclicCtxEmbed_bijective le_rfl c) _ _
      fun _ ↦ rfl]
  simp [cyclicCell, Fintype.sum_prod_type, cyclicCtxEmbed_self, cyclicCtxEmbed_succ, cyclicSign]
  ring

private lemma rankTwo_corrDiff_div_two_eq
    (laws : ∀ j : ZMod 2, ProbabilityMeasure (CyclicCtxSpace 2 j)) :
    |cyclicPairCorr laws 0 - cyclicPairCorr laws 1| / 2 =
      |(cyclicCell le_rfl laws 0 (true, true) + cyclicCell le_rfl laws 0 (false, false)) -
        (cyclicCell le_rfl laws 1 (true, true) + cyclicCell le_rfl laws 1 (false, false))| := by
  rw [rankTwo_pairCorr_eq laws 0, rankTwo_pairCorr_eq laws 1]
  have hs0 := sum_cyclicCell le_rfl laws 0
  have hs1 := sum_cyclicCell le_rfl laws 1
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs0 hs1
  have hdiff :
      (cyclicCell le_rfl laws 0 (true, true) + cyclicCell le_rfl laws 0 (false, false) -
        cyclicCell le_rfl laws 0 (true, false) - cyclicCell le_rfl laws 0 (false, true)) -
      (cyclicCell le_rfl laws 1 (true, true) + cyclicCell le_rfl laws 1 (false, false) -
        cyclicCell le_rfl laws 1 (true, false) - cyclicCell le_rfl laws 1 (false, true)) =
      2 * ((cyclicCell le_rfl laws 0 (true, true) + cyclicCell le_rfl laws 0 (false, false)) -
        (cyclicCell le_rfl laws 1 (true, true) + cyclicCell le_rfl laws 1 (false, false))) := by
    linarith
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private def rankTwoIsEvenCell (s : Bool × Bool) : Bool := s.1 == s.2

private def rankTwoOptWeight (a b : Bool × Bool → ℝ) (st : (Bool × Bool) × (Bool × Bool)) : ℝ :=
  let da : Bool × Bool → ℝ := fun s ↦ a s - min (a s) (b s)
  let db : Bool × Bool → ℝ := fun s ↦ b s - min (a s) (b s)
  let aE : ℝ := da (true, true) + da (false, false)
  let aO : ℝ := da (true, false) + da (false, true)
  let bE : ℝ := db (true, true) + db (false, false)
  let bO : ℝ := db (true, false) + db (false, true)
  (if st.1 = st.2 then min (a st.1) (b st.1) else 0) +
    match rankTwoIsEvenCell st.1, rankTwoIsEvenCell st.2 with
    | true, false => min aE bO * (da st.1 / aE) * (db st.2 / bO)
    | false, true => min aO bE * (da st.1 / aO) * (db st.2 / bE)
    | true, true => max (aE - bO) 0 * (da st.1 / aE) * (db st.2 / bE)
    | false, false => max (aO - bE) 0 * (da st.1 / aO) * (db st.2 / bO)

private lemma rankTwoOptWeight_nonneg {a b : Bool × Bool → ℝ}
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s) (st : (Bool × Bool) × (Bool × Bool)) :
    0 ≤ rankTwoOptWeight a b st := by
  dsimp only [rankTwoOptWeight]
  have hda : ∀ s, 0 ≤ a s - min (a s) (b s) := fun s ↦ sub_nonneg.mpr (min_le_left _ _)
  have hdb : ∀ s, 0 ≤ b s - min (a s) (b s) := fun s ↦ sub_nonneg.mpr (min_le_right _ _)
  refine add_nonneg (by split_ifs; exacts [le_min (ha _) (hb _), le_rfl]) ?_
  cases rankTwoIsEvenCell st.1 <;> cases rankTwoIsEvenCell st.2 <;> dsimp only <;>
    refine mul_nonneg (mul_nonneg ?_ (div_nonneg (hda _) (add_nonneg (hda _) (hda _))))
      (div_nonneg (hdb _) (add_nonneg (hdb _) (hdb _)))
  · exact le_max_right _ _
  · exact le_min (add_nonneg (hda _) (hda _)) (add_nonneg (hdb _) (hdb _))
  · exact le_min (add_nonneg (hda _) (hda _)) (add_nonneg (hdb _) (hdb _))
  · exact le_max_right _ _

private lemma rankTwo_even_odd_balance {a b : Bool × Bool → ℝ}
    (hsum_a : ∑ s : Bool × Bool, a s = 1) (hsum_b : ∑ s : Bool × Bool, b s = 1) :
    let da : Bool × Bool → ℝ := fun s ↦ a s - min (a s) (b s)
    let db : Bool × Bool → ℝ := fun s ↦ b s - min (a s) (b s)
    (da (true, true) + da (false, false)) + (da (true, false) + da (false, true)) =
      (db (true, true) + db (false, false)) + (db (true, false) + db (false, true)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum_a hsum_b; dsimp only; linarith

private lemma rankTwo_split_combine {u v w d : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    (hu_pos : 0 < u) (hbal_le : u ≤ v + w) :
    min u v * (d / u) * (v / v) + max (u - v) 0 * (d / u) * (w / w) = d := by
  rcases eq_or_lt_of_le hv0 with hv_eq | hv_pos
  · have hw_pos : 0 < w := by linarith
    rw [← hv_eq, min_eq_right hu0, sub_zero, max_eq_left hu0,
      div_self (ne_of_gt hw_pos), zero_div]; field_simp [ne_of_gt hu_pos]; ring
  · rcases eq_or_lt_of_le hw0 with hw_eq | hw_pos
    · have hu_le_v : u ≤ v := by linarith
      rw [← hw_eq, min_eq_left hu_le_v, max_eq_right (sub_nonpos.mpr hu_le_v),
        div_self (ne_of_gt hv_pos), zero_div]; field_simp [ne_of_gt hu_pos]; ring
    · have hmin_max : min u v + max (u - v) 0 = u := by
        rcases le_total u v with h | h
        · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
        · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
      rw [div_self (ne_of_gt hv_pos), div_self (ne_of_gt hw_pos), mul_one, mul_one,
        ← add_mul, hmin_max]; field_simp [ne_of_gt hu_pos]

private lemma rankTwoOptWeight_fst_sum {a b : Bool × Bool → ℝ}
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hsum_a : ∑ s : Bool × Bool, a s = 1) (hsum_b : ∑ s : Bool × Bool, b s = 1)
    (s : Bool × Bool) :
    ∑ t : Bool × Bool, rankTwoOptWeight a b (s, t) = a s := by
  have hbal := rankTwo_even_odd_balance hsum_a hsum_b; dsimp only at hbal
  have hda : ∀ u, 0 ≤ a u - min (a u) (b u) := fun u ↦ sub_nonneg.mpr (min_le_left _ _)
  have hdb : ∀ u, 0 ≤ b u - min (a u) (b u) := fun u ↦ sub_nonneg.mpr (min_le_right _ _)
  have _ := ha s; have _ := hb s
  set aE := (a (true, true) - min (a (true, true)) (b (true, true))) +
      (a (false, false) - min (a (false, false)) (b (false, false)))
  set aO := (a (true, false) - min (a (true, false)) (b (true, false))) +
      (a (false, true) - min (a (false, true)) (b (false, true)))
  set bE := (b (true, true) - min (a (true, true)) (b (true, true))) +
      (b (false, false) - min (a (false, false)) (b (false, false)))
  set bO := (b (true, false) - min (a (true, false)) (b (true, false))) +
      (b (false, true) - min (a (false, true)) (b (false, true)))
  have hbal_set : aE + aO = bE + bO := by dsimp only [aE, aO, bE, bO]; exact hbal
  have haE0 : 0 ≤ aE := add_nonneg (hda _) (hda _)
  have haO0 : 0 ≤ aO := add_nonneg (hda _) (hda _)
  have hbranch : ∀ u v w : ℝ, a s - min (a s) (b s) ≤ u → 0 ≤ u → 0 ≤ v → 0 ≤ w → u ≤ v + w →
      min (a s) (b s) +
        (min u v * ((a s - min (a s) (b s)) / u) * (v / v) +
          max (u - v) 0 * ((a s - min (a s) (b s)) / u) * (w / w)) = a s := by
    intro u v w hdu hu0 hv0 hw0 hle
    rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
    · have hd0 : a s - min (a s) (b s) = 0 := le_antisymm (hdu.trans_eq hu_eq.symm) (hda s)
      rw [← hu_eq, hd0]; simp only [zero_div, mul_zero, zero_mul, add_zero]; linarith
    · rw [rankTwo_split_combine hu0 hv0 hw0 hu_pos hle, add_sub_cancel]
  have hsum_cells : ∑ t : Bool × Bool, rankTwoOptWeight a b (s, t) =
      min (a s) (b s) +
        if rankTwoIsEvenCell s then
          min aE bO * ((a s - min (a s) (b s)) / aE) * (bO / bO) +
            max (aE - bO) 0 * ((a s - min (a s) (b s)) / aE) * (bE / bE)
        else
          min aO bE * ((a s - min (a s) (b s)) / aO) * (bE / bE) +
            max (aO - bE) 0 * ((a s - min (a s) (b s)) / aO) * (bO / bO) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, rankTwoOptWeight, rankTwoIsEvenCell]
    rcases s with ⟨_ | _, _ | _⟩ <;> simp [bE, bO, add_div] <;> ring
  rw [hsum_cells]
  rcases hpar : rankTwoIsEvenCell s with _ | _
  · have hds_le : a s - min (a s) (b s) ≤ aO := by
      rcases s with ⟨_ | _, _ | _⟩ <;> simp [rankTwoIsEvenCell] at hpar
      · dsimp only [aO]; linarith [hda (true, false)]
      · dsimp only [aO]; linarith [hda (false, true)]
    simpa [hpar] using hbranch aO bE bO hds_le haO0
      (add_nonneg (hdb _) (hdb _)) (add_nonneg (hdb _) (hdb _)) (by linarith)
  · have hds_le : a s - min (a s) (b s) ≤ aE := by
      rcases s with ⟨_ | _, _ | _⟩ <;> simp [rankTwoIsEvenCell] at hpar
      · dsimp only [aE]; linarith [hda (true, true)]
      · dsimp only [aE]; linarith [hda (false, false)]
    simpa [hpar] using hbranch aE bO bE hds_le haE0
      (add_nonneg (hdb _) (hdb _)) (add_nonneg (hdb _) (hdb _)) (by linarith)

private lemma rankTwoOptWeight_symm {a b : Bool × Bool → ℝ}
    (hsum_a : ∑ s : Bool × Bool, a s = 1) (hsum_b : ∑ s : Bool × Bool, b s = 1)
    (s t : Bool × Bool) :
    rankTwoOptWeight a b (s, t) = rankTwoOptWeight b a (t, s) := by
  have hbal := rankTwo_even_odd_balance hsum_a hsum_b
  dsimp only [rankTwoOptWeight] at hbal ⊢
  have hmin : (if s = t then min (a s) (b s) else 0) =
      (if t = s then min (b t) (a t) else 0) := by
    by_cases h : s = t <;> simp [h, Ne.symm, min_comm]
  rw [hmin]; congr 1
  set dE := (a (true, true) - min (a (true, true)) (b (true, true))) +
    (a (false, false) - min (a (false, false)) (b (false, false)))
  set dO := (a (true, false) - min (a (true, false)) (b (true, false))) +
    (a (false, true) - min (a (false, true)) (b (false, true)))
  set eE := (b (true, true) - min (a (true, true)) (b (true, true))) +
    (b (false, false) - min (a (false, false)) (b (false, false)))
  set eO := (b (true, false) - min (a (true, false)) (b (true, false))) +
    (b (false, true) - min (a (false, true)) (b (false, true)))
  have hbal_set : dE + dO = eE + eO := by dsimp only [dE, dO, eE, eO]; exact hbal
  cases rankTwoIsEvenCell s <;> cases rankTwoIsEvenCell t <;> simp only [min_comm]
  · have hmax : max (dO - eE) 0 = max (eO - dE) 0 := by congr 1; linarith
    change max (dO - eE) 0 * _ * _ = max (eO - dE) 0 * _ * _; rw [hmax]; ring
  · ring
  · ring
  · have hmax : max (dE - eO) 0 = max (eE - dO) 0 := by congr 1; linarith
    change max (dE - eO) 0 * _ * _ = max (eE - dO) 0 * _ * _; rw [hmax]; ring

private lemma rankTwoOptWeight_snd_sum {a b : Bool × Bool → ℝ}
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hsum_a : ∑ s : Bool × Bool, a s = 1) (hsum_b : ∑ s : Bool × Bool, b s = 1)
    (t : Bool × Bool) :
    ∑ s : Bool × Bool, rankTwoOptWeight a b (s, t) = b t := by
  simp_rw [rankTwoOptWeight_symm hsum_a hsum_b]
  exact rankTwoOptWeight_fst_sum hb ha hsum_b hsum_a t

private lemma sub_min_eq_max_sub_zero (x y : ℝ) : x - min x y = max (x - y) 0 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

private lemma min_sub_eq_max_neg_sub_zero (x y : ℝ) : y - min x y = max (-(x - y)) 0 := by
  rw [min_comm, sub_min_eq_max_sub_zero]; ring_nf

private lemma abs_add_abs_eq_max (x y : ℝ) : |x| + |y| = max |x + y| |x - y| := by
  refine le_antisymm ?_ (max_le (abs_add_le x y) (abs_sub x y))
  rcases le_total (0 : ℝ) x with hx | hx <;> rcases le_total (0 : ℝ) y with hy | hy
  · calc |x| + |y| = x + y := by rw [abs_of_nonneg hx, abs_of_nonneg hy]
      _ = |x + y| := (abs_of_nonneg (add_nonneg hx hy)).symm
      _ ≤ max |x + y| |x - y| := le_max_left _ _
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]; exact (le_abs_self (x - y)).trans (le_max_right _ _)
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    exact (by have := neg_le_abs (x - y); linarith : -x + y ≤ |x - y|).trans (le_max_right _ _)
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    exact (by have := neg_le_abs (x + y); linarith : -x + -y ≤ |x + y|).trans (le_max_left _ _)

private lemma rankTwo_four_diff_identity (dTT dFF dTF dFT : ℝ)
    (hsum : dTT + dFF + dTF + dFT = 0) :
    let aE := max dTT 0 + max dFF 0
    let aO := max dTF 0 + max dFT 0
    let bE := max (-dTT) 0 + max (-dFF) 0
    let bO := max (-dTF) 0 + max (-dFT) 0
    min aE bO + min aO bE + 2 * max (aE - bO) 0 + 2 * max (aO - bE) 0 =
      max (|dTT + dTF| + |dTT + dFT|) |dTT + dFF| := by
  dsimp only
  have hpm : ∀ x : ℝ, max x 0 + max (-x) 0 = |x| := fun x ↦ by
    rcases le_total 0 x with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]
  have hdiff : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x ↦ by
    rcases le_total 0 x with h | h <;> simp [h]
  set aE := max dTT 0 + max dFF 0
  set aO := max dTF 0 + max dFT 0
  set bE := max (-dTT) 0 + max (-dFF) 0
  set bO := max (-dTF) 0 + max (-dFT) 0
  have haE_bE : aE - bE = dTT + dFF := by
    have := hdiff dTT; have := hdiff dFF; dsimp only [aE, bE]; linarith
  have haO_bO : aO - bO = dTF + dFT := by
    have := hdiff dTF; have := hdiff dFT; dsimp only [aO, bO]; linarith
  have hreduce : min aE bO + min aO bE + 2 * max (aE - bO) 0 + 2 * max (aO - bE) 0 =
      max (aO + bO) (2 * aE + aO - bO) := by
    rcases le_total aE bO with hle | hge
    · have hle' : bE ≤ aO := by linarith
      rw [min_eq_left hle, min_eq_right hle', max_eq_right (sub_nonpos.mpr hle),
        max_eq_left (sub_nonneg.mpr hle'), max_eq_left (by linarith)]; linarith
    · have hge' : aO ≤ bE := by linarith
      rw [min_eq_right hge, min_eq_left hge', max_eq_left (sub_nonneg.mpr hge),
        max_eq_right (sub_nonpos.mpr hge'), max_eq_right (by linarith)]; linarith
  have haObO : aO + bO = |dTF| + |dFT| := by
    have := hpm dTF; have := hpm dFT; dsimp only [aO, bO]; linarith
  have h2aE : 2 * aE + aO - bO = |dTT| + |dFF| := by
    have := hpm dTT; have := hpm dFF; dsimp only [aE, bE] at *; linarith
  rw [hreduce, haObO, h2aE, abs_add_abs_eq_max, abs_add_abs_eq_max]
  have h1 : dTF + dFT = -(dTT + dFF) := by linarith
  have h2 : dTF - dFT = (dTT + dTF) - (dTT + dFT) := by ring
  have h3 : dTT - dFF = (dTT + dTF) + (dTT + dFT) := by linarith
  rw [h1, abs_neg, h2, h3]
  refine le_antisymm
    (max_le (max_le (le_max_right _ _) (le_trans (abs_sub _ _) (le_max_left _ _)))
      (max_le (le_max_right _ _) (le_trans (abs_add_le _ _) (le_max_left _ _))))
    (max_le ?_ (le_trans (le_max_left _ _) (le_max_left _ _)))
  rw [abs_add_abs_eq_max]
  exact max_le (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))

private lemma rankTwoOptWeight_hamming_cost {a b : Bool × Bool → ℝ}
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hsum_a : ∑ s : Bool × Bool, a s = 1) (hsum_b : ∑ s : Bool × Bool, b s = 1) :
    ∑ st : (Bool × Bool) × (Bool × Bool),
      rankTwoOptWeight a b st *
        ((if st.1.1 ≠ st.2.1 then (1 : ℝ) else 0) + (if st.1.2 ≠ st.2.2 then (1 : ℝ) else 0)) =
    max (|(a (true, true) + a (true, false)) - (b (true, true) + b (true, false))| +
          |(b (true, true) + b (false, true)) - (a (true, true) + a (false, true))|)
        (|(a (true, true) + a (false, false)) - (b (true, true) + b (false, false))|) := by
  have _ := ha (true, true); have _ := hb (true, true)
  have hda : ∀ u, 0 ≤ a u - min (a u) (b u) := fun u ↦ sub_nonneg.mpr (min_le_left _ _)
  have hdb : ∀ u, 0 ≤ b u - min (a u) (b u) := fun u ↦ sub_nonneg.mpr (min_le_right _ _)
  have hbal := rankTwo_even_odd_balance hsum_a hsum_b; dsimp only at hbal
  have haE0 := add_nonneg (hda (true, true)) (hda (false, false))
  have haO0 := add_nonneg (hda (true, false)) (hda (false, true))
  have hbE0 := add_nonneg (hdb (true, true)) (hdb (false, false))
  have hbO0 := add_nonneg (hdb (true, false)) (hdb (false, true))
  have hTT : rankTwoIsEvenCell (true, true) = true := rfl
  have hFF : rankTwoIsEvenCell (false, false) = true := rfl
  have hTF : rankTwoIsEvenCell (true, false) = false := rfl
  have hFT : rankTwoIsEvenCell (false, true) = false := rfl
  have hda_db : ∀ s : Bool × Bool,
      (a s - min (a s) (b s)) * (b s - min (a s) (b s)) = 0 := fun s ↦ by
    rcases le_total (a s) (b s) with h | h
    · rw [min_eq_left h, sub_self, zero_mul]
    · rw [min_eq_right h, sub_self, mul_zero]
  have halg :
      let aE := (a (true, true) - min (a (true, true)) (b (true, true))) +
        (a (false, false) - min (a (false, false)) (b (false, false)))
      let aO := (a (true, false) - min (a (true, false)) (b (true, false))) +
        (a (false, true) - min (a (false, true)) (b (false, true)))
      let bE := (b (true, true) - min (a (true, true)) (b (true, true))) +
        (b (false, false) - min (a (false, false)) (b (false, false)))
      let bO := (b (true, false) - min (a (true, false)) (b (true, false))) +
        (b (false, true) - min (a (false, true)) (b (false, true)))
      ∑ st : (Bool × Bool) × (Bool × Bool),
        rankTwoOptWeight a b st *
          ((if st.1.1 ≠ st.2.1 then (1 : ℝ) else 0) + (if st.1.2 ≠ st.2.2 then (1 : ℝ) else 0)) =
      min aE bO * (aE / aE) * (bO / bO) + min aO bE * (aO / aO) * (bE / bE) +
        2 * (max (aE - bO) 0 * (aE / aE) * (bE / bE)) +
        2 * (max (aO - bE) 0 * (aO / aO) * (bO / bO)) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, rankTwoOptWeight,
      Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, ne_eq, not_true_eq_false,
      not_false_eq_true, and_self, and_false, false_and, ↓reduceIte, hTT, hFF, hTF, hFT]
    have h1 := hda_db (true, true); have h2 := hda_db (false, false)
    have h3 := hda_db (true, false); have h4 := hda_db (false, true)
    linear_combination
      2 * (max ((a (true, true) - min (a (true, true)) (b (true, true))) +
          (a (false, false) - min (a (false, false)) (b (false, false))) -
          ((b (true, false) - min (a (true, false)) (b (true, false))) +
            (b (false, true) - min (a (false, true)) (b (false, true))))) 0 *
        ((a (true, true) - min (a (true, true)) (b (true, true))) +
          (a (false, false) - min (a (false, false)) (b (false, false))))⁻¹ *
        ((b (true, true) - min (a (true, true)) (b (true, true))) +
          (b (false, false) - min (a (false, false)) (b (false, false))))⁻¹) * (-h1 - h2) +
      2 * (max ((a (true, false) - min (a (true, false)) (b (true, false))) +
          (a (false, true) - min (a (false, true)) (b (false, true))) -
          ((b (true, true) - min (a (true, true)) (b (true, true))) +
            (b (false, false) - min (a (false, false)) (b (false, false))))) 0 *
        ((a (true, false) - min (a (true, false)) (b (true, false))) +
          (a (false, true) - min (a (false, true)) (b (false, true))))⁻¹ *
        ((b (true, false) - min (a (true, false)) (b (true, false))) +
          (b (false, true) - min (a (false, true)) (b (false, true))))⁻¹) * (-h3 - h4)
  dsimp only at halg
  generalize haE : (a (true, true) - min (a (true, true)) (b (true, true))) +
      (a (false, false) - min (a (false, false)) (b (false, false))) = aE at haE0 hbal halg
  generalize haO : (a (true, false) - min (a (true, false)) (b (true, false))) +
      (a (false, true) - min (a (false, true)) (b (false, true))) = aO at haO0 hbal halg
  generalize hbE : (b (true, true) - min (a (true, true)) (b (true, true))) +
      (b (false, false) - min (a (false, false)) (b (false, false))) = bE at hbE0 hbal halg
  generalize hbO : (b (true, false) - min (a (true, false)) (b (true, false))) +
      (b (false, true) - min (a (false, true)) (b (false, true))) = bO at hbO0 hbal halg
  have hcancel : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      min u v * (u / u) * (v / v) = min u v := fun u v hu hv ↦ by
    rcases eq_or_lt_of_le hu with h1 | h1
    · simp [← h1, min_eq_left hv]
    · rcases eq_or_lt_of_le hv with h2 | h2
      · simp [← h2, min_eq_right hu]
      · rw [div_self (ne_of_gt h1), div_self (ne_of_gt h2), mul_one, mul_one]
  have hcancel_max : ∀ u v w : ℝ, 0 ≤ v → u - v ≤ w →
      max (u - v) 0 * (u / u) * (w / w) = max (u - v) 0 := fun u v w hv hw_ge ↦ by
    rcases le_or_gt u v with hle | hgt
    · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul, zero_mul]
    · rw [div_self (ne_of_gt (lt_of_le_of_lt hv hgt)), div_self (ne_of_gt (by linarith)),
        mul_one, mul_one]
  rw [halg, hcancel aE bO haE0 hbO0, hcancel aO bE haO0 hbE0,
    hcancel_max aE bO bE hbO0 (by linarith), hcancel_max aO bE bO hbE0 (by linarith),
    ← haE, ← haO, ← hbE, ← hbO]
  simp only [sub_min_eq_max_sub_zero, min_sub_eq_max_neg_sub_zero]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum_a hsum_b
  have hid := rankTwo_four_diff_identity
    (a (true, true) - b (true, true)) (a (false, false) - b (false, false))
    (a (true, false) - b (true, false)) (a (false, true) - b (false, true)) (by linarith)
  dsimp only at hid
  rw [abs_sub_comm (b (true, true) + b (false, true)) (a (true, true) + a (false, true))]
  convert hid using 2 <;> ring_nf

/-- **Exact minimum total disagreement for rank-2 cyclic binary systems (`ZMod 2`)**: the minimum
total pairwise disagreement equals `max (sumIsolatedDist) (|c₀ - c₁| / 2)`. -/
theorem cyclicRankTwo_minTotalDisagreement_eq
    (laws : ∀ j : ZMod 2, ProbabilityMeasure (∀ _ : {i : ZMod 2 // cyclicInc 2 i j}, Bool)) :
    (cyclicSystem laws).minTotalDisagreement (cyclicCanonicalPairs laws) =
      max ((cyclicSystem laws).sumIsolatedDist (cyclicCanonicalPairs laws))
        (|cyclicPairCorr laws 0 - cyclicPairCorr laws 1| / 2) := by
  refine le_antisymm ?_ ?_
  · let a := cyclicCell le_rfl laws 0
    let b := cyclicCell le_rfl laws 1
    let b' : Bool × Bool → ℝ := fun t ↦ b (t.2, t.1)
    have ha : ∀ s, 0 ≤ a s := fun _ ↦ measureReal_nonneg
    have hb' : ∀ s, 0 ≤ b' s := fun _ ↦ measureReal_nonneg
    have hsa : ∑ s : Bool × Bool, a s = 1 := sum_cyclicCell le_rfl laws 0
    have hsb' : ∑ s : Bool × Bool, b' s = 1 := by
      have hswap : Function.Bijective (fun t : Bool × Bool ↦ (t.2, t.1)) :=
        ⟨fun _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1,
         fun t ↦ ⟨(t.2, t.1), rfl⟩⟩
      exact (Fintype.sum_bijective _ hswap _ _ fun _ ↦ rfl).trans (sum_cyclicCell le_rfl laws 1)
    let w : (Bool × Bool) × (Bool × Bool) → ℝ :=
      fun st ↦ rankTwoOptWeight a b' (st.1, (st.2.2, st.2.1))
    have hw0 : ∀ st, 0 ≤ w st := fun st ↦ rankTwoOptWeight_nonneg ha hb' _
    have hwsum : ∑ st : (Bool × Bool) × (Bool × Bool), w st = 1 := by
      rw [Fintype.sum_prod_type]
      have hswap : Function.Bijective (fun t : Bool × Bool ↦ (t.2, t.1)) :=
        ⟨fun _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1,
         fun t ↦ ⟨(t.2, t.1), rfl⟩⟩
      have hrow : ∀ s : Bool × Bool, ∑ t : Bool × Bool, w (s, t) = a s := fun s ↦
        (Fintype.sum_bijective _ hswap _ _ fun _ ↦ rfl).trans
          (rankTwoOptWeight_fst_sum ha hb' hsa hsb' s)
      simp_rw [hrow]; exact hsa
    let toVar : (Bool × Bool) × (Bool × Bool) → ∀ _ : (cyclicSystem laws).VarIndex, Bool :=
      fun st idx ↦
        if h0 : idx.1.2 = 0 then
          cyclicCtxEmbed le_rfl 0 st.1 ⟨idx.1.1, by simpa [h0] using idx.2⟩
        else
          have h1 : idx.1.2 = 1 := zmod_two_eq_one_of_ne_zero h0
          cyclicCtxEmbed le_rfl 1 st.2 ⟨idx.1.1, by simpa [h1] using idx.2⟩
    have hmarg : ∀ (c : ZMod 2) (y : CyclicCtxSpace 2 c),
        ((finProbMeasure w hw0 hwsum).map
          (((cyclicSystem laws).contextProj c) ∘ toVar)).toMeasure.real {y} =
          (laws c : Measure _).real {y} := by
      classical
      intro c y
      change ((finProbMeasure w hw0 hwsum).map
        (((cyclicSystem laws).contextProj c) ∘ toVar : _ → CyclicCtxSpace 2 c) :
        Measure (CyclicCtxSpace 2 c)).real {y} = _
      rw [finProbMeasure_map_real_singleton]
      rcases eq_or_ne c 0 with rfl | hc
      · let s0 : Bool × Bool := (y ⟨0, cyclicInc_self 2 0⟩, y ⟨0 + 1, cyclicInc_succ_self 2 0⟩)
        have hiff : ∀ st : (Bool × Bool) × (Bool × Bool),
            (((cyclicSystem laws).contextProj 0 ∘ toVar : _ → CyclicCtxSpace 2 0) st = y) ↔
              st.1 = s0 := by
          intro ⟨s, t⟩
          refine ⟨fun h ↦ ?_, fun h ↦ funext fun q ↦ ?_⟩
          · have h' (q : {i : ZMod 2 // cyclicInc 2 i 0}) :
                toVar (s, t) ⟨(q.1, 0), q.2⟩ = y q :=
              (ContentContextFamily.contextProj_apply (cyclicSystem laws) 0
                (toVar (s, t)) q).symm.trans (congrFun h q)
            have h0 := h' ⟨0, cyclicInc_self 2 0⟩
            have h1 := h' ⟨0 + 1, cyclicInc_succ_self 2 0⟩
            simp only [toVar, ↓reduceDIte, cyclicCtxEmbed_self, cyclicCtxEmbed_succ] at h0 h1
            exact Prod.ext h0 h1
          · subst h
            refine (ContentContextFamily.contextProj_apply (cyclicSystem laws) 0
              (toVar (s0, t)) q).trans ?_
            simp only [toVar, ↓reduceDIte]
            exact congrFun (cyclicCtxEmbed_surj le_rfl 0 y) q
        have hsum_eq :
            (∑ x : (Bool × Bool) × (Bool × Bool),
              w x * if ((cyclicSystem laws).contextProj 0 ∘ toVar : _ → CyclicCtxSpace 2 0) x = y
                then 1 else 0) =
            ∑ x : (Bool × Bool) × (Bool × Bool), w x * if x.1 = s0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x.1 = s0
          · have hy' := (hiff x).mpr hx; simp [hx, hy']
          · have hy' := mt (hiff x).mp hx; simp [hx, hy']
        rw [hsum_eq, Fintype.sum_prod_type, Finset.sum_eq_single s0]
        · simp only [↓reduceIte, mul_one]
          have hswap : Function.Bijective (fun t : Bool × Bool ↦ (t.2, t.1)) :=
            ⟨fun _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1,
             fun t ↦ ⟨(t.2, t.1), rfl⟩⟩
          rw [(Fintype.sum_bijective _ hswap _ _ fun _ ↦ rfl).trans
            (rankTwoOptWeight_fst_sum ha hb' hsa hsb' s0)]
          dsimp only [a, cyclicCell]; rw [cyclicCtxEmbed_surj le_rfl 0 y]
        · intro s _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ s0) hmem
      · obtain rfl := zmod_two_eq_one_of_ne_zero hc
        let s1 : Bool × Bool := (y ⟨1, cyclicInc_self 2 1⟩, y ⟨1 + 1, cyclicInc_succ_self 2 1⟩)
        have hiff : ∀ st : (Bool × Bool) × (Bool × Bool),
            (((cyclicSystem laws).contextProj 1 ∘ toVar : _ → CyclicCtxSpace 2 1) st = y) ↔
              st.2 = s1 := by
          intro ⟨s, t⟩
          refine ⟨fun h ↦ ?_, fun h ↦ funext fun q ↦ ?_⟩
          · have h' (q : {i : ZMod 2 // cyclicInc 2 i 1}) :
                toVar (s, t) ⟨(q.1, 1), q.2⟩ = y q :=
              (ContentContextFamily.contextProj_apply (cyclicSystem laws) 1
                (toVar (s, t)) q).symm.trans (congrFun h q)
            have h10 : (1 : ZMod 2) ≠ 0 := by decide
            have h0 := h' ⟨1, cyclicInc_self 2 1⟩
            have h1 := h' ⟨1 + 1, cyclicInc_succ_self 2 1⟩
            simp only [toVar, h10, ↓reduceDIte, cyclicCtxEmbed_self, cyclicCtxEmbed_succ] at h0 h1
            exact Prod.ext h0 h1
          · subst h
            have h10 : (1 : ZMod 2) ≠ 0 := by decide
            refine (ContentContextFamily.contextProj_apply (cyclicSystem laws) 1
              (toVar (s, s1)) q).trans ?_
            simp only [toVar, h10, ↓reduceDIte]
            exact congrFun (cyclicCtxEmbed_surj le_rfl 1 y) q
        have hsum_eq :
            (∑ x : (Bool × Bool) × (Bool × Bool),
              w x * if ((cyclicSystem laws).contextProj 1 ∘ toVar : _ → CyclicCtxSpace 2 1) x = y
                then 1 else 0) =
            ∑ x : (Bool × Bool) × (Bool × Bool), w x * if x.2 = s1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x.2 = s1
          · have hy' := (hiff x).mpr hx; simp [hx, hy']
          · have hy' := mt (hiff x).mp hx; simp [hx, hy']
        rw [hsum_eq, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single s1]
        · simp only [↓reduceIte, mul_one]
          rw [rankTwoOptWeight_snd_sum ha hb' hsa hsb' (s1.2, s1.1)]
          dsimp only [b', b, cyclicCell]; rw [cyclicCtxEmbed_surj le_rfl 1 y]
        · intro t _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ s1) hmem
    let π := cyclic_familyCoupling_of_fin laws (finProbMeasure w hw0 hwsum) toVar hmarg
    have hd0 : (cyclicSystem laws).pairDisagreement π 0 0 (0 - 1)
        (cyclicInc_self 2 0) (cyclicInc_self_sub_one 2 0) =
        ∑ x, w x * (if toVar x ⟨(0, 0), cyclicInc_self 2 0⟩ ≠
          toVar x ⟨(0, 0 - 1), cyclicInc_self_sub_one 2 0⟩ then (1 : ℝ) else 0) :=
      cyclic_pairDisagreement_of_fin laws w hw0 hwsum toVar hmarg
        0 0 (0 - 1) (cyclicInc_self 2 0) (cyclicInc_self_sub_one 2 0)
    have hd1 : (cyclicSystem laws).pairDisagreement π 1 1 (1 - 1)
        (cyclicInc_self 2 1) (cyclicInc_self_sub_one 2 1) =
        ∑ x, w x * (if toVar x ⟨(1, 1), cyclicInc_self 2 1⟩ ≠
          toVar x ⟨(1, 1 - 1), cyclicInc_self_sub_one 2 1⟩ then (1 : ℝ) else 0) :=
      cyclic_pairDisagreement_of_fin laws w hw0 hwsum toVar hmarg
        1 1 (1 - 1) (cyclicInc_self 2 1) (cyclicInc_self_sub_one 2 1)
    have htot : (cyclicSystem laws).totalPairDisagreement (cyclicCanonicalPairs laws) π =
        max ((cyclicSystem laws).sumIsolatedDist (cyclicCanonicalPairs laws))
          (|cyclicPairCorr laws 0 - cyclicPairCorr laws 1| / 2) := by
      rw [ContentContextFamily.totalPairDisagreement_def, zmod_two_sum,
        rankTwo_sumIsolatedDist_eq, rankTwo_corrDiff_div_two_eq]
      dsimp only [cyclicCanonicalPairs]
      have hcost := rankTwoOptWeight_hamming_cost ha hb' hsa hsb'
      dsimp only [b', a, b] at hcost
      rw [← hcost, hd0, hd1, ← Finset.sum_add_distrib]
      have hbij : Function.Bijective
          (fun st : (Bool × Bool) × (Bool × Bool) ↦ (st.1, (st.2.2, st.2.1))) :=
        ⟨fun _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).1
           (Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
             (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1),
         fun st ↦ ⟨(st.1, (st.2.2, st.2.1)), rfl⟩⟩
      refine Fintype.sum_bijective _ hbij _ _ fun st ↦ ?_
      have h0 : toVar st ⟨(0, 0), cyclicInc_self 2 0⟩ = st.1.1 := by
        simp [toVar, cyclicCtxEmbed_self]
      have h0' : toVar st ⟨(0, 0 - 1), cyclicInc_self_sub_one 2 0⟩ = st.2.2 := by
        have h0eq : (⟨0, cyclicInc_self_sub_one 2 0⟩ : {i : ZMod 2 // cyclicInc 2 i 1}) =
            ⟨1 + 1, cyclicInc_succ_self 2 1⟩ := rfl
        simp [toVar, h0eq, cyclicCtxEmbed_succ]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h1 : toVar st ⟨(1, 1), cyclicInc_self 2 1⟩ = st.2.1 := by
        simp [toVar, h10, cyclicCtxEmbed_self]
      have h1' : toVar st ⟨(1, 1 - 1), cyclicInc_self_sub_one 2 1⟩ = st.1.2 := by
        simp only [toVar, sub_self, ↓reduceDIte]
        exact cyclicCtxEmbed_succ le_rfl 0 st.1
      rw [h0, h0', h1, h1']; dsimp only [w, b', b]
      by_cases h12 : st.1.2 = st.2.1 <;> by_cases h02 : st.1.1 = st.2.2 <;>
        simp [h12, h02, Ne.symm] <;> ring
    exact ((cyclicSystem laws).minTotalDisagreement_le (cyclicCanonicalPairs laws) π).trans_eq htot
  · refine max_le ((cyclicSystem laws).sumIsolatedDist_le_minTotalDisagreement
        (cyclicCanonicalPairs laws)) ?_
    let γ : ZMod 2 → ℤ := fun j ↦ if j = 0 then 1 else -1
    have hγ : IsOddParitySign γ := ⟨fun j ↦ by dsimp only [γ]; split_ifs <;> simp, by decide⟩
    have hsum : oddParitySignedSum laws γ = cyclicPairCorr laws 0 - cyclicPairCorr laws 1 := by
      rw [oddParitySignedSum_def, zmod_two_sum]; simp [γ]; ring
    let γ' : ZMod 2 → ℤ := fun j ↦ if j = 0 then -1 else 1
    have hγ' : IsOddParitySign γ' := ⟨fun j ↦ by dsimp only [γ']; split_ifs <;> simp, by decide⟩
    have hsum' : oddParitySignedSum laws γ' = cyclicPairCorr laws 1 - cyclicPairCorr laws 0 := by
      rw [oddParitySignedSum_def, zmod_two_sum]; simp [γ']; ring
    have hge1 := two_mul_contextualityDegree_cyclic_ge (n := 2) le_rfl laws γ hγ
    have hge2 := two_mul_contextualityDegree_cyclic_ge (n := 2) le_rfl laws γ' hγ'
    rw [ContentContextFamily.contextualityDegree_def,
      cyclicShiftIndex_eq_two_mul_sumIsolatedDist laws, hsum] at hge1
    rw [ContentContextFamily.contextualityDegree_def,
      cyclicShiftIndex_eq_two_mul_sumIsolatedDist laws, hsum'] at hge2
    norm_num at hge1 hge2
    rcases le_total 0 (cyclicPairCorr laws 0 - cyclicPairCorr laws 1) with hpos | hneg
    · rw [abs_of_nonneg hpos]; linarith
    · rw [abs_of_nonpos hneg]; linarith

/-- **Exact contextuality degree for rank-2 cyclic binary systems (`ZMod 2`)**:
`contextualityDegree = max 0 ((|c₀ - c₁| - cyclicShiftIndex laws) / 2)`. -/
theorem cyclicRankTwo_contextualityDegree_eq
    (laws : ∀ j : ZMod 2, ProbabilityMeasure (∀ _ : {i : ZMod 2 // cyclicInc 2 i j}, Bool)) :
    (cyclicSystem laws).contextualityDegree (cyclicCanonicalPairs laws) =
      max 0 ((|cyclicPairCorr laws 0 - cyclicPairCorr laws 1| - cyclicShiftIndex laws) / 2) := by
  rw [ContentContextFamily.contextualityDegree_def, cyclicRankTwo_minTotalDisagreement_eq]
  have hshift := cyclicShiftIndex_eq_two_mul_sumIsolatedDist laws
  rcases le_total ((cyclicSystem laws).sumIsolatedDist (cyclicCanonicalPairs laws))
      (|cyclicPairCorr laws 0 - cyclicPairCorr laws 1| / 2) with hle | hge
  · rw [max_eq_right hle, max_eq_right (by linarith)]; linarith
  · rw [max_eq_left hge, sub_self, max_eq_left (by linarith)]

/-- **Exact contextuality criterion for rank-2 cyclic binary systems (`ZMod 2`)**: a rank-2 cyclic
binary system is contextual if and only if
`cyclicShiftIndex laws < |cyclicPairCorr laws 0 - cyclicPairCorr laws 1|`. -/
theorem cyclicRankTwo_isContextual_iff
    (laws : ∀ j : ZMod 2, ProbabilityMeasure (∀ _ : {i : ZMod 2 // cyclicInc 2 i j}, Bool)) :
    (cyclicSystem laws).IsContextual ↔
      cyclicShiftIndex laws < |cyclicPairCorr laws 0 - cyclicPairCorr laws 1| := by
  rw [cyclic_isContextual_iff_contextualityDegree_pos (n := 2) le_rfl laws,
    cyclicRankTwo_contextualityDegree_eq]
  constructor
  · intro hpos; by_contra hle; push Not at hle; rw [max_eq_left (by linarith)] at hpos
    exact lt_irrefl 0 hpos
  · intro hlt; rw [max_eq_right (by linarith)]; linarith

end RankTwoExact

end ProbabilityTheory
