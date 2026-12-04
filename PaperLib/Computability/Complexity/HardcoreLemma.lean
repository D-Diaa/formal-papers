/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.SaddlePoint
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Computability.Circuit.Defs.Basic
public import PaperLib.Computability.Circuit.Grafting
public import PaperLib.Computability.Circuit.Monotone
public import PaperLib.Computability.Circuit.ShannonCount

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sion

/-!
# Impagliazzo's Hard-Core Distribution Lemma

This module formalizes Impagliazzo's Hard-Core Distribution Lemma (Impagliazzo 1995; Arora and
Barak 2009, Chapter 19) for straight-line De Morgan Boolean circuits (`BooleanCircuit.Circuit`)
over arbitrary finite input alphabets `α`:

1. **Dense measures and circuit hardness**: `IsDenseMeasure`, `measureExpect`, `measureAgreement`,
   `normalizedPMF`, `IsHardOnMeasure`, and `IsAverageCaseHard`, including exact-density rescaling
   (`IsDenseMeasure.scale_to_exact`) and combinatorial counting equivalences.
2. **Finite bilinear minimax on exact-density measures**: `denseMeasureSet`, `probSimplexSet`,
   saddle-point existence via `Sion.exists_isSaddlePointOn`, and the circuit-hardness minimax
   dichotomy (`hardcore_minimax_dichotomy`).
3. **Majority circuit grafting and weighted Hoeffding concentration**: `majorityCircuit` built by
   grafting onto `BooleanCircuit.thresholdNetwork` via `BooleanCircuit.Circuit.bindInputs`, exact
   gate-count and odd-majority evaluation laws, and the weighted finite Bernoulli Hoeffding bound
   (`weightedBernoulli_hoeffding_le`).
4. **Hard-core lemma and quantitative corollaries**: `impagliazzo_hardcore_measure`, the
   logarithmic-factor bound `impagliazzo_hardcore_measure_inv_log`, the explicit
   `Ω(ε^2 δ^2 S)` corollary `impagliazzo_hardcore_measure_omega`, and non-degenerate finite
   witnesses on `Fin 2 → Bool`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Complexity.IsDenseMeasure`: $\delta$-dense bounded weight functions on `α → Bool`.
- `PaperLib.Complexity.measureExpect`, `PaperLib.Complexity.measureAgreement`,
  `PaperLib.Complexity.normalizedPMF`: conditional expectation, circuit agreement, and induced
  probability mass function.
- `PaperLib.Complexity.IsHardOnMeasure`, `PaperLib.Complexity.IsAverageCaseHard`: circuit
  hardness relative to a measure and average-case hardness under the uniform measure.
- `PaperLib.Complexity.denseMeasureSet`, `PaperLib.Complexity.probSimplexSet`: exact-density
  measure polytope and finite probability simplex.
- `PaperLib.Complexity.majorityCircuit`: majority circuit obtained by grafting onto
  `BooleanCircuit.thresholdNetwork`.

## Main results

- `PaperLib.Complexity.IsDenseMeasure.scale_to_exact`: exact-mass rescaling preserving conditional
  expectation.
- `PaperLib.Complexity.exists_isSaddlePointOn_denseMeasureSet`,
  `PaperLib.Complexity.minimax_dichotomy_denseMeasureSet`,
  `PaperLib.Complexity.hardcore_minimax_dichotomy`: finite bilinear von Neumann minimax theorem
  and hardness dichotomy.
- `PaperLib.Complexity.size_majorityCircuit_le`, `PaperLib.Complexity.eval_majorityCircuit_ne_iff`,
  `PaperLib.Complexity.weightedBernoulli_hoeffding_le`: majority circuit bounds and weighted
  finite Bernoulli Hoeffding concentration.
- `PaperLib.Complexity.impagliazzo_hardcore_measure`,
  `PaperLib.Complexity.impagliazzo_hardcore_measure_inv_log`,
  `PaperLib.Complexity.impagliazzo_hardcore_measure_omega`: Impagliazzo's Hard-Core Distribution
  Lemma in constructive, inverse-logarithmic, and $\Omega(\varepsilon^2 \delta^2 S)$ forms.

## References

- R. Impagliazzo, "Hard-core distributions for somewhat hard problems", *Proceedings of the 36th
  Annual Symposium on Foundations of Computer Science (FOCS 1995)*, IEEE, 1995, pp. 538–545.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Chapter 19, ISBN 978-0-521-42426-4, doi:10.1017/CBO9780511804090, Zbl 1193.68112.

## Tags

Impagliazzo, hard-core lemma, average-case hardness, Boolean circuits, minimax theorem, Hoeffding
-/

public section

open scoped BigOperators ENNReal NNReal

namespace PaperLib.Complexity

/-! ### 1. Dense Measures, Conditional Expectation, and Circuit Hardness -/

section DenseMeasure

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A weight function `μ : (α → Bool) → ℝ` is a `δ`-dense measure if `0 ≤ μ x ≤ 1` for every
`x` and `δ * |(α → Bool)| ≤ ∑ x, μ x`. -/
@[expose]
def IsDenseMeasure (δ : ℝ) (μ : (α → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x ∧ μ x ≤ 1) ∧ δ * (Fintype.card (α → Bool) : ℝ) ≤ ∑ x, μ x

/-- Definitional unfolding of `IsDenseMeasure`. -/
theorem isDenseMeasure_def (δ : ℝ) (μ : (α → Bool) → ℝ) :
    IsDenseMeasure δ μ =
      ((∀ x, 0 ≤ μ x ∧ μ x ≤ 1) ∧ δ * (Fintype.card (α → Bool) : ℝ) ≤ ∑ x, μ x) :=
  rfl

/-- Logical equivalence unfolding `IsDenseMeasure`. -/
theorem isDenseMeasure_iff {δ : ℝ} {μ : (α → Bool) → ℝ} :
    IsDenseMeasure δ μ ↔
      ((∀ x, 0 ≤ μ x ∧ μ x ≤ 1) ∧ δ * (Fintype.card (α → Bool) : ℝ) ≤ ∑ x, μ x) :=
  Iff.rfl

/-- Every coordinate of a `δ`-dense measure is nonnegative. -/
theorem IsDenseMeasure.nonneg {δ : ℝ} {μ : (α → Bool) → ℝ} (hμ : IsDenseMeasure δ μ)
    (x : α → Bool) : 0 ≤ μ x :=
  (hμ.left x).left

/-- Every coordinate of a `δ`-dense measure is at most `1`. -/
theorem IsDenseMeasure.le_one {δ : ℝ} {μ : (α → Bool) → ℝ} (hμ : IsDenseMeasure δ μ)
    (x : α → Bool) : μ x ≤ 1 :=
  (hμ.left x).right

/-- The total weight of a `δ`-dense measure is at least `δ * |(α → Bool)|`. -/
theorem IsDenseMeasure.sum_ge {δ : ℝ} {μ : (α → Bool) → ℝ} (hμ : IsDenseMeasure δ μ) :
    δ * (Fintype.card (α → Bool) : ℝ) ≤ ∑ x, μ x :=
  hμ.right

/-- The density parameter `δ` of any `δ`-dense measure satisfies `δ ≤ 1`. -/
theorem IsDenseMeasure.le_one_param {δ : ℝ} {μ : (α → Bool) → ℝ}
    (hμ : IsDenseMeasure δ μ) : δ ≤ 1 := by
  have hcard : (0 : ℝ) < (Fintype.card (α → Bool) : ℝ) := by positivity
  have hsum : ∑ x : α → Bool, μ x ≤ (Fintype.card (α → Bool) : ℝ) := by
    calc ∑ x : α → Bool, μ x
        ≤ ∑ _x : α → Bool, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ hμ.le_one x
      _ = (Fintype.card (α → Bool) : ℝ) := by simp
  nlinarith [hμ.sum_ge]

/-- If `0 < δ`, any `δ`-dense measure has strictly positive total mass. -/
theorem IsDenseMeasure.sum_pos {δ : ℝ} {μ : (α → Bool) → ℝ}
    (hμ : IsDenseMeasure δ μ) (hδ : 0 < δ) : 0 < ∑ x, μ x := by
  have hcard : (0 : ℝ) < (Fintype.card (α → Bool) : ℝ) := by positivity
  exact lt_of_lt_of_le (mul_pos hδ hcard) hμ.sum_ge

/-- For `0 ≤ δ ≤ 1`, the uniform weight `fun _ ↦ δ` is a `δ`-dense measure. -/
theorem isDenseMeasure_uniform {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsDenseMeasure δ (fun _ : α → Bool ↦ δ) := by
  refine ⟨fun _ ↦ ⟨hδ0, hδ1⟩, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, le_refl]

/-- For `δ ≤ 1`, the constant weight `fun _ ↦ 1` is a `δ`-dense measure. -/
theorem isDenseMeasure_one {δ : ℝ} (hδ1 : δ ≤ 1) :
    IsDenseMeasure δ (fun _ : α → Bool ↦ 1) := by
  refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
  have hcard : (0 : ℝ) ≤ (Fintype.card (α → Bool) : ℝ) := by positivity
  calc δ * (Fintype.card (α → Bool) : ℝ)
      ≤ 1 * (Fintype.card (α → Bool) : ℝ) := mul_le_mul_of_nonneg_right hδ1 hcard
    _ = ∑ _x : α → Bool, (1 : ℝ) := by simp

/-- Normalized expectation of `g : (α → Bool) → ℝ` with respect to weight function `μ`. -/
@[expose]
noncomputable def measureExpect (μ : (α → Bool) → ℝ) (g : (α → Bool) → ℝ) : ℝ :=
  (∑ x, μ x * g x) / (∑ x, μ x)

/-- Definitional unfolding of `measureExpect`. -/
theorem measureExpect_def (μ : (α → Bool) → ℝ) (g : (α → Bool) → ℝ) :
    measureExpect μ g = (∑ x, μ x * g x) / (∑ x, μ x) := rfl

/-- Pointwise monotonicity of `measureExpect` for nonnegative weights `μ`. -/
@[gcongr]
theorem measureExpect_mono {μ g₁ g₂ : (α → Bool) → ℝ}
    (hnn : ∀ x, 0 ≤ μ x) (hg : ∀ x, g₁ x ≤ g₂ x) :
    measureExpect μ g₁ ≤ measureExpect μ g₂ := by
  rw [measureExpect_def, measureExpect_def]
  have hsum_nn : 0 ≤ ∑ x, μ x := Finset.sum_nonneg fun x _ ↦ hnn x
  refine div_le_div_of_nonneg_right ?_ hsum_nn
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hg x) (hnn x)

/-- Normalized agreement of circuit `C` with Boolean function `f` under weight function `μ`. -/
@[expose]
noncomputable def measureAgreement (C : BooleanCircuit.Circuit α) (f : (α → Bool) → Bool)
    (μ : (α → Bool) → ℝ) : ℝ :=
  measureExpect μ (fun x ↦ if C.eval x = f x then 1 else 0)

/-- Definitional unfolding of `measureAgreement`. -/
theorem measureAgreement_def (C : BooleanCircuit.Circuit α) (f : (α → Bool) → Bool)
    (μ : (α → Bool) → ℝ) :
    measureAgreement C f μ =
      (∑ x, μ x * (if C.eval x = f x then 1 else 0)) / (∑ x, μ x) := rfl

/-- Scaling a `δ`-dense measure (`0 < δ`) down to exact total mass `δ * |(α → Bool)|` preserves
`IsDenseMeasure` and all normalized expectations `measureExpect`. -/
theorem IsDenseMeasure.scale_to_exact {δ : ℝ} {μ : (α → Bool) → ℝ}
    (hμ : IsDenseMeasure δ μ) (hδ : 0 < δ) :
    ∃ μ' : (α → Bool) → ℝ,
      IsDenseMeasure δ μ' ∧
      ∑ x, μ' x = δ * (Fintype.card (α → Bool) : ℝ) ∧
      ∀ g : (α → Bool) → ℝ, measureExpect μ' g = measureExpect μ g := by
  have hSpos : 0 < ∑ x, μ x := hμ.sum_pos hδ
  have hcard : (0 : ℝ) < (Fintype.card (α → Bool) : ℝ) := by positivity
  let Sμ : ℝ := ∑ x, μ x
  let c : ℝ := (δ * (Fintype.card (α → Bool) : ℝ)) / Sμ
  have hc0 : 0 < c := div_pos (mul_pos hδ hcard) hSpos
  have hc1 : c ≤ 1 := (div_le_one hSpos).mpr hμ.sum_ge
  have htot : ∑ x, c * μ x = δ * (Fintype.card (α → Bool) : ℝ) := by
    rw [← Finset.mul_sum]
    dsimp only [c, Sμ]
    field_simp [hSpos.ne']
  refine ⟨fun x ↦ c * μ x, ⟨fun x ↦ ⟨mul_nonneg hc0.le (hμ.nonneg x), ?_⟩, htot.ge⟩, htot, ?_⟩
  · calc c * μ x ≤ 1 * 1 := mul_le_mul hc1 (hμ.le_one x) (hμ.nonneg x) zero_le_one
      _ = 1 := one_mul 1
  · intro g
    simp only [measureExpect_def, ← Finset.mul_sum, mul_assoc]
    field_simp [hc0.ne', hSpos.ne']

/-- Probability mass function on `α → Bool` induced by normalizing a nonnegative weight function `μ`
with strictly positive total mass `0 < ∑ x, μ x`. -/
@[expose]
noncomputable def normalizedPMF (μ : (α → Bool) → ℝ) (hnn : ∀ x, 0 ≤ μ x)
    (hpos : 0 < ∑ x, μ x) : PMF (α → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (μ x / ∑ y, μ y))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg (hnn x) hpos.le)]
      have hsum : ∑ x : α → Bool, μ x / ∑ y, μ y = 1 := by
        rw [← Finset.sum_div, div_self hpos.ne']
      rw [hsum, ENNReal.ofReal_one])

/-- Pointwise `ENNReal` mass formula for `normalizedPMF`. -/
theorem normalizedPMF_apply (μ : (α → Bool) → ℝ) (hnn : ∀ x, 0 ≤ μ x)
    (hpos : 0 < ∑ x, μ x) (x : α → Bool) :
    normalizedPMF μ hnn hpos x = ENNReal.ofReal (μ x / ∑ y, μ y) := rfl

/-- Pointwise mass formula for `normalizedPMF`. -/
theorem toReal_normalizedPMF_apply (μ : (α → Bool) → ℝ) (hnn : ∀ x, 0 ≤ μ x)
    (hpos : 0 < ∑ x, μ x) (x : α → Bool) :
    (normalizedPMF μ hnn hpos x).toReal = μ x / ∑ y, μ y := by
  simp only [normalizedPMF_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (hnn x) hpos.le)

/-- `measureAgreement C f μ` equals the agreement probability under `normalizedPMF`. -/
theorem measureAgreement_eq_pmf (C : BooleanCircuit.Circuit α) (f : (α → Bool) → Bool)
    (μ : (α → Bool) → ℝ) (hnn : ∀ x, 0 ≤ μ x) (hpos : 0 < ∑ x, μ x) :
    measureAgreement C f μ =
      ((normalizedPMF μ hnn hpos).bind
        (fun x ↦ PMF.pure (decide (C.eval x = f x))) true).toReal := by
  classical
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · rw [measureAgreement_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_mul, toReal_normalizedPMF_apply]
    by_cases hx : C.eval x = f x <;> simp [PMF.pure_apply, hx]
  · exact fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- A Boolean function `f : (α → Bool) → Bool` is `(μ, γ, S)`-hard (`IsHardOnMeasure`) if every
straight-line De Morgan circuit `C` of gate size at most `S` satisfies
`∑ x, μ x * (if C.eval x = f x then 1 else 0) ≤ γ * ∑ x, μ x`. -/
@[expose]
def IsHardOnMeasure (f : (α → Bool) → Bool) (μ : (α → Bool) → ℝ) (γ : ℝ) (S : ℕ) : Prop :=
  ∀ C : BooleanCircuit.Circuit α,
    C.size ≤ S → ∑ x, μ x * (if C.eval x = f x then 1 else 0) ≤ γ * ∑ x, μ x

/-- Definitional unfolding of `IsHardOnMeasure`. -/
theorem isHardOnMeasure_def (f : (α → Bool) → Bool) (μ : (α → Bool) → ℝ) (γ : ℝ) (S : ℕ) :
    IsHardOnMeasure f μ γ S =
      (∀ C : BooleanCircuit.Circuit α,
        C.size ≤ S → ∑ x, μ x * (if C.eval x = f x then 1 else 0) ≤ γ * ∑ x, μ x) :=
  rfl

/-- Logical equivalence unfolding `IsHardOnMeasure`. -/
theorem isHardOnMeasure_iff {f : (α → Bool) → Bool} {μ : (α → Bool) → ℝ} {γ : ℝ} {S : ℕ} :
    IsHardOnMeasure f μ γ S ↔
      (∀ C : BooleanCircuit.Circuit α,
        C.size ≤ S → ∑ x, μ x * (if C.eval x = f x then 1 else 0) ≤ γ * ∑ x, μ x) :=
  Iff.rfl

/-- Downward monotonicity of `IsHardOnMeasure` in the circuit size bound `S`. -/
theorem IsHardOnMeasure.mono_size {f : (α → Bool) → Bool} {μ : (α → Bool) → ℝ} {γ : ℝ}
    {S S' : ℕ} (h : IsHardOnMeasure f μ γ S) (hSS' : S' ≤ S) :
    IsHardOnMeasure f μ γ S' :=
  fun C hC ↦ h C (le_trans hC hSS')

/-- Upward monotonicity of `IsHardOnMeasure` in the agreement threshold `γ` when `0 ≤ ∑ x, μ x`. -/
theorem IsHardOnMeasure.mono_gamma {f : (α → Bool) → Bool} {μ : (α → Bool) → ℝ} {γ γ' : ℝ}
    {S : ℕ} (h : IsHardOnMeasure f μ γ S) (hγγ' : γ ≤ γ') (hsum : 0 ≤ ∑ x, μ x) :
    IsHardOnMeasure f μ γ' S :=
  fun C hC ↦ le_trans (h C hC) (mul_le_mul_of_nonneg_right hγγ' hsum)

/-- Normalized `measureAgreement` characterization of `IsHardOnMeasure` when `0 < ∑ x, μ x`. -/
theorem isHardOnMeasure_iff_measureAgreement {f : (α → Bool) → Bool} {μ : (α → Bool) → ℝ}
    {γ : ℝ} {S : ℕ} (hpos : 0 < ∑ x, μ x) :
    IsHardOnMeasure f μ γ S ↔
      ∀ C : BooleanCircuit.Circuit α, C.size ≤ S → measureAgreement C f μ ≤ γ := by
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · rw [measureAgreement_def, div_le_iff₀ hpos]
    exact h C hC
  · have h' := h C hC
    rw [measureAgreement_def, div_le_iff₀ hpos] at h'
    exact h'

/-- `PMF` characterization of `IsHardOnMeasure` under `normalizedPMF`. -/
theorem isHardOnMeasure_iff_pmf {f : (α → Bool) → Bool} {μ : (α → Bool) → ℝ}
    {γ : ℝ} {S : ℕ} (hnn : ∀ x, 0 ≤ μ x) (hpos : 0 < ∑ x, μ x) :
    IsHardOnMeasure f μ γ S ↔
      ∀ C : BooleanCircuit.Circuit α, C.size ≤ S →
        ((normalizedPMF μ hnn hpos).bind
          (fun x ↦ PMF.pure (decide (C.eval x = f x))) true).toReal ≤ γ := by
  rw [isHardOnMeasure_iff_measureAgreement hpos]
  refine forall₂_congr fun C _ ↦ ?_
  rw [measureAgreement_eq_pmf C f μ hnn hpos]

/-- `f : (α → Bool) → Bool` is `(γ, S)`-average-case hard (`IsAverageCaseHard`) if it is
`((fun _ ↦ 1), γ, S)`-hard under the uniform weight on `α → Bool`. -/
@[expose]
def IsAverageCaseHard (f : (α → Bool) → Bool) (γ : ℝ) (S : ℕ) : Prop :=
  IsHardOnMeasure f (fun _ ↦ 1) γ S

/-- Definitional unfolding of `IsAverageCaseHard`. -/
theorem isAverageCaseHard_def (f : (α → Bool) → Bool) (γ : ℝ) (S : ℕ) :
    IsAverageCaseHard f γ S = IsHardOnMeasure f (fun _ ↦ 1) γ S := rfl

/-- Logical equivalence unfolding `IsAverageCaseHard`. -/
theorem isAverageCaseHard_iff {f : (α → Bool) → Bool} {γ : ℝ} {S : ℕ} :
    IsAverageCaseHard f γ S ↔ IsHardOnMeasure f (fun _ ↦ 1) γ S := Iff.rfl

/-- Cardinality characterization of `IsAverageCaseHard`. -/
theorem isAverageCaseHard_iff_card {f : (α → Bool) → Bool} {γ : ℝ} {S : ℕ} :
    IsAverageCaseHard f γ S ↔
      ∀ C : BooleanCircuit.Circuit α, C.size ≤ S →
        ((Finset.univ.filter (fun x : α → Bool ↦ C.eval x = f x)).card : ℝ) ≤
          γ * (Fintype.card (α → Bool) : ℝ) := by
  simp only [IsAverageCaseHard, IsHardOnMeasure, one_mul, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Error-count characterization of `(1 - δ)`-average-case hardness: every circuit of size at most
`S` disagrees with `f` on at least `δ * |(α → Bool)|` inputs. -/
theorem isAverageCaseHard_one_sub_iff_card_ne {f : (α → Bool) → Bool} {δ : ℝ} {S : ℕ} :
    IsAverageCaseHard f (1 - δ) S ↔
      ∀ C : BooleanCircuit.Circuit α, C.size ≤ S →
        δ * (Fintype.card (α → Bool) : ℝ) ≤
          ((Finset.univ.filter (fun x : α → Bool ↦ C.eval x ≠ f x)).card : ℝ) := by
  rw [isAverageCaseHard_iff_card]
  refine forall₂_congr fun C _ ↦ ?_
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (α → Bool)))
    (p := fun x ↦ C.eval x = f x)
  rw [Finset.card_univ] at hpart
  have hcast : ((Finset.univ.filter (fun x : α → Bool ↦ C.eval x = f x)).card : ℝ) +
      ((Finset.univ.filter (fun x : α → Bool ↦ C.eval x ≠ f x)).card : ℝ) =
      (Fintype.card (α → Bool) : ℝ) := by
    exact_mod_cast hpart
  constructor <;> intro h <;> linarith

end DenseMeasure

/-! ### 2. Finite Von Neumann Minimax on Exact-Density Measures -/

section Minimax

/-- Polytope `M_δ` of exact `δ`-dense measures on `α → Bool`. -/
@[expose]
def denseMeasureSet (α : Type*) [Fintype α] [DecidableEq α] (δ : ℝ) : Set ((α → Bool) → ℝ) :=
  {μ | (∀ x, 0 ≤ μ x ∧ μ x ≤ 1) ∧ ∑ x, μ x = δ * (Fintype.card (α → Bool) : ℝ)}

/-- Membership characterization for `denseMeasureSet`. -/
theorem mem_denseMeasureSet_iff {α : Type*} [Fintype α] [DecidableEq α] {δ : ℝ}
    {μ : (α → Bool) → ℝ} :
    μ ∈ denseMeasureSet α δ ↔
      (∀ x, 0 ≤ μ x ∧ μ x ≤ 1) ∧ ∑ x, μ x = δ * (Fintype.card (α → Bool) : ℝ) :=
  Iff.rfl

/-- Every element of `denseMeasureSet α δ` is a `δ`-dense measure. -/
theorem isDenseMeasure_of_mem_denseMeasureSet {α : Type*} [Fintype α] [DecidableEq α] {δ : ℝ}
    {μ : (α → Bool) → ℝ} (hμ : μ ∈ denseMeasureSet α δ) : IsDenseMeasure δ μ :=
  ⟨hμ.left, hμ.right.ge⟩

/-- When `0 ≤ δ ≤ 1`, `denseMeasureSet α δ` is nonempty (witnessed by `fun _ ↦ δ`). -/
theorem nonempty_denseMeasureSet {α : Type*} [Fintype α] [DecidableEq α] {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : (denseMeasureSet α δ).Nonempty := by
  refine ⟨fun _ ↦ δ, (mem_denseMeasureSet_iff).mpr ⟨fun _ ↦ ⟨hδ0, hδ1⟩, ?_⟩⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- `denseMeasureSet α δ` is convex in `(α → Bool) → ℝ`. -/
theorem convex_denseMeasureSet (α : Type*) [Fintype α] [DecidableEq α] (δ : ℝ) :
    Convex ℝ (denseMeasureSet α δ) := by
  rintro μ₁ h₁ μ₂ h₂ a b ha hb hab
  rw [mem_denseMeasureSet_iff] at h₁ h₂ ⊢
  refine ⟨fun x ↦ ⟨?_, ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg ha (h₁.left x).left) (mul_nonneg hb (h₂.left x).left)
  · calc a * μ₁ x + b * μ₂ x
        ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.left x).right ha)
            (mul_le_mul_of_nonneg_left (h₂.left x).right hb)
      _ = 1 := by linarith
  · calc ∑ x, (a * μ₁ x + b * μ₂ x)
        = a * (∑ x, μ₁ x) + b * (∑ x, μ₂ x) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = a * (δ * (Fintype.card (α → Bool) : ℝ)) + b * (δ * (Fintype.card (α → Bool) : ℝ)) := by
          rw [h₁.right, h₂.right]
      _ = δ * (Fintype.card (α → Bool) : ℝ) := by
          rw [← add_mul, hab, one_mul]

/-- `denseMeasureSet α δ` is compact in the product topology on `(α → Bool) → ℝ`. -/
theorem isCompact_denseMeasureSet (α : Type*) [Fintype α] [DecidableEq α] (δ : ℝ) :
    IsCompact (denseMeasureSet α δ) := by
  let box : Set ((α → Bool) → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : denseMeasureSet α δ =
      box ∩ (fun μ : (α → Bool) → ℝ ↦ ∑ x, μ x) ⁻¹' {δ * (Fintype.card (α → Bool) : ℝ)} := by
    ext μ
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      Set.mem_preimage, Set.mem_singleton_iff, mem_denseMeasureSet_iff, box]
  rw [heq]
  refine hbox.inter_right ?_
  have hcont : Continuous (fun μ : (α → Bool) → ℝ ↦ ∑ x, μ x) := by fun_prop
  exact isClosed_singleton.preimage hcont

/-- Finite probability simplex on `ι`. -/
@[expose]
def probSimplexSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}

/-- Membership characterization for `probSimplexSet`. -/
theorem mem_probSimplexSet_iff {ι : Type*} [Fintype ι] {q : ι → ℝ} :
    q ∈ probSimplexSet ι ↔ (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 :=
  Iff.rfl

/-- Any nonempty finite type `ι` has a nonempty probability simplex `probSimplexSet ι`. -/
theorem nonempty_probSimplexSet (ι : Type*) [Fintype ι] [Nonempty ι] :
    (probSimplexSet ι).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun i ↦ if i = i₀ then 1 else 0, (mem_probSimplexSet_iff).mpr ⟨fun i ↦ ?_, ?_⟩⟩
  · split_ifs <;> norm_num
  · simp

/-- `probSimplexSet ι` is convex in `ι → ℝ`. -/
theorem convex_probSimplexSet (ι : Type*) [Fintype ι] : Convex ℝ (probSimplexSet ι) := by
  rintro q₁ h₁ q₂ h₂ a b ha hb hab
  rw [mem_probSimplexSet_iff] at h₁ h₂ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (h₁.left i)) (mul_nonneg hb (h₂.left i)), ?_⟩
  calc ∑ i, (a * q₁ i + b * q₂ i)
      = a * (∑ i, q₁ i) + b * (∑ i, q₂ i) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = a * 1 + b * 1 := by rw [h₁.right, h₂.right]
    _ = 1 := by linarith

/-- `probSimplexSet ι` is compact in `ι → ℝ`. -/
theorem isCompact_probSimplexSet (ι : Type*) [Fintype ι] : IsCompact (probSimplexSet ι) := by
  let box : Set (ι → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : probSimplexSet ι =
      box ∩ (fun q : ι → ℝ ↦ ∑ i, q i) ⁻¹' {(1 : ℝ)} := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      Set.mem_preimage, Set.mem_singleton_iff, mem_probSimplexSet_iff, box]
    constructor
    · rintro ⟨hq0, hq1⟩
      refine ⟨fun i ↦ ⟨hq0 i, ?_⟩, hq1⟩
      calc q i ≤ ∑ j, q j := Finset.single_le_sum (fun j _ ↦ hq0 j) (Finset.mem_univ i)
        _ = 1 := hq1
    · rintro ⟨hq, hq1⟩
      exact ⟨fun i ↦ (hq i).left, hq1⟩
  rw [heq]
  refine hbox.inter_right ?_
  have hcont : Continuous (fun q : ι → ℝ ↦ ∑ i, q i) := by fun_prop
  exact isClosed_singleton.preimage hcont

/-- **Finite Bilinear Saddle-Point Theorem on `M_δ × Δ(ι)`**: for `0 ≤ δ ≤ 1`, finite nonempty `ι`,
and any matrix `A : (α → Bool) → ι → ℝ`, the bilinear pairing `∑ x, ∑ i, μ x * A x i * q i` admits
a saddle point `(μStar, qStar)` in `denseMeasureSet α δ × probSimplexSet ι`. -/
theorem exists_isSaddlePointOn_denseMeasureSet {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [Nonempty ι] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (A : (α → Bool) → ι → ℝ) :
    ∃ μStar ∈ denseMeasureSet α δ, ∃ qStar ∈ probSimplexSet ι,
      IsSaddlePointOn (denseMeasureSet α δ) (probSimplexSet ι)
        (fun μ q ↦ ∑ x, ∑ i, μ x * A x i * q i) μStar qStar := by
  let Φ : ((α → Bool) → ℝ) → (ι → ℝ) → ℝ := fun μ q ↦ ∑ x, ∑ i, μ x * A x i * q i
  have hcont_left : ∀ q : ι → ℝ, Continuous (fun μ ↦ Φ μ q) := fun q ↦ by
    dsimp only [Φ]; fun_prop
  have hcont_right : ∀ μ : (α → Bool) → ℝ, Continuous (fun q ↦ Φ μ q) := fun μ ↦ by
    dsimp only [Φ]; fun_prop
  have hconv : ∀ q ∈ probSimplexSet ι, ConvexOn ℝ (denseMeasureSet α δ) (fun μ ↦ Φ μ q) := by
    intro q _
    refine ⟨convex_denseMeasureSet α δ, fun μ₁ _ μ₂ _ a b _ _ _ ↦ ?_⟩
    have hlin : Φ (a • μ₁ + b • μ₂) q = a * Φ μ₁ q + b * Φ μ₂ q := by
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    simpa only [smul_eq_mul] using le_of_eq hlin
  have hconc : ∀ μ ∈ denseMeasureSet α δ, ConcaveOn ℝ (probSimplexSet ι) (fun q ↦ Φ μ q) := by
    intro μ _
    refine ⟨convex_probSimplexSet ι, fun q₁ _ q₂ _ a b _ _ _ ↦ ?_⟩
    have hlin : Φ μ (a • q₁ + b • q₂) = a * Φ μ q₁ + b * Φ μ q₂ := by
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ a, mul_left_comm _ b,
        ← Finset.mul_sum]
    simpa only [smul_eq_mul] using le_of_eq hlin.symm
  exact Sion.exists_isSaddlePointOn
    (nonempty_denseMeasureSet hδ0 hδ1) (convex_denseMeasureSet α δ)
    (isCompact_denseMeasureSet α δ)
    (fun q _ ↦ (hcont_left q).continuousOn.lowerSemicontinuousOn)
    (fun q hq ↦ (hconv q hq).quasiconvexOn)
    (convex_probSimplexSet ι) (nonempty_probSimplexSet ι) (isCompact_probSimplexSet ι)
    (fun μ _ ↦ (hcont_right μ).continuousOn.upperSemicontinuousOn)
    (fun μ hμ ↦ (hconc μ hμ).quasiconcaveOn)

/-- **Minimax Dichotomy on `M_δ × Δ(ι)`**: for any `0 ≤ δ ≤ 1`, nonempty finite `ι`, payoff `A`,
and threshold `θ`, either some exact `δ`-dense measure `μ ∈ M_δ` forces every pure action `i : ι`
to score at most `θ`, or some mixed strategy `q ∈ Δ(ι)` scores strictly above `θ` against every
`μ ∈ M_δ`. -/
theorem minimax_dichotomy_denseMeasureSet {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [Nonempty ι] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (A : (α → Bool) → ι → ℝ) (θ : ℝ) :
    (∃ μ ∈ denseMeasureSet α δ, ∀ i : ι, (∑ x, μ x * A x i) ≤ θ) ∨
    (∃ q ∈ probSimplexSet ι,
      ∀ μ ∈ denseMeasureSet α δ, θ < ∑ x, μ x * (∑ i, q i * A x i)) := by
  classical
  by_cases hex : ∃ μ ∈ denseMeasureSet α δ, ∀ i : ι, (∑ x, μ x * A x i) ≤ θ
  · exact Or.inl hex
  · right
    obtain ⟨μStar, hμStar, qStar, hqStar, hsaddle⟩ :=
      exists_isSaddlePointOn_denseMeasureSet (α := α) hδ0 hδ1 A
    refine ⟨qStar, hqStar, fun μ hμ ↦ ?_⟩
    have hnot : ¬ ∀ i : ι, (∑ x, μStar x * A x i) ≤ θ := fun h ↦ hex ⟨μStar, hμStar, h⟩
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    let qi₀ : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have hqi₀ : qi₀ ∈ probSimplexSet ι := by
      refine (mem_probSimplexSet_iff).mpr ⟨fun i ↦ by dsimp only [qi₀]; split_ifs <;> norm_num, ?_⟩
      simp [qi₀]
    have hpt : (∑ x, ∑ i, μStar x * A x i * qi₀ i) = ∑ x, μStar x * A x i₀ := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [qi₀]
    have hsp := hsaddle μ hμ qi₀ hqi₀
    dsimp only at hsp
    have hrew : ∑ x, ∑ i, μ x * A x i * qStar i = ∑ x, μ x * (∑ i, qStar i * A x i) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpt] at hsp
    rw [← hrew]
    exact lt_of_lt_of_le hi₀ hsp

/-- **Circuit-Hardness Minimax Dichotomy**: for `0 ≤ δ ≤ 1`, `f : (α → Bool) → Bool`, `γ : ℝ`,
and `S' : ℕ`, either there exists an exact `δ`-dense measure `μ ∈ denseMeasureSet α δ` on which `f`
is `(γ, S')`-hard, or there exists a distribution `q` over circuits of size at most `S'` achieving
expected agreement strictly greater than `γ * δ * |(α → Bool)|` against every
`μ ∈ denseMeasureSet α δ`. -/
theorem hardcore_minimax_dichotomy {α : Type*} [Fintype α] [DecidableEq α] {δ γ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (f : (α → Bool) → Bool) (S' : ℕ) :
    (∃ μ ∈ denseMeasureSet α δ, IsHardOnMeasure f μ γ S') ∨
    (∃ q ∈ probSimplexSet
        (Σ s : Fin (S' + 1), {C : BooleanCircuit.Circuit α // C.size = s.val}),
      ∀ μ ∈ denseMeasureSet α δ,
        γ * (δ * (Fintype.card (α → Bool) : ℝ)) <
          ∑ x, μ x * (∑ C : Σ s : Fin (S' + 1), {C : BooleanCircuit.Circuit α // C.size = s.val},
            q C * (if C.snd.val.eval x = f x then 1 else 0))) := by
  let ι := Σ s : Fin (S' + 1), {C : BooleanCircuit.Circuit α // C.size = s.val}
  have _ : Nonempty ι := ⟨⟨0, ⟨BooleanCircuit.Circuit.const false, rfl⟩⟩⟩
  let A : (α → Bool) → ι → ℝ := fun x C ↦ if C.snd.val.eval x = f x then 1 else 0
  rcases minimax_dichotomy_denseMeasureSet (α := α) hδ0 hδ1 A
      (γ * (δ * (Fintype.card (α → Bool) : ℝ))) with ⟨μ, hμ, hle⟩ | ⟨q, hq, hgt⟩
  · left
    refine ⟨μ, hμ, fun C hC ↦ ?_⟩
    let C' : ι := ⟨⟨C.size, Nat.lt_succ_of_le hC⟩, ⟨C, rfl⟩⟩
    have hleC := hle C'
    rw [mem_denseMeasureSet_iff] at hμ
    rw [hμ.right]
    exact hleC
  · right
    exact ⟨q, hq, hgt⟩

end Minimax

/-! ### 3. Majority Circuit Grafting and Weighted Finite Bernoulli Hoeffding Bound -/

section MajorityAndHoeffding

/-- Majority circuit over `α` combining `t` subcircuits `F : Fin t → BooleanCircuit.Circuit α`
via `BooleanCircuit.thresholdNetwork t` at threshold `t / 2 + 1`. -/
@[expose]
def majorityCircuit {α : Type*} (t : ℕ) (F : Fin t → BooleanCircuit.Circuit α) :
    BooleanCircuit.Circuit α :=
  BooleanCircuit.Circuit.bindInputs
    ⟨(BooleanCircuit.thresholdNetwork t).size,
      (BooleanCircuit.thresholdNetwork t).gates,
      BooleanCircuit.thresholdWire t ⟨t / 2 + 1, by omega⟩⟩ F

/-- Definitional unfolding of `majorityCircuit`. -/
theorem majorityCircuit_def {α : Type*} (t : ℕ) (F : Fin t → BooleanCircuit.Circuit α) :
    majorityCircuit t F =
      BooleanCircuit.Circuit.bindInputs
        ⟨(BooleanCircuit.thresholdNetwork t).size,
          (BooleanCircuit.thresholdNetwork t).gates,
          BooleanCircuit.thresholdWire t ⟨t / 2 + 1, by omega⟩⟩ F :=
  rfl

/-- Exact gate size of `majorityCircuit t F`. -/
@[simp]
theorem size_majorityCircuit {α : Type*} (t : ℕ) (F : Fin t → BooleanCircuit.Circuit α) :
    (majorityCircuit t F).size = (∑ k : Fin t, (F k).size) + t * (t + 1) := by
  simp only [majorityCircuit, BooleanCircuit.Circuit.size_bindInputs,
    BooleanCircuit.size_thresholdNetwork]

/-- Upper bound on the gate size of `majorityCircuit t F` when each subcircuit has size `≤ S'`. -/
theorem size_majorityCircuit_le {α : Type*} {t S' : ℕ}
    (F : Fin t → BooleanCircuit.Circuit α) (hF : ∀ k, (F k).size ≤ S') :
    (majorityCircuit t F).size ≤ t * S' + t * (t + 1) := by
  rw [size_majorityCircuit]
  have hsum : ∑ k : Fin t, (F k).size ≤ t * S' := by
    calc ∑ k : Fin t, (F k).size
        ≤ ∑ _k : Fin t, S' := Finset.sum_le_sum fun k _ ↦ hF k
      _ = t * S' := by simp
  omega

private lemma eval_mk_eq_wireVal {α B : Type*} [BooleanAlgebra B] (C : BooleanCircuit.Circuit α)
    (w : BooleanCircuit.Wire α C.size) (v : α → B) :
    (BooleanCircuit.Circuit.mk C.size C.gates w).eval v = C.wireVal v le_rfl w := by
  rw [BooleanCircuit.Circuit.eval_def, BooleanCircuit.Circuit.wireVal_def,
    BooleanCircuit.Circuit.wireVal_def]
  congr 1
  ext j
  exact BooleanCircuit.Circuit.gateVal_congr_prefix
    (C₁ := ⟨C.size, C.gates, w⟩) (C₂ := C) le_rfl le_rfl (fun _ _ ↦ rfl) v j.val j.isLt

/-- Evaluation formula for `majorityCircuit t F` in terms of `BooleanCircuit.thresholdFunc`. -/
@[simp]
theorem eval_majorityCircuit {α : Type*} (t : ℕ) (F : Fin t → BooleanCircuit.Circuit α)
    (x : α → Bool) :
    (majorityCircuit t F).eval x =
      BooleanCircuit.thresholdFunc (t / 2 + 1) (fun k ↦ (F k).eval x) := by
  dsimp only [majorityCircuit]
  rw [BooleanCircuit.Circuit.eval_bindInputs, eval_mk_eq_wireVal]
  exact BooleanCircuit.wireVal_thresholdWire t ⟨t / 2 + 1, by omega⟩ (fun k ↦ (F k).eval x)

/-- For odd `t = 2 * m + 1`, `majorityCircuit (2 * m + 1) F` outputs `b` on `x` if and only if at
least `m + 1` of the subcircuits `F k` output `b` on `x`. -/
theorem eval_majorityCircuit_eq_iff {α : Type*} (m : ℕ)
    (F : Fin (2 * m + 1) → BooleanCircuit.Circuit α) (x : α → Bool) (b : Bool) :
    (majorityCircuit (2 * m + 1) F).eval x = b ↔
      m + 1 ≤ (Finset.univ.filter fun k : Fin (2 * m + 1) ↦ (F k).eval x = b).card := by
  rw [eval_majorityCircuit, show (2 * m + 1) / 2 + 1 = m + 1 by omega]
  have htrue :
      BooleanCircuit.thresholdFunc (m + 1) (fun k ↦ (F k).eval x) = true ↔
        m + 1 ≤ (Finset.univ.filter fun k : Fin (2 * m + 1) ↦ (F k).eval x = true).card := by
    rw [BooleanCircuit.thresholdFunc_eq_true_iff, BooleanCircuit.hammingWeight_def]
  cases b
  · have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m + 1)))) (p := fun k ↦ (F k).eval x = true)
    have hnot : (Finset.univ.filter fun k : Fin (2 * m + 1) ↦ ¬ (F k).eval x = true) =
        Finset.univ.filter fun k : Fin (2 * m + 1) ↦ (F k).eval x = false := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, Bool.not_eq_true, true_and]
    rw [hnot, Finset.card_univ, Fintype.card_fin] at hpart
    cases hval : BooleanCircuit.thresholdFunc (m + 1) fun k ↦ (F k).eval x
    · simp only [true_iff]
      have hnot_true :
          ¬ m + 1 ≤ (Finset.univ.filter fun k : Fin (2 * m + 1) ↦ (F k).eval x = true).card :=
        fun hle ↦ Bool.false_ne_true (hval.symm.trans (htrue.mpr hle))
      omega
    · simp only [Bool.true_eq_false, false_iff, not_le]
      have h_true := htrue.mp hval
      omega
  · exact htrue

/-- For odd `t = 2 * m + 1`, `majorityCircuit (2 * m + 1) F` disagrees with `b` on `x` if and only
if at most `m` of the subcircuits `F k` agree with `b` on `x`. -/
theorem eval_majorityCircuit_ne_iff {α : Type*} (m : ℕ)
    (F : Fin (2 * m + 1) → BooleanCircuit.Circuit α) (x : α → Bool) (b : Bool) :
    (majorityCircuit (2 * m + 1) F).eval x ≠ b ↔
      (Finset.univ.filter fun k : Fin (2 * m + 1) ↦ (F k).eval x = b).card ≤ m := by
  rw [ne_eq, eval_majorityCircuit_eq_iff]
  omega

private noncomputable def boolBiasPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
      norm_num)

private lemma pushforward_prod_weight {ι : Type*} [Fintype ι] (q : ι → ℝ) (g : ι → Bool)
    (p : ℝ) (hp : p = ∑ i, q i * (if g i then (1 : ℝ) else 0)) (hq1 : ∑ i, q i = 1) :
    ∀ (t : ℕ) (f : (Fin t → Bool) → ℝ),
      ∑ ω : Fin t → ι, (∏ k : Fin t, q (ω k)) * f (fun k ↦ g (ω k)) =
        ∑ b : Fin t → Bool, (∏ k : Fin t, (if b k then p else 1 - p)) * f b := by
  intro t
  induction t with
  | zero =>
    intro f
    have h0 : (fun k : Fin 0 ↦ g (Fin.elim0 k)) = fun k : Fin 0 ↦ Fin.elim0 k := by
      ext k; exact Fin.elim0 k
    have h_ι : ∑ ω : Fin 0 → ι, (∏ k : Fin 0, q (ω k)) * f (fun k ↦ g (ω k)) =
        f (fun k ↦ Fin.elim0 k) := by
      rw [Finset.sum_eq_single (fun k ↦ Fin.elim0 k)]
      · simp [h0]
      · intro ω _ hne; exfalso; apply hne; ext k; exact Fin.elim0 k
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h_b : ∑ b : Fin 0 → Bool,
          (∏ k : Fin 0, (if b k then p else 1 - p)) * f b = f (fun k ↦ Fin.elim0 k) := by
      rw [Finset.sum_eq_single (fun k ↦ Fin.elim0 k)]
      · simp
      · intro b _ hne; exfalso; apply hne; ext k; exact Fin.elim0 k
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact h_ι.trans h_b.symm
  | succ t ih =>
    intro f
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ ι)).sum_comp]
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ Bool)).sum_comp]
    simp only [Fintype.sum_prod_type]
    have hLHS :
        ∑ a : ι, ∑ ω : Fin t → ι,
          (∏ k : Fin (t + 1), q (Fin.cons (α := fun _ ↦ ι) a ω k)) *
            f (fun k ↦ g (Fin.cons (α := fun _ ↦ ι) a ω k)) =
        ∑ a : ι, q a * ∑ ω : Fin t → ι,
          (∏ k : Fin t, q (ω k)) * f (Fin.cons (α := fun _ ↦ Bool) (g a) (fun k ↦ g (ω k))) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hfun : (fun k : Fin (t + 1) ↦ g (Fin.cons (α := fun _ ↦ ι) a ω k)) =
          Fin.cons (α := fun _ ↦ Bool) (g a) (fun k ↦ g (ω k)) := by
        ext k; cases k using Fin.cases <;> rfl
      rw [hfun, mul_assoc]
    have hRHS :
        ∑ b₀ : Bool, ∑ b : Fin t → Bool,
          (∏ k : Fin (t + 1), (if Fin.cons (α := fun _ ↦ Bool) b₀ b k then p else 1 - p)) *
            f (Fin.cons (α := fun _ ↦ Bool) b₀ b) =
        ∑ b₀ : Bool, (if b₀ then p else 1 - p) * ∑ b : Fin t → Bool,
          (∏ k : Fin t, (if b k then p else 1 - p)) * f (Fin.cons (α := fun _ ↦ Bool) b₀ b) := by
      refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
    change ∑ a : ι, ∑ ω : Fin t → ι,
        (∏ k : Fin (t + 1), q (Fin.cons (α := fun _ ↦ ι) a ω k)) *
          f (fun k ↦ g (Fin.cons (α := fun _ ↦ ι) a ω k)) =
      ∑ b₀ : Bool, ∑ b : Fin t → Bool,
        (∏ k : Fin (t + 1), (if Fin.cons (α := fun _ ↦ Bool) b₀ b k then p else 1 - p)) *
          f (Fin.cons (α := fun _ ↦ Bool) b₀ b)
    rw [hLHS, hRHS]
    have hLHS_ih :
        ∑ a : ι, q a * ∑ ω : Fin t → ι,
          (∏ k : Fin t, q (ω k)) * f (Fin.cons (α := fun _ ↦ Bool) (g a) (fun k ↦ g (ω k))) =
        ∑ a : ι, q a * ∑ b : Fin t → Bool,
          (∏ k : Fin t, (if b k then p else 1 - p)) * f (Fin.cons (α := fun _ ↦ Bool) (g a) b) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [ih (fun b ↦ f (Fin.cons (α := fun _ ↦ Bool) (g a) b))]
    rw [hLHS_ih]
    have hsum_false : ∑ a : ι, q a * (if g a then (0 : ℝ) else 1) = 1 - p := by
      have h1 : ∀ a : ι, q a * (if g a then (0 : ℝ) else 1) =
          q a - q a * (if g a then (1 : ℝ) else 0) := fun a ↦ by cases g a <;> simp [sub_self]
      rw [Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_sub_distrib, hq1, ← hp]
    rw [Fintype.sum_bool]
    have htrue_split :
        ∑ a : ι, q a * ∑ b : Fin t → Bool,
          (∏ k : Fin t, (if b k then p else 1 - p)) * f (Fin.cons (α := fun _ ↦ Bool) (g a) b) =
        ∑ a : ι, ((q a * (if g a then (1 : ℝ) else 0)) *
            ∑ b : Fin t → Bool,
              (∏ k : Fin t, (if b k then p else 1 - p)) * f (Fin.cons (α := fun _ ↦ Bool) true b) +
          (q a * (if g a then (0 : ℝ) else 1)) *
            ∑ b : Fin t → Bool,
              (∏ k : Fin t, (if b k then p else 1 - p)) *
                f (Fin.cons (α := fun _ ↦ Bool) false b)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      cases g a <;> simp
    rw [htrue_split, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hp, hsum_false]
    simp only [↓reduceIte, Bool.false_eq_true]

/-- **Weighted Finite Bernoulli Hoeffding Bound**: for any weights `q ∈ probSimplexSet ι` and
predicate `g : ι → Bool` with expectation `p = ∑ i, q i * (if g i then 1 else 0)` satisfying
`1 / 2 + η ≤ p` (`0 ≤ η`), the product-distribution probability that at most `t / 2` of `t`
independent draws satisfy `g` is at most `Real.exp (-2 * (t : ℝ) * η ^ 2)`. -/
theorem weightedBernoulli_hoeffding_le {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (g : ι → Bool) (t : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hp : 1 / 2 + η ≤ ∑ i, q i * (if g i then (1 : ℝ) else 0)) :
    ∑ ω : Fin t → ι,
        (if (Finset.univ.filter fun k : Fin t ↦ g (ω k) = true).card ≤ t / 2 then
          ∏ k : Fin t, q (ω k) else 0) ≤
      Real.exp (-2 * (t : ℝ) * η ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hqprod : ∑ ω : Fin 0 → ι, ∏ k : Fin 0, q (ω k) = 1 := by
      rw [Finset.sum_eq_single (fun k ↦ Fin.elim0 k)]
      · simp
      · intro ω _ hne; exfalso; apply hne; ext k; exact Fin.elim0 k
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h0 : ∀ ω : Fin 0 → ι,
        (if (Finset.univ.filter fun k : Fin 0 ↦ g (ω k) = true).card ≤ 0 / 2 then
          ∏ k : Fin 0, q (ω k) else 0) = ∏ k : Fin 0, q (ω k) := fun ω ↦ by simp
    simp only [h0, hqprod, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, le_refl]
  · let p : ℝ := ∑ i, q i * (if g i then (1 : ℝ) else 0)
    have hp0 : 0 ≤ p := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hq0 i) (by split_ifs <;> norm_num)
    have hp1 : p ≤ 1 := by
      calc p ≤ ∑ i, q i * (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hq0 i)
        _ = 1 := by simpa using hq1
    let f : (Fin t → Bool) → ℝ := fun b ↦
      if (Finset.univ.filter fun k : Fin t ↦ b k = true).card ≤ t / 2 then 1 else 0
    have hlhs :
        ∑ ω : Fin t → ι,
          (if (Finset.univ.filter fun k : Fin t ↦ g (ω k) = true).card ≤ t / 2 then
            ∏ k : Fin t, q (ω k) else 0) =
        ∑ b : Fin t → Bool, (∏ k : Fin t, (if b k then p else 1 - p)) * f b := by
      rw [← pushforward_prod_weight q g p rfl hq1 t f]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only [f]; split_ifs <;> ring
    rw [hlhs]
    let P0 : PMF Bool := boolBiasPMF p hp0 hp1
    let P : MeasureTheory.Measure (Fin t → Bool) :=
      MeasureTheory.Measure.pi fun _ : Fin t ↦ P0.toMeasure
    let Z : Fin t → (Fin t → Bool) → ℝ := fun k b ↦ if b k then (1 : ℝ) else 0
    have h_indep : ProbabilityTheory.iIndepFun Z P :=
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin t ↦ P0.toMeasure)
        (X := fun _ (x : Bool) ↦ if x then (1 : ℝ) else 0)
        fun _ ↦ Measurable.of_discrete.aemeasurable
    have h_int : ∀ k : Fin t, ∫ b, Z k b ∂P = p := fun k ↦ by
      have hmap : MeasureTheory.Measure.map (fun b : Fin t → Bool ↦ b k) P = P0.toMeasure :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin t ↦ P0.toMeasure) k).map_eq
      have hint_P0 : ∫ x : Bool, (if x then (1 : ℝ) else 0) ∂P0.toMeasure = p := by
        rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
        simp only [Fintype.sum_bool, MeasureTheory.Measure.real_def, smul_eq_mul]
        have ht_val : (P0 true).toReal = p := by simp [P0, boolBiasPMF, ENNReal.toReal_ofReal hp0]
        have hf_val : (P0 false).toReal = 1 - p := by
          simp [P0, boolBiasPMF, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
        rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
          PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, ht_val, hf_val]
        norm_num
      have hcomp : ∫ b : Fin t → Bool, Z k b ∂P =
          ∫ x : Bool, (if x then (1 : ℝ) else 0) ∂
            (MeasureTheory.Measure.map (fun b : Fin t → Bool ↦ b k) P) :=
        (MeasureTheory.integral_map (f := fun x : Bool ↦ if x then (1 : ℝ) else 0)
          (φ := fun b : Fin t → Bool ↦ b k) Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable).symm
      rw [hcomp, hmap, hint_P0]
    have hsubG : ∀ k ∈ (Finset.univ : Finset (Fin t)),
        ProbabilityTheory.HasSubgaussianMGF (fun b ↦ Z k b - ∫ b', Z k b' ∂P)
          ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P :=
      fun k _ ↦ ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
        Measurable.of_discrete.aemeasurable
        (Filter.Eventually.of_forall fun b ↦ by dsimp only [Z]; split_ifs <;> norm_num)
    have hneg_ind : ProbabilityTheory.iIndepFun (fun k b ↦ -(Z k b - ∫ b', Z k b' ∂P)) P :=
      (h_indep.comp (fun k x ↦ x - ∫ b', Z k b' ∂P)
        fun _ ↦ measurable_id.sub measurable_const).comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
    have htail := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hneg_ind (fun k hk ↦ (hsubG k hk).neg) (ε := (t : ℝ) * η)
      (mul_nonneg (Nat.cast_nonneg t) hη)
    have h_event_sub :
        {b : Fin t → Bool | (Finset.univ.filter fun k : Fin t ↦ b k = true).card ≤ t / 2} ⊆
        {b : Fin t → Bool | (t : ℝ) * η ≤ ∑ k : Fin t, -(Z k b - ∫ b', Z k b' ∂P)} := by
      intro b hb
      simp only [Set.mem_ofPred_eq] at hb ⊢
      have hsumZ : ∑ k : Fin t, Z k b =
          ((Finset.univ.filter fun k : Fin t ↦ b k = true).card : ℝ) := by
        simp only [Z, Finset.sum_boole]
      have hle_half : ∑ k : Fin t, Z k b ≤ (t : ℝ) / 2 := by
        rw [hsumZ]
        have hdiv : ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) / 2 := by
          have : (2 : ℝ) * ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.mul_div_le t 2
          linarith
        exact le_trans (by exact_mod_cast hb) hdiv
      have hint_sum : ∑ k : Fin t, ∫ b', Z k b' ∂P = (t : ℝ) * p := by
        simp_rw [h_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, hint_sum]
      nlinarith [show (t : ℝ) * (1 / 2 + η) ≤ (t : ℝ) * p from
        mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg t)]
    have h_real_le :
        P.real {b : Fin t → Bool | (Finset.univ.filter fun k : Fin t ↦ b k = true).card ≤ t / 2} ≤
          Real.exp (-2 * (t : ℝ) * η ^ 2) := by
      refine le_trans (MeasureTheory.measureReal_mono h_event_sub
        (MeasureTheory.measure_ne_top P _)) ?_
      refine htail.trans_eq ?_
      have h_param : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
        simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
          NNReal.coe_ofNat]
        norm_num
      have hden :
          (2 : ℝ) * ((∑ _k : Fin t, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ) =
            (t : ℝ) / 2 := by
        rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          h_param]
        ring
      have hpos_t : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
      rw [hden]
      congr 1
      field_simp [hpos_t.ne']
    have h_sum_eq_real :
        ∑ b : Fin t → Bool, (∏ k : Fin t, (if b k then p else 1 - p)) * f b =
        P.real {b : Fin t → Bool |
          (Finset.univ.filter fun k : Fin t ↦ b k = true).card ≤ t / 2} := by
      rw [MeasureTheory.measureReal_def]
      let S : Finset (Fin t → Bool) := Finset.univ.filter fun b : Fin t → Bool ↦
        (Finset.univ.filter fun k : Fin t ↦ b k = true).card ≤ t / 2
      have hset : {b : Fin t → Bool |
            (Finset.univ.filter fun k : Fin t ↦ b k = true).card ≤ t / 2} =
          (S : Set (Fin t → Bool)) := by ext b; simp [S]
      rw [hset]
      have hP_fin : P (S : Set (Fin t → Bool)) = ∑ b ∈ S, P {b} := by
        have hS_eq : (S : Set (Fin t → Bool)) = ⋃ b ∈ S, ({b} : Set (Fin t → Bool)) := by
          ext b; simp
        rw [hS_eq, MeasureTheory.measure_biUnion_finset]
        · intro x _ y _ hxy; exact Set.disjoint_singleton.mpr hxy
        · intro _ _; exact MeasurableSet.of_discrete
      rw [hP_fin, ENNReal.toReal_sum (fun b _ ↦ MeasureTheory.measure_ne_top P {b})]
      have h_single : ∀ b : Fin t → Bool,
          (P {b}).toReal = ∏ k : Fin t, (if b k then p else 1 - p) := fun b ↦ by
        have hbox : ({b} : Set (Fin t → Bool)) = Set.univ.pi fun k ↦ ({b k} : Set Bool) := by
          ext b'
          simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies, funext_iff]
        rw [hbox, MeasureTheory.Measure.pi_pi, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
        cases b k
        · simp [P0, boolBiasPMF, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
        · simp [P0, boolBiasPMF, ENNReal.toReal_ofReal hp0]
      simp_rw [h_single]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [f]; split_ifs <;> ring
    rw [h_sum_eq_real]
    exact h_real_le

end MajorityAndHoeffding

/-! ### 4. Impagliazzo's Hard-Core Distribution Lemma -/

section HardcoreTheorem

private lemma two_div_eps_delta_gt_four {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : (4 : ℝ) < 2 / (ε * δ) := by
  have heps_delta_pos : 0 < ε * δ := mul_pos hε0 hδ0
  have hlt : ε * δ < 1 / 2 := by
    calc ε * δ ≤ ε * 1 := mul_le_mul_of_nonneg_left hδ1 hε0.le
      _ = ε := mul_one ε
      _ < 1 / 2 := hε1
  rw [lt_div_iff₀ heps_delta_pos]
  linarith

private lemma exp_neg_majority_lt {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let t := 2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1
    Real.exp (-((t : ℝ) * ε ^ 2 / 2)) < ε * δ := by
  intro t
  have h4 : (4 : ℝ) < 2 / (ε * δ) := two_div_eps_delta_gt_four hδ0 hδ1 hε0 hε1
  have hlog_pos : 0 < Real.log (2 / (ε * δ)) := Real.log_pos (by linarith)
  have hm_ge : (4 / ε ^ 2) * Real.log (2 / (ε * δ)) ≤
      (Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) : ℝ) := Nat.le_ceil _
  have ht_ge : (8 / ε ^ 2) * Real.log (2 / (ε * δ)) ≤ (t : ℝ) := by
    have ht_eq :
        (t : ℝ) = 2 * (Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) : ℝ) + 1 := by
      push_cast [t]; ring
    have hmul : 2 * ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) =
        (8 / ε ^ 2) * Real.log (2 / (ε * δ)) := by ring
    linarith
  have hpow : Real.log (2 / (ε * δ)) ≤ (t : ℝ) * ε ^ 2 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right ht_ge (sq_nonneg ε)
    have h2 : (8 / ε ^ 2) * Real.log (2 / (ε * δ)) * ε ^ 2 = 8 * Real.log (2 / (ε * δ)) := by
      field_simp [hε0.ne']
    linarith
  have hexp_le : Real.exp (-((t : ℝ) * ε ^ 2 / 2)) ≤ (ε * δ) / 2 := by
    calc Real.exp (-((t : ℝ) * ε ^ 2 / 2))
        ≤ Real.exp (-Real.log (2 / (ε * δ))) := Real.exp_le_exp.mpr (neg_le_neg hpow)
      _ = (2 / (ε * δ))⁻¹ := Real.exp_neg _ |>.trans (by rw [Real.exp_log (by positivity)])
      _ = (ε * δ) / 2 := by field_simp
  linarith [mul_pos hε0 hδ0]

private lemma hard_set_card_lt {α : Type*} [Fintype α] [DecidableEq α] {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {p : (α → Bool) → ℝ}
    (hp_bounds : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hgt_all : ∀ μ ∈ denseMeasureSet α δ,
      (1 / 2 + ε) * (δ * (Fintype.card (α → Bool) : ℝ)) < ∑ x, μ x * p x) :
    ((Finset.univ.filter fun x ↦ p x ≤ 1 / 2 + ε / 2).card : ℝ) <
      (1 - ε) * δ * (Fintype.card (α → Bool) : ℝ) := by
  let H : Finset (α → Bool) := Finset.univ.filter fun x ↦ p x ≤ 1 / 2 + ε / 2
  have hcard_Ω : (0 : ℝ) < (Fintype.card (α → Bool) : ℝ) := by positivity
  by_cases hH_ge : δ * (Fintype.card (α → Bool) : ℝ) ≤ (H.card : ℝ)
  · have hH_pos : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le (mul_pos hδ0 hcard_Ω) hH_ge
    let μH : (α → Bool) → ℝ :=
      fun x ↦ if x ∈ H then δ * (Fintype.card (α → Bool) : ℝ) / H.card else 0
    have hμH_mem : μH ∈ denseMeasureSet α δ := by
      rw [mem_denseMeasureSet_iff]
      refine ⟨fun x ↦ ?_, ?_⟩
      · dsimp only [μH]
        split_ifs
        · exact ⟨div_nonneg (mul_nonneg hδ0.le hcard_Ω.le) hH_pos.le,
            (div_le_one hH_pos).mpr hH_ge⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · simp only [μH, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        field_simp [hH_pos.ne']
    have hgt := hgt_all μH hμH_mem
    have hμH_props := (mem_denseMeasureSet_iff).mp hμH_mem
    have hle : ∑ x, μH x * p x ≤ (1 / 2 + ε / 2) * (δ * (Fintype.card (α → Bool) : ℝ)) := by
      calc ∑ x, μH x * p x
          ≤ ∑ x, μH x * (1 / 2 + ε / 2) := Finset.sum_le_sum fun x _ ↦ by
            have hx_nn : 0 ≤ μH x := (hμH_props.left x).left
            dsimp only [μH] at hx_nn ⊢
            split_ifs with hx
            · simp only [hx, ↓reduceIte] at hx_nn
              exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).right hx_nn
            · simp
        _ = (1 / 2 + ε / 2) * ∑ x, μH x := by rw [← Finset.sum_mul, mul_comm]
        _ = (1 / 2 + ε / 2) * (δ * (Fintype.card (α → Bool) : ℝ)) := by rw [hμH_props.right]
    nlinarith [mul_pos hδ0 hcard_Ω]
  · push Not at hH_ge
    have hH_lt_Ω : (H.card : ℝ) < (Fintype.card (α → Bool) : ℝ) := by
      calc (H.card : ℝ) < δ * (Fintype.card (α → Bool) : ℝ) := hH_ge
        _ ≤ 1 * (Fintype.card (α → Bool) : ℝ) := mul_le_mul_of_nonneg_right hδ1 hcard_Ω.le
        _ = (Fintype.card (α → Bool) : ℝ) := one_mul _
    have hrem_pos : 0 < (Fintype.card (α → Bool) : ℝ) - H.card := sub_pos.mpr hH_lt_Ω
    let c : ℝ := (δ * (Fintype.card (α → Bool) : ℝ) - H.card) /
      ((Fintype.card (α → Bool) : ℝ) - H.card)
    have hc0 : 0 < c := div_pos (sub_pos.mpr hH_ge) hrem_pos
    have hc1 : c ≤ 1 := by
      rw [div_le_one hrem_pos]
      nlinarith [hcard_Ω]
    let μH : (α → Bool) → ℝ := fun x ↦ if x ∈ H then 1 else c
    have hH_sub_card :
        ((Finset.univ \ H).card : ℝ) = (Fintype.card (α → Bool) : ℝ) - H.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ,
        Nat.cast_sub (Finset.card_le_univ H)]
    have hμH_mem : μH ∈ denseMeasureSet α δ := by
      rw [mem_denseMeasureSet_iff]
      refine ⟨fun x ↦ ?_, ?_⟩
      · dsimp only [μH]; split_ifs; exacts [⟨zero_le_one, le_rfl⟩, ⟨hc0.le, hc1⟩]
      · have hsplit :
            ∑ x : α → Bool, μH x = (∑ x ∈ H, μH x) + ∑ x ∈ Finset.univ \ H, μH x :=
          (Finset.sum_sdiff (Finset.subset_univ H)).symm.trans (add_comm _ _)
        have h1 : ∑ x ∈ H, μH x = (H.card : ℝ) := by
          have hcongr : ∑ x ∈ H, μH x = ∑ _x ∈ H, (1 : ℝ) :=
            Finset.sum_congr rfl fun x hx ↦ by simp only [μH, hx, ↓reduceIte]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : ∑ x ∈ Finset.univ \ H, μH x =
            δ * (Fintype.card (α → Bool) : ℝ) - H.card := by
          have hcongr : ∑ x ∈ Finset.univ \ H, μH x = ∑ _x ∈ Finset.univ \ H, c :=
            Finset.sum_congr rfl fun x hx ↦ by
              have hx_not : x ∉ H := (Finset.mem_sdiff.mp hx).right
              simp only [μH, hx_not, ↓reduceIte]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, hH_sub_card]
          dsimp only [c]; field_simp [hrem_pos.ne']
        rw [hsplit, h1, h2]; ring
    have hgt := hgt_all μH hμH_mem
    have hμH_props := (mem_denseMeasureSet_iff).mp hμH_mem
    have hsplit : ∑ x : α → Bool, μH x * p x =
        (∑ x ∈ H, μH x * p x) + ∑ x ∈ Finset.univ \ H, μH x * p x :=
      (Finset.sum_sdiff (Finset.subset_univ H)).symm.trans (add_comm _ _)
    have hsum_H : ∑ x ∈ H, μH x * p x ≤ (H.card : ℝ) * (1 / 2 + ε / 2) := by
      calc ∑ x ∈ H, μH x * p x
          = ∑ x ∈ H, p x := Finset.sum_congr rfl fun x hx ↦ by
              simp only [μH, hx, ↓reduceIte, one_mul]
        _ ≤ ∑ _x ∈ H, (1 / 2 + ε / 2) := Finset.sum_le_sum fun x hx ↦
              (Finset.mem_filter.mp hx).right
        _ = (H.card : ℝ) * (1 / 2 + ε / 2) := by simp [mul_add]
    have hsum_Hc : ∑ x ∈ Finset.univ \ H, μH x * p x ≤
        δ * (Fintype.card (α → Bool) : ℝ) - H.card := by
      calc ∑ x ∈ Finset.univ \ H, μH x * p x
          ≤ ∑ x ∈ Finset.univ \ H, μH x * 1 := Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (hp_bounds x).right (hμH_props.left x).left
        _ = ∑ _x ∈ Finset.univ \ H, c := Finset.sum_congr rfl fun x hx ↦ by
              have hx_not : x ∉ H := (Finset.mem_sdiff.mp hx).right
              simp only [μH, hx_not, ↓reduceIte, mul_one]
        _ = δ * (Fintype.card (α → Bool) : ℝ) - H.card := by
              rw [Finset.sum_const, nsmul_eq_mul, hH_sub_card]
              dsimp only [c]; field_simp [hrem_pos.ne']
    have hcombined : (1 / 2 + ε) * (δ * (Fintype.card (α → Bool) : ℝ)) <
        (H.card : ℝ) * (1 / 2 + ε / 2) + (δ * (Fintype.card (α → Bool) : ℝ) - H.card) := by
      rw [hsplit] at hgt; linarith
    have hrearr : (H.card : ℝ) * (1 / 2 - ε / 2) <
        (1 / 2 - ε) * (δ * (Fintype.card (α → Bool) : ℝ)) := by linarith
    have hpos_half : 0 < (1 / 2 : ℝ) - ε / 2 := by linarith
    have hratio : (1 / 2 - ε) / (1 / 2 - ε / 2) ≤ 1 - ε := by
      rw [div_le_iff₀ hpos_half]
      have hsq : (1 - ε) * (1 / 2 - ε / 2) - (1 / 2 - ε) = ε ^ 2 / 2 := by ring
      linarith [sq_nonneg ε]
    calc (H.card : ℝ)
        < ((1 / 2 - ε) * (δ * (Fintype.card (α → Bool) : ℝ))) / (1 / 2 - ε / 2) :=
          (lt_div_iff₀ hpos_half).mpr hrearr
      _ = ((1 / 2 - ε) / (1 / 2 - ε / 2)) * (δ * (Fintype.card (α → Bool) : ℝ)) := by ring
      _ ≤ (1 - ε) * (δ * (Fintype.card (α → Bool) : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio (mul_nonneg hδ0.le hcard_Ω.le)
      _ = (1 - ε) * δ * (Fintype.card (α → Bool) : ℝ) := by ring

/-- **Impagliazzo's Hard-Core Distribution Lemma (1995)**:
Let `0 < δ ≤ 1` and `0 < ε < 1 / 2`, and set
`t = 2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1`.
If `f : (α → Bool) → Bool` is `(1 - δ, S)`-average-case hard (`IsAverageCaseHard f (1 - δ) S`) and
`t * S' + t * (t + 1) ≤ S`, then there exists a `δ`-dense measure `μ : (α → Bool) → ℝ` with exact
total mass `∑ x, μ x = δ * |(α → Bool)|` such that `IsHardOnMeasure f μ (1 / 2 + ε) S'`. -/
theorem impagliazzo_hardcore_measure {α : Type*} [Fintype α] [DecidableEq α] {δ ε : ℝ}
    {S S' : ℕ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {f : (α → Bool) → Bool} (hf : IsAverageCaseHard f (1 - δ) S)
    (hsize :
      (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1) * S' +
        (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1) *
          (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 2) ≤ S) :
    ∃ μ : (α → Bool) → ℝ,
      IsDenseMeasure δ μ ∧
      ∑ x, μ x = δ * (Fintype.card (α → Bool) : ℝ) ∧
      IsHardOnMeasure f μ (1 / 2 + ε) S' := by
  classical
  rcases hardcore_minimax_dichotomy (α := α) hδ0.le hδ1 (γ := 1 / 2 + ε) f S' with
    ⟨μ, hμ_mem, hμ_hard⟩ | ⟨q, hq_mem, hq_gt⟩
  · exact ⟨μ, isDenseMeasure_of_mem_denseMeasureSet hμ_mem,
      ((mem_denseMeasureSet_iff).mp hμ_mem).right, hμ_hard⟩
  · exfalso
    rw [mem_probSimplexSet_iff] at hq_mem
    let ι := Σ s : Fin (S' + 1), {C : BooleanCircuit.Circuit α // C.size = s.val}
    have _ : Nonempty ι := ⟨⟨0, ⟨BooleanCircuit.Circuit.const false, rfl⟩⟩⟩
    let p : (α → Bool) → ℝ :=
      fun x ↦ ∑ C : ι, q C * (if C.snd.val.eval x = f x then 1 else 0)
    have hp_bounds : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := fun x ↦ by
      refine ⟨Finset.sum_nonneg fun C _ ↦ mul_nonneg (hq_mem.left C) (by split_ifs <;> norm_num),
        ?_⟩
      calc p x ≤ ∑ C : ι, q C * (1 : ℝ) := Finset.sum_le_sum fun C _ ↦
            mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hq_mem.left C)
        _ = 1 := by simpa using hq_mem.right
    let H : Finset (α → Bool) := Finset.univ.filter fun x ↦ p x ≤ 1 / 2 + ε / 2
    have hcard_Ω : (0 : ℝ) < (Fintype.card (α → Bool) : ℝ) := by positivity
    have hH_lt : (H.card : ℝ) < (1 - ε) * δ * (Fintype.card (α → Bool) : ℝ) :=
      hard_set_card_lt hδ0 hδ1 hε0 hε1 hp_bounds hq_gt
    let m : ℕ := Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ)))
    let t : ℕ := 2 * m + 1
    let maj : (Fin t → ι) → BooleanCircuit.Circuit α :=
      fun ω ↦ majorityCircuit t (fun k ↦ (ω k).snd.val)
    have hexp_bound : Real.exp (-2 * (t : ℝ) * (ε / 2) ^ 2) < ε * δ := by
      rw [show -2 * (t : ℝ) * (ε / 2) ^ 2 = -((t : ℝ) * ε ^ 2 / 2) by ring]
      exact exp_neg_majority_lt hδ0 hδ1 hε0 hε1
    have hpointwise : ∀ x ∈ Finset.univ \ H,
        ∑ ω : Fin t → ι,
          (∏ k : Fin t, q (ω k)) * (if (maj ω).eval x ≠ f x then (1 : ℝ) else 0) ≤
            Real.exp (-2 * (t : ℝ) * (ε / 2) ^ 2) := by
      intro x hx
      have hx_notH : x ∉ H := (Finset.mem_sdiff.mp hx).right
      have hpx : 1 / 2 + ε / 2 ≤ p x := by
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx_notH
        exact hx_notH.le
      have hhoeff := weightedBernoulli_hoeffding_le (η := ε / 2) q hq_mem.left hq_mem.right
        (fun C : ι ↦ decide (C.snd.val.eval x = f x)) t (by positivity) (by simpa [p] using hpx)
      have h_eq :
          ∑ ω : Fin t → ι,
            (∏ k : Fin t, q (ω k)) * (if (maj ω).eval x ≠ f x then (1 : ℝ) else 0) =
          ∑ ω : Fin t → ι,
            (if (Finset.univ.filter fun k : Fin t ↦
                decide ((ω k).snd.val.eval x = f x) = true).card ≤ t / 2 then
              ∏ k : Fin t, q (ω k) else 0) := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        have hne_iff := eval_majorityCircuit_ne_iff m (fun k ↦ (ω k).snd.val) x (f x)
        have ht_div : t / 2 = m := by dsimp only [t]; omega
        have hfilt_eq :
            (Finset.univ.filter fun k : Fin t ↦ decide ((ω k).snd.val.eval x = f x) = true) =
            (Finset.univ.filter fun k : Fin t ↦ (ω k).snd.val.eval x = f x) := by ext k; simp
        dsimp only [maj]
        rw [ht_div, hfilt_eq]
        by_cases hne : (majorityCircuit (2 * m + 1) (fun k ↦ (ω k).snd.val)).eval x ≠ f x
        · have hcard_le :
              (Finset.univ.filter fun k : Fin t ↦ (ω k).snd.val.eval x = f x).card ≤ m :=
            hne_iff.mp hne
          have h1 : (majorityCircuit t (fun k ↦ (ω k).snd.val)).eval x ≠ f x := hne
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_left_of_eq_true _ _ (eq_true hcard_le), mul_one]
        · have hnot_le :
              ¬ (Finset.univ.filter fun k : Fin t ↦ (ω k).snd.val.eval x = f x).card ≤ m :=
            fun hc ↦ hne (hne_iff.mpr hc)
          have h0 : ¬ (majorityCircuit t (fun k ↦ (ω k).snd.val)).eval x ≠ f x := hne
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0),
            ite_eq_right_of_eq_false _ _ (eq_false hnot_le), mul_zero]
      rw [h_eq]; exact hhoeff
    have hprod_sum : ∑ ω : Fin t → ι, ∏ k : Fin t, q (ω k) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin t) (i : ι) ↦ q i)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hq_mem.right, one_pow]
    have hsum_err :
        ∑ ω : Fin t → ι, (∏ k : Fin t, q (ω k)) *
          ((Finset.univ.filter fun x : α → Bool ↦ (maj ω).eval x ≠ f x).card : ℝ) <
            δ * (Fintype.card (α → Bool) : ℝ) := by
      have hcard_eq : ∀ ω : Fin t → ι,
          ((Finset.univ.filter fun x : α → Bool ↦ (maj ω).eval x ≠ f x).card : ℝ) =
            ∑ x : α → Bool, (if (maj ω).eval x ≠ f x then (1 : ℝ) else 0) := fun ω ↦ by
        rw [Finset.card_filter]; simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [hcard_eq, Finset.mul_sum]
      rw [Finset.sum_comm, (Finset.sum_sdiff (Finset.subset_univ H)).symm.trans (add_comm _ _)]
      have hH_term :
          ∑ x ∈ H, ∑ ω : Fin t → ι,
            (∏ k : Fin t, q (ω k)) * (if (maj ω).eval x ≠ f x then (1 : ℝ) else 0) ≤
              (H.card : ℝ) := by
        calc ∑ x ∈ H, ∑ ω : Fin t → ι,
              (∏ k : Fin t, q (ω k)) * (if (maj ω).eval x ≠ f x then (1 : ℝ) else 0)
            ≤ ∑ _x ∈ H, ∑ ω : Fin t → ι, (∏ k : Fin t, q (ω k)) * 1 := by
              refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun ω _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                (Finset.prod_nonneg fun k _ ↦ hq_mem.left (ω k))
          _ = (H.card : ℝ) := by simp_rw [mul_one, hprod_sum]; simp
      have hHc_term :
          ∑ x ∈ Finset.univ \ H, ∑ ω : Fin t → ι,
            (∏ k : Fin t, q (ω k)) * (if (maj ω).eval x ≠ f x then (1 : ℝ) else 0) ≤
              ((Finset.univ \ H).card : ℝ) * Real.exp (-2 * (t : ℝ) * (ε / 2) ^ 2) := by
        calc ∑ x ∈ Finset.univ \ H, ∑ ω : Fin t → ι,
              (∏ k : Fin t, q (ω k)) * (if (maj ω).eval x ≠ f x then (1 : ℝ) else 0)
            ≤ ∑ _x ∈ Finset.univ \ H, Real.exp (-2 * (t : ℝ) * (ε / 2) ^ 2) :=
              Finset.sum_le_sum fun x hx ↦ hpointwise x hx
          _ = ((Finset.univ \ H).card : ℝ) * Real.exp (-2 * (t : ℝ) * (ε / 2) ^ 2) := by simp
      have hHc_le : ((Finset.univ \ H).card : ℝ) ≤ (Fintype.card (α → Bool) : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (Finset.univ \ H))
      have hHc_strict :
          ((Finset.univ \ H).card : ℝ) * Real.exp (-2 * (t : ℝ) * (ε / 2) ^ 2) ≤
            (Fintype.card (α → Bool) : ℝ) * Real.exp (-2 * (t : ℝ) * (ε / 2) ^ 2) :=
        mul_le_mul_of_nonneg_right hHc_le (Real.exp_pos _).le
      have hHc_final :
          (Fintype.card (α → Bool) : ℝ) * Real.exp (-2 * (t : ℝ) * (ε / 2) ^ 2) <
            (Fintype.card (α → Bool) : ℝ) * (ε * δ) :=
        mul_lt_mul_of_pos_left hexp_bound hcard_Ω
      linarith
    have hexists_ω : ∃ ω : Fin t → ι,
        ((Finset.univ.filter fun x : α → Bool ↦ (maj ω).eval x ≠ f x).card : ℝ) <
          δ * (Fintype.card (α → Bool) : ℝ) := by
      by_contra hnone
      push Not at hnone
      have hge : δ * (Fintype.card (α → Bool) : ℝ) ≤
          ∑ ω : Fin t → ι, (∏ k : Fin t, q (ω k)) *
            ((Finset.univ.filter fun x : α → Bool ↦ (maj ω).eval x ≠ f x).card : ℝ) := by
        calc δ * (Fintype.card (α → Bool) : ℝ)
            = ∑ ω : Fin t → ι, (∏ k : Fin t, q (ω k)) * (δ * (Fintype.card (α → Bool) : ℝ)) := by
              rw [← Finset.sum_mul, hprod_sum, one_mul]
          _ ≤ ∑ ω : Fin t → ι, (∏ k : Fin t, q (ω k)) *
                ((Finset.univ.filter fun x : α → Bool ↦ (maj ω).eval x ≠ f x).card : ℝ) :=
              Finset.sum_le_sum fun ω _ ↦
                mul_le_mul_of_nonneg_left (hnone ω)
                  (Finset.prod_nonneg fun k _ ↦ hq_mem.left (ω k))
      linarith
    obtain ⟨ω, hω_lt⟩ := hexists_ω
    have hmaj_size : (maj ω).size ≤ S := by
      have hsub : ∀ k : Fin t, ((ω k).snd.val).size ≤ S' := fun k ↦ by
        rw [(ω k).snd.property]
        exact Nat.le_of_lt_succ (ω k).fst.isLt
      have hle := size_majorityCircuit_le (fun k ↦ (ω k).snd.val) hsub
      have ht1_eq : t + 1 = 2 * m + 2 := rfl
      have hsize' : t * S' + t * (t + 1) ≤ S := by simpa only [m, t, ht1_eq] using hsize
      exact le_trans hle hsize'
    have hhard := (isAverageCaseHard_one_sub_iff_card_ne.mp hf) (maj ω) hmaj_size
    linarith

private lemma log_two_div_gt_one {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : 1 < Real.log (2 / (ε * δ)) := by
  have h4 : (4 : ℝ) < 2 / (ε * δ) := two_div_eps_delta_gt_four hδ0 hδ1 hε0 hε1
  have hexp1 : Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (2 / (ε * δ)) := Real.log_lt_log (Real.exp_pos 1) (lt_trans hexp1 h4)

/-- **Logarithmic-Factor Hard-Core Corollary**: without assuming `δ ≤ ε`, if
`0 < δ ≤ 1`, `0 < ε < 1 / 2`, `IsAverageCaseHard f (1 - δ) S`, and
`2 * t * (t + 1) ≤ S` (where `t = 2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1`),
then there exists a `δ`-dense exact-mass measure `μ` on which `f` is
`(1 / 2 + ε, Nat.floor (ε ^ 2 / (32 * Real.log (2 / (ε * δ))) * S))`-hard. -/
theorem impagliazzo_hardcore_measure_inv_log {α : Type*} [Fintype α] [DecidableEq α] {δ ε : ℝ}
    {S : ℕ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {f : (α → Bool) → Bool} (hf : IsAverageCaseHard f (1 - δ) S)
    (hthresh :
      2 * (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1) *
        (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 2) ≤ S) :
    ∃ μ : (α → Bool) → ℝ,
      IsDenseMeasure δ μ ∧
      ∑ x, μ x = δ * (Fintype.card (α → Bool) : ℝ) ∧
      IsHardOnMeasure f μ (1 / 2 + ε)
        (Nat.floor (ε ^ 2 / (32 * Real.log (2 / (ε * δ))) * (S : ℝ))) := by
  let L : ℝ := Real.log (2 / (ε * δ))
  have hL : 1 < L := log_two_div_gt_one hδ0 hδ1 hε0 hε1
  have hLpos : 0 < L := by linarith
  let m : ℕ := Nat.ceil ((4 / ε ^ 2) * L)
  let t : ℕ := 2 * m + 1
  have hm_lt : (m : ℝ) < (4 / ε ^ 2) * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have h16 : (3 : ℝ) < (8 / ε ^ 2) * L := by
    have heps_sq : ε ^ 2 < 1 / 4 := by nlinarith
    have hdiv : (32 : ℝ) < 8 / ε ^ 2 := by rw [lt_div_iff₀ (sq_pos_of_pos hε0)]; linarith
    nlinarith
  have ht_le : (t : ℝ) ≤ (16 / ε ^ 2) * L := by
    have ht_eq : (t : ℝ) = 2 * (m : ℝ) + 1 := by push_cast [t]; ring
    have h2 : 2 * ((4 / ε ^ 2) * L) = (8 / ε ^ 2) * L := by ring
    have h16_eq : (16 / ε ^ 2) * L = (8 / ε ^ 2) * L + (8 / ε ^ 2) * L := by ring
    linarith
  let S' : ℕ := Nat.floor (ε ^ 2 / (32 * L) * (S : ℝ))
  have hS'_le : (S' : ℝ) ≤ ε ^ 2 / (32 * L) * (S : ℝ) := Nat.floor_le (by positivity)
  have htS'_real : (t : ℝ) * (S' : ℝ) ≤ (S : ℝ) / 2 := by
    calc (t : ℝ) * (S' : ℝ)
        ≤ ((16 / ε ^ 2) * L) * (ε ^ 2 / (32 * L) * (S : ℝ)) :=
          mul_le_mul ht_le hS'_le (Nat.cast_nonneg _) (by positivity)
      _ = (S : ℝ) / 2 := by field_simp [hε0.ne', hLpos.ne']; ring
  have htS' : 2 * (t * S') ≤ S := by
    have h2 : ((2 * (t * S') : ℕ) : ℝ) ≤ (S : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have htt1 : 2 * (t * (t + 1)) ≤ S := by
    simpa only [m, t, show 2 * m + 1 + 1 = 2 * m + 2 by omega, mul_assoc] using hthresh
  have hsize : t * S' + t * (t + 1) ≤ S := by omega
  exact impagliazzo_hardcore_measure hδ0 hδ1 hε0 hε1 hf hsize

/-- **Impagliazzo's Hard-Core Distribution Lemma (Explicit `Ω(ε^2 δ^2 S)` Form)**:
with universal constants `c = 1 / 128 > 0` and `C₀ = 1024`, whenever `0 < δ ≤ ε < 1 / 2`,
`IsAverageCaseHard f (1 - δ) S`, and `1024 / (ε ^ 4 * δ ^ 2) ≤ S`, there exists a `δ`-dense measure
`μ` with `∑ x, μ x = δ * |(α → Bool)|` such that
`IsHardOnMeasure f μ (1 / 2 + ε) (Nat.floor ((1 / 128) * ε ^ 2 * δ ^ 2 * S))`. -/
theorem impagliazzo_hardcore_measure_omega {α : Type*} [Fintype α] [DecidableEq α] {δ ε : ℝ}
    {S : ℕ} (hδ0 : 0 < δ) (hδε : δ ≤ ε) (hε1 : ε < 1 / 2)
    {f : (α → Bool) → Bool} (hf : IsAverageCaseHard f (1 - δ) S)
    (hS : 1024 / (ε ^ 4 * δ ^ 2) ≤ (S : ℝ)) :
    ∃ μ : (α → Bool) → ℝ,
      IsDenseMeasure δ μ ∧
      ∑ x, μ x = δ * (Fintype.card (α → Bool) : ℝ) ∧
      IsHardOnMeasure f μ (1 / 2 + ε) (Nat.floor ((1 / 128 : ℝ) * ε ^ 2 * δ ^ 2 * S)) := by
  have hε0 : 0 < ε := lt_of_lt_of_le hδ0 hδε
  have hδ1 : δ ≤ 1 := by linarith
  have hlog_le : Real.log (2 / (ε * δ)) ≤ 2 / δ := by
    have hle_div : 2 / (ε * δ) ≤ 2 / δ ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hε0 hδ0) (sq_pos_of_pos hδ0)]; nlinarith
    have hlog1 : Real.log (2 / (ε * δ)) ≤ Real.log (2 / δ ^ 2) :=
      Real.log_le_log (by positivity) hle_div
    have hlog2 : Real.log (2 / δ ^ 2) = Real.log 2 + 2 * Real.log (1 / δ) := by
      rw [Real.log_div (by positivity) (sq_pos_of_pos hδ0).ne', Real.log_pow, one_div,
        Real.log_inv]
      ring
    have hlog_two : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hlog_inv : Real.log (1 / δ) ≤ 1 / δ - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hδ0)
    have h2div : 2 * (1 / δ) = 2 / δ := by ring
    linarith
  let m : ℕ := Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ)))
  let t : ℕ := 2 * m + 1
  have hm_lt : (m : ℝ) < (4 / ε ^ 2) * Real.log (2 / (ε * δ)) + 1 :=
    Nat.ceil_lt_add_one (by
      have h4 := two_div_eps_delta_gt_four hδ0 hδ1 hε0 hε1
      have hlp : 0 < Real.log (2 / (ε * δ)) := Real.log_pos (by linarith)
      positivity)
  have ht_le : (t : ℝ) ≤ 17 / (ε ^ 2 * δ) := by
    have hmul : (8 / ε ^ 2) * Real.log (2 / (ε * δ)) ≤ 16 / (ε ^ 2 * δ) := by
      have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ (8 : ℝ) / ε ^ 2)
      refine this.trans_eq ?_; field_simp [hε0.ne', hδ0.ne']; ring
    have h1 : (t : ℝ) < 16 / (ε ^ 2 * δ) + 3 := by
      have ht_eq : (t : ℝ) = 2 * (m : ℝ) + 1 := by push_cast [t]; ring
      have h2m : 2 * ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) =
          (8 / ε ^ 2) * Real.log (2 / (ε * δ)) := by ring
      linarith
    have h3 : (3 : ℝ) ≤ 1 / (ε ^ 2 * δ) := by
      rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hε0) hδ0)]; nlinarith
    have h17 : 16 / (ε ^ 2 * δ) + 1 / (ε ^ 2 * δ) = 17 / (ε ^ 2 * δ) := by ring
    linarith
  have htt1_real : (t : ℝ) * ((t : ℝ) + 1) ≤ (S : ℝ) / 2 := by
    have ht1_le : (t : ℝ) + 1 ≤ 18 / (ε ^ 2 * δ) := by
      have h1 : (1 : ℝ) ≤ 1 / (ε ^ 2 * δ) := by
        rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hε0) hδ0)]; nlinarith
      have h18 : 17 / (ε ^ 2 * δ) + 1 / (ε ^ 2 * δ) = 18 / (ε ^ 2 * δ) := by ring
      linarith
    have hhalf : (512 : ℝ) / (ε ^ 4 * δ ^ 2) = (1024 / (ε ^ 4 * δ ^ 2)) / 2 := by ring
    calc (t : ℝ) * ((t : ℝ) + 1)
        ≤ (17 / (ε ^ 2 * δ)) * (18 / (ε ^ 2 * δ)) :=
          mul_le_mul ht_le ht1_le (by positivity) (by positivity)
      _ = 306 / (ε ^ 4 * δ ^ 2) := by field_simp [hε0.ne', hδ0.ne']; ring
      _ ≤ 512 / (ε ^ 4 * δ ^ 2) := by gcongr; norm_num
      _ ≤ (S : ℝ) / 2 := by linarith
  let S' : ℕ := Nat.floor ((1 / 128 : ℝ) * ε ^ 2 * δ ^ 2 * S)
  have htS'_real : (t : ℝ) * (S' : ℝ) ≤ (S : ℝ) / 2 := by
    have hS'_le : (S' : ℝ) ≤ (1 / 128 : ℝ) * ε ^ 2 * δ ^ 2 * S := Nat.floor_le (by positivity)
    calc (t : ℝ) * (S' : ℝ)
        ≤ (17 / (ε ^ 2 * δ)) * ((1 / 128 : ℝ) * ε ^ 2 * δ ^ 2 * S) :=
          mul_le_mul ht_le hS'_le (Nat.cast_nonneg _) (by positivity)
      _ = (17 / 128 : ℝ) * δ * (S : ℝ) := by field_simp [hε0.ne', hδ0.ne']
      _ ≤ (17 / 128 : ℝ) * 1 * (S : ℝ) := by gcongr
      _ ≤ (S : ℝ) / 2 := by linarith
  have htt1 : 2 * (t * (t + 1)) ≤ S := by
    have h2 : ((2 * (t * (t + 1)) : ℕ) : ℝ) ≤ (S : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have htS' : 2 * (t * S') ≤ S := by
    have h2 : ((2 * (t * S') : ℕ) : ℝ) ≤ (S : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hsize : t * S' + t * (t + 1) ≤ S := by omega
  exact impagliazzo_hardcore_measure hδ0 hδ1 hε0 hε1 hf hsize

end HardcoreTheorem

/-! ### 5. Non-Degenerate Finite Witnesses and Separation -/

section Witnesses

private theorem size_zero_eval_const_or_var (C : BooleanCircuit.Circuit (Fin 2))
    (hC : C.size = 0) :
    (∀ x : Fin 2 → Bool, C.eval x = true) ∨
    (∀ x : Fin 2 → Bool, C.eval x = false) ∨
    (∃ i : Fin 2, ∀ x : Fin 2 → Bool, C.eval x = x i) := by
  simp_rw [BooleanCircuit.Circuit.eval_def]
  cases ho : C.output with
  | const b =>
    cases b
    · right; left; intro x; simp [BooleanCircuit.Circuit.wireVal_def]
    · left; intro x; simp [BooleanCircuit.Circuit.wireVal_def]
  | input i =>
    right; right; exact ⟨i, fun x ↦ by simp [BooleanCircuit.Circuit.wireVal_def]⟩
  | gate j =>
    have hj := j.isLt; omega

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.fst else p.snd
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma card_filter_xor_const (b : Bool) :
    (Finset.univ.filter fun x : Fin 2 → Bool ↦ b = bne (x 0) (x 1)).card = 2 := by
  have heq : Fintype.card {x : Fin 2 → Bool // b = bne (x 0) (x 1)} =
      Fintype.card {p : Bool × Bool // b = bne p.fst p.snd} :=
    Fintype.card_congr (Equiv.subtypeEquiv fin2BoolEquiv fun x ↦ by rfl)
  rw [← Fintype.card_subtype, heq]
  cases b <;> decide

private lemma card_filter_xor_var (i : Fin 2) :
    (Finset.univ.filter fun x : Fin 2 → Bool ↦ x i = bne (x 0) (x 1)).card = 2 := by
  have heq : Fintype.card {x : Fin 2 → Bool // x i = bne (x 0) (x 1)} =
      Fintype.card {p : Bool × Bool // (if i = 0 then p.fst else p.snd) = bne p.fst p.snd} :=
    Fintype.card_congr (Equiv.subtypeEquiv fin2BoolEquiv fun x ↦ by
      fin_cases i <;> simp [fin2BoolEquiv])
  rw [← Fintype.card_subtype, heq]
  fin_cases i <;> decide

private lemma isAverageCaseHard_xor_zero :
    IsAverageCaseHard (fun x : Fin 2 → Bool ↦ bne (x 0) (x 1)) (1 / 2) 0 := by
  rw [isAverageCaseHard_iff_card]
  intro C hC
  have hC0 : C.size = 0 := Nat.eq_zero_of_le_zero hC
  have hcard : Fintype.card (Fin 2 → Bool) = 4 := by simp
  rcases size_zero_eval_const_or_var C hC0 with ht | hf | ⟨i, hi⟩
  · have hcongr : (Finset.univ.filter fun x : Fin 2 → Bool ↦ C.eval x = bne (x 0) (x 1)) =
        Finset.univ.filter fun x : Fin 2 → Bool ↦ true = bne (x 0) (x 1) := by ext x; simp [ht x]
    rw [hcongr, card_filter_xor_const true, hcard]; norm_num
  · have hcongr : (Finset.univ.filter fun x : Fin 2 → Bool ↦ C.eval x = bne (x 0) (x 1)) =
        Finset.univ.filter fun x : Fin 2 → Bool ↦ false = bne (x 0) (x 1) := by ext x; simp [hf x]
    rw [hcongr, card_filter_xor_const false, hcard]; norm_num
  · have hcongr : (Finset.univ.filter fun x : Fin 2 → Bool ↦ C.eval x = bne (x 0) (x 1)) =
        Finset.univ.filter fun x : Fin 2 → Bool ↦ x i = bne (x 0) (x 1) := by ext x; simp [hi x]
    rw [hcongr, card_filter_xor_var i, hcard]; norm_num

/-- Non-degenerate witness on `Fin 2 → Bool`: two-variable parity `fun x ↦ bne (x 0) (x 1)` is
`(1 / 2, 0)`-average-case hard (and has a `(1 / 2)`-dense measure witness), while every constant
function fails `IsAverageCaseHard` for every `γ < 1`. -/
example :
    IsAverageCaseHard (fun x : Fin 2 → Bool ↦ bne (x 0) (x 1)) (1 / 2) 0 ∧
    (∃ μ : (Fin 2 → Bool) → ℝ,
      IsDenseMeasure (1 / 2) μ ∧
      IsHardOnMeasure (fun x : Fin 2 → Bool ↦ bne (x 0) (x 1)) μ (1 / 2) 0) ∧
    (∀ (b : Bool) {γ : ℝ}, γ < 1 →
      ¬ IsAverageCaseHard (fun _ : Fin 2 → Bool ↦ b) γ 0) := by
  refine ⟨isAverageCaseHard_xor_zero, ⟨fun _ ↦ 1, isDenseMeasure_one (by norm_num),
    isAverageCaseHard_xor_zero⟩, ?_⟩
  intro b γ hγ hhard
  rw [isAverageCaseHard_iff_card] at hhard
  have hC := hhard (BooleanCircuit.Circuit.const b) (by simp)
  have hfilt : (Finset.univ.filter fun x : Fin 2 → Bool ↦
      (BooleanCircuit.Circuit.const b).eval x = b).card = 4 := by
    simp
  have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by simp
  rw [hfilt, hcard] at hC
  norm_num at hC
  linarith

end Witnesses

end PaperLib.Complexity
