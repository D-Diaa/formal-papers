module

public import PaperLib.Probability.Distributions.GammaMixture.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Nested Linear-Threshold Survival Integrals for Independent Gamma Mixtures

This module evaluates nested linear-threshold survival probabilities
$$\Pr\left[\bigcap_{t=0}^{n-1} \{p_t X_{t+1} + q_t < X_t\} \cap \{w_n < X_n\}\right]$$
for independent finite Gamma / Erlang mixture random variables $X_0, \dots, X_n$ with nonnegative
linear coefficients $p_t \ge 0$ and nonnegative thresholds $q_t \ge 0, w_n \ge 0$.

By representing each mixture as a finite list of unnormalized `(coeff, scale, shape)` Gamma-kernel
triples and integrating inductively via Fubini's theorem, `Real.integral_Ioi_rpow_mul_exp_neg_mul`,
`Real.upperIncompleteGamma_nat_add_one`, and the binomial expansion `add_pow`, each step preserves
finite lists of positive-scale, positive-integer-shape Gamma kernels.

## Main declarations

- `ProbabilityTheory.gammaKernelCoeff`, `ProbabilityTheory.gammaKernelCoeff_def`: unnormalized
  Erlang kernel coefficient `weight / ((shape - 1).factorial : ℝ) * scale ^ (-(shape : ℝ))`.
- `ProbabilityTheory.gammaMixtureKernels`, `ProbabilityTheory.gammaKernelStep`,
  `ProbabilityTheory.gammaKernelListStep`, `ProbabilityTheory.gammaKernelTail`,
  `ProbabilityTheory.gammaMixtureChain`: recursive `n`-step kernel-list reduction and closed-form
  evaluation over lists of `(coeff, scale, shape)` kernel triples.
- `ProbabilityTheory.gammaMixtureChainOne`, `ProbabilityTheory.gammaMixtureChainTwo`: explicit
  1-step and 2-step nested linear-threshold survival closed forms in terms of
  `Real.upperIncompleteGamma` and `Finset.range` sums.
- `ProbabilityTheory.indepFun_gammaMixtureMeasure_prob_chain_one`,
  `ProbabilityTheory.iIndepFun_gammaMixtureMeasure_prob_chain_two`,
  `ProbabilityTheory.iIndepFun_gammaMixtureMeasure_prob_chain`: exact 1-step, 2-step, and general
  `n`-step survival probability identities for independent Gamma / Erlang mixtures.
- `ProbabilityTheory.witness_gammaMixtureChainOne_exp`,
  `ProbabilityTheory.witness_gammaMixtureChainTwo_exp`,
  `ProbabilityTheory.witness_gammaMixtureChainOne_sharpness_neg_threshold`: concrete exponential
  witnesses and negative-threshold sharpness counterexample.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

section Definitions

/-- Unnormalized Erlang / Gamma kernel coefficient
`weight / ((shape - 1).factorial : ℝ) * scale ^ (-(shape : ℝ))`. -/
def gammaKernelCoeff (weight scale : ℝ) (shape : ℕ) : ℝ :=
  weight / ((shape - 1).factorial : ℝ) * scale ^ (-(shape : ℝ))

/-- Unfolding lemma for `ProbabilityTheory.gammaKernelCoeff`. -/
theorem gammaKernelCoeff_def (weight scale : ℝ) (shape : ℕ) :
    gammaKernelCoeff weight scale shape =
      weight / ((shape - 1).factorial : ℝ) * scale ^ (-(shape : ℝ)) := by
  rfl

/-- List of unnormalized `(coeff, scale, shape)` Gamma-kernel triples representing a finite
Gamma / Erlang mixture. -/
def gammaMixtureKernels {ι : Type*} [Fintype ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) : List (ℝ × ℝ × ℕ) :=
  (Finset.univ : Finset ι).toList.map fun k ↦
    (gammaKernelCoeff (weight k) (scale k) (shape k), scale k, shape k)

/-- Unfolding lemma for `ProbabilityTheory.gammaMixtureKernels`. -/
theorem gammaMixtureKernels_def {ι : Type*} [Fintype ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) :
    gammaMixtureKernels weight scale shape =
      (Finset.univ : Finset ι).toList.map fun k ↦
        (gammaKernelCoeff (weight k) (scale k) (shape k), scale k, shape k) := by
  rfl

/-- Single linear-threshold integration step combining two `(coeff, scale, shape)` Gamma-kernel
triples `t₀ = (c₀, Λ₀, κ₀)` and `t₁ = (c₁, Ω₁, κ₁)` across the threshold `p * x₁ + q < x₀`. -/
def gammaKernelStep (p q : ℝ) (t₀ t₁ : ℝ × ℝ × ℕ) : List (ℝ × ℝ × ℕ) :=
  let Λ₁ := (1 / t₁.2.1 + p / t₀.2.1)⁻¹
  (List.range t₀.2.2).flatMap fun i ↦
    (List.range (i + 1)).map fun j ↦
      (t₁.1 * (t₀.1 * t₀.2.1 ^ t₀.2.2 * ((t₀.2.2 - 1).factorial : ℝ) *
        (q ^ j * p ^ (i - j) /
          ((j.factorial : ℝ) * ((i - j).factorial : ℝ) * t₀.2.1 ^ i)) *
        Real.exp (-q / t₀.2.1)), Λ₁, t₁.2.2 + (i - j))

/-- Unfolding lemma for `ProbabilityTheory.gammaKernelStep`. -/
theorem gammaKernelStep_def (p q : ℝ) (t₀ t₁ : ℝ × ℝ × ℕ) :
    gammaKernelStep p q t₀ t₁ =
      let Λ₁ := (1 / t₁.2.1 + p / t₀.2.1)⁻¹
      (List.range t₀.2.2).flatMap fun i ↦
        (List.range (i + 1)).map fun j ↦
          (t₁.1 * (t₀.1 * t₀.2.1 ^ t₀.2.2 * ((t₀.2.2 - 1).factorial : ℝ) *
            (q ^ j * p ^ (i - j) /
              ((j.factorial : ℝ) * ((i - j).factorial : ℝ) * t₀.2.1 ^ i)) *
            Real.exp (-q / t₀.2.1)), Λ₁, t₁.2.2 + (i - j)) := by
  rfl

/-- Pairwise linear-threshold integration step over two lists of `(coeff, scale, shape)`
Gamma-kernel triples. -/
def gammaKernelListStep (p q : ℝ) (L₀ L₁ : List (ℝ × ℝ × ℕ)) : List (ℝ × ℝ × ℕ) :=
  L₀.flatMap fun t₀ ↦ L₁.flatMap fun t₁ ↦ gammaKernelStep p q t₀ t₁

/-- Unfolding lemma for `ProbabilityTheory.gammaKernelListStep`. -/
theorem gammaKernelListStep_def (p q : ℝ) (L₀ L₁ : List (ℝ × ℝ × ℕ)) :
    gammaKernelListStep p q L₀ L₁ =
      L₀.flatMap fun t₀ ↦ L₁.flatMap fun t₁ ↦ gammaKernelStep p q t₀ t₁ := by
  rfl

/-- Upper-tail integral evaluation on `(w, ∞)` for a list of `(coeff, scale, shape)`
Gamma-kernel triples. -/
def gammaKernelTail (L : List (ℝ × ℝ × ℕ)) (w : ℝ) : ℝ :=
  (L.map fun t ↦
    t.1 * t.2.1 ^ t.2.2 * Real.upperIncompleteGamma (t.2.2 : ℝ) (w / t.2.1)).sum

/-- Unfolding lemma for `ProbabilityTheory.gammaKernelTail`. -/
theorem gammaKernelTail_def (L : List (ℝ × ℝ × ℕ)) (w : ℝ) :
    gammaKernelTail L w =
      (L.map fun t ↦
        t.1 * t.2.1 ^ t.2.2 * Real.upperIncompleteGamma (t.2.2 : ℝ) (w / t.2.1)).sum := by
  rfl

/-- General `n`-step recursive nested linear-threshold survival closed form over lists of
`(coeff, scale, shape)` Gamma-kernel triples. -/
def gammaMixtureChain :
    ∀ (n : ℕ), List (ℝ × ℝ × ℕ) → (Fin n → List (ℝ × ℝ × ℕ)) →
      (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ
  | 0, L₀, _, _, _, wLast => gammaKernelTail L₀ wLast
  | n + 1, L₀, L, p, q, wLast =>
      gammaMixtureChain n (gammaKernelListStep (p 0) (q 0) L₀ (L 0))
        (fun t ↦ L t.succ) (fun t ↦ p t.succ) (fun t ↦ q t.succ) wLast

/-- Base evaluation (`0` steps) of `ProbabilityTheory.gammaMixtureChain`. -/
@[simp, grind =]
theorem gammaMixtureChain_zero (L₀ : List (ℝ × ℝ × ℕ)) (L : Fin 0 → List (ℝ × ℝ × ℕ))
    (p q : Fin 0 → ℝ) (wLast : ℝ) :
    gammaMixtureChain 0 L₀ L p q wLast = gammaKernelTail L₀ wLast := by
  rfl

/-- Recursive step (`n + 1` steps) of `ProbabilityTheory.gammaMixtureChain`. -/
@[simp, grind =]
theorem gammaMixtureChain_succ (n : ℕ) (L₀ : List (ℝ × ℝ × ℕ))
    (L : Fin (n + 1) → List (ℝ × ℝ × ℕ)) (p q : Fin (n + 1) → ℝ) (wLast : ℝ) :
    gammaMixtureChain (n + 1) L₀ L p q wLast =
      gammaMixtureChain n (gammaKernelListStep (p 0) (q 0) L₀ (L 0))
        (fun t ↦ L t.succ) (fun t ↦ p t.succ) (fun t ↦ q t.succ) wLast := by
  rfl

/-- Explicit 1-step nested linear-threshold survival closed form for two independent finite
Gamma / Erlang mixtures: `P(p₀ * X₁ + q₀ < X₀ ∧ wLast < X₁)`. -/
def gammaMixtureChainOne {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    (w₀ Ω₀ : ι₀ → ℝ) (μ₀ : ι₀ → ℕ)
    (w₁ Ω₁ : ι₁ → ℝ) (μ₁ : ι₁ → ℕ)
    (p₀ q₀ wLast : ℝ) : ℝ :=
  ∑ k₀ : ι₀, ∑ k₁ : ι₁,
    ∑ i₀ ∈ Finset.range (μ₀ k₀), ∑ j₀ ∈ Finset.range (i₀ + 1),
      let Λ₀ := Ω₀ k₀
      let κ₀ := μ₀ k₀
      let Λ₁ := (1 / Ω₁ k₁ + p₀ / Λ₀)⁻¹
      let κ₁ := μ₁ k₁ + (i₀ - j₀)
      gammaKernelCoeff (w₁ k₁) (Ω₁ k₁) (μ₁ k₁) *
        (gammaKernelCoeff (w₀ k₀) Λ₀ κ₀ * Λ₀ ^ κ₀ * ((κ₀ - 1).factorial : ℝ) *
          (q₀ ^ j₀ * p₀ ^ (i₀ - j₀) /
            ((j₀.factorial : ℝ) * ((i₀ - j₀).factorial : ℝ) * Λ₀ ^ i₀)) *
          Real.exp (-q₀ / Λ₀)) *
        Λ₁ ^ κ₁ * Real.upperIncompleteGamma (κ₁ : ℝ) (wLast / Λ₁)

/-- Unfolding lemma for `ProbabilityTheory.gammaMixtureChainOne`. -/
theorem gammaMixtureChainOne_def {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    (w₀ Ω₀ : ι₀ → ℝ) (μ₀ : ι₀ → ℕ)
    (w₁ Ω₁ : ι₁ → ℝ) (μ₁ : ι₁ → ℕ)
    (p₀ q₀ wLast : ℝ) :
    gammaMixtureChainOne w₀ Ω₀ μ₀ w₁ Ω₁ μ₁ p₀ q₀ wLast =
      ∑ k₀ : ι₀, ∑ k₁ : ι₁,
        ∑ i₀ ∈ Finset.range (μ₀ k₀), ∑ j₀ ∈ Finset.range (i₀ + 1),
          let Λ₀ := Ω₀ k₀
          let κ₀ := μ₀ k₀
          let Λ₁ := (1 / Ω₁ k₁ + p₀ / Λ₀)⁻¹
          let κ₁ := μ₁ k₁ + (i₀ - j₀)
          gammaKernelCoeff (w₁ k₁) (Ω₁ k₁) (μ₁ k₁) *
            (gammaKernelCoeff (w₀ k₀) Λ₀ κ₀ * Λ₀ ^ κ₀ * ((κ₀ - 1).factorial : ℝ) *
              (q₀ ^ j₀ * p₀ ^ (i₀ - j₀) /
                ((j₀.factorial : ℝ) * ((i₀ - j₀).factorial : ℝ) * Λ₀ ^ i₀)) *
              Real.exp (-q₀ / Λ₀)) *
            Λ₁ ^ κ₁ * Real.upperIncompleteGamma (κ₁ : ℝ) (wLast / Λ₁) := by
  rfl

/-- Explicit 2-step nested linear-threshold survival closed form for three mutually independent
finite Gamma / Erlang mixtures: `P(p₀ * X₁ + q₀ < X₀ ∧ p₁ * X₂ + q₁ < X₁ ∧ wLast < X₂)`. -/
def gammaMixtureChainTwo {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    (w₀ Ω₀ : ι₀ → ℝ) (μ₀ : ι₀ → ℕ)
    (w₁ Ω₁ : ι₁ → ℝ) (μ₁ : ι₁ → ℕ)
    (w₂ Ω₂ : ι₂ → ℝ) (μ₂ : ι₂ → ℕ)
    (p₀ q₀ p₁ q₁ wLast : ℝ) : ℝ :=
  ∑ k₀ : ι₀, ∑ k₁ : ι₁, ∑ k₂ : ι₂,
    ∑ i₀ ∈ Finset.range (μ₀ k₀), ∑ j₀ ∈ Finset.range (i₀ + 1),
      let Λ₀ := Ω₀ k₀
      let κ₀ := μ₀ k₀
      let Λ₁ := (1 / Ω₁ k₁ + p₀ / Λ₀)⁻¹
      let κ₁ := μ₁ k₁ + (i₀ - j₀)
      let Φ₀ := gammaKernelCoeff (w₀ k₀) Λ₀ κ₀ * Λ₀ ^ κ₀ * ((κ₀ - 1).factorial : ℝ) *
        (q₀ ^ j₀ * p₀ ^ (i₀ - j₀) /
          ((j₀.factorial : ℝ) * ((i₀ - j₀).factorial : ℝ) * Λ₀ ^ i₀)) *
        Real.exp (-q₀ / Λ₀)
      ∑ i₁ ∈ Finset.range κ₁, ∑ j₁ ∈ Finset.range (i₁ + 1),
        let Λ₂ := (1 / Ω₂ k₂ + p₁ / Λ₁)⁻¹
        let κ₂ := μ₂ k₂ + (i₁ - j₁)
        let Φ₁ := gammaKernelCoeff (w₁ k₁) (Ω₁ k₁) (μ₁ k₁) * Φ₀ *
          Λ₁ ^ κ₁ * ((κ₁ - 1).factorial : ℝ) *
          (q₁ ^ j₁ * p₁ ^ (i₁ - j₁) /
            ((j₁.factorial : ℝ) * ((i₁ - j₁).factorial : ℝ) * Λ₁ ^ i₁)) *
          Real.exp (-q₁ / Λ₁)
        gammaKernelCoeff (w₂ k₂) (Ω₂ k₂) (μ₂ k₂) * Φ₁ *
          Λ₂ ^ κ₂ * Real.upperIncompleteGamma (κ₂ : ℝ) (wLast / Λ₂)

/-- Unfolding lemma for `ProbabilityTheory.gammaMixtureChainTwo`. -/
theorem gammaMixtureChainTwo_def {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    (w₀ Ω₀ : ι₀ → ℝ) (μ₀ : ι₀ → ℕ)
    (w₁ Ω₁ : ι₁ → ℝ) (μ₁ : ι₁ → ℕ)
    (w₂ Ω₂ : ι₂ → ℝ) (μ₂ : ι₂ → ℕ)
    (p₀ q₀ p₁ q₁ wLast : ℝ) :
    gammaMixtureChainTwo w₀ Ω₀ μ₀ w₁ Ω₁ μ₁ w₂ Ω₂ μ₂ p₀ q₀ p₁ q₁ wLast =
      ∑ k₀ : ι₀, ∑ k₁ : ι₁, ∑ k₂ : ι₂,
        ∑ i₀ ∈ Finset.range (μ₀ k₀), ∑ j₀ ∈ Finset.range (i₀ + 1),
          let Λ₀ := Ω₀ k₀
          let κ₀ := μ₀ k₀
          let Λ₁ := (1 / Ω₁ k₁ + p₀ / Λ₀)⁻¹
          let κ₁ := μ₁ k₁ + (i₀ - j₀)
          let Φ₀ := gammaKernelCoeff (w₀ k₀) Λ₀ κ₀ * Λ₀ ^ κ₀ * ((κ₀ - 1).factorial : ℝ) *
            (q₀ ^ j₀ * p₀ ^ (i₀ - j₀) /
              ((j₀.factorial : ℝ) * ((i₀ - j₀).factorial : ℝ) * Λ₀ ^ i₀)) *
            Real.exp (-q₀ / Λ₀)
          ∑ i₁ ∈ Finset.range κ₁, ∑ j₁ ∈ Finset.range (i₁ + 1),
            let Λ₂ := (1 / Ω₂ k₂ + p₁ / Λ₁)⁻¹
            let κ₂ := μ₂ k₂ + (i₁ - j₁)
            let Φ₁ := gammaKernelCoeff (w₁ k₁) (Ω₁ k₁) (μ₁ k₁) * Φ₀ *
              Λ₁ ^ κ₁ * ((κ₁ - 1).factorial : ℝ) *
              (q₁ ^ j₁ * p₁ ^ (i₁ - j₁) /
                ((j₁.factorial : ℝ) * ((i₁ - j₁).factorial : ℝ) * Λ₁ ^ i₁)) *
              Real.exp (-q₁ / Λ₁)
            gammaKernelCoeff (w₂ k₂) (Ω₂ k₂) (μ₂ k₂) * Φ₁ *
              Λ₂ ^ κ₂ * Real.upperIncompleteGamma (κ₂ : ℝ) (wLast / Λ₂) := by
  rfl

end Definitions

section KernelAlgebra

private lemma sum_map_flatMap {α β : Type*} (L : List α) (F : α → List β) (g : β → ℝ) :
    ((L.flatMap F).map g).sum = (L.map fun a ↦ ((F a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
        List.sum_cons]

private lemma sum_map_listRange (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ]

private lemma sum_map_gammaKernelStep (p q : ℝ) (t₀ t₁ : ℝ × ℝ × ℕ)
    (f : ℝ × ℝ × ℕ → ℝ) :
    ((gammaKernelStep p q t₀ t₁).map f).sum =
      ∑ i ∈ Finset.range t₀.2.2, ∑ j ∈ Finset.range (i + 1),
        let Λ₁ := (1 / t₁.2.1 + p / t₀.2.1)⁻¹
        f (t₁.1 * (t₀.1 * t₀.2.1 ^ t₀.2.2 * ((t₀.2.2 - 1).factorial : ℝ) *
          (q ^ j * p ^ (i - j) /
            ((j.factorial : ℝ) * ((i - j).factorial : ℝ) * t₀.2.1 ^ i)) *
          Real.exp (-q / t₀.2.1)), Λ₁, t₁.2.2 + (i - j)) := by
  rw [gammaKernelStep_def, sum_map_flatMap, sum_map_listRange]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.map_map, sum_map_listRange]
  rfl

private lemma sum_map_gammaKernelListStep (p q : ℝ) (L₀ L₁ : List (ℝ × ℝ × ℕ))
    (f : ℝ × ℝ × ℕ → ℝ) :
    ((gammaKernelListStep p q L₀ L₁).map f).sum =
      (L₀.map fun t₀ ↦ (L₁.map fun t₁ ↦ ((gammaKernelStep p q t₀ t₁).map f).sum).sum).sum := by
  rw [gammaKernelListStep_def, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun t₀ _ ↦ sum_map_flatMap L₁ _ f)

private lemma sum_map_gammaMixtureKernels {ι : Type*} [Fintype ι]
    (w Ω : ι → ℝ) (μ : ι → ℕ) (f : ℝ × ℝ × ℕ → ℝ) :
    ((gammaMixtureKernels w Ω μ).map f).sum =
      ∑ k : ι, f (gammaKernelCoeff (w k) (Ω k) (μ k), Ω k, μ k) := by
  rw [gammaMixtureKernels_def, List.map_map]
  exact Finset.sum_map_toList Finset.univ
    (fun k ↦ f (gammaKernelCoeff (w k) (Ω k) (μ k), Ω k, μ k))

/-- Bridge identifying the 1-step recursive chain `gammaMixtureChain 1` with
`gammaMixtureChainOne`. -/
theorem gammaMixtureChain_one_eq_gammaMixtureChainOne {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    (w₀ Ω₀ : ι₀ → ℝ) (μ₀ : ι₀ → ℕ)
    (w₁ Ω₁ : ι₁ → ℝ) (μ₁ : ι₁ → ℕ)
    (p₀ q₀ wLast : ℝ) :
    gammaMixtureChain 1
        (gammaMixtureKernels w₀ Ω₀ μ₀)
        (fun _ : Fin 1 ↦ gammaMixtureKernels w₁ Ω₁ μ₁)
        (fun _ : Fin 1 ↦ p₀) (fun _ : Fin 1 ↦ q₀) wLast =
      gammaMixtureChainOne w₀ Ω₀ μ₀ w₁ Ω₁ μ₁ p₀ q₀ wLast := by
  rw [gammaMixtureChain_succ, gammaMixtureChain_zero, gammaKernelTail_def,
    sum_map_gammaKernelListStep, sum_map_gammaMixtureKernels]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  rw [sum_map_gammaMixtureKernels]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  exact sum_map_gammaKernelStep p₀ q₀ _ _ _

/-- Bridge identifying the 2-step recursive chain `gammaMixtureChain 2` with
`gammaMixtureChainTwo`. -/
theorem gammaMixtureChain_two_eq_gammaMixtureChainTwo
    {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    (w₀ Ω₀ : ι₀ → ℝ) (μ₀ : ι₀ → ℕ)
    (w₁ Ω₁ : ι₁ → ℝ) (μ₁ : ι₁ → ℕ)
    (w₂ Ω₂ : ι₂ → ℝ) (μ₂ : ι₂ → ℕ)
    (p₀ q₀ p₁ q₁ wLast : ℝ) :
    gammaMixtureChain 2
        (gammaMixtureKernels w₀ Ω₀ μ₀)
        ![gammaMixtureKernels w₁ Ω₁ μ₁, gammaMixtureKernels w₂ Ω₂ μ₂]
        ![p₀, p₁] ![q₀, q₁] wLast =
      gammaMixtureChainTwo w₀ Ω₀ μ₀ w₁ Ω₁ μ₁ w₂ Ω₂ μ₂ p₀ q₀ p₁ q₁ wLast := by
  rw [gammaMixtureChain_succ, gammaMixtureChain_succ, gammaMixtureChain_zero,
    gammaKernelTail_def, sum_map_gammaKernelListStep, sum_map_gammaKernelListStep,
    sum_map_gammaMixtureKernels, gammaMixtureChainTwo_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  rw [sum_map_gammaMixtureKernels]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [sum_map_gammaKernelStep]
  let t₀₁ : ℕ → ℕ → ℝ × ℝ × ℕ := fun i₀ j₀ ↦
    let Λ₀ := Ω₀ k₀
    let κ₀ := μ₀ k₀
    let Λ₁ := (1 / Ω₁ k₁ + p₀ / Λ₀)⁻¹
    (gammaKernelCoeff (w₁ k₁) (Ω₁ k₁) (μ₁ k₁) *
      (gammaKernelCoeff (w₀ k₀) Λ₀ κ₀ * Λ₀ ^ κ₀ * ((κ₀ - 1).factorial : ℝ) *
        (q₀ ^ j₀ * p₀ ^ (i₀ - j₀) /
          ((j₀.factorial : ℝ) * ((i₀ - j₀).factorial : ℝ) * Λ₀ ^ i₀)) *
        Real.exp (-q₀ / Λ₀)), Λ₁, μ₁ k₁ + (i₀ - j₀))
  have hswap1 :
      (∑ i₀ ∈ Finset.range (μ₀ k₀), ∑ j₀ ∈ Finset.range (i₀ + 1),
        ((gammaMixtureKernels w₂ Ω₂ μ₂).map fun t₂ ↦
          ((gammaKernelStep p₁ q₁ (t₀₁ i₀ j₀) t₂).map fun t ↦
            t.1 * t.2.1 ^ t.2.2 * Real.upperIncompleteGamma (t.2.2 : ℝ) (wLast / t.2.1)).sum).sum) =
      ∑ k₂ : ι₂, ∑ i₀ ∈ Finset.range (μ₀ k₀), ∑ j₀ ∈ Finset.range (i₀ + 1),
        ((gammaKernelStep p₁ q₁ (t₀₁ i₀ j₀)
            (gammaKernelCoeff (w₂ k₂) (Ω₂ k₂) (μ₂ k₂), Ω₂ k₂, μ₂ k₂)).map
          fun t ↦ t.1 * t.2.1 ^ t.2.2 *
            Real.upperIncompleteGamma (t.2.2 : ℝ) (wLast / t.2.1)).sum := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₀ _ ↦ sum_map_gammaMixtureKernels w₂ Ω₂ μ₂ _
  rw [hswap1]
  refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun i₀ _ ↦
    Finset.sum_congr rfl fun j₀ _ ↦ ?_
  dsimp only [t₀₁]
  rw [sum_map_gammaKernelStep]

end KernelAlgebra

section FubiniKernelReduction

private def IsValidKernelList (L : List (ℝ × ℝ × ℕ)) : Prop :=
  ∀ t ∈ L, 0 ≤ t.1 ∧ 0 < t.2.1 ∧ 1 ≤ t.2.2

private lemma isValidKernelList_gammaMixtureKernels {ι : Type*} [Fintype ι]
    {w Ω : ι → ℝ} {μ : ι → ℕ} (h : IsGammaMixture w Ω μ) :
    IsValidKernelList (gammaMixtureKernels w Ω μ) := by
  intro t ht
  rw [gammaMixtureKernels_def, List.mem_map] at ht
  obtain ⟨k, _, rfl⟩ := ht
  refine ⟨?_, h.scale_pos k, h.one_le_shape k⟩
  rw [gammaKernelCoeff_def]
  exact mul_nonneg (div_nonneg (h.nonneg k) (Nat.cast_nonneg _))
    (Real.rpow_nonneg (h.scale_pos k).le _)

private lemma isValidKernelList_gammaKernelStep {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {t₀ t₁ : ℝ × ℝ × ℕ} (h₀ : 0 ≤ t₀.1 ∧ 0 < t₀.2.1 ∧ 1 ≤ t₀.2.2)
    (h₁ : 0 ≤ t₁.1 ∧ 0 < t₁.2.1 ∧ 1 ≤ t₁.2.2) :
    IsValidKernelList (gammaKernelStep p q t₀ t₁) := by
  intro t ht
  rw [gammaKernelStep_def, List.mem_flatMap] at ht
  obtain ⟨i, _, hi⟩ := ht
  rw [List.mem_map] at hi
  obtain ⟨j, _, rfl⟩ := hi
  refine ⟨?_, ?_, ?_⟩
  · have hc0 := h₀.1; have hΩ0 := h₀.2.1.le; have hc1 := h₁.1
    positivity
  · have hΩ0 := h₀.2.1; have hΩ1 := h₁.2.1
    positivity
  · exact le_add_of_le_of_nonneg h₁.2.2 (Nat.zero_le _)

private lemma isValidKernelList_gammaKernelListStep {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {L₀ L₁ : List (ℝ × ℝ × ℕ)} (h₀ : IsValidKernelList L₀) (h₁ : IsValidKernelList L₁) :
    IsValidKernelList (gammaKernelListStep p q L₀ L₁) := by
  intro t ht
  rw [gammaKernelListStep_def, List.mem_flatMap] at ht
  obtain ⟨t₀, ht₀, ht₁⟩ := ht
  rw [List.mem_flatMap] at ht₁
  obtain ⟨t₁, ht₁_mem, ht_step⟩ := ht₁
  exact isValidKernelList_gammaKernelStep hp hq (h₀ t₀ ht₀) (h₁ t₁ ht₁_mem) t ht_step

private def kernelTerm (t : ℝ × ℝ × ℕ) (x : ℝ) : ℝ :=
  if 0 < x then t.1 * x ^ (t.2.2 - 1) * Real.exp (-(x / t.2.1)) else 0

private lemma kernelTerm_nonneg {t : ℝ × ℝ × ℕ} (ht : 0 ≤ t.1) (x : ℝ) :
    0 ≤ kernelTerm t x := by
  rw [kernelTerm]
  split_ifs with hx
  · positivity
  · exact le_rfl

private lemma kernelTerm_of_nonpos (t : ℝ × ℝ × ℕ) {x : ℝ} (hx : x ≤ 0) :
    kernelTerm t x = 0 :=
  ite_eq_right (not_lt.mpr hx)

@[fun_prop]
private lemma measurable_kernelTerm (t : ℝ × ℝ × ℕ) : Measurable (kernelTerm t) := by
  rw [show kernelTerm t = fun x : ℝ ↦
      if 0 < x then t.1 * x ^ (t.2.2 - 1) * Real.exp (-(x / t.2.1)) else 0 from rfl]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
    measurable_const

private lemma kernelTerm_eq_rpow_of_pos {t : ℝ × ℝ × ℕ} (hκ : 1 ≤ t.2.2) {x : ℝ} (hx : 0 < x) :
    kernelTerm t x = t.1 * (x ^ ((t.2.2 : ℝ) - 1) * Real.exp (-(t.2.1⁻¹ * x))) := by
  rw [kernelTerm, ite_eq_left hx, ← Real.rpow_natCast x (t.2.2 - 1),
    Nat.cast_sub hκ, Nat.cast_one, inv_mul_eq_div]
  ring

private lemma integrable_kernelTerm {t : ℝ × ℝ × ℕ} (hΩ : 0 < t.2.1) (hκ : 1 ≤ t.2.2) :
    Integrable (kernelTerm t) volume := by
  have hint_Ioi : IntegrableOn (kernelTerm t) (Ioi 0) := by
    have hbase := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (Nat.cast_pos.mpr hκ) (inv_pos.mpr hΩ) le_rfl).const_mul t.1
    exact IntegrableOn.congr_fun hbase
      (fun x hx ↦ (kernelTerm_eq_rpow_of_pos hκ hx).symm) measurableSet_Ioi
  have hint_Iic : IntegrableOn (kernelTerm t) (Iic 0) :=
    integrableOn_zero.congr_fun (fun x hx ↦ (kernelTerm_of_nonpos t hx).symm) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hint_Iic.union hint_Ioi

private def kernelListPDFReal (L : List (ℝ × ℝ × ℕ)) (x : ℝ) : ℝ :=
  (L.map fun t ↦ kernelTerm t x).sum

private lemma kernelListPDFReal_nonneg {L : List (ℝ × ℝ × ℕ)} (hL : IsValidKernelList L) (x : ℝ) :
    0 ≤ kernelListPDFReal L x := by
  induction L with
  | nil => simp [kernelListPDFReal]
  | cons t L ih =>
      rw [kernelListPDFReal, List.map_cons, List.sum_cons]
      exact add_nonneg (kernelTerm_nonneg (hL t (by simp)).1 x)
        (ih fun s hs ↦ hL s (by simp [hs]))

private lemma kernelListPDFReal_of_nonpos (L : List (ℝ × ℝ × ℕ)) {x : ℝ} (hx : x ≤ 0) :
    kernelListPDFReal L x = 0 := by
  induction L with
  | nil => simp [kernelListPDFReal]
  | cons t L ih =>
      rw [kernelListPDFReal, List.map_cons, List.sum_cons, kernelTerm_of_nonpos t hx, zero_add]
      exact ih

@[fun_prop]
private lemma measurable_kernelListPDFReal (L : List (ℝ × ℝ × ℕ)) :
    Measurable (kernelListPDFReal L) := by
  induction L with
  | nil =>
      rw [show kernelListPDFReal [] = fun _ ↦ 0 from rfl]
      exact measurable_const
  | cons t L ih =>
      rw [show kernelListPDFReal (t :: L) = fun x ↦ kernelTerm t x + kernelListPDFReal L x from
        funext fun x ↦ by simp [kernelListPDFReal]]
      exact (measurable_kernelTerm t).add ih

private lemma integrable_kernelListPDFReal {L : List (ℝ × ℝ × ℕ)} (hL : IsValidKernelList L) :
    Integrable (kernelListPDFReal L) volume := by
  induction L with
  | nil =>
      rw [show kernelListPDFReal [] = fun _ ↦ 0 from rfl]
      exact integrable_zero _ _ _
  | cons t L ih =>
      have ht := hL t (by simp)
      rw [show kernelListPDFReal (t :: L) = fun x ↦ kernelTerm t x + kernelListPDFReal L x from
        funext fun x ↦ by simp [kernelListPDFReal]]
      exact (integrable_kernelTerm ht.2.1 ht.2.2).add (ih fun s hs ↦ hL s (by simp [hs]))

private def kernelListMeasure (L : List (ℝ × ℝ × ℕ)) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (kernelListPDFReal L x))

private lemma isFiniteMeasure_kernelListMeasure {L : List (ℝ × ℝ × ℕ)}
    (hL : IsValidKernelList L) :
    IsFiniteMeasure (kernelListMeasure L) :=
  isFiniteMeasure_withDensity_ofReal (integrable_kernelListPDFReal hL).hasFiniteIntegral

private lemma ae_pos_kernelListMeasure (L : List (ℝ × ℝ × ℕ)) :
    ∀ᵐ x ∂kernelListMeasure L, 0 < x := by
  rw [ae_iff]
  have hle : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
  rw [hle, kernelListMeasure, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic
      (fun x hx ↦ by rw [kernelListPDFReal_of_nonpos L hx, ENNReal.ofReal_zero]),
    lintegral_zero]

private lemma gammaMixtureMeasure_eq_kernelListMeasure {ι : Type*} [Fintype ι]
    {w Ω : ι → ℝ} {μ : ι → ℕ} (h : IsGammaMixture w Ω μ) :
    gammaMixtureMeasure w Ω μ = kernelListMeasure (gammaMixtureKernels w Ω μ) := by
  rw [gammaMixtureMeasure_eq_withDensity, kernelListMeasure]
  congr 1
  ext x
  congr 1
  by_cases hx : 0 < x
  · rw [gammaMixturePDFReal_of_pos h hx, kernelListPDFReal, sum_map_gammaMixtureKernels]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.Probability.gammaPDFReal_nat_eq (h.one_le_shape k) hx.le,
      kernelTerm, ite_eq_left hx, gammaKernelCoeff_def, inv_mul_eq_div,
      inv_pow, ← Real.rpow_natCast (Ω k) (μ k), ← Real.rpow_neg (h.scale_pos k).le]
    ring
  · rw [gammaMixturePDFReal_of_nonpos w Ω μ (not_lt.mp hx),
      kernelListPDFReal_of_nonpos _ (not_lt.mp hx)]

private lemma setIntegral_Ioi_kernelTerm {t : ℝ × ℝ × ℕ} (hΩ : 0 < t.2.1) (hκ : 1 ≤ t.2.2)
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi a, kernelTerm t x =
      t.1 * t.2.1 ^ t.2.2 * Real.upperIncompleteGamma (t.2.2 : ℝ) (a / t.2.1) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun x hx ↦ kernelTerm_eq_rpow_of_pos hκ (ha.trans_lt hx)),
    integral_const_mul,
    Real.integral_Ioi_rpow_mul_exp_neg_mul (t.2.2 : ℝ) (inv_pos.mpr hΩ) ha,
    inv_mul_eq_div, ← mul_assoc]
  congr 2
  rw [← Real.rpow_neg_one t.2.1, ← Real.rpow_mul hΩ.le, neg_one_mul, neg_neg,
    Real.rpow_natCast]

private lemma setIntegral_Ioi_kernelListPDFReal {L : List (ℝ × ℝ × ℕ)} (hL : IsValidKernelList L)
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi a, kernelListPDFReal L x = gammaKernelTail L a := by
  induction L with
  | nil => simp [kernelListPDFReal, gammaKernelTail]
  | cons t L ih =>
      have ht := hL t (by simp)
      have hL' : IsValidKernelList L := fun s hs ↦ hL s (by simp [hs])
      rw [show kernelListPDFReal (t :: L) = fun x ↦ kernelTerm t x + kernelListPDFReal L x from
          funext fun x ↦ by simp [kernelListPDFReal],
        integral_add (integrable_kernelTerm ht.2.1 ht.2.2).integrableOn
          (integrable_kernelListPDFReal hL').integrableOn,
        setIntegral_Ioi_kernelTerm ht.2.1 ht.2.2 ha, ih hL']
      simp only [gammaKernelTail_def, List.map_cons, List.sum_cons]

private lemma kernelTail_singleton_linear_mul_kernelTerm
    {t₀ t₁ : ℝ × ℝ × ℕ} (hΩ₀ : 0 < t₀.2.1) (hκ₀ : 1 ≤ t₀.2.2)
    (hΩ₁ : 0 < t₁.2.1) (hκ₁ : 1 ≤ t₁.2.2)
    {p q y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hy : 0 < y) :
    (t₀.1 * t₀.2.1 ^ t₀.2.2 *
        Real.upperIncompleteGamma (t₀.2.2 : ℝ) ((p * y + q) / t₀.2.1)) *
      kernelTerm t₁ y =
    kernelListPDFReal (gammaKernelStep p q t₀ t₁) y := by
  rcases t₀ with ⟨c₀, Λ₀, κ₀⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hκ₀
  have ha : 0 ≤ (p * y + q) / Λ₀ :=
    div_nonneg (add_nonneg (mul_nonneg hp hy.le) hq) hΩ₀.le
  have hgam : Real.upperIncompleteGamma (((m + 1 : ℕ) : ℝ)) ((p * y + q) / Λ₀) =
      (m.factorial : ℝ) * Real.exp (-((p * y + q) / Λ₀)) *
        ∑ i ∈ Finset.range (m + 1), ((p * y + q) / Λ₀) ^ i / (i.factorial : ℝ) :=
    Real.upperIncompleteGamma_nat_add_one m ha
  dsimp only
  rw [hgam, kernelListPDFReal, sum_map_gammaKernelStep, kernelTerm, ite_eq_left hy]
  simp only [Nat.add_sub_cancel]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : (p * y + q) ^ i =
      ∑ j ∈ Finset.range (i + 1), q ^ j * (p * y) ^ (i - j) * (i.choose j : ℝ) := by
    simpa [add_comm] using add_pow q (p * y) i
  rw [div_pow, hpow, Finset.sum_div, Finset.sum_div]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (i.choose j : ℝ) * (j.factorial : ℝ) * ((i - j).factorial : ℝ) =
      (i.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
  have hchoose_ne : (i.choose j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hj_le).ne'
  have hfac_i : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfac_j : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfac_ij : ((i - j).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - j))
  have hΩ₀_pow : Λ₀ ^ i ≠ 0 := pow_ne_zero i hΩ₀.ne'
  rw [kernelTerm, ite_eq_left hy]
  have hpow_y : y ^ (i - j) * y ^ (t₁.2.2 - 1) = y ^ (t₁.2.2 + (i - j) - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hexp_y : Real.exp (-((p * y + q) / Λ₀)) * Real.exp (-(y / t₁.2.1)) =
      Real.exp (-q / Λ₀) * Real.exp (-(y / (1 / t₁.2.1 + p / Λ₀)⁻¹)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [div_inv_eq_mul]
    ring
  calc
    c₀ * Λ₀ ^ (m + 1) *
        ((m.factorial : ℝ) * Real.exp (-((p * y + q) / Λ₀)) *
          (q ^ j * (p * y) ^ (i - j) * (i.choose j : ℝ) / Λ₀ ^ i / (i.factorial : ℝ))) *
        (t₁.1 * y ^ (t₁.2.2 - 1) * Real.exp (-(y / t₁.2.1)))
      = t₁.1 * (c₀ * Λ₀ ^ (m + 1) * (m.factorial : ℝ) *
          (q ^ j * p ^ (i - j) *
            ((i.choose j : ℝ) / ((i.factorial : ℝ) * Λ₀ ^ i)))) *
          (y ^ (i - j) * y ^ (t₁.2.2 - 1)) *
          (Real.exp (-((p * y + q) / Λ₀)) * Real.exp (-(y / t₁.2.1))) := by
        rw [mul_pow]; ring
    _ = t₁.1 * (c₀ * Λ₀ ^ (m + 1) * (m.factorial : ℝ) *
          (q ^ j * p ^ (i - j) /
            ((j.factorial : ℝ) * ((i - j).factorial : ℝ) * Λ₀ ^ i)) *
          Real.exp (-q / Λ₀)) *
          y ^ (t₁.2.2 + (i - j) - 1) *
          Real.exp (-(y / (1 / t₁.2.1 + p / Λ₀)⁻¹)) := by
        rw [hpow_y, hexp_y, ← hchoose]
        field_simp [hfac_i, hfac_j, hfac_ij, hΩ₀_pow, hchoose_ne]

private lemma kernelTail_linear_mul_kernelListPDFReal
    {L₀ L₁ : List (ℝ × ℝ × ℕ)} (hL₀ : IsValidKernelList L₀) (hL₁ : IsValidKernelList L₁)
    {p q y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hy : 0 < y) :
    gammaKernelTail L₀ (p * y + q) * kernelListPDFReal L₁ y =
      kernelListPDFReal (gammaKernelListStep p q L₀ L₁) y := by
  rw [gammaKernelTail_def, kernelListPDFReal, kernelListPDFReal, sum_map_gammaKernelListStep]
  induction L₀ with
  | nil => simp
  | cons t₀ L₀ ih =>
      have ht₀ := hL₀ t₀ (by simp)
      have hL₀' : IsValidKernelList L₀ := fun s hs ↦ hL₀ s (by simp [hs])
      rw [List.map_cons, List.sum_cons, add_mul, List.map_cons, List.sum_cons, ← ih hL₀']
      congr 1
      clear ih hL₀'
      induction L₁ with
      | nil => simp
      | cons t₁ L₁ ih₁ =>
          have ht₁ := hL₁ t₁ (by simp)
          have hL₁' : IsValidKernelList L₁ := fun s hs ↦ hL₁ s (by simp [hs])
          rw [List.map_cons, List.sum_cons, mul_add, List.map_cons, List.sum_cons, ← ih₁ hL₁']
          congr 1
          exact kernelTail_singleton_linear_mul_kernelTerm
            ht₀.2.1 ht₀.2.2 ht₁.2.1 ht₁.2.2 hp hq hy

private lemma integral_prod_linear_threshold_kernelListMeasure
    {L₀ L₁ : List (ℝ × ℝ × ℕ)} (hL₀ : IsValidKernelList L₀) (hL₁ : IsValidKernelList L₁)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {C : ℝ} (hφ_bound : ∀ x, ‖φ x‖ ≤ C) :
    ∫ z : ℝ × ℝ, (if p * z.2 + q < z.1 then φ z.2 else 0)
        ∂((kernelListMeasure L₀).prod (kernelListMeasure L₁)) =
      ∫ x₁ : ℝ, φ x₁ ∂(kernelListMeasure (gammaKernelListStep p q L₀ L₁)) := by
  have hfin₀ := isFiniteMeasure_kernelListMeasure hL₀
  have hfin₁ := isFiniteMeasure_kernelListMeasure hL₁
  have hF_meas : Measurable fun z : ℝ × ℝ ↦ if p * z.2 + q < z.1 then φ z.2 else 0 :=
    Measurable.ite (measurableSet_lt ((measurable_const.mul measurable_snd).add measurable_const)
      measurable_fst) (hφ_meas.comp measurable_snd) measurable_const
  have hC0 : 0 ≤ C := (norm_nonneg (φ 0)).trans (hφ_bound 0)
  have hF_int : Integrable (fun z : ℝ × ℝ ↦ if p * z.2 + q < z.1 then φ z.2 else 0)
      ((kernelListMeasure L₀).prod (kernelListMeasure L₁)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable C (ae_of_all _ fun z ↦ by
      split_ifs
      · exact hφ_bound z.2
      · simpa using hC0)
  rw [integral_prod_symm _ hF_int]
  have hae_outer :
      (fun x₁ : ℝ ↦ ∫ x₀ : ℝ, (if p * x₁ + q < x₀ then φ x₁ else 0) ∂(kernelListMeasure L₀))
      =ᵐ[kernelListMeasure L₁]
      fun x₁ : ℝ ↦ φ x₁ * gammaKernelTail L₀ (p * x₁ + q) := by
    filter_upwards [ae_pos_kernelListMeasure L₁] with x₁ hx₁
    rw [kernelListMeasure, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_kernelListPDFReal L₀).aemeasurable
      (ae_of_all _ (kernelListPDFReal_nonneg hL₀))]
    have ha : 0 ≤ p * x₁ + q := add_nonneg (mul_nonneg hp hx₁.le) hq
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (p * x₁ + q))
      fun x₀ hx₀ ↦ by simp [mem_Ioi.not.mp hx₀]]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x₀ hx₀ ↦ by
        rw [ite_eq_left (mem_Ioi.mp hx₀), smul_eq_mul]),
      integral_mul_const, setIntegral_Ioi_kernelListPDFReal hL₀ ha, mul_comm]
  rw [integral_congr_ae hae_outer, kernelListMeasure,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_kernelListPDFReal L₁).aemeasurable
      (ae_of_all _ (kernelListPDFReal_nonneg hL₁))]
  have hL01 := isValidKernelList_gammaKernelListStep hp hq hL₀ hL₁
  rw [kernelListMeasure, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_kernelListPDFReal (gammaKernelListStep p q L₀ L₁)).aemeasurable
    (ae_of_all _ (kernelListPDFReal_nonneg hL01))]
  trans ∫ x₁ in Ioi 0, kernelListPDFReal L₁ x₁ • (φ x₁ * gammaKernelTail L₀ (p * x₁ + q))
  · exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x₁ hx₁ ↦ by
      rw [kernelListPDFReal_of_nonpos L₁ (not_lt.mp (mem_Ioi.not.mp hx₁)), zero_smul]).symm
  · trans ∫ x₁ in Ioi 0, kernelListPDFReal (gammaKernelListStep p q L₀ L₁) x₁ • φ x₁
    · refine setIntegral_congr_fun measurableSet_Ioi fun x₁ hx₁ ↦ ?_
      simp only [smul_eq_mul]
      rw [← kernelTail_linear_mul_kernelListPDFReal hL₀ hL₁ hp hq hx₁]
      ring
    · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x₁ hx₁ ↦ by
        rw [kernelListPDFReal_of_nonpos (gammaKernelListStep p q L₀ L₁)
          (not_lt.mp (mem_Ioi.not.mp hx₁)), zero_smul]

private lemma integral_tail_kernelListMeasure {L : List (ℝ × ℝ × ℕ)} (hL : IsValidKernelList L)
    {w : ℝ} (hw : 0 ≤ w) :
    ∫ x : ℝ, (if w < x then (1 : ℝ) else 0) ∂(kernelListMeasure L) = gammaKernelTail L w := by
  rw [kernelListMeasure, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_kernelListPDFReal L).aemeasurable
    (ae_of_all _ (kernelListPDFReal_nonneg hL)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi w) fun x hx ↦ by
      simp [mem_Ioi.not.mp hx],
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [ite_eq_left (mem_Ioi.mp hx), smul_eq_mul, mul_one],
    setIntegral_Ioi_kernelListPDFReal hL hw]

private def chainPred (n : ℕ) (p q : Fin n → ℝ) (wLast : ℝ) (x : Fin (n + 1) → ℝ) : Prop :=
  (∀ t : Fin n, p t * x t.succ + q t < x t.castSucc) ∧ wLast < x (Fin.last n)

private lemma measurableSet_chainPred (n : ℕ) (p q : Fin n → ℝ) (wLast : ℝ) :
    MeasurableSet {x : Fin (n + 1) → ℝ | chainPred n p q wLast x} := by
  have heq : {x : Fin (n + 1) → ℝ | chainPred n p q wLast x} =
      (⋂ t : Fin n, {x : Fin (n + 1) → ℝ | p t * x t.succ + q t < x t.castSucc}) ∩
        {x : Fin (n + 1) → ℝ | wLast < x (Fin.last n)} := by
    ext x
    simp [chainPred]
  rw [heq]
  refine (MeasurableSet.iInter fun t ↦ ?_).inter
    (measurableSet_lt measurable_const (measurable_pi_apply (Fin.last n)))
  exact measurableSet_lt
    ((measurable_const.mul (measurable_pi_apply t.succ)).add measurable_const)
    (measurable_pi_apply t.castSucc)

private lemma chainPred_succ_iff (n : ℕ) (p q : Fin (n + 1) → ℝ) (wLast : ℝ)
    (x₀ x₁ : ℝ) (y : Fin n → ℝ) :
    chainPred (n + 1) p q wLast (Fin.cons x₀ (Fin.cons x₁ y)) ↔
      p 0 * x₁ + q 0 < x₀ ∧
        chainPred n (fun s ↦ p s.succ) (fun s ↦ q s.succ) wLast (Fin.cons x₁ y) := by
  simp only [chainPred, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.castSucc_zero, Fin.castSucc_succ]
  rw [← Fin.succ_last n, Fin.cons_succ]
  tauto

private lemma measurable_indicator_chainPred_cons {α : Type*} [MeasurableSpace α]
    {n : ℕ} (p q : Fin n → ℝ) (wLast : ℝ)
    {f : α → ℝ} (hf : Measurable f) {g : α → Fin n → ℝ} (hg : Measurable g) :
    Measurable fun a : α ↦
      ({y : Fin (n + 1) → ℝ | chainPred n p q wLast y}).indicator (fun _ ↦ (1 : ℝ))
        (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) (f a) (g a)) := by
  have hcons : Measurable fun a : α ↦
      Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) (f a) (g a) := by
    rw [measurable_pi_iff]
    exact Fin.cases hf (fun s ↦ (measurable_pi_apply s).comp hg)
  exact (measurable_const.indicator (measurableSet_chainPred n p q wLast)).comp hcons

private lemma integrable_indicator_chainPred_cons {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {n : ℕ} (p q : Fin n → ℝ) (wLast : ℝ)
    {f : α → ℝ} (hf : Measurable f) {g : α → Fin n → ℝ} (hg : Measurable g) :
    Integrable (fun a : α ↦
      ({y : Fin (n + 1) → ℝ | chainPred n p q wLast y}).indicator (fun _ ↦ (1 : ℝ))
        (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) (f a) (g a))) μ := by
  classical
  exact Integrable.of_bound
    (measurable_indicator_chainPred_cons p q wLast hf hg).aestronglyMeasurable
    1 (ae_of_all _ fun _ ↦ by
      simp only [Set.indicator_apply, Real.norm_eq_abs]
      split_ifs <;> norm_num)

private lemma integral_pi_chainPred :
    ∀ (n : ℕ) (L₀ : List (ℝ × ℝ × ℕ)) (_hL₀ : IsValidKernelList L₀)
      (L : Fin n → List (ℝ × ℝ × ℕ)) (_hL : ∀ t, IsValidKernelList (L t))
      (p q : Fin n → ℝ) (_hp : ∀ t, 0 ≤ p t) (_hq : ∀ t, 0 ≤ q t)
      (wLast : ℝ) (_hw : 0 ≤ wLast),
      ∫ x : Fin (n + 1) → ℝ,
          ({y : Fin (n + 1) → ℝ | chainPred n p q wLast y}).indicator (fun _ ↦ (1 : ℝ)) x
          ∂(Measure.pi (Fin.cons (kernelListMeasure L₀) fun t ↦ kernelListMeasure (L t))) =
        gammaMixtureChain n L₀ L p q wLast
  | 0, L₀, hL₀, L, _, p, q, _, _, wLast, hw => by
      classical
      let μ : Fin 1 → Measure ℝ :=
        Fin.cons (kernelListMeasure L₀) fun t : Fin 0 ↦ kernelListMeasure (L t)
      have hfin : ∀ i, IsFiniteMeasure (μ i) := fun i ↦ by
        fin_cases i
        exact isFiniteMeasure_kernelListMeasure hL₀
      rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
      have hmeas : Measurable fun z : ℝ × (Fin 0 → ℝ) ↦
          ({y : Fin 1 → ℝ | chainPred 0 p q wLast y}).indicator (fun _ ↦ (1 : ℝ))
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm z) :=
        (measurable_const.indicator (measurableSet_chainPred 0 p q wLast)).comp
          (MeasurableEquiv.measurable _)
      have hint : Integrable (fun z : ℝ × (Fin 0 → ℝ) ↦
          ({y : Fin 1 → ℝ | chainPred 0 p q wLast y}).indicator (fun _ ↦ (1 : ℝ))
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm z))
          ((μ 0).prod (Measure.pi fun i : Fin 0 ↦ μ i.succ)) :=
        Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
          simp only [Set.indicator_apply, Real.norm_eq_abs]
          split_ifs <;> norm_num)
      simp only [Fin.zero_succAbove] at hint ⊢
      rw [integral_prod _ hint]
      have hcongr :
          (fun x₀ : ℝ ↦ ∫ y : Fin 0 → ℝ,
            ({y' : Fin 1 → ℝ | chainPred 0 p q wLast y'}).indicator (fun _ ↦ (1 : ℝ))
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm (x₀, y))
            ∂(Measure.pi fun i : Fin 0 ↦ μ i.succ)) =
          fun x₀ : ℝ ↦ if wLast < x₀ then (1 : ℝ) else 0 := by
        ext x₀
        have heq : ∀ y : Fin 0 → ℝ,
            ({y' : Fin 1 → ℝ | chainPred 0 p q wLast y'}).indicator (fun _ ↦ (1 : ℝ))
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm (x₀, y)) =
              if wLast < x₀ then (1 : ℝ) else 0 := fun y ↦ by
          simp [Set.indicator_apply, chainPred, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv]
        rw [integral_congr_ae (ae_of_all _ heq), integral_const, smul_eq_mul, measureReal_def]
        simp only [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
          ENNReal.toReal_one, one_mul]
      rw [hcongr]
      exact integral_tail_kernelListMeasure hL₀ hw
  | n + 1, L₀, hL₀, L, hL, p, q, hp, hq, wLast, hw => by
      classical
      have hfin₀ : IsFiniteMeasure (kernelListMeasure L₀) := isFiniteMeasure_kernelListMeasure hL₀
      have hfinL0 : IsFiniteMeasure (kernelListMeasure (L 0)) :=
        isFiniteMeasure_kernelListMeasure (hL 0)
      let μ : Fin (n + 2) → Measure ℝ :=
        Fin.cons (kernelListMeasure L₀) fun t : Fin (n + 1) ↦ kernelListMeasure (L t)
      have hfin : ∀ i, IsFiniteMeasure (μ i) := fun i ↦
        Fin.cases hfin₀ (fun t ↦ isFiniteMeasure_kernelListMeasure (hL t)) i
      let μtail : Fin (n + 1) → Measure ℝ :=
        Fin.cons (kernelListMeasure (L 0)) fun s : Fin n ↦ kernelListMeasure (L s.succ)
      have hfin_tail : ∀ i, IsFiniteMeasure (μtail i) := fun i ↦
        Fin.cases hfinL0 (fun s ↦ isFiniteMeasure_kernelListMeasure (hL s.succ)) i
      have hμ_eq : (fun i : Fin (n + 1) ↦ μ i.succ) = μtail :=
        funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      let ν : Measure (Fin n → ℝ) := Measure.pi fun s : Fin n ↦ kernelListMeasure (L s.succ)
      have hfin_ν : ∀ s : Fin n, IsFiniteMeasure (kernelListMeasure (L s.succ)) :=
        fun s ↦ isFiniteMeasure_kernelListMeasure (hL s.succ)
      have hν_fin : IsFiniteMeasure ν := inferInstance
      let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0).symm
      let e₂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
      have hmp₁ : MeasurePreserving e₁ ((kernelListMeasure L₀).prod (Measure.pi μtail))
          (Measure.pi μ) := by
        rw [← hμ_eq]
        exact (measurePreserving_piFinSuccAbove μ 0).symm
      have hmp₂ : MeasurePreserving e₂ ((kernelListMeasure (L 0)).prod ν) (Measure.pi μtail) :=
        (measurePreserving_piFinSuccAbove μtail 0).symm
      have hmp₁₂ : MeasurePreserving (Prod.map id e₂)
          ((kernelListMeasure L₀).prod ((kernelListMeasure (L 0)).prod ν))
          ((kernelListMeasure L₀).prod (Measure.pi μtail)) :=
        (MeasurePreserving.id (μ := kernelListMeasure L₀)).prod hmp₂
      have hmp_assoc : MeasurePreserving MeasurableEquiv.prodAssoc
          (((kernelListMeasure L₀).prod (kernelListMeasure (L 0))).prod ν)
          ((kernelListMeasure L₀).prod ((kernelListMeasure (L 0)).prod ν)) :=
        MeasureTheory.measurePreserving_prodAssoc _ _ _
      rw [← hmp₁.integral_comp',
        ← hmp₁₂.integral_comp (MeasurableEmbedding.id.prodMap e₂.measurableEmbedding),
        ← hmp_assoc.integral_comp']
      let p' : Fin n → ℝ := fun s ↦ p s.succ
      let q' : Fin n → ℝ := fun s ↦ q s.succ
      have hrew : ∀ w : (ℝ × ℝ) × (Fin n → ℝ),
          ({y : Fin (n + 2) → ℝ | chainPred (n + 1) p q wLast y}).indicator (fun _ ↦ (1 : ℝ))
            (e₁ ((Prod.map id e₂) (MeasurableEquiv.prodAssoc w))) =
          if p 0 * w.1.2 + q 0 < w.1.1 then
            ({y : Fin (n + 1) → ℝ | chainPred n p' q' wLast y}).indicator (fun _ ↦ (1 : ℝ))
              (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) w.1.2 w.2)
          else 0 := fun w ↦ by
        have hpassoc : MeasurableEquiv.prodAssoc w = (w.1.1, (w.1.2, w.2)) := rfl
        have he_eq : e₁ ((Prod.map id e₂) (MeasurableEquiv.prodAssoc w)) =
            Fin.cons (α := fun _ : Fin (n + 2) ↦ ℝ) w.1.1
              (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) w.1.2 w.2) := by
          rw [hpassoc]
          simp [e₁, e₂, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
        rw [he_eq]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, chainPred_succ_iff]
        by_cases h1 : p 0 * w.1.2 + q 0 < w.1.1 <;>
          by_cases h2 : chainPred n p' q' wLast
            (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) w.1.2 w.2) <;>
          simp [h1, h2, p', q']
      simp_rw [hrew]
      have hF_meas : Measurable fun w : (ℝ × ℝ) × (Fin n → ℝ) ↦
          if p 0 * w.1.2 + q 0 < w.1.1 then
            ({y : Fin (n + 1) → ℝ | chainPred n p' q' wLast y}).indicator (fun _ ↦ (1 : ℝ))
              (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) w.1.2 w.2)
          else 0 :=
        Measurable.ite
          (measurableSet_lt
            ((measurable_const.mul (measurable_snd.comp measurable_fst)).add measurable_const)
            (measurable_fst.comp measurable_fst))
          (measurable_indicator_chainPred_cons p' q' wLast
            (measurable_snd.comp measurable_fst) measurable_snd)
          measurable_const
      have hF_int : Integrable (fun w : (ℝ × ℝ) × (Fin n → ℝ) ↦
          if p 0 * w.1.2 + q 0 < w.1.1 then
            ({y : Fin (n + 1) → ℝ | chainPred n p' q' wLast y}).indicator (fun _ ↦ (1 : ℝ))
              (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) w.1.2 w.2)
          else 0)
          (((kernelListMeasure L₀).prod (kernelListMeasure (L 0))).prod ν) :=
        Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
          simp only [Set.indicator_apply, Real.norm_eq_abs]
          split_ifs <;> norm_num)
      rw [integral_prod_symm _ hF_int]
      let L' : List (ℝ × ℝ × ℕ) := gammaKernelListStep (p 0) (q 0) L₀ (L 0)
      have hL' : IsValidKernelList L' :=
        isValidKernelList_gammaKernelListStep (hp 0) (hq 0) hL₀ (hL 0)
      have hfin'₀ : IsFiniteMeasure (kernelListMeasure L') := isFiniteMeasure_kernelListMeasure hL'
      have hinner : ∀ y : Fin n → ℝ,
          (∫ z : ℝ × ℝ,
            (if p 0 * z.2 + q 0 < z.1 then
              ({y' : Fin (n + 1) → ℝ | chainPred n p' q' wLast y'}).indicator (fun _ ↦ (1 : ℝ))
                (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) z.2 y)
            else 0)
            ∂((kernelListMeasure L₀).prod (kernelListMeasure (L 0)))) =
          ∫ x₁ : ℝ,
            ({y' : Fin (n + 1) → ℝ | chainPred n p' q' wLast y'}).indicator (fun _ ↦ (1 : ℝ))
              (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) x₁ y)
            ∂(kernelListMeasure L') := fun y ↦
        integral_prod_linear_threshold_kernelListMeasure hL₀ (hL 0) (hp 0) (hq 0)
          (measurable_indicator_chainPred_cons p' q' wLast measurable_id measurable_const)
          (C := 1) fun x₁ ↦ by
            simp only [Set.indicator_apply, Real.norm_eq_abs]
            split_ifs <;> norm_num
      simp_rw [hinner]
      let μ' : Fin (n + 1) → Measure ℝ :=
        Fin.cons (kernelListMeasure L') fun s : Fin n ↦ kernelListMeasure (L s.succ)
      have hfin' : ∀ i, IsFiniteMeasure (μ' i) := fun i ↦
        Fin.cases hfin'₀ (fun s ↦ isFiniteMeasure_kernelListMeasure (hL s.succ)) i
      have hmp' : MeasurePreserving e₂ ((kernelListMeasure L').prod ν) (Measure.pi μ') :=
        (measurePreserving_piFinSuccAbove μ' 0).symm
      rw [← integral_prod_symm _ (integrable_indicator_chainPred_cons _ p' q' wLast
        measurable_fst measurable_snd)]
      have hrew2 : ∀ w : ℝ × (Fin n → ℝ),
          e₂ w = Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) w.1 w.2 := fun w ↦ by
        simp [e₂, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      simp_rw [← hrew2]
      rw [hmp'.integral_comp', gammaMixtureChain_succ]
      exact integral_pi_chainPred n L' hL' (fun s ↦ L s.succ) (fun s ↦ hL s.succ)
        p' q' (fun s ↦ hp s.succ) (fun s ↦ hq s.succ) wLast hw

end FubiniKernelReduction

section MainTheorems

/-- General `n`-step nested linear-threshold survival probability for `n + 1` mutually independent
finite Gamma / Erlang mixture random variables `X : Fin (n + 1) → Ω → ℝ`. -/
theorem iIndepFun_gammaMixtureMeasure_prob_chain
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ι : Fin (n + 1) → Type*} [∀ t, Fintype (ι t)]
    {w scale : ∀ t, ι t → ℝ} {shape : ∀ t, ι t → ℕ}
    (hmix : ∀ t, IsGammaMixture (w t) (scale t) (shape t))
    {X : Fin (n + 1) → Ω → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ t, HasLaw (X t) (gammaMixtureMeasure (w t) (scale t) (shape t)) P)
    {p q : Fin n → ℝ} (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t)
    {wLast : ℝ} (hw : 0 ≤ wLast) :
    P.real {ω | (∀ t : Fin n, p t * X t.succ ω + q t < X t.castSucc ω) ∧
        wLast < X (Fin.last n) ω} =
      gammaMixtureChain n
        (gammaMixtureKernels (w 0) (scale 0) (shape 0))
        (fun t : Fin n ↦ gammaMixtureKernels (w t.succ) (scale t.succ) (shape t.succ))
        p q wLast := by
  have hpi : HasLaw (fun ω t ↦ X t ω)
      (Measure.pi fun t ↦ gammaMixtureMeasure (w t) (scale t) (shape t)) P := by
    refine ⟨AEMeasurable.of_eval fun t ↦ (hLaw t).aemeasurable, ?_⟩
    rw [hIndep.map_fun_eq_pi_map fun t ↦ (hLaw t).aemeasurable]
    simp_rw [(hLaw _).map_eq]
  have hset : {ω | (∀ t : Fin n, p t * X t.succ ω + q t < X t.castSucc ω) ∧
      wLast < X (Fin.last n) ω} =
      (fun ω t ↦ X t ω) ⁻¹' {x : Fin (n + 1) → ℝ | chainPred n p q wLast x} := by
    ext ω
    simp [chainPred]
  rw [hset, ← map_measureReal_apply_of_aemeasurable hpi.aemeasurable
      (measurableSet_chainPred n p q wLast),
    hpi.map_eq, ← integral_indicator_one (measurableSet_chainPred n p q wLast)]
  have hmeas_eq :
      (fun t : Fin (n + 1) ↦ gammaMixtureMeasure (w t) (scale t) (shape t)) =
      Fin.cons (kernelListMeasure (gammaMixtureKernels (w 0) (scale 0) (shape 0)))
        (fun t : Fin n ↦
          kernelListMeasure (gammaMixtureKernels (w t.succ) (scale t.succ) (shape t.succ))) :=
    funext fun t ↦ Fin.cases
      (gammaMixtureMeasure_eq_kernelListMeasure (hmix 0))
      (fun j ↦ gammaMixtureMeasure_eq_kernelListMeasure (hmix j.succ)) t
  rw [hmeas_eq]
  exact integral_pi_chainPred n
    (gammaMixtureKernels (w 0) (scale 0) (shape 0))
    (isValidKernelList_gammaMixtureKernels (hmix 0))
    (fun t : Fin n ↦ gammaMixtureKernels (w t.succ) (scale t.succ) (shape t.succ))
    (fun t : Fin n ↦ isValidKernelList_gammaMixtureKernels (hmix t.succ))
    p q hp hq wLast hw

/-- 1-step nested linear-threshold survival probability for two independent finite Gamma / Erlang
mixture random variables `X₀` and `X₁`:
`P.real {ω | p₀ * X₁ ω + q₀ < X₀ ω ∧ w₁ < X₁ ω} = gammaMixtureChainOne w₀ Ω₀ μ₀ w₁ Ω₁ μ₁ p₀ q₀ w₁`.
-/
theorem indepFun_gammaMixtureMeasure_prob_chain_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    {w₀ Ω₀ : ι₀ → ℝ} {μ₀ : ι₀ → ℕ}
    {w₁ Ω₁ : ι₁ → ℝ} {μ₁ : ι₁ → ℕ}
    (hmix₀ : IsGammaMixture w₀ Ω₀ μ₀) (hmix₁ : IsGammaMixture w₁ Ω₁ μ₁)
    {X₀ X₁ : Ω → ℝ} (hIndep : IndepFun X₀ X₁ P)
    (hX₀ : HasLaw X₀ (gammaMixtureMeasure w₀ Ω₀ μ₀) P)
    (hX₁ : HasLaw X₁ (gammaMixtureMeasure w₁ Ω₁ μ₁) P)
    {p₀ q₀ wLast : ℝ} (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) (hw : 0 ≤ wLast) :
    P.real {ω | p₀ * X₁ ω + q₀ < X₀ ω ∧ wLast < X₁ ω} =
      gammaMixtureChainOne w₀ Ω₀ μ₀ w₁ Ω₁ μ₁ p₀ q₀ wLast := by
  have hprob₀ := isProbabilityMeasure_gammaMixtureMeasure hmix₀
  have hP : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := X₀),
      ← Measure.map_apply_of_aemeasurable hX₀.aemeasurable MeasurableSet.univ,
      hX₀.map_eq, measure_univ]⟩
  have hprod : HasLaw (fun ω ↦ (X₀ ω, X₁ ω))
      ((gammaMixtureMeasure w₀ Ω₀ μ₀).prod (gammaMixtureMeasure w₁ Ω₁ μ₁)) P :=
    hIndep.hasLaw_prod hX₀ hX₁
  have hs : MeasurableSet {z : ℝ × ℝ | p₀ * z.2 + q₀ < z.1 ∧ wLast < z.2} :=
    (measurableSet_lt ((measurable_const.mul measurable_snd).add measurable_const)
      measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
  have hset : {ω | p₀ * X₁ ω + q₀ < X₀ ω ∧ wLast < X₁ ω} =
      (fun ω ↦ (X₀ ω, X₁ ω)) ⁻¹' {z : ℝ × ℝ | p₀ * z.2 + q₀ < z.1 ∧ wLast < z.2} := by
    ext ω; simp
  rw [hset, ← map_measureReal_apply_of_aemeasurable hprod.aemeasurable hs, hprod.map_eq,
    ← integral_indicator_one hs, gammaMixtureMeasure_eq_kernelListMeasure hmix₀,
    gammaMixtureMeasure_eq_kernelListMeasure hmix₁]
  have hind :
      (fun z : ℝ × ℝ ↦
        ({q : ℝ × ℝ | p₀ * q.2 + q₀ < q.1 ∧ wLast < q.2}).indicator (1 : ℝ × ℝ → ℝ) z) =
      fun z : ℝ × ℝ ↦
        if p₀ * z.2 + q₀ < z.1 then (if wLast < z.2 then (1 : ℝ) else 0) else 0 := by
    ext z
    simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
    by_cases h1 : p₀ * z.2 + q₀ < z.1 <;> by_cases h2 : wLast < z.2 <;> simp [h1, h2]
  rw [hind,
    integral_prod_linear_threshold_kernelListMeasure
      (isValidKernelList_gammaMixtureKernels hmix₀)
      (isValidKernelList_gammaMixtureKernels hmix₁)
      hp₀ hq₀
      (φ := fun x₁ : ℝ ↦ if wLast < x₁ then (1 : ℝ) else 0)
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
      (C := 1) (fun x₁ ↦ by split_ifs <;> simp),
    integral_tail_kernelListMeasure
      (isValidKernelList_gammaKernelListStep hp₀ hq₀
        (isValidKernelList_gammaMixtureKernels hmix₀)
        (isValidKernelList_gammaMixtureKernels hmix₁)) hw,
    ← gammaMixtureChain_zero _ (fun _ : Fin 0 ↦ []) (fun _ ↦ 0) (fun _ ↦ 0),
    ← gammaMixtureChain_one_eq_gammaMixtureChainOne]
  rfl

/-- 2-step nested linear-threshold survival probability for three mutually independent finite
Gamma / Erlang mixture random variables `X : Fin 3 → Ω → ℝ`:
`P.real {ω | p₀ * X 1 ω + q₀ < X 0 ω ∧ p₁ * X 2 ω + q₁ < X 1 ω ∧ wLast < X 2 ω} =`
`gammaMixtureChainTwo (w 0) (Ω 0) (μ 0) (w 1) (Ω 1) (μ 1) (w 2) (Ω 2) (μ 2) p₀ q₀ p₁ q₁ wLast`.
-/
theorem iIndepFun_gammaMixtureMeasure_prob_chain_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Fin 3 → Type*} [∀ t, Fintype (ι t)]
    {w Ω_scale : ∀ t, ι t → ℝ} {μ : ∀ t, ι t → ℕ}
    (hmix : ∀ t, IsGammaMixture (w t) (Ω_scale t) (μ t))
    {X : Fin 3 → Ω → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ t, HasLaw (X t) (gammaMixtureMeasure (w t) (Ω_scale t) (μ t)) P)
    {p₀ q₀ p₁ q₁ wLast : ℝ}
    (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁) (hw : 0 ≤ wLast) :
    P.real {ω | p₀ * X 1 ω + q₀ < X 0 ω ∧ p₁ * X 2 ω + q₁ < X 1 ω ∧ wLast < X 2 ω} =
      gammaMixtureChainTwo (w 0) (Ω_scale 0) (μ 0) (w 1) (Ω_scale 1) (μ 1)
        (w 2) (Ω_scale 2) (μ 2) p₀ q₀ p₁ q₁ wLast := by
  have hp : ∀ t : Fin 2, 0 ≤ (![p₀, p₁] : Fin 2 → ℝ) t := fun t ↦ by
    fin_cases t <;> assumption
  have hq : ∀ t : Fin 2, 0 ≤ (![q₀, q₁] : Fin 2 → ℝ) t := fun t ↦ by
    fin_cases t <;> assumption
  have hmain := iIndepFun_gammaMixtureMeasure_prob_chain hmix hIndep hLaw hp hq hw
  have hset :
      {ω | p₀ * X 1 ω + q₀ < X 0 ω ∧ p₁ * X 2 ω + q₁ < X 1 ω ∧ wLast < X 2 ω} =
      {ω | (∀ t : Fin 2, (![p₀, p₁] : Fin 2 → ℝ) t * X t.succ ω +
          (![q₀, q₁] : Fin 2 → ℝ) t < X t.castSucc ω) ∧
        wLast < X (Fin.last 2) ω} := by
    ext ω
    simp [Fin.forall_fin_two, and_assoc]
  rw [hset, hmain, ← gammaMixtureChain_two_eq_gammaMixtureChainTwo]
  rfl

end MainTheorems

section Witnesses

private lemma isGammaMixture_unitExp :
    IsGammaMixture (![1] : Fin 1 → ℝ) ![1] ![1] :=
  isGammaMixture_iff.mpr ⟨fun k ↦ by fin_cases k; exact zero_le_one, by simp,
    fun k ↦ by fin_cases k; exact zero_lt_one, fun k ↦ by fin_cases k; exact le_rfl⟩

/-- Active concrete exponential witness for `gammaMixtureChainOne` and
`indepFun_gammaMixtureMeasure_prob_chain_one`: for independent unit-rate exponential variables
`X₀, X₁ ~ Exp(1)`, `P(X₁ + 1 < X₀ ∧ 0 < X₁) = exp (-1) / 2`. -/
theorem witness_gammaMixtureChainOne_exp :
    let w : Fin 1 → ℝ := ![1]
    let s : Fin 1 → ℝ := ![1]
    let μ : Fin 1 → ℕ := ![1]
    let P : Measure (ℝ × ℝ) := (gammaMixtureMeasure w s μ).prod (gammaMixtureMeasure w s μ)
    gammaMixtureChainOne w s μ w s μ 1 1 0 = Real.exp (-1) / 2 ∧
      P.real {ω : ℝ × ℝ | 1 * ω.2 + 1 < ω.1 ∧ 0 < ω.2} = Real.exp (-1) / 2 := by
  intro w s μ P
  have hm : IsGammaMixture w s μ := isGammaMixture_unitExp
  have hprob := isProbabilityMeasure_gammaMixtureMeasure hm
  have hval : gammaMixtureChainOne w s μ w s μ 1 1 0 = Real.exp (-1) / 2 := by
    rw [gammaMixtureChainOne_def]
    simp_rw [gammaKernelCoeff_def]
    dsimp [w, s, μ]
    simp
    ring
  refine ⟨hval, ?_⟩
  have hX₀ : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gammaMixtureMeasure w s μ) P :=
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
  have hX₁ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gammaMixtureMeasure w s μ) P :=
    ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P := by
    refine indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable |>.mpr ?_
    have hid : (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id := funext fun ω ↦ Prod.mk.eta
    rw [hX₀.map_eq, hX₁.map_eq, hid, Measure.map_id]
  rw [indepFun_gammaMixtureMeasure_prob_chain_one hm hm hindep hX₀ hX₁
    zero_le_one zero_le_one le_rfl, hval]

/-- Active concrete 2-step exponential witness for `gammaMixtureChainTwo` and
`iIndepFun_gammaMixtureMeasure_prob_chain_two`: for three i.i.d. unit-rate exponential variables
`X₀, X₁, X₂ ~ Exp(1)`, `P(X₁ + 1 < X₀ ∧ X₂ < X₁ ∧ 0 < X₂) = exp (-1) / 6`. -/
theorem witness_gammaMixtureChainTwo_exp :
    let w : Fin 1 → ℝ := ![1]
    let s : Fin 1 → ℝ := ![1]
    let μ : Fin 1 → ℕ := ![1]
    let P : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ gammaMixtureMeasure w s μ
    gammaMixtureChainTwo w s μ w s μ w s μ 1 1 1 0 0 = Real.exp (-1) / 6 ∧
      P.real {ω : Fin 3 → ℝ | 1 * ω 1 + 1 < ω 0 ∧ 1 * ω 2 + 0 < ω 1 ∧ 0 < ω 2} =
        Real.exp (-1) / 6 := by
  intro w s μ P
  have hm : IsGammaMixture w s μ := isGammaMixture_unitExp
  have hprob := isProbabilityMeasure_gammaMixtureMeasure hm
  have hval : gammaMixtureChainTwo w s μ w s μ w s μ 1 1 1 0 0 = Real.exp (-1) / 6 := by
    rw [gammaMixtureChainTwo_def]
    simp_rw [gammaKernelCoeff_def]
    dsimp [w, s, μ]
    simp
    ring
  refine ⟨hval, ?_⟩
  have hLaw : ∀ t : Fin 3, HasLaw (fun ω : Fin 3 → ℝ ↦ ω t) (gammaMixtureMeasure w s μ) P :=
    fun t ↦ ⟨(measurable_pi_apply t).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 3 ↦ gammaMixtureMeasure w s μ) t).map_eq⟩
  have hindep : iIndepFun (fun (t : Fin 3) (ω : Fin 3 → ℝ) ↦ ω t) P :=
    iIndepFun_iff_map_fun_eq_pi_map (fun t ↦ (measurable_pi_apply t).aemeasurable) |>.mpr (by
      have hid : (fun (ω : Fin 3 → ℝ) (t : Fin 3) ↦ ω t) = id := rfl
      have hmap : (fun t : Fin 3 ↦ gammaMixtureMeasure w s μ) =
          fun t : Fin 3 ↦ P.map (fun ω : Fin 3 → ℝ ↦ ω t) :=
        funext fun t ↦ (hLaw t).map_eq.symm
      rw [hid, Measure.map_id, ← hmap])
  rw [iIndepFun_gammaMixtureMeasure_prob_chain_two (fun _ ↦ hm) hindep hLaw
    zero_le_one zero_le_one zero_le_one le_rfl le_rfl, hval]

/-- Sharpness witness for the nonnegative threshold hypothesis `0 ≤ q₀`: for independent
unit-rate exponential variables `X₀, X₁ ~ Exp(1)` with `p₀ = 0`, negative threshold `q₀ = -1`, and
`wLast = 0`, the true probability is `1` whereas `gammaMixtureChainOne` evaluates to `exp 1 ≠ 1`. -/
theorem witness_gammaMixtureChainOne_sharpness_neg_threshold :
    let w : Fin 1 → ℝ := ![1]
    let s : Fin 1 → ℝ := ![1]
    let μ : Fin 1 → ℕ := ![1]
    let P : Measure (ℝ × ℝ) := (gammaMixtureMeasure w s μ).prod (gammaMixtureMeasure w s μ)
    P.real {ω : ℝ × ℝ | 0 * ω.2 + (-1) < ω.1 ∧ 0 < ω.2} = 1 ∧
      gammaMixtureChainOne w s μ w s μ 0 (-1) 0 = Real.exp 1 ∧
      P.real {ω : ℝ × ℝ | 0 * ω.2 + (-1) < ω.1 ∧ 0 < ω.2} ≠
        gammaMixtureChainOne w s μ w s μ 0 (-1) 0 := by
  intro w s μ P
  have hm : IsGammaMixture w s μ := isGammaMixture_unitExp
  have hprob := isProbabilityMeasure_gammaMixtureMeasure hm
  have hae₁ : ∀ᵐ ω : ℝ × ℝ ∂P, 0 < ω.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_pos_gammaMixtureMeasure w s μ)
  have hae₂ : ∀ᵐ ω : ℝ × ℝ ∂P, 0 < ω.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_pos_gammaMixtureMeasure w s μ)
  have hae : ∀ᵐ ω ∂P, 0 * ω.2 + (-1) < ω.1 ∧ 0 < ω.2 := by
    filter_upwards [hae₁, hae₂] with ω h1 h2
    exact ⟨by linarith, h2⟩
  have hprob_one : P.real {ω : ℝ × ℝ | 0 * ω.2 + (-1) < ω.1 ∧ 0 < ω.2} = 1 := by
    have huniv : {ω : ℝ × ℝ | 0 * ω.2 + (-1) < ω.1 ∧ 0 < ω.2} =ᵐ[P] (univ : Set (ℝ × ℝ)) := by
      filter_upwards [hae] with ω hω
      simp only [Set.mem_univ]
      exact iff_true_intro hω
    rw [measureReal_congr huniv, probReal_univ]
  have hchain : gammaMixtureChainOne w s μ w s μ 0 (-1) 0 = Real.exp 1 := by
    rw [gammaMixtureChainOne_def]
    simp_rw [gammaKernelCoeff_def]
    dsimp [w, s, μ]
    simp
  refine ⟨hprob_one, hchain, ?_⟩
  rw [hprob_one, hchain]
  exact ne_of_lt (Real.one_lt_exp_iff.mpr one_pos)

end Witnesses

end ProbabilityTheory
