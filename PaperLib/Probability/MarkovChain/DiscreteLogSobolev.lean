/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.MarkovChain.DisjointDecomposition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Discrete Logarithmic Sobolev Inequalities for Finite Markov Chains

Finite-state discrete logarithmic Sobolev entropy $\mathscr{L}_\pi(f) = \sum_{x} f(x)^2
\log(f(x)^2 / \|f\|_\pi^2)\,\pi(x)$, the discrete logarithmic Sobolev constant $\alpha(P)$ of a
Markov transition matrix $P$, the general entropy-dissipation inequality
$D_{\mathrm{KL}}(\mu K \Vert \pi) \le (1 - \alpha(K K^*))\,D_{\mathrm{KL}}(\mu \Vert \pi)$
and its reversible $l$-step contraction corollary, the spectral-gap comparison
$2\,\alpha(P) \le \gamma(P)$, and exact two-state logarithmic Sobolev constants (symmetric and
asymmetric) following Diaconis and Saloff-Coste (1996).

## Main declarations

* `ProbabilityTheory.logSobolevEntropy`, `ProbabilityTheory.logSobolevEntropy_nonneg`,
  `ProbabilityTheory.logSobolevEntropy_sqrt_div`,
  `ProbabilityTheory.l2Var_le_logSobolevEntropy`: log-Sobolev entropy functional
  $\mathscr{L}_\pi$, KL divergence identity, and variance comparison for nonnegative functions.
* `Matrix.logSobolevConstant`,
  `Matrix.logSobolevConstant_mul_logSobolevEntropy_le_dirichletEnergy`,
  `Matrix.two_mul_logSobolevConstant_le_spectralGap`,
  `Matrix.logSobolevConstant_le_one`: discrete log-Sobolev constant $\alpha(P)$ and spectral-gap
  upper bound.
* `ProbabilityTheory.discreteKLDiv_vecMul_le_of_logSobolevConstant`,
  `ProbabilityTheory.discreteKLDiv_vecMul_pow_le_of_logSobolevConstant`: Diaconis–Saloff-Coste KL
  contraction bounds.
* `Matrix.logSobolevConstant_two_state_symm`,
  `Matrix.logSobolevConstant_two_state_lt`: exact two-state symmetric and asymmetric log-Sobolev
  constants.
* `Matrix.logSobolevConstant_flipChainFinTwo`,
  `Matrix.logSobolevConstant_asymmetricTwoState`: concrete nontrivial witnesses on `Fin 2`.
-/

public section

open scoped BigOperators Matrix Topology
open Finset InformationTheory

namespace ProbabilityTheory

/-! ### 1. Discrete logarithmic Sobolev entropy $\mathscr{L}_\pi(f)$ -/

section LogSobolevEntropy

variable {S : Type*} [Fintype S]

/-- Discrete logarithmic Sobolev entropy
$\mathscr{L}_\pi(f) = \sum_{x} f(x)^2 \log(f(x)^2 / \|f\|_\pi^2)\,\pi(x)$. -/
noncomputable def logSobolevEntropy (π f : S → ℝ) : ℝ :=
  ∑ x : S, f x ^ 2 * Real.log (f x ^ 2 / l2Inner π f f) * π x

/-- Definitional unfolding of `ProbabilityTheory.logSobolevEntropy`. -/
lemma logSobolevEntropy_def (π f : S → ℝ) :
    logSobolevEntropy π f = ∑ x : S, f x ^ 2 * Real.log (f x ^ 2 / l2Inner π f f) * π x := by
  rfl

@[simp, grind =]
lemma logSobolevEntropy_zero (π : S → ℝ) : logSobolevEntropy π 0 = 0 := by
  simp [logSobolevEntropy_def]

@[simp]
lemma logSobolevEntropy_abs (π f : S → ℝ) :
    logSobolevEntropy π (fun x ↦ |f x|) = logSobolevEntropy π f := by
  simp only [logSobolevEntropy_def, l2Inner_def, sq_abs]
  have hl2 : (∑ x : S, π x * (|f x| * |f x|)) = ∑ x : S, π x * (f x * f x) := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sq, sq_abs, sq]
  rw [hl2]

/-- Constant functions have vanishing discrete logarithmic Sobolev entropy under probability
weights. -/
lemma logSobolevEntropy_const {π : S → ℝ} (hπ : IsProbDist π) (c : ℝ) :
    logSobolevEntropy π (fun _ ↦ c) = 0 := by
  by_cases hc : c = 0
  · subst hc; simp [logSobolevEntropy_def]
  · have hcc : l2Inner π (fun _ ↦ c) (fun _ ↦ c) = c ^ 2 := by
      rw [l2Inner_def]
      calc ∑ x : S, π x * (c * c) = (∑ x : S, π x) * c ^ 2 := by
            rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
        _ = c ^ 2 := by rw [hπ.sum_eq_one, one_mul]
    simp [logSobolevEntropy_def, hcc, div_self (pow_ne_zero 2 hc)]

/-- Quadratic scaling $\mathscr{L}_\pi(c f) = c^2\,\mathscr{L}_\pi(f)$. -/
theorem logSobolevEntropy_smul (π : S → ℝ) (c : ℝ) (f : S → ℝ) :
    logSobolevEntropy π (c • f) = c ^ 2 * logSobolevEntropy π f := by
  by_cases hc : c = 0
  · subst hc; simp [logSobolevEntropy_def]
  · have hl2 : l2Inner π (c • f) (c • f) = c ^ 2 * l2Inner π f f := by
      rw [l2Inner_smul_left, l2Inner_comm, l2Inner_smul_left, l2Inner_comm]; ring
    rw [logSobolevEntropy_def, logSobolevEntropy_def, mul_sum, hl2]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    have hdiv : c ^ 2 * f x ^ 2 / (c ^ 2 * l2Inner π f f) = f x ^ 2 / l2Inner π f f :=
      mul_div_mul_left _ _ (pow_ne_zero 2 hc)
    rw [hdiv]; ring

/-- KL divergence representation of `logSobolevEntropy` when $\|f\|_\pi^2 > 0$. -/
theorem logSobolevEntropy_eq_mul_discreteKLDiv {π f : S → ℝ} (hf : 0 < l2Inner π f f) :
    logSobolevEntropy π f =
      l2Inner π f f * discreteKLDiv (fun x ↦ π x * f x ^ 2 / l2Inner π f f) π := by
  rw [logSobolevEntropy_def, discreteKLDiv_eq_sum, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hfx : f x = 0
  · simp [hfx]
  · by_cases hπx : π x = 0
    · simp [hπx]
    · have hdiv : (π x * f x ^ 2 / l2Inner π f f) / π x = f x ^ 2 / l2Inner π f f := by
        field_simp [hπx, hf.ne']
      rw [hdiv]
      field_simp [hf.ne']

/-- Nonnegativity of `logSobolevEntropy` when $\pi$ is a probability distribution. -/
theorem logSobolevEntropy_nonneg {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    0 ≤ logSobolevEntropy π f := by
  rcases eq_or_lt_of_le (l2Inner_self_nonneg hπ.nonneg f) with h0 | hpos
  · rw [logSobolevEntropy_def]
    have hall := (sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hπ.nonneg x) (mul_self_nonneg (f x))).mp h0.symm
    refine sum_nonneg fun x _ ↦ ?_
    rcases mul_eq_zero.mp (hall x (mem_univ x)) with hπ0 | hff
    · simp [hπ0]
    · simp [mul_self_eq_zero.mp hff]
  · rw [logSobolevEntropy_eq_mul_discreteKLDiv hpos]
    refine mul_nonneg hpos.le (discreteKLDiv_nonneg ?_ hπ.nonneg ?_ hπ.sum_eq_one ?_)
    · exact fun x ↦ div_nonneg (mul_nonneg (hπ.nonneg x) (sq_nonneg _)) hpos.le
    · rw [← sum_div, show ∑ x : S, π x * f x ^ 2 = l2Inner π f f by
        rw [l2Inner_def]; exact sum_congr rfl fun _ _ ↦ by ring, div_self hpos.ne']
    · intro x hx; simp [hx]

/-- Density identity: $\mathscr{L}_\pi(\sqrt{\mu / \pi}) = D_{\mathrm{KL}}(\mu \Vert \pi)$ when
$\mu$ is a probability distribution and $\pi > 0$. -/
theorem logSobolevEntropy_sqrt_div {π μ : S → ℝ} (hπ : ∀ x, 0 < π x) (hμ : IsProbDist μ) :
    logSobolevEntropy π (fun x ↦ √(μ x / π x)) = discreteKLDiv μ π := by
  have hsq (x : S) : (√(μ x / π x)) ^ 2 = μ x / π x :=
    Real.sq_sqrt (div_nonneg (hμ.nonneg x) (hπ x).le)
  have hl2 : l2Inner π (fun x ↦ √(μ x / π x)) (fun x ↦ √(μ x / π x)) = 1 := by
    rw [l2Inner_def]
    calc ∑ x : S, π x * (√(μ x / π x) * √(μ x / π x))
        = ∑ x : S, π x * (√(μ x / π x)) ^ 2 := by
          exact sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ x : S, μ x := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [hsq, mul_div_cancel₀ _ (hπ x).ne']
      _ = 1 := hμ.sum_eq_one
  rw [logSobolevEntropy_def, discreteKLDiv_eq_sum, hl2]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [hsq, div_one, mul_right_comm, div_mul_cancel₀ _ (hπ x).ne']

/-- Logarithmic-entropy vs. variance inequality: for every probability distribution $\pi$ and
nonnegative function $f \ge 0$, $\mathrm{Var}_\pi(f) \le \mathscr{L}_\pi(f)$. -/
theorem l2Var_le_logSobolevEntropy {π f : S → ℝ} (hπ : IsProbDist π) (hf : ∀ x, 0 ≤ f x) :
    l2Var π f ≤ logSobolevEntropy π f := by
  set A : ℝ := l2Inner π f (fun _ ↦ 1)
  set B : ℝ := l2Inner π f f
  have hA_eq : A = ∑ x : S, π x * f x := by simp [A, l2Inner_def]
  have hB_eq : B = ∑ x : S, π x * f x ^ 2 := by
    simp_rw [B, l2Inner_def, ← sq]
  have hA_nn : 0 ≤ A := hA_eq ▸ sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) (hf x)
  have hB_nn : 0 ≤ B := l2Inner_self_nonneg hπ.nonneg f
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hA0' : l2Inner π f (fun _ ↦ 1) = 0 := hA0.symm
    rw [l2Var_def, hA0', zero_pow two_ne_zero, sub_zero]
    have hall := (sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hπ.nonneg x) (hf x)).mp (hA_eq ▸ hA0.symm)
    have hB0 : B = 0 := by
      rw [hB_eq]; refine sum_eq_zero fun x hx ↦ ?_
      rcases mul_eq_zero.mp (hall x hx) with hπ0 | hf0
      · simp [hπ0]
      · simp [hf0]
    change B ≤ logSobolevEntropy π f
    rw [hB0]; exact logSobolevEntropy_nonneg hπ f
  · have hAB : A ^ 2 ≤ B := by
      have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset S)
        (fun x ↦ √(π x)) (fun x ↦ √(π x) * f x)
      have h1 : ∑ x : S, √(π x) * (√(π x) * f x) = A := by
        rw [hA_eq]; refine sum_congr rfl fun x _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hπ.nonneg x)]
      have h2 : ∑ x : S, (√(π x)) ^ 2 = 1 := by
        simpa [Real.sq_sqrt (hπ.nonneg _)] using hπ.sum_eq_one
      have h3 : ∑ x : S, (√(π x) * f x) ^ 2 = B := by
        rw [hB_eq]; refine sum_congr rfl fun x _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hπ.nonneg x)]
      rwa [h1, h2, h3, one_mul] at hcs
    have hB_pos : 0 < B := lt_of_lt_of_le (sq_pos_of_pos hA_pos) hAB
    have hkl := discreteKLDiv_nonneg (X := S)
      (p := fun x ↦ π x * f x ^ 2 / B) (q := fun x ↦ π x * f x / A)
      (fun x ↦ div_nonneg (mul_nonneg (hπ.nonneg x) (sq_nonneg _)) hB_pos.le)
      (fun x ↦ div_nonneg (mul_nonneg (hπ.nonneg x) (hf x)) hA_pos.le)
      (by rw [← sum_div, ← hB_eq, div_self hB_pos.ne'])
      (by rw [← sum_div, ← hA_eq, div_self hA_pos.ne'])
      (fun x hx ↦ by
        rcases div_eq_zero_iff.mp hx with hnum | hden
        · rcases mul_eq_zero.mp hnum with hπ0 | hf0
          · simp [hπ0]
          · simp [hf0]
        · exact absurd hden hA_pos.ne')
    have hmul_kl : B * discreteKLDiv (fun x ↦ π x * f x ^ 2 / B)
        (fun x ↦ π x * f x / A) =
        (∑ x : S, π x * f x ^ 2 * Real.log (f x / A)) - B * Real.log (B / A ^ 2) := by
      rw [discreteKLDiv_eq_sum, mul_sum]
      have hBsum : B * Real.log (B / A ^ 2) =
          ∑ x : S, π x * f x ^ 2 * Real.log (B / A ^ 2) := by
        rw [← sum_mul, ← hB_eq]
      rw [hBsum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hfx : f x = 0
      · simp [hfx]
      · by_cases hπx : π x = 0
        · simp [hπx]
        · have hfpos : 0 < f x := lt_of_le_of_ne (hf x) (Ne.symm hfx)
          have hdiv : (π x * f x ^ 2 / B) / (π x * f x / A) = (f x / A) / (B / A ^ 2) := by
            field_simp [hπx, hfx, hA_pos.ne', hB_pos.ne']
          rw [hdiv, Real.log_div (div_pos hfpos hA_pos).ne'
            (div_pos hB_pos (sq_pos_of_pos hA_pos)).ne']
          field_simp [hB_pos.ne']
    have hlog_bound : B * Real.log (B / A ^ 2) ≤ ∑ x : S, π x * f x ^ 2 * Real.log (f x / A) := by
      have hnn := mul_nonneg hB_pos.le hkl
      linarith
    have hL_id : logSobolevEntropy π f + B * Real.log (B / A ^ 2) =
        2 * ∑ x : S, π x * f x ^ 2 * Real.log (f x / A) := by
      rw [logSobolevEntropy_def, mul_sum]
      have hBsum : B * Real.log (B / A ^ 2) =
          ∑ x : S, π x * f x ^ 2 * Real.log (B / A ^ 2) := by
        rw [← sum_mul, ← hB_eq]
      rw [hBsum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hfx : f x = 0
      · simp [hfx]
      · have hfpos : 0 < f x := lt_of_le_of_ne (hf x) (Ne.symm hfx)
        have hmul : (f x ^ 2 / B) * (B / A ^ 2) = (f x / A) ^ 2 := by
          field_simp [hB_pos.ne', hA_pos.ne']
        rw [show f x ^ 2 * Real.log (f x ^ 2 / B) * π x +
            π x * f x ^ 2 * Real.log (B / A ^ 2) =
            π x * f x ^ 2 * (Real.log (f x ^ 2 / B) + Real.log (B / A ^ 2)) by ring,
          ← Real.log_mul (div_pos (sq_pos_of_pos hfpos) hB_pos).ne'
            (div_pos hB_pos (sq_pos_of_pos hA_pos)).ne',
          hmul, Real.log_pow, Nat.cast_ofNat]
        ring
    have hvar_bound : B - A ^ 2 ≤ B * Real.log (B / A ^ 2) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hA_pos) hB_pos)
      rw [← inv_div B (A ^ 2), Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hB_pos.le
      rw [neg_neg, inv_div] at hmul
      have hsimp : B * -(A ^ 2 / B - 1) = B - A ^ 2 := by field_simp [hB_pos.ne']; ring
      linarith
    have hvar_eq : l2Var π f = B - A ^ 2 := by rw [l2Var_def]
    linarith

end LogSobolevEntropy

end ProbabilityTheory

namespace Matrix

open ProbabilityTheory

/-! ### 2. Discrete logarithmic Sobolev constant $\alpha(P)$ and spectral gap bound -/

section LogSobolevConstant

variable {S : Type*} [Fintype S]

/-- Discrete logarithmic Sobolev constant
$\alpha(P) = \inf \{ \mathcal{E}_{P,\pi}(f) / \mathscr{L}_\pi(f) : \mathscr{L}_\pi(f) > 0 \}$
(returning $0$ on subsingletons where $\mathscr{L}_\pi \equiv 0$). -/
noncomputable def logSobolevConstant (P : Matrix S S ℝ) (π : S → ℝ) : ℝ := by
  classical
  exact if ∃ f : S → ℝ, 0 < logSobolevEntropy π f then
    sInf ((fun f : S → ℝ ↦ P.dirichletEnergy π f / logSobolevEntropy π f) ''
      {f : S → ℝ | 0 < logSobolevEntropy π f})
  else 0

/-- Definitional unfolding of `Matrix.logSobolevConstant`. -/
lemma logSobolevConstant_def (P : Matrix S S ℝ) (π : S → ℝ)
    [Decidable (∃ f : S → ℝ, 0 < logSobolevEntropy π f)] :
    P.logSobolevConstant π = if ∃ f : S → ℝ, 0 < logSobolevEntropy π f then
      sInf ((fun f : S → ℝ ↦ P.dirichletEnergy π f / logSobolevEntropy π f) ''
        {f : S → ℝ | 0 < logSobolevEntropy π f})
    else 0 := by
  change @ite _ (∃ f : S → ℝ, 0 < logSobolevEntropy π f) (Classical.propDecidable _) _ _ = _
  congr

/-- Nonnegativity of `P.logSobolevConstant π` for stationary stochastic matrices. -/
theorem logSobolevConstant_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x) :
    0 ≤ P.logSobolevConstant π := by
  classical
  rw [logSobolevConstant_def]
  split_ifs with hex
  · refine Real.sInf_nonneg fun r hr ↦ ?_
    rcases hr with ⟨f, hf, rfl⟩
    exact div_nonneg (dirichletEnergy_nonneg hP hstat hπ f) hf.le
  · exact le_rfl

/-- Fundamental log-Sobolev inequality: for every function $f : S \to \mathbb{R}$,
$\alpha(P)\,\mathscr{L}_\pi(f) \le \mathcal{E}_{P,\pi}(f)$. -/
theorem logSobolevConstant_mul_logSobolevEntropy_le_dirichletEnergy
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) (f : S → ℝ) :
    P.logSobolevConstant π * logSobolevEntropy π f ≤ P.dirichletEnergy π f := by
  classical
  have hL_nn : 0 ≤ logSobolevEntropy π f := logSobolevEntropy_nonneg hπ_prob f
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · rw [← hL0, mul_zero]
    exact dirichletEnergy_nonneg hP hstat hπ_prob.nonneg f
  · have hex : ∃ g : S → ℝ, 0 < logSobolevEntropy π g := ⟨f, hL_pos⟩
    have hbd : BddBelow ((fun g : S → ℝ ↦ P.dirichletEnergy π g / logSobolevEntropy π g) ''
        {g : S → ℝ | 0 < logSobolevEntropy π g}) := by
      refine ⟨0, fun r hr ↦ ?_⟩
      rcases hr with ⟨g, hg, rfl⟩
      exact div_nonneg (dirichletEnergy_nonneg hP hstat hπ_prob.nonneg g) hg.le
    have hle : P.logSobolevConstant π ≤ P.dirichletEnergy π f / logSobolevEntropy π f := by
      rw [logSobolevConstant_def, ite_eq_left_iff.mpr (fun h ↦ absurd hex h)]
      exact csInf_le hbd ⟨f, hL_pos, rfl⟩
    exact (le_div_iff₀ hL_pos).mp hle

private lemma exists_pos_logSobolevEntropy_of_nontrivial [Nontrivial S]
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    ∃ f : S → ℝ, 0 < logSobolevEntropy π f := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne S
  let f : S → ℝ := fun x ↦ if x = x₀ then 1 else 0
  have hpi0 : π x₀ < 1 := by
    have hsum := hπ_prob.sum_eq_one
    have hle : π x₀ + π x₁ ≤ ∑ x : S, π x := by
      rw [← sum_add_sum_compl {x₀, x₁} π]
      have hpair : ∑ x ∈ ({x₀, x₁} : Finset S), π x = π x₀ + π x₁ := sum_pair hne
      linarith [sum_nonneg (s := ({x₀, x₁} : Finset S)ᶜ) (fun x _ ↦ hπ_prob.nonneg x)]
    linarith [hπ x₁]
  have hl2 : l2Inner π f f = π x₀ := by
    rw [l2Inner_def]
    have hterm (x : S) : π x * (f x * f x) = if x = x₀ then π x₀ else 0 := by
      by_cases hx : x = x₀ <;> simp [f, hx]
    simp only [hterm, sum_ite_eq', mem_univ, ↓reduceIte]
  have hL : logSobolevEntropy π f = -π x₀ * Real.log (π x₀) := by
    rw [logSobolevEntropy_def, hl2]
    have hterm (x : S) :
        f x ^ 2 * Real.log (f x ^ 2 / π x₀) * π x =
          if x = x₀ then Real.log (1 / π x₀) * π x₀ else 0 := by
      by_cases hx : x = x₀ <;> simp [f, hx]
    simp only [hterm, sum_ite_eq', mem_univ, ↓reduceIte, one_div, Real.log_inv]
    ring
  refine ⟨f, ?_⟩
  rw [hL, neg_mul, neg_pos]
  exact mul_neg_of_pos_of_neg (hπ x₀) (Real.log_neg (hπ x₀) hpi0)

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
    have hpos : 0 ≤ (f b - f a) / (b - a) := hslope ▸ hnn c hc
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hmul := mul_nonneg hpos hba.le
    rw [div_mul_cancel₀ _ hba.ne'] at hmul
    linarith

private lemma ge_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) : f b ≤ f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
    have hle : (f b - f a) / (b - a) ≤ 0 := hslope ▸ hnp c hc
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hmul := mul_nonpos_of_nonpos_of_nonneg hle hba.le
    rw [div_mul_cancel₀ _ hba.ne'] at hmul
    linarith

private lemma hasDerivAt_two_mul_sq_log_sub {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun t : ℝ ↦ 2 * (1 + t) ^ 2 * Real.log (1 + t) - 2 * t)
      (4 * (1 + x) * Real.log (1 + x) + 2 * x) x := by
  have h1x : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have hsq : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t) ^ 2) (4 * (1 + x)) x := by
    convert (h1x.pow 2).const_mul (2 : ℝ) using 1
    ring
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
    h1x.log hx.ne'
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  convert (hsq.mul hlog).sub h2t using 1
  field_simp [hx.ne']
  ring

private lemma two_mul_sq_mul_log_one_add_ge {u : ℝ} (hu : -1 / 2 ≤ u) :
    3 * u ^ 2 - 2 * |u| ^ 3 ≤ 2 * (1 + u) ^ 2 * Real.log (1 + u) - 2 * u := by
  by_cases hu0 : 0 ≤ u
  · let ψ : ℝ → ℝ := fun t ↦ 2 * (1 + t) ^ 2 * Real.log (1 + t) - 2 * t - 3 * t ^ 2
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt ψ (4 * (1 + x) * Real.log (1 + x) - 4 * x) x := fun x hx ↦ by
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      have hsq3 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (3 : ℝ) using 1
        ring
      convert (hasDerivAt_two_mul_sq_log_sub hx1).sub hsq3 using 1
      ring
    have hnn : ∀ x ∈ Set.Ioo (0 : ℝ) u, 0 ≤ 4 * (1 + x) * Real.log (1 + x) - 4 * x := by
      intro x hx
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      have hlog := Real.one_sub_inv_le_log_of_pos hx1
      have hm := mul_le_mul_of_nonneg_left hlog hx1.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hx1.ne'] at hm
      linarith
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hle := le_of_hasDerivAt_nonneg hu0 hderiv hnn
    rw [hψ0] at hle
    have h3 : 0 ≤ 2 * |u| ^ 3 := by positivity
    dsimp only [ψ] at hle
    linarith
  · have hu_lt : u < 0 := lt_of_not_ge hu0
    let η : ℝ → ℝ := fun t ↦ 2 * (1 + t) ^ 2 * Real.log (1 + t) - 2 * t - (3 * t ^ 2 + 2 * t ^ 3)
    have hderiv : ∀ x ∈ Set.Icc u (0 : ℝ),
        HasDerivAt η (4 * (1 + x) * Real.log (1 + x) - 4 * x - 6 * x ^ 2) x := fun x hx ↦ by
      have hx1 : 0 < 1 + x := by linarith [hx.1, hu]
      have hpoly : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 + 2 * t ^ 3) (6 * x + 6 * x ^ 2) x := by
        convert ((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).add
          ((hasDerivAt_pow 3 x).const_mul (2 : ℝ)) using 1
        ring
      convert (hasDerivAt_two_mul_sq_log_sub hx1).sub hpoly using 1
      ring
    have hnp : ∀ x ∈ Set.Ioo u (0 : ℝ),
        4 * (1 + x) * Real.log (1 + x) - 4 * x - 6 * x ^ 2 ≤ 0 := by
      intro x hx
      have hx1 : 0 < 1 + x := by linarith [hx.1, hu]
      have hlog : Real.log (1 + x) ≤ x := by simpa using Real.log_le_sub_one_of_pos hx1
      have hm := mul_le_mul_of_nonneg_left hlog hx1.le
      nlinarith [sq_nonneg x]
    have hη0 : η 0 = 0 := by simp [η]
    have hle := ge_of_hasDerivAt_nonpos hu_lt.le hderiv hnp
    rw [hη0] at hle
    have habs : |u| ^ 3 = -u ^ 3 := by
      rw [abs_of_neg hu_lt]
      ring
    rw [habs]
    dsimp only [η] at hle
    linarith

/-- Spectral gap upper bound: on a nontrivial state space with strictly positive reversible
probability distribution $\pi$, $2\,\alpha(P) \le \gamma(P)$. -/
theorem two_mul_logSobolevConstant_le_spectralGap [Nontrivial S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    2 * P.logSobolevConstant π ≤ P.spectralGap := by
  classical
  obtain ⟨g, hg_var, hg_dir⟩ :=
    exists_l2Var_eq_one_and_dirichletEnergy_eq_spectralGap hP hrev hπ_prob hπ
  set μ : ℝ := l2Inner π g (fun _ ↦ 1)
  let g₀ : S → ℝ := fun x ↦ g x - μ
  have hg0_mean : l2Inner π g₀ (fun _ ↦ 1) = 0 := by
    simp only [g₀, μ, l2Inner_def, mul_one, mul_sub, sum_sub_distrib, ← sum_mul,
      hπ_prob.sum_eq_one, one_mul, sub_self]
  have hg0_var : l2Var π g₀ = 1 := by
    rw [← hg_var]
    exact l2Var_sub_const hπ_prob g μ
  have hg0_norm : l2Inner π g₀ g₀ = 1 := by
    have hvd := l2Var_def π g₀
    rw [hg0_var, hg0_mean, zero_pow two_ne_zero, sub_zero] at hvd
    exact hvd.symm
  have hg0_dir : P.dirichletEnergy π g₀ = P.spectralGap := by
    rw [← hg_dir]
    exact dirichletEnergy_sub_const hP (hrev.isStationaryMeasure hP) g μ
  let M : ℝ := univ.sup' univ_nonempty (fun x : S ↦ |g₀ x|)
  have hM_nn : 0 ≤ M := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
    exact le_trans (abs_nonneg (g₀ x₀)) (le_sup' (fun x : S ↦ |g₀ x|) (mem_univ x₀))
  have hg0_le_M : ∀ x : S, |g₀ x| ≤ M := fun x ↦ le_sup' (fun y : S ↦ |g₀ y|) (mem_univ x)
  let C : ℝ := ∑ x : S, π x * |g₀ x| ^ 3
  have hC_nn : 0 ≤ C := sum_nonneg fun x _ ↦ mul_nonneg (hπ x).le (pow_nonneg (abs_nonneg _) 3)
  have hbound : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ε * M ≤ 1 / 2 →
      2 * P.logSobolevConstant π - P.spectralGap ≤
        P.logSobolevConstant π * (2 * C + 1) * ε := by
    intro ε hε_pos hε_le hεM
    let f : S → ℝ := fun x ↦ 1 + ε * g₀ x
    have hf_l2 : l2Inner π f f = 1 + ε ^ 2 := by
      have hpt (x : S) : π x * (f x * f x) =
          π x + 2 * ε * (π x * (g₀ x * 1)) + ε ^ 2 * (π x * (g₀ x * g₀ x)) := by
        dsimp only [f]; ring
      rw [l2Inner_def]
      simp_rw [hpt, sum_add_distrib, ← mul_sum]
      rw [hπ_prob.sum_eq_one, ← l2Inner_def, hg0_mean, ← l2Inner_def, hg0_norm]
      ring
    have hge_half : ∀ x : S, -1 / 2 ≤ ε * g₀ x := fun x ↦ by
      have hle : ε * |g₀ x| ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (hg0_le_M x) hε_pos.le).trans hεM
      have habs : |ε * g₀ x| ≤ 1 / 2 := by rwa [abs_mul, abs_of_pos hε_pos]
      linarith [neg_abs_le (ε * g₀ x)]
    have hf_pos : ∀ x : S, 0 < f x := fun x ↦ by dsimp only [f]; linarith [hge_half x]
    have hL_lb : 2 * ε ^ 2 - (2 * C + 1) * ε ^ 3 ≤ logSobolevEntropy π f := by
      rw [logSobolevEntropy_def, hf_l2]
      have h1e_pos : 0 < 1 + ε ^ 2 := by positivity
      have hpt_eq (x : S) :
          f x ^ 2 * Real.log (f x ^ 2 / (1 + ε ^ 2)) * π x =
            π x * (2 * (1 + ε * g₀ x) ^ 2 * Real.log (1 + ε * g₀ x) - 2 * (ε * g₀ x)) +
              2 * ε * (π x * (g₀ x * 1)) - π x * (f x * f x) * Real.log (1 + ε ^ 2) := by
        have hfx := hf_pos x
        rw [Real.log_div (sq_pos_of_pos hfx).ne' h1e_pos.ne', Real.log_pow, Nat.cast_ofNat]
        dsimp only [f]
        ring
      simp_rw [hpt_eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
      rw [← l2Inner_def, hg0_mean, ← l2Inner_def, hf_l2]
      have hsum_ge : 3 * ε ^ 2 - 2 * C * ε ^ 3 ≤
          ∑ x : S, π x * (2 * (1 + ε * g₀ x) ^ 2 * Real.log (1 + ε * g₀ x) - 2 * (ε * g₀ x)) := by
        have hterm (x : S) :
            π x * (3 * (ε * g₀ x) ^ 2 - 2 * |ε * g₀ x| ^ 3) ≤
              π x * (2 * (1 + ε * g₀ x) ^ 2 * Real.log (1 + ε * g₀ x) - 2 * (ε * g₀ x)) :=
          mul_le_mul_of_nonneg_left (two_mul_sq_mul_log_one_add_ge (hge_half x)) (hπ x).le
        have hsum := sum_le_sum (s := (univ : Finset S)) fun x _ ↦ hterm x
        have hlhs : ∑ x : S, π x * (3 * (ε * g₀ x) ^ 2 - 2 * |ε * g₀ x| ^ 3) =
            3 * ε ^ 2 - 2 * C * ε ^ 3 := by
          have hpt2 (x : S) : π x * (3 * (ε * g₀ x) ^ 2 - 2 * |ε * g₀ x| ^ 3) =
              3 * ε ^ 2 * (π x * (g₀ x * g₀ x)) - 2 * ε ^ 3 * (π x * |g₀ x| ^ 3) := by
            rw [abs_mul, abs_of_pos hε_pos]
            ring
          simp_rw [hpt2, sum_sub_distrib, ← mul_sum, ← l2Inner_def, hg0_norm]
          dsimp only [C]; ring
        linarith
      have hlog_ub : (1 + ε ^ 2) * Real.log (1 + ε ^ 2) ≤ ε ^ 2 + ε ^ 3 := by
        have hl : Real.log (1 + ε ^ 2) ≤ ε ^ 2 := by
          simpa using Real.log_le_sub_one_of_pos h1e_pos
        have hm := mul_le_mul_of_nonneg_left hl h1e_pos.le
        have he4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε_pos.le hε_le (by norm_num : 3 ≤ 4)
        nlinarith
      linarith
    have hdir_eq : P.dirichletEnergy π f = ε ^ 2 * P.spectralGap := by
      have hf_eq : f = fun x ↦ (ε • g₀) x - (-1 : ℝ) := by
        ext x; simp [f, Pi.smul_apply, smul_eq_mul]; ring
      rw [hf_eq, dirichletEnergy_sub_const hP (hrev.isStationaryMeasure hP),
        dirichletEnergy_smul, hg0_dir]
    have hα_nn : 0 ≤ P.logSobolevConstant π :=
      logSobolevConstant_nonneg hP (hrev.isStationaryMeasure hP) hπ_prob.nonneg
    have hls := P.logSobolevConstant_mul_logSobolevEntropy_le_dirichletEnergy
      hP (hrev.isStationaryMeasure hP) hπ_prob f
    rw [hdir_eq] at hls
    have hmul : P.logSobolevConstant π * (2 * ε ^ 2 - (2 * C + 1) * ε ^ 3) ≤
        ε ^ 2 * P.spectralGap :=
      (mul_le_mul_of_nonneg_left hL_lb hα_nn).trans hls
    have hdiv := div_le_div_of_nonneg_right hmul (sq_pos_of_pos hε_pos).le
    have h_lhs : P.logSobolevConstant π * (2 * ε ^ 2 - (2 * C + 1) * ε ^ 3) / ε ^ 2 =
        2 * P.logSobolevConstant π - P.logSobolevConstant π * (2 * C + 1) * ε := by
      field_simp [hε_pos.ne']
    have h_rhs : ε ^ 2 * P.spectralGap / ε ^ 2 = P.spectralGap := by
      field_simp [hε_pos.ne']
    rw [h_lhs, h_rhs] at hdiv
    linarith
  by_contra! hlt
  set δ : ℝ := 2 * P.logSobolevConstant π - P.spectralGap
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hα_nn : 0 ≤ P.logSobolevConstant π :=
    logSobolevConstant_nonneg hP (hrev.isStationaryMeasure hP) hπ_prob.nonneg
  set K : ℝ := P.logSobolevConstant π * (2 * C + 1) + 1
  have hK_pos : 0 < K := by positivity
  let ε : ℝ := min (1 / 2) (min (1 / (2 * (M + 1))) (δ / (2 * K)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε_le : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hεM : ε * M ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * (M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hM1 : 0 < M + 1 := by positivity
    calc ε * M ≤ (1 / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right h1 hM_nn
      _ ≤ (1 / (2 * (M + 1))) * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hM1.ne']
  have hbd := hbound hε_pos hε_le hεM
  have hεK : ε ≤ δ / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
  have h1 : P.logSobolevConstant π * (2 * C + 1) * ε ≤ K * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
  have h2 : K * ε ≤ δ / 2 := by
    calc K * ε ≤ K * (δ / (2 * K)) := mul_le_mul_of_nonneg_left hεK hK_pos.le
      _ = δ / 2 := by field_simp [hK_pos.ne']
  linarith

/-- For every nontrivial reversible chain with $\pi > 0$, $\alpha(P) \le 1$. -/
theorem logSobolevConstant_le_one [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    P.logSobolevConstant π ≤ 1 := by
  classical
  have h1 := two_mul_logSobolevConstant_le_spectralGap hP hrev hπ_prob hπ
  have h2 := spectralGap_le_two hP hrev hπ_prob hπ
  linarith

end LogSobolevConstant

end Matrix

namespace ProbabilityTheory

/-! ### 3. Diaconis–Saloff-Coste KL divergence contraction (1996, Remark p. 725) -/

section KLContraction

variable {S : Type*} [Fintype S]

/-- General one-step KL contraction: for any $\pi$-stationary stochastic matrix $K$ with $\pi > 0$
and any probability distribution $\mu$,
$D_{\mathrm{KL}}(\mu K \Vert \pi) \le (1 - \alpha(K K^*))\,D_{\mathrm{KL}}(\mu \Vert \pi)$. -/
theorem discreteKLDiv_vecMul_le_of_logSobolevConstant {K : Matrix S S ℝ} {π μ : S → ℝ}
    (hK : IsStochasticMatrix K) (hstat : IsStationaryMeasure K π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (hμ : IsProbDist μ) :
    discreteKLDiv (μ ᵥ* K) π ≤
      (1 - (K * weightedAdjoint π K).logSobolevConstant π) * discreteKLDiv μ π := by
  let Kst : Matrix S S ℝ := weightedAdjoint π K
  have hKst_stoch : IsStochasticMatrix Kst := by
    refine ⟨fun y x ↦ ?_, fun y ↦ ?_⟩
    · simp only [Kst, weightedAdjoint_apply]
      exact mul_nonneg (div_nonneg (hπ x).le (hπ y).le) (hK.nonneg x y)
    · simp only [Kst, weightedAdjoint_apply]
      have hinv := congrFun ((isStationaryMeasure_iff K π).mp hstat) y
      simp only [Matrix.vecMul, dotProduct] at hinv
      calc ∑ x : S, (π x / π y) * K x y
          = (∑ x : S, π x * K x y) / π y := by
            rw [sum_div]; exact sum_congr rfl fun _ _ ↦ by ring
        _ = 1 := by rw [hinv, div_self (hπ y).ne']
  have hM_stoch : IsStochasticMatrix (K * Kst) := hK.mul hKst_stoch
  have hM_rev : IsReversibleMeasure (K * Kst) π := fun x y ↦ by
    have hst := (isReversibleMeasure_iff_weightedAdjoint_eq hπ (K * Kst)).mpr
    apply hst
    rw [weightedAdjoint_mul (fun z ↦ (hπ z).ne'),
      weightedAdjoint_involutive (fun z ↦ (hπ z).ne') K]
  have hM_stat : IsStationaryMeasure (K * Kst) π := hM_rev.isStationaryMeasure hM_stoch
  let f : S → ℝ := fun x ↦ √(μ x / π x)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Real.sqrt_nonneg _
  have hμK_prob : IsProbDist (μ ᵥ* K) := hK.vecMul_isProbDist hμ
  let g : S → ℝ := fun y ↦ (μ ᵥ* K) y / π y
  have hg_eq (y : S) : g y = ∑ x : S, Kst y x * (f x) ^ 2 := by
    simp only [g, Matrix.vecMul, dotProduct, f, Kst, weightedAdjoint_apply]
    rw [sum_div]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Real.sq_sqrt (div_nonneg (hμ.nonneg x) (hπ x).le)]
    field_simp [(hπ x).ne', (hπ y).ne']
  have hKL_diff : discreteKLDiv μ π - discreteKLDiv (μ ᵥ* K) π =
      ∑ y : S, π y * ∑ x : S, Kst y x * f x ^ 2 * Real.log (f x ^ 2 / g y) := by
    have hterm1 : ∑ y : S, π y * ∑ x : S, Kst y x * f x ^ 2 * Real.log (f x ^ 2) =
        discreteKLDiv μ π := by
      rw [discreteKLDiv_eq_sum]
      calc ∑ y : S, π y * ∑ x : S, Kst y x * f x ^ 2 * Real.log (f x ^ 2)
          = ∑ x : S, (∑ y : S, K x y) * (μ x * Real.log (μ x / π x)) := by
            simp_rw [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun x _ ↦ ?_
            rw [sum_mul]
            refine sum_congr rfl fun y _ ↦ ?_
            simp only [Kst, weightedAdjoint_apply, f,
              Real.sq_sqrt (div_nonneg (hμ.nonneg x) (hπ x).le)]
            field_simp [(hπ x).ne', (hπ y).ne']
        _ = ∑ x : S, μ x * Real.log (μ x / π x) := by
            refine sum_congr rfl fun x _ ↦ by rw [hK.row_sum x, one_mul]
    have hterm2 : ∑ y : S, π y * ∑ x : S, Kst y x * f x ^ 2 * Real.log (g y) =
        discreteKLDiv (μ ᵥ* K) π := by
      rw [discreteKLDiv_eq_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      have hfac : ∑ x : S, Kst y x * f x ^ 2 * Real.log (g y) = g y * Real.log (g y) := by
        rw [← sum_mul, hg_eq y]
      rw [hfac, show π y * (g y * Real.log (g y)) = (μ ᵥ* K) y * Real.log ((μ ᵥ* K) y / π y) by
        dsimp only [g]; field_simp [(hπ y).ne']]
    rw [← hterm1, ← hterm2, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hfx : f x = 0
    · simp [hfx]
    · by_cases hKst0 : Kst y x = 0
      · simp [hKst0]
      · have hfx_pos : 0 < f x ^ 2 := sq_pos_of_ne_zero hfx
        have hKst_pos : 0 < Kst y x := lt_of_le_of_ne (hKst_stoch.nonneg y x) (Ne.symm hKst0)
        have hgy_pos : 0 < g y := by
          rw [hg_eq]
          exact lt_of_lt_of_le (mul_pos hKst_pos hfx_pos)
            (single_le_sum (fun z _ ↦ mul_nonneg (hKst_stoch.nonneg y z) (sq_nonneg _))
              (mem_univ x))
        rw [Real.log_div hfx_pos.ne' hgy_pos.ne']
        ring
  have hvar_sum : ∑ y : S, π y * l2Var (Kst y) f ≤
      ∑ y : S, π y * logSobolevEntropy (Kst y) f := by
    refine sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ y).le
    exact l2Var_le_logSobolevEntropy ⟨hKst_stoch.nonneg y, hKst_stoch.row_sum y⟩ hf_nn
  have hL_sum_eq : ∑ y : S, π y * logSobolevEntropy (Kst y) f =
      discreteKLDiv μ π - discreteKLDiv (μ ᵥ* K) π := by
    rw [hKL_diff]
    refine sum_congr rfl fun y _ ↦ ?_
    congr 1
    rw [logSobolevEntropy_def]
    have hKst_ff : l2Inner (Kst y) f f = g y := by
      rw [l2Inner_def, hg_eq]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hKst_ff]
    exact sum_congr rfl fun x _ ↦ by ring
  have hvar_sum_eq : ∑ y : S, π y * l2Var (Kst y) f = (K * Kst).dirichletEnergy π f := by
    have hleft : ∑ y : S, π y * l2Inner (Kst y) f f = l2Inner π f f := by
      simp_rw [l2Inner_def, mul_sum, ← sq]
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      calc ∑ y : S, π y * (Kst y x * f x ^ 2)
          = (∑ y : S, K x y) * (π x * f x ^ 2) := by
            rw [sum_mul]; refine sum_congr rfl fun y _ ↦ ?_
            simp only [Kst, weightedAdjoint_apply]; field_simp [(hπ y).ne']
        _ = π x * f x ^ 2 := by rw [hK.row_sum x, one_mul]
    have hright : ∑ y : S, π y * l2Inner (Kst y) f (fun _ ↦ 1) ^ 2 =
        l2Inner π f ((K * Kst) *ᵥ f) := by
      have hterm (y : S) : l2Inner (Kst y) f (fun _ ↦ 1) = (Kst *ᵥ f) y := by
        simp only [l2Inner_def, Matrix.mulVec, dotProduct, mul_one]
      simp_rw [hterm, sq, ← mul_assoc]
      have hadj : l2Inner π (Kst *ᵥ f) (Kst *ᵥ f) = l2Inner π f ((K * Kst) *ᵥ f) := by
        rw [l2Inner_mulVec_eq_weightedAdjoint (fun z ↦ (hπ z).ne') Kst f (Kst *ᵥ f)]
        simp only [Kst, weightedAdjoint_involutive (fun z ↦ (hπ z).ne') K,
          Matrix.mulVec_mulVec]
      simpa only [l2Inner_def, mul_assoc] using hadj
    have hsub_right : l2Inner π f (f - (K * Kst) *ᵥ f) =
        l2Inner π f f - l2Inner π f ((K * Kst) *ᵥ f) := by
      simp only [l2Inner_def, Pi.sub_apply, mul_sub, sum_sub_distrib]
    simp_rw [l2Var_def, mul_sub, sum_sub_distrib, hleft, hright, Matrix.dirichletEnergy_def,
      Matrix.dirichletForm_def, hsub_right]
  have hLS : (K * Kst).logSobolevConstant π * discreteKLDiv μ π ≤
      (K * Kst).dirichletEnergy π f := by
    rw [← logSobolevEntropy_sqrt_div hπ hμ]
    exact (K * Kst).logSobolevConstant_mul_logSobolevEntropy_le_dirichletEnergy
      hM_stoch hM_stat hπ_prob f
  linarith

/-- Reversible power contraction: for a $\pi$-reversible stochastic matrix $K$ ($\pi > 0$),
$D_{\mathrm{KL}}(\mu K^l \Vert \pi) \le (1 - \alpha(K^2))^l\,D_{\mathrm{KL}}(\mu \Vert \pi)$
for every $l \in \mathbb{N}$. -/
theorem discreteKLDiv_vecMul_pow_le_of_logSobolevConstant [DecidableEq S] {K : Matrix S S ℝ}
    {π μ : S → ℝ} (hK : IsStochasticMatrix K) (hrev : IsReversibleMeasure K π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (hμ : IsProbDist μ) (l : ℕ) :
    discreteKLDiv (μ ᵥ* K ^ l) π ≤
      (1 - (K ^ 2).logSobolevConstant π) ^ l * discreteKLDiv μ π := by
  have hKst : weightedAdjoint π K = K :=
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ K).mp hrev
  have hKstat : IsStationaryMeasure K π := hrev.isStationaryMeasure hK
  have hK2_stoch : IsStochasticMatrix (K ^ 2) := hK.pow 2
  have hK2_rev : IsReversibleMeasure (K ^ 2) π := hrev.pow 2
  have hnonneg : 0 ≤ 1 - (K ^ 2).logSobolevConstant π := by
    by_cases hsub : Subsingleton S
    · have _ : Nonempty S := hπ_prob.nonempty
      have hex : ¬ ∃ f : S → ℝ, 0 < logSobolevEntropy π f := by
        rintro ⟨f, hf⟩
        obtain ⟨x₀⟩ := hπ_prob.nonempty
        have hfconst : f = fun _ ↦ f x₀ := funext fun x ↦ congrArg f (Subsingleton.elim x x₀)
        rw [hfconst, logSobolevEntropy_const hπ_prob] at hf
        exact lt_irrefl 0 hf
      classical
      rw [Matrix.logSobolevConstant_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hex)]
      norm_num
    · have _ : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
      exact sub_nonneg.mpr (Matrix.logSobolevConstant_le_one hK2_stoch hK2_rev hπ_prob hπ)
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    have hstep := discreteKLDiv_vecMul_le_of_logSobolevConstant hK hKstat hπ_prob hπ
      (hK.pow l |>.vecMul_isProbDist hμ)
    rw [hKst, ← pow_two] at hstep
    calc discreteKLDiv ((μ ᵥ* K ^ l) ᵥ* K) π
        ≤ (1 - (K ^ 2).logSobolevConstant π) * discreteKLDiv (μ ᵥ* K ^ l) π := hstep
      _ ≤ (1 - (K ^ 2).logSobolevConstant π) *
            ((1 - (K ^ 2).logSobolevConstant π) ^ l * discreteKLDiv μ π) :=
          mul_le_mul_of_nonneg_left ih hnonneg
      _ = (1 - (K ^ 2).logSobolevConstant π) ^ (l + 1) * discreteKLDiv μ π := by ring

end KLContraction

end ProbabilityTheory

namespace Matrix

open ProbabilityTheory

/-! ### 4. Exact two-state log-Sobolev constants (Diaconis–Saloff-Coste 1996, Thm A.2–Cor A.3) -/

section TwoStateLogSobolev

private lemma abs_mul_abs_eq_mul_abs_aux (a b : ℝ) : a * b ≤ |a| * |b| := by
  rw [← abs_mul]; exact le_abs_self _

private lemma abs_sub_abs_sq_le_sq {a b : ℝ} : (|a| - |b|) ^ 2 ≤ (a - b) ^ 2 := by
  nlinarith [abs_mul_abs_eq_mul_abs_aux a b, sq_abs a, sq_abs b]

private lemma two_state_dirichletEnergy_eq {α : Type*} [Fintype α] {M : Matrix α α ℝ}
    {π : α → ℝ} (hM : IsStochasticMatrix M) (hrev : IsReversibleMeasure M π)
    (hcard : Fintype.card α = 2) {x₀ x₁ : α} (hne : x₀ ≠ x₁) (f : α → ℝ) :
    M.dirichletEnergy π f = π x₀ * M x₀ x₁ * (f x₀ - f x₁) ^ 2 := by
  classical
  have huniv : (univ : Finset α) = {x₀, x₁} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcard, card_pair hne])).symm
  rw [dirichletEnergy_eq_half_sum_sq_sub hM (hrev.isStationaryMeasure hM), huniv]
  simp_rw [sum_pair hne]
  rw [hrev x₁ x₀]
  ring

private lemma two_state_l2Inner {α : Type*} [Fintype α] (π : α → ℝ)
    (hcard : Fintype.card α = 2) {x₀ x₁ : α} (hne : x₀ ≠ x₁) (f g : α → ℝ) :
    l2Inner π f g = π x₀ * (f x₀ * g x₀) + π x₁ * (f x₁ * g x₁) := by
  classical
  have huniv : (univ : Finset α) = {x₀, x₁} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcard, card_pair hne])).symm
  rw [l2Inner_def, huniv, sum_pair hne]

private lemma two_state_logSobolevEntropy {α : Type*} [Fintype α] (π : α → ℝ)
    (hcard : Fintype.card α = 2) {x₀ x₁ : α} (hne : x₀ ≠ x₁) (f : α → ℝ) :
    logSobolevEntropy π f =
      π x₀ * f x₀ ^ 2 * Real.log (f x₀ ^ 2 / (π x₀ * f x₀ ^ 2 + π x₁ * f x₁ ^ 2)) +
        π x₁ * f x₁ ^ 2 * Real.log (f x₁ ^ 2 / (π x₀ * f x₀ ^ 2 + π x₁ * f x₁ ^ 2)) := by
  classical
  have huniv : (univ : Finset α) = {x₀, x₁} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcard, card_pair hne])).symm
  rw [logSobolevEntropy_def, huniv, sum_pair hne, two_state_l2Inner π hcard hne]
  simp_rw [← sq]
  ring

private lemma log_two_mul_div_add_one_gt_of_gt_one {t : ℝ} (ht : 1 < t) :
    2 * (t - 1) / (t + 1) < Real.log t := by
  let g : ℝ → ℝ := fun s ↦ Real.log s - 2 * (s - 1) / (s + 1)
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ s ∈ Set.Icc 1 t,
      HasDerivAt g ((s - 1) ^ 2 / (s * (s + 1) ^ 2)) s := fun s hs ↦ by
    have hs1 : 0 < s := by linarith [hs.1]
    have hs2 : 0 < s + 1 := by linarith [hs.1]
    have hnum : HasDerivAt (fun x : ℝ ↦ 2 * (x - 1)) 2 s := by
      simpa using ((hasDerivAt_id s).sub_const 1).const_mul 2
    have hden : HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := (hasDerivAt_id s).add_const 1
    convert (Real.hasDerivAt_log hs1.ne').sub (hnum.div hden hs2.ne') using 1
    field_simp [hs1.ne', hs2.ne']; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ ht
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s (Set.Ioo_subset_Icc_self hs))
  have hc_pos : 0 < c := by linarith [hc.1]
  have hpos : 0 < (c - 1) ^ 2 / (c * (c + 1) ^ 2) :=
    div_pos (sq_pos_of_pos (by linarith [hc.1])) (by positivity)
  have hgt : 0 < (g t - g 1) / (t - 1) := hslope ▸ hpos
  rw [hg1, sub_zero, div_pos_iff_of_pos_right (by linarith)] at hgt
  dsimp only [g] at hgt; linarith

private lemma two_mul_log_lt_sub_inv {u : ℝ} (hu : 1 < u) :
    2 * Real.log u < u - u⁻¹ := by
  let g : ℝ → ℝ := fun s ↦ (s - s⁻¹) / 2 - Real.log s
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ s ∈ Set.Icc 1 u,
      HasDerivAt g ((s - 1) ^ 2 / (2 * s ^ 2)) s := fun s hs ↦ by
    have hs1 : 0 < s := by linarith [hs.1]
    have hnum : HasDerivAt (fun x : ℝ ↦ (x - x⁻¹) / 2) ((1 + (s ^ 2)⁻¹) / 2) s := by
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
      convert (hid.fun_sub (hasDerivAt_inv hs1.ne')).div_const 2 using 1
      ring
    convert hnum.fun_sub (Real.hasDerivAt_log hs1.ne') using 1
    field_simp [hs1.ne']; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hu
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s (Set.Ioo_subset_Icc_self hs))
  have hc_pos : 0 < c := by linarith [hc.1]
  have hpos : 0 < (c - 1) ^ 2 / (2 * c ^ 2) :=
    div_pos (sq_pos_of_pos (by linarith [hc.1])) (by positivity)
  have hgt : 0 < (g u - g 1) / (u - 1) := hslope ▸ hpos
  rw [hg1, sub_zero, div_pos_iff_of_pos_right (by linarith)] at hgt
  dsimp only [g] at hgt; linarith

private lemma asymm_boundary_ineq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    p * Real.log p < (1 - p) * Real.log (1 - p) := by
  let h : ℝ → ℝ := fun u ↦ (1 - u) * Real.log (1 - u) - u * Real.log u
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt h (-(Real.log (u * (1 - u)) + 2)) u := fun u hu ↦ by
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
        ((-1) * Real.log (1 - u) + (1 - u) * (-1 / (1 - u))) u :=
      hsub.fun_mul (hsub.log hu1.ne')
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log u + u * u⁻¹) u :=
      (hasDerivAt_id u).fun_mul (Real.hasDerivAt_log hu0.ne')
    convert hd1.fun_sub hd2 using 1
    rw [Real.log_mul hu0.ne' hu1.ne']
    field_simp [hu0.ne', hu1.ne']; ring
  let q : ℝ := min (p / 2) (Real.exp (-2))
  have hq_pos : 0 < q := lt_min (by linarith) (Real.exp_pos _)
  have hq_lt_p : q < p := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1q_pos : 0 < 1 - q := by linarith
  have hlog_q : Real.log q ≤ -2 := by
    rw [← Real.log_exp (-2)]
    exact Real.log_le_log hq_pos (min_le_right _ _)
  have hlog_1q : -2 * q ≤ Real.log (1 - q) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1q_pos
    have hdiff : 1 - (1 - q)⁻¹ - (-2 * q) = q * (1 - 2 * q) / (1 - q) := by
      field_simp [h1q_pos.ne']; ring
    have hnn : 0 ≤ q * (1 - 2 * q) / (1 - q) :=
      div_nonneg (mul_nonneg hq_pos.le (by linarith)) h1q_pos.le
    linarith
  have hq_gt : 0 < h q := by
    have h1 : (1 - q) * (-2 * q) ≤ (1 - q) * Real.log (1 - q) :=
      mul_le_mul_of_nonneg_left hlog_1q h1q_pos.le
    have h2 : q * Real.log q ≤ q * (-2) := mul_le_mul_of_nonneg_left hlog_q hq_pos.le
    have hq2 : 0 < 2 * q ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hq_pos)
    dsimp only [h]; nlinarith
  have hhalf : h (1 / 2) = 0 := by
    dsimp only [h]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self]
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope h _ hq_lt_p
    (fun u hu ↦
      (hderiv u ⟨lt_of_lt_of_le hq_pos hu.1, by linarith [hu.2]⟩).continuousAt.continuousWithinAt)
    (fun u hu ↦ hderiv u ⟨lt_trans hq_pos hu.1, by linarith [hu.2]⟩)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope h _ hp1
    (fun u hu ↦
      (hderiv u ⟨lt_of_lt_of_le hp0 hu.1, by linarith [hu.2]⟩).continuousAt.continuousWithinAt)
    (fun u hu ↦ hderiv u ⟨lt_trans hp0 hu.1, by linarith [hu.2]⟩)
  have hc₁_pos : 0 < c₁ := lt_trans hq_pos hc₁.1
  have hc₁_lt_c₂ : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hprod_lt : c₁ * (1 - c₁) < c₂ * (1 - c₂) := by
    have hdiff : c₂ * (1 - c₂) - c₁ * (1 - c₁) = (c₂ - c₁) * (1 - c₁ - c₂) := by ring
    have hpos : 0 < (c₂ - c₁) * (1 - c₁ - c₂) :=
      mul_pos (by linarith) (by linarith [hc₂.2])
    linarith
  have hlog_lt := Real.log_lt_log (mul_pos hc₁_pos (by linarith [hc₁.2, hp1])) hprod_lt
  have hslope_lt : (h (1 / 2) - h p) / (1 / 2 - p) < (h p - h q) / (p - q) := by
    rw [← hs₁, ← hs₂]; linarith
  have hp_pos : 0 < h p := by
    by_contra! hle
    have hL : 0 ≤ (h (1 / 2) - h p) / (1 / 2 - p) := by
      rw [hhalf]; exact div_nonneg (by linarith) (by linarith)
    have hR : (h p - h q) / (p - q) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  dsimp only [h] at hp_pos; linarith

private noncomputable def twoStateF (p q τ s : ℝ) : ℝ :=
  p * (1 - s) ^ 2 -
    τ * (q * s ^ 2 * Real.log (s ^ 2) - (p + q * s ^ 2) * Real.log (p + q * s ^ 2))

private noncomputable def twoStateG (p q τ s : ℝ) : ℝ :=
  (p / q) * (1 - s⁻¹) - τ * Real.log (s ^ 2 / (p + q * s ^ 2))

private def twoStateQ (p q τ s : ℝ) : ℝ :=
  q * s ^ 2 - 2 * τ * q * s + p

private lemma hasDerivAt_twoStateF {p q τ s : ℝ} (hq : 0 < q) (hp : 0 < p) (hs : 0 < s) :
    HasDerivAt (twoStateF p q τ) (2 * q * s * twoStateG p q τ s) s := by
  have hD : 0 < p + q * s ^ 2 := by positivity
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
  have hd_left : HasDerivAt (fun x : ℝ ↦ p * (1 - x) ^ 2) (-2 * p * (1 - s)) s := by
    convert (hsub.pow 2).const_mul p using 1; ring
  have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have hqx2 : HasDerivAt (fun x : ℝ ↦ q * x ^ 2) (2 * q * s) s := by
    convert hx2.const_mul q using 1; ring
  have hd_term1 : HasDerivAt (fun x : ℝ ↦ q * x ^ 2 * Real.log (x ^ 2))
      (2 * q * s * Real.log (s ^ 2) + 2 * q * s) s := by
    convert hqx2.fun_mul (hx2.log (sq_pos_of_pos hs).ne') using 1
    field_simp [hs.ne']
  have hD_deriv : HasDerivAt (fun x : ℝ ↦ p + q * x ^ 2) (2 * q * s) s := hqx2.const_add p
  have hd_term2 : HasDerivAt (fun x : ℝ ↦ (p + q * x ^ 2) * Real.log (p + q * x ^ 2))
      (2 * q * s * Real.log (p + q * s ^ 2) + 2 * q * s) s := by
    convert hD_deriv.fun_mul (hD_deriv.log hD.ne') using 1
    field_simp [hD.ne']
  change HasDerivAt (fun x : ℝ ↦ p * (1 - x) ^ 2 -
    τ * (q * x ^ 2 * Real.log (x ^ 2) - (p + q * x ^ 2) * Real.log (p + q * x ^ 2))) _ s
  convert hd_left.fun_sub ((hd_term1.fun_sub hd_term2).const_mul τ) using 1
  dsimp only [twoStateG]
  rw [Real.log_div (sq_pos_of_pos hs).ne' hD.ne']
  field_simp [hq.ne', hs.ne']; ring

private lemma hasDerivAt_twoStateG {p q τ s : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    HasDerivAt (twoStateG p q τ)
      (p / (q * s ^ 2 * (p + q * s ^ 2)) * twoStateQ p q τ s) s := by
  have hD : 0 < p + q * s ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ (p / q) * (1 - x⁻¹)) (p / (q * s ^ 2)) s := by
    convert ((hasDerivAt_inv hs.ne').const_sub (1 : ℝ)).const_mul (p / q) using 1
    field_simp [hq.ne', hs.ne']
  have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have hqx2 : HasDerivAt (fun x : ℝ ↦ q * x ^ 2) (2 * q * s) s := by
    convert hx2.const_mul q using 1; ring
  have hD_deriv : HasDerivAt (fun x : ℝ ↦ p + q * x ^ 2) (2 * q * s) s := hqx2.const_add p
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (x ^ 2 / (p + q * x ^ 2)))
      (2 * p / (s * (p + q * s ^ 2))) s := by
    convert (hx2.fun_div hD_deriv hD.ne').log (div_pos (sq_pos_of_pos hs) hD).ne' using 1
    field_simp [hs.ne', hD.ne']; ring
  change HasDerivAt (fun x : ℝ ↦
    (p / q) * (1 - x⁻¹) - τ * Real.log (x ^ 2 / (p + q * x ^ 2))) _ s
  convert h1.fun_sub (h2.const_mul τ) using 1
  dsimp only [twoStateQ]
  field_simp [hq.ne', hs.ne', hD.ne']; ring

private lemma twoStateF_le_of_G_nonneg {p q τ a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    (hab : a ≤ b) (hG : ∀ t ∈ Set.Ioo a b, 0 ≤ twoStateG p q τ t) :
    twoStateF p q τ a ≤ twoStateF p q τ b :=
  le_of_hasDerivAt_nonneg hab
    (fun t ht ↦ hasDerivAt_twoStateF hq hp (lt_of_lt_of_le ha ht.1))
    (fun t ht ↦ by
      have ht0 : 0 < t := lt_trans ha ht.1
      exact mul_nonneg (by positivity) (hG t ht))

private lemma twoStateF_ge_of_G_nonpos {p q τ a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    (hab : a ≤ b) (hG : ∀ t ∈ Set.Ioo a b, twoStateG p q τ t ≤ 0) :
    twoStateF p q τ b ≤ twoStateF p q τ a :=
  ge_of_hasDerivAt_nonpos hab
    (fun t ht ↦ hasDerivAt_twoStateF hq hp (lt_of_lt_of_le ha ht.1))
    (fun t ht ↦ by
      have ht0 : 0 < t := lt_trans ha ht.1
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hG t ht))

private lemma twoStateG_mono_of_Q_nonneg {p q τ a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    (hab : a ≤ b) (hQ : ∀ u ∈ Set.Ioo a b, 0 ≤ twoStateQ p q τ u) :
    twoStateG p q τ a ≤ twoStateG p q τ b :=
  le_of_hasDerivAt_nonneg hab
    (fun u hu ↦ hasDerivAt_twoStateG hp hq (lt_of_lt_of_le ha hu.1))
    (fun u hu ↦ by
      have hu0 : 0 < u := lt_trans ha hu.1
      exact mul_nonneg (by positivity) (hQ u hu))

private lemma twoStateG_anti_of_Q_nonpos {p q τ a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    (hab : a ≤ b) (hQ : ∀ u ∈ Set.Ioo a b, twoStateQ p q τ u ≤ 0) :
    twoStateG p q τ b ≤ twoStateG p q τ a :=
  ge_of_hasDerivAt_nonpos hab
    (fun u hu ↦ hasDerivAt_twoStateG hp hq (lt_of_lt_of_le ha hu.1))
    (fun u hu ↦ by
      have hu0 : 0 < u := lt_trans ha hu.1
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hQ u hu))

private lemma two_state_entropy_le_of_twoStateF {α : Type*} [Fintype α] {π : α → ℝ}
    (hcard : Fintype.card α = 2) {x₀ x₁ : α} (hne : x₀ ≠ x₁)
    {p q τ : ℝ} (hp : 0 < p) (hq : 0 < q) (hp0 : π x₀ = p) (hq0 : π x₁ = q)
    (hbd1 : -τ * Real.log p ≤ 1) (hbd2 : -τ * q * Real.log q ≤ p)
    (hF : ∀ s : ℝ, 0 < s → 0 ≤ twoStateF p q τ s) (f : α → ℝ) :
    τ * logSobolevEntropy π f ≤ p * (f x₀ - f x₁) ^ 2 := by
  rw [← logSobolevEntropy_abs]
  have hsq := abs_sub_abs_sq_le_sq (a := f x₀) (b := f x₁)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsq hp.le)
  rw [two_state_logSobolevEntropy π hcard hne, hp0, hq0]
  set a : ℝ := |f x₀|
  set b : ℝ := |f x₁|
  have ha_nn : 0 ≤ a := abs_nonneg _
  have hb_nn : 0 ≤ b := abs_nonneg _
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp [ha, hb]
    · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb)
      have hdiv : b ^ 2 / (q * b ^ 2) = q⁻¹ := by
        field_simp [hq.ne', hb_pos.ne']
      rw [ha]; simp only [zero_pow two_ne_zero, mul_zero, zero_div, Real.log_zero, zero_add]
      rw [hdiv, Real.log_inv]
      have hm := mul_le_mul_of_nonneg_left hbd2 (sq_nonneg b)
      calc τ * (q * b ^ 2 * -Real.log q) = b ^ 2 * (-τ * q * Real.log q) := by ring
        _ ≤ b ^ 2 * p := hm
        _ = p * (0 - b) ^ 2 := by ring
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha)
    by_cases hb : b = 0
    · have hdiv : a ^ 2 / (p * a ^ 2) = p⁻¹ := by
        field_simp [hp.ne', ha_pos.ne']
      rw [hb]; simp only [zero_pow two_ne_zero, mul_zero, zero_div, Real.log_zero, add_zero]
      rw [hdiv, Real.log_inv]
      have hm := mul_le_mul_of_nonneg_left hbd1 (mul_nonneg hp.le (sq_nonneg a))
      calc τ * (p * a ^ 2 * -Real.log p) = p * a ^ 2 * (-τ * Real.log p) := by ring
        _ ≤ p * a ^ 2 * 1 := hm
        _ = p * (a - 0) ^ 2 := by ring
    · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb)
      set s : ℝ := b / a
      have hs_pos : 0 < s := div_pos hb_pos ha_pos
      have hb_eq : b = a * s := (mul_div_cancel₀ b ha_pos.ne').symm
      have hD : 0 < p + q * s ^ 2 := by positivity
      have hdiv1 : a ^ 2 / (p * a ^ 2 + q * b ^ 2) = (p + q * s ^ 2)⁻¹ := by
        rw [hb_eq]; field_simp [ha_pos.ne', hD.ne']
      have hdiv2 : b ^ 2 / (p * a ^ 2 + q * b ^ 2) = s ^ 2 / (p + q * s ^ 2) := by
        rw [hb_eq]; field_simp [ha_pos.ne', hD.ne']
      have hF_le := hF s hs_pos
      dsimp only [twoStateF] at hF_le
      rw [hdiv1, hdiv2, Real.log_inv, Real.log_div (sq_pos_of_pos hs_pos).ne' hD.ne']
      have hrewrite :
          τ * (p * a ^ 2 * -Real.log (p + q * s ^ 2) +
              q * b ^ 2 * (Real.log (s ^ 2) - Real.log (p + q * s ^ 2))) =
            a ^ 2 * (τ * (q * s ^ 2 * Real.log (s ^ 2) -
              (p + q * s ^ 2) * Real.log (p + q * s ^ 2))) := by
        rw [hb_eq]; ring
      have hrhs : p * (a - b) ^ 2 = a ^ 2 * (p * (1 - s) ^ 2) := by rw [hb_eq]; ring
      rw [hrewrite, hrhs]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)

private lemma logSobolevConstant_two_state_zero {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} {π : α → ℝ} (hM : IsStochasticMatrix M)
    (hrev : IsReversibleMeasure M π) (hπ_prob : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (hcard : Fintype.card α = 2) {x₀ x₁ : α} (hne : x₀ ≠ x₁)
    (hM0 : M x₀ x₁ = 0) : M.logSobolevConstant π = 0 := by
  classical
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨f₀, hf₀⟩ := exists_pos_logSobolevEntropy_of_nontrivial hπ_prob hπ_pos
  have hex : ∃ f : α → ℝ, 0 < logSobolevEntropy π f := ⟨f₀, hf₀⟩
  have hdir0 (f : α → ℝ) : M.dirichletEnergy π f = 0 := by
    rw [two_state_dirichletEnergy_eq hM hrev hcard hne, hM0, mul_zero, zero_mul]
  rw [logSobolevConstant_def, ite_eq_left_iff.mpr (fun h ↦ absurd hex h)]
  refine le_antisymm ?_ (Real.sInf_nonneg fun r hr ↦ ?_)
  · refine csInf_le ⟨0, fun r hr ↦ ?_⟩ ⟨f₀, hf₀, by simp [hdir0 f₀]⟩
    rcases hr with ⟨f, hf, rfl⟩
    exact div_nonneg (dirichletEnergy_nonneg hM (hrev.isStationaryMeasure hM)
      hπ_prob.nonneg f) hf.le
  · rcases hr with ⟨f, hf, rfl⟩
    exact div_nonneg (dirichletEnergy_nonneg hM (hrev.isStationaryMeasure hM)
      hπ_prob.nonneg f) hf.le

private lemma le_logSobolevConstant_two_state {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} {π : α → ℝ} (hM : IsStochasticMatrix M)
    (hrev : IsReversibleMeasure M π) (hπ_prob : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (hcard : Fintype.card α = 2) {x₀ x₁ : α} (hne : x₀ ≠ x₁)
    {τ : ℝ} (hτ_ineq : ∀ f : α → ℝ, τ * logSobolevEntropy π f ≤ π x₀ * (f x₀ - f x₁) ^ 2) :
    M x₀ x₁ * τ ≤ M.logSobolevConstant π := by
  classical
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨f₀, hf₀⟩ := exists_pos_logSobolevEntropy_of_nontrivial hπ_prob hπ_pos
  have hex : ∃ f : α → ℝ, 0 < logSobolevEntropy π f := ⟨f₀, hf₀⟩
  rw [logSobolevConstant_def, ite_eq_left_iff.mpr (fun h ↦ absurd hex h)]
  refine le_csInf ⟨_, ⟨f₀, hf₀, rfl⟩⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  refine (le_div_iff₀ hf).mpr ?_
  rw [two_state_dirichletEnergy_eq hM hrev hcard hne]
  have hmul := mul_le_mul_of_nonneg_left (hτ_ineq f) (hM.nonneg x₀ x₁)
  linarith

/-- Exact symmetric two-state log-Sobolev constant (Diaconis–Saloff-Coste 1996, Theorem A.2):
when $\pi(x_0) = \pi(x_1) = 1/2$, $\alpha(M) = M(x_0, x_1)$. -/
theorem logSobolevConstant_two_state_symm {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} {π : α → ℝ} (hM : IsStochasticMatrix M)
    (hrev : IsReversibleMeasure M π) (hcard : Fintype.card α = 2) {x₀ x₁ : α}
    (hne : x₀ ≠ x₁) (hπ₀ : π x₀ = 1 / 2) (hπ₁ : π x₁ = 1 / 2) :
    M.logSobolevConstant π = M x₀ x₁ := by
  classical
  have huniv : (univ : Finset α) = {x₀, x₁} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcard, card_pair hne])).symm
  have hmem (x : α) : x = x₀ ∨ x = x₁ := by simpa [huniv] using mem_univ x
  have hπ_prob : IsProbDist π := ⟨fun x ↦ by rcases hmem x with rfl | rfl <;> linarith,
    by rw [huniv, sum_pair hne, hπ₀, hπ₁]; norm_num⟩
  have hπ_pos : ∀ x, 0 < π x := fun x ↦ by rcases hmem x with rfl | rfl <;> linarith
  rcases eq_or_lt_of_le (hM.nonneg x₀ x₁) with hM0 | _
  · rw [← hM0]
    exact logSobolevConstant_two_state_zero hM hrev hπ_prob hπ_pos hcard hne hM0.symm
  · have hG1 : twoStateG (1 / 2) (1 / 2) 1 1 = 0 := by dsimp only [twoStateG]; norm_num
    have hF1 : twoStateF (1 / 2) (1 / 2) 1 1 = 0 := by dsimp only [twoStateF]; norm_num
    have hQ_nn (t : ℝ) : 0 ≤ twoStateQ (1 / 2) (1 / 2) 1 t := by
      dsimp only [twoStateQ]; nlinarith [sq_nonneg (t - 1)]
    have hF_nn : ∀ s : ℝ, 0 < s → 0 ≤ twoStateF (1 / 2) (1 / 2) 1 s := by
      intro s hs
      rcases le_or_gt s 1 with hs1 | hs1
      · have hle := twoStateF_ge_of_G_nonpos (p := 1 / 2) (q := 1 / 2) (τ := 1)
          (by norm_num) (by norm_num) hs hs1 fun t ht ↦ by
          have hG := twoStateG_mono_of_Q_nonneg (p := 1 / 2) (q := 1 / 2) (τ := 1)
            (by norm_num) (by norm_num) (lt_trans hs ht.1) ht.2.le (fun u _ ↦ hQ_nn u)
          linarith [hG1]
        linarith [hF1]
      · have hle := twoStateF_le_of_G_nonneg (p := 1 / 2) (q := 1 / 2) (τ := 1)
          (by norm_num) (by norm_num) one_pos hs1.le fun t ht ↦ by
            have hG := twoStateG_mono_of_Q_nonneg (p := 1 / 2) (q := 1 / 2) (τ := 1)
              (by norm_num) (by norm_num) one_pos ht.1.le (fun u _ ↦ hQ_nn u)
            linarith [hG1]
        linarith [hF1]
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans_eq (by norm_num)
    have hbd1 : -(1 : ℝ) * Real.log (1 / 2) ≤ 1 := by rw [one_div, Real.log_inv]; linarith
    have hbd2 : -(1 : ℝ) * (1 / 2) * Real.log (1 / 2) ≤ 1 / 2 := by
      rw [one_div, Real.log_inv]; linarith
    have hineq : ∀ f : α → ℝ, 1 * logSobolevEntropy π f ≤ π x₀ * (f x₀ - f x₁) ^ 2 := by
      intro f; rw [hπ₀]
      exact two_state_entropy_le_of_twoStateF hcard hne (by norm_num) (by norm_num) hπ₀ hπ₁
        hbd1 hbd2 hF_nn f
    have hlb : M x₀ x₁ ≤ M.logSobolevConstant π := by
      simpa using le_logSobolevConstant_two_state hM hrev hπ_prob hπ_pos hcard hne hineq
    have hub : M.logSobolevConstant π ≤ M x₀ x₁ := by
      have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hgap := two_mul_logSobolevConstant_le_spectralGap hM hrev hπ_prob hπ_pos
      have hsp := spectralGap_two_state hM hcard hne
      have hM_symm : M x₁ x₀ = M x₀ x₁ := by have hr := hrev x₀ x₁; rw [hπ₀, hπ₁] at hr; linarith
      linarith
    exact le_antisymm hub hlb

private lemma twoStateF_asymm_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (hlt : p < q) :
    ∀ s : ℝ, 0 < s → 0 ≤ twoStateF p q ((1 - 2 * p) / (q * Real.log (q / p))) s := by
  set τ : ℝ := (1 - 2 * p) / (q * Real.log (q / p))
  have hq_eq : q = 1 - p := by linarith
  have h12p : 0 < 1 - 2 * p := by linarith
  have ht_gt : 1 < q / p := (one_lt_div hp).mpr hlt
  have hlog_qp_pos : 0 < Real.log (q / p) := Real.log_pos ht_gt
  have hτq : τ * q = (1 - 2 * p) / Real.log (q / p) := by dsimp only [τ]; field_simp [hq.ne']
  have hQ1 : 0 < twoStateQ p q τ 1 := by
    have hml := log_two_mul_div_add_one_gt_of_gt_one ht_gt
    have hlhs : 2 * (q / p - 1) / (q / p + 1) = 2 * (1 - 2 * p) := by
      rw [hq_eq]; field_simp [hp.ne']; ring
    rw [hlhs] at hml
    have hdiv : 2 * (1 - 2 * p) / Real.log (q / p) < 1 := (div_lt_one hlog_qp_pos).mpr hml
    have h2τq : 2 * τ * q = 2 * (1 - 2 * p) / Real.log (q / p) := by rw [mul_assoc, hτq]; ring
    dsimp only [twoStateQ]; linarith [hpq, hdiv, h2τq]
  have hQpq : 0 < twoStateQ p q τ (p / q) := by
    have hid : twoStateQ p q τ (p / q) = (p / q) * twoStateQ p q τ 1 := by
      dsimp only [twoStateQ]; field_simp [hq.ne']; rw [hq_eq]; ring
    rw [hid]; exact mul_pos (div_pos hp hq) hQ1
  have hQsqrt : twoStateQ p q τ √(p / q) < 0 := by
    set u : ℝ := √(q / p)
    have hu_gt : 1 < u := Real.lt_sqrt_of_sq_lt (by simpa using ht_gt)
    have hlog_u := two_mul_log_lt_sub_inv hu_gt
    have hu_sq : u ^ 2 = q / p := Real.sq_sqrt (div_pos hq hp).le
    have hlog_eq : 2 * Real.log u = Real.log (q / p) := by
      rw [← Nat.cast_ofNat (n := 2), ← Real.log_pow, hu_sq]
    have hsqrt_inv : u⁻¹ = √(p / q) := by dsimp only [u]; rw [← Real.sqrt_inv, inv_div]
    have hu_sub : u - u⁻¹ = (1 - 2 * p) * √(p / q) / p := by
      have h1 : u - u⁻¹ = (u ^ 2 - 1) * u⁻¹ := by field_simp [(by positivity : 0 < u)]
      rw [h1, hu_sq, hsqrt_inv, hq_eq]; field_simp [hp.ne']; ring
    rw [hlog_eq, hu_sub] at hlog_u
    have hlt_mul : p * Real.log (q / p) < (1 - 2 * p) * √(p / q) := by
      simpa [mul_div_cancel₀ _ hp.ne'] using mul_lt_mul_of_pos_left hlog_u hp
    have hlt_τ : p < τ * q * √(p / q) := by
      rw [hτq, div_mul_eq_mul_div, lt_div_iff₀ hlog_qp_pos]; linarith
    dsimp only [twoStateQ]
    rw [Real.sq_sqrt (div_pos hp hq).le, mul_div_cancel₀ _ hq.ne']; linarith
  have hdisc_pos : 0 < τ ^ 2 - p / q := by
    have hid : twoStateQ p q τ √(p / q) = q * ((√(p / q) - τ) ^ 2 - (τ ^ 2 - p / q)) := by
      dsimp only [twoStateQ]; field_simp [hq.ne']; ring
    rw [hid] at hQsqrt
    nlinarith [sq_nonneg (√(p / q) - τ)]
  set d : ℝ := √(τ ^ 2 - p / q)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc_pos
  set r₁ : ℝ := τ - d
  set r₂ : ℝ := τ + d
  have hQ_fac (s : ℝ) : twoStateQ p q τ s = q * (s - r₁) * (s - r₂) := by
    have hd2 : d ^ 2 = τ ^ 2 - p / q := Real.sq_sqrt hdisc_pos.le
    dsimp only [twoStateQ, r₁, r₂]
    calc q * s ^ 2 - 2 * τ * q * s + p
        = q * ((s - τ) ^ 2 - (τ ^ 2 - p / q)) := by field_simp [hq.ne']; ring
      _ = q * ((s - τ) ^ 2 - d ^ 2) := by rw [hd2]
      _ = q * (s - (τ - d)) * (s - (τ + d)) := by ring
  have hr1_lt_sqrt_lt_r2 : r₁ < √(p / q) ∧ √(p / q) < r₂ := by
    rw [hQ_fac] at hQsqrt
    have hprod : (√(p / q) - r₁) * (√(p / q) - r₂) < 0 := by nlinarith
    rcases mul_neg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith [show r₁ < r₂ by dsimp [r₁, r₂]; linarith]
  have hpq_pos : 0 < p / q := div_pos hp hq
  have hpq_lt_sqrt : p / q < √(p / q) := by
    have hsq : (p / q) ^ 2 < (√(p / q)) ^ 2 := by
      rw [Real.sq_sqrt hpq_pos.le, sq]
      exact mul_lt_of_lt_one_right hpq_pos ((div_lt_one hq).mpr hlt)
    nlinarith [Real.sqrt_nonneg (p / q)]
  have hsqrt_lt_one : √(p / q) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by simpa using (div_lt_one hq).mpr hlt)
  have hpq_lt_r1 : p / q < r₁ := by
    rw [hQ_fac] at hQpq
    have hprod : 0 < (p / q - r₁) * (p / q - r₂) := by nlinarith
    have h2 : p / q - r₂ < 0 := by linarith [hpq_lt_sqrt, hr1_lt_sqrt_lt_r2.2]
    linarith [neg_of_mul_pos_left hprod h2.le]
  have hr2_lt_one : r₂ < 1 := by
    rw [hQ_fac] at hQ1
    have hprod : 0 < (1 - r₁) * (1 - r₂) := by nlinarith
    have h1 : 0 < 1 - r₁ := by linarith [hr1_lt_sqrt_lt_r2.1, hsqrt_lt_one]
    linarith [pos_of_mul_pos_right hprod h1.le]
  have hr1_pos : 0 < r₁ := lt_trans hpq_pos hpq_lt_r1
  have hr1_lt_r2 : r₁ < r₂ := lt_trans hr1_lt_sqrt_lt_r2.1 hr1_lt_sqrt_lt_r2.2
  have hG1 : twoStateG p q τ 1 = 0 := by simp [twoStateG, hpq]
  have hGpq : twoStateG p q τ (p / q) = 0 := by
    have hD : p + q * (p / q) ^ 2 = p / q := by field_simp [hq.ne']; rw [hq_eq]; ring
    have hlog : Real.log ((p / q) ^ 2 / (p + q * (p / q) ^ 2)) = -Real.log (q / p) := by
      rw [hD, show (p / q) ^ 2 / (p / q) = p / q by field_simp [hpq_pos.ne'],
        ← inv_div q p, Real.log_inv]
    dsimp only [twoStateG, τ]; rw [hlog, inv_div]
    field_simp [hp.ne', hq.ne', hlog_qp_pos.ne']; rw [hq_eq]; ring
  have hF1 : twoStateF p q τ 1 = 0 := by simp [twoStateF, hpq]
  have hFpq : twoStateF p q τ (p / q) = 0 := by
    have hD : p + q * (p / q) ^ 2 = p / q := by field_simp [hq.ne']; rw [hq_eq]; ring
    dsimp only [twoStateF, τ]
    rw [hD, Real.log_pow, Nat.cast_ofNat, ← inv_div q p, Real.log_inv]
    field_simp [hp.ne', hq.ne', hlog_qp_pos.ne']; rw [hq_eq]; ring
  have hQ_left (t : ℝ) (ht : t ≤ r₁) : 0 ≤ twoStateQ p q τ t := by
    rw [hQ_fac]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr ht))
      (sub_nonpos.mpr (ht.trans hr1_lt_r2.le))
  have hQ_right (t : ℝ) (ht : r₂ ≤ t) : 0 ≤ twoStateQ p q τ t := by
    rw [hQ_fac]
    exact mul_nonneg
      (mul_nonneg hq.le (sub_nonneg.mpr (hr1_lt_r2.le.trans ht))) (sub_nonneg.mpr ht)
  have hQ_mid (t : ℝ) (ht1 : r₁ ≤ t) (ht2 : t ≤ r₂) : twoStateQ p q τ t ≤ 0 := by
    rw [hQ_fac]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hq.le (sub_nonneg.mpr ht1)) (sub_nonpos.mpr ht2)
  have hF_r1 : 0 ≤ twoStateF p q τ r₁ := by
    have hle := twoStateF_le_of_G_nonneg hp hq hpq_pos hpq_lt_r1.le fun t ht ↦ by
      have := twoStateG_mono_of_Q_nonneg hp hq hpq_pos ht.1.le
        (fun u hu ↦ hQ_left u (hu.2.le.trans ht.2.le))
      linarith [hGpq]
    linarith [hFpq]
  have hF_r2 : 0 ≤ twoStateF p q τ r₂ := by
    have hr2_pos : 0 < r₂ := lt_trans hr1_pos hr1_lt_r2
    have hle := twoStateF_ge_of_G_nonpos hp hq hr2_pos hr2_lt_one.le fun t ht ↦ by
      have := twoStateG_mono_of_Q_nonneg hp hq (lt_trans hr2_pos ht.1) ht.2.le
        (fun u hu ↦ hQ_right u (ht.1.le.trans hu.1.le))
      linarith [hG1]
    linarith [hF1]
  intro s hs
  rcases le_or_gt s (p / q) with hspq | hspq
  · have hle := twoStateF_ge_of_G_nonpos hp hq hs hspq fun t ht ↦ by
      have := twoStateG_mono_of_Q_nonneg hp hq (lt_trans hs ht.1) ht.2.le
        (fun u hu ↦ hQ_left u (hu.2.le.trans hpq_lt_r1.le))
      linarith [hGpq]
    linarith [hFpq]
  · rcases le_or_gt s r₁ with hsr1 | hsr1
    · have hle := twoStateF_le_of_G_nonneg hp hq hpq_pos hspq.le fun t ht ↦ by
        have := twoStateG_mono_of_Q_nonneg hp hq hpq_pos ht.1.le
          (fun u hu ↦ hQ_left u (hu.2.le.trans (ht.2.le.trans hsr1)))
        linarith [hGpq]
      linarith [hFpq]
    · rcases le_or_gt s r₂ with hsr2 | hsr2
      · by_cases hGs : 0 ≤ twoStateG p q τ s
        · have hle := twoStateF_le_of_G_nonneg hp hq hr1_pos hsr1.le fun t ht ↦ by
            have := twoStateG_anti_of_Q_nonpos hp hq (lt_trans hr1_pos ht.1) ht.2.le
              (fun u hu ↦ hQ_mid u (ht.1.le.trans hu.1.le) (hu.2.le.trans hsr2))
            linarith
          linarith [hF_r1]
        · have hGs' : twoStateG p q τ s ≤ 0 := le_of_not_ge hGs
          have hle := twoStateF_ge_of_G_nonpos hp hq (lt_trans hr1_pos hsr1) hsr2 fun t ht ↦ by
            have := twoStateG_anti_of_Q_nonpos hp hq (lt_trans hr1_pos hsr1) ht.1.le
              (fun u hu ↦ hQ_mid u (hsr1.le.trans hu.1.le) (hu.2.le.trans ht.2.le))
            linarith
          linarith [hF_r2]
      · rcases le_or_gt s 1 with hs1 | hs1
        · have hs_pos : 0 < s := lt_trans (lt_trans hr1_pos hr1_lt_r2) hsr2
          have hle := twoStateF_ge_of_G_nonpos hp hq hs_pos hs1 fun t ht ↦ by
            have := twoStateG_mono_of_Q_nonneg hp hq (lt_trans hs_pos ht.1) ht.2.le
              (fun u hu ↦ hQ_right u (hsr2.le.trans (ht.1.le.trans hu.1.le)))
            linarith [hG1]
          linarith [hF1]
        · have hle := twoStateF_le_of_G_nonneg hp hq one_pos hs1.le fun t ht ↦ by
            have := twoStateG_mono_of_Q_nonneg hp hq one_pos ht.1.le
              (fun u hu ↦ hQ_right u (hr2_lt_one.le.trans hu.1.le))
            linarith [hG1]
          linarith [hF1]

/-- Exact asymmetric two-state log-Sobolev constant (Diaconis–Saloff-Coste 1996, Corollary A.3):
when $0 < \pi(x_0) < \pi(x_1)$,
$\alpha(M) = \frac{M(x_0, x_1)\,(1 - 2\pi(x_0))}{\pi(x_1)\,\log(\pi(x_1)/\pi(x_0))}$. -/
theorem logSobolevConstant_two_state_lt {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} {π : α → ℝ} (hM : IsStochasticMatrix M)
    (hrev : IsReversibleMeasure M π) (hπ_prob : IsProbDist π) (hcard : Fintype.card α = 2)
    {x₀ x₁ : α} (hne : x₀ ≠ x₁) (hpos : 0 < π x₀) (hlt : π x₀ < π x₁) :
    M.logSobolevConstant π =
      M x₀ x₁ * (1 - 2 * π x₀) / (π x₁ * Real.log (π x₁ / π x₀)) := by
  classical
  have huniv : (univ : Finset α) = {x₀, x₁} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcard, card_pair hne])).symm
  have hmem (x : α) : x = x₀ ∨ x = x₁ := by simpa [huniv] using mem_univ x
  set p : ℝ := π x₀
  set q : ℝ := π x₁
  have hpq : p + q = 1 := by
    have hsum := hπ_prob.sum_eq_one; rwa [huniv, sum_pair hne] at hsum
  have hq : 0 < q := lt_trans hpos hlt
  have hπ_pos : ∀ x, 0 < π x := fun x ↦ by rcases hmem x with rfl | rfl <;> linarith
  have hp_half : p < 1 / 2 := by linarith
  have h12p : 0 < 1 - 2 * p := by linarith
  have hlog_qp_pos : 0 < Real.log (q / p) := Real.log_pos ((one_lt_div hpos).mpr hlt)
  set τ : ℝ := (1 - 2 * p) / (q * Real.log (q / p))
  rcases eq_or_lt_of_le (hM.nonneg x₀ x₁) with hM0 | _
  · rw [← hM0, zero_mul, zero_div]
    exact logSobolevConstant_two_state_zero hM hrev hπ_prob hπ_pos hcard hne hM0.symm
  · have hF_nn := twoStateF_asymm_nonneg hpos hq hpq hlt
    have hbd_asymm := asymm_boundary_ineq hpos hp_half
    have hq_eq : q = 1 - p := by linarith
    have hbd1 : -τ * Real.log p ≤ 1 := by
      dsimp only [τ]
      rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_le_one (mul_pos hq hlog_qp_pos),
        Real.log_div hq.ne' hpos.ne', hq_eq]
      linarith [hbd_asymm]
    have hbd2 : -τ * q * Real.log q ≤ p := by
      have hτq : τ * q = (1 - 2 * p) / Real.log (q / p) := by dsimp only [τ]; field_simp [hq.ne']
      rw [neg_mul, neg_mul, hτq, div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hlog_qp_pos,
        Real.log_div hq.ne' hpos.ne', hq_eq]
      linarith [hbd_asymm]
    have hineq : ∀ f : α → ℝ, τ * logSobolevEntropy π f ≤ π x₀ * (f x₀ - f x₁) ^ 2 :=
      two_state_entropy_le_of_twoStateF hcard hne hpos hq rfl rfl hbd1 hbd2 hF_nn
    have hlb : M x₀ x₁ * τ ≤ M.logSobolevConstant π :=
      le_logSobolevConstant_two_state hM hrev hπ_prob hπ_pos hcard hne hineq
    have hub : M.logSobolevConstant π ≤ M x₀ x₁ * τ := by
      let f : α → ℝ := fun x ↦ if x = x₀ then 1 else p / q
      have hfx0 : f x₀ = 1 := by simp [f]
      have hfx1 : f x₁ = p / q := by simp [f, hne.symm]
      have hpq_pos : 0 < p / q := div_pos hpos hq
      have hL : logSobolevEntropy π f = p * (1 - 2 * p) / q * Real.log (q / p) := by
        rw [two_state_logSobolevEntropy π hcard hne, hfx0, hfx1]
        have hl2 : π x₀ * 1 ^ 2 + π x₁ * (p / q) ^ 2 = p / q := by
          change p * 1 ^ 2 + q * (p / q) ^ 2 = p / q
          field_simp [hq.ne']; rw [hq_eq]; ring
        have hdiv1 : 1 ^ 2 / (p / q) = q / p := by field_simp [hpos.ne', hq.ne']
        have hdiv2 : (p / q) ^ 2 / (p / q) = p / q := by field_simp [hpq_pos.ne']
        have hlog_pq : Real.log (p / q) = -Real.log (q / p) := by
          rw [← inv_div q p, Real.log_inv]
        rw [hl2, hdiv1, hdiv2, hlog_pq]
        change p * 1 ^ 2 * Real.log (q / p) + q * (p / q) ^ 2 * -Real.log (q / p) = _
        field_simp [hq.ne']; rw [hq_eq]; ring
      have hL_pos : 0 < logSobolevEntropy π f := by
        rw [hL]; exact mul_pos (div_pos (mul_pos hpos h12p) hq) hlog_qp_pos
      have hdir : M.dirichletEnergy π f = M x₀ x₁ * p * (1 - 2 * p) ^ 2 / q ^ 2 := by
        rw [two_state_dirichletEnergy_eq hM hrev hcard hne, hfx0, hfx1]
        change p * M x₀ x₁ * (1 - p / q) ^ 2 = _
        field_simp [hq.ne']; rw [hq_eq]; ring
      have hls := M.logSobolevConstant_mul_logSobolevEntropy_le_dirichletEnergy
        hM (hrev.isStationaryMeasure hM) hπ_prob f
      have hle := (le_div_iff₀ hL_pos).mpr hls
      rw [hdir, hL] at hle
      have hrhs : (M x₀ x₁ * p * (1 - 2 * p) ^ 2 / q ^ 2) /
          (p * (1 - 2 * p) / q * Real.log (q / p)) = M x₀ x₁ * τ := by
        dsimp only [τ]; field_simp [hpos.ne', hq.ne', h12p.ne', hlog_qp_pos.ne']
      linarith
    exact (le_antisymm hub hlb).trans
      (mul_div_assoc (M x₀ x₁) (1 - 2 * p) (q * Real.log (q / p))).symm

/-! ### 5. Concrete nontrivial witnesses on `Fin 2` -/

/-- The symmetric two-state lazy flip chain `Matrix.flipChainFinTwo` with uniform distribution
has $\alpha = 1/4$. -/
theorem logSobolevConstant_flipChainFinTwo :
    Matrix.flipChainFinTwo.logSobolevConstant (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 / 4 := by
  rw [logSobolevConstant_two_state_symm Matrix.isStochasticMatrix_flipChainFinTwo
    Matrix.isReversibleMeasure_flipChainFinTwo (Fintype.card_fin 2)
    (by decide : (0 : Fin 2) ≠ 1) rfl rfl, Matrix.flipChainFinTwo_apply]
  norm_num

/-- Concrete asymmetric two-state chain on `Fin 2` with stationary distribution $(1/3, 2/3)$ and
transitions $0 \to 1$ w.p. $1$, $1 \to 0$ w.p. $1/2$: attains $\alpha = 1 / (2 \log 2)$. -/
theorem logSobolevConstant_asymmetricTwoState :
    let π : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 / 2 else 1 / 2)
    IsStochasticMatrix M ∧ IsReversibleMeasure M π ∧ IsProbDist π ∧
      M.logSobolevConstant π = 1 / (2 * Real.log 2) := by
  intro π M
  have hM : IsStochasticMatrix M := ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M], fun i ↦ by
    fin_cases i <;> norm_num [M, Fin.sum_univ_two]⟩
  have hrev : IsReversibleMeasure M π := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M, π]
  have hπ_prob : IsProbDist π := ⟨fun i ↦ by fin_cases i <;> norm_num [π], by
    norm_num [π, Fin.sum_univ_two]⟩
  refine ⟨hM, hrev, hπ_prob, ?_⟩
  rw [logSobolevConstant_two_state_lt hM hrev hπ_prob (Fintype.card_fin 2)
    (by decide : (0 : Fin 2) ≠ 1) (by norm_num [π]) (by norm_num [π])]
  simp only [M, π, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]
  norm_num

end TwoStateLogSobolev

end Matrix
