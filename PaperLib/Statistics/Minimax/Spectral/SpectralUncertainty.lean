/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Minimax.Spectral.LinearEstimation

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral Uncertainty Classes and Variational Optimality Theorems

Reusable spectral uncertainty models and first-order Karush–Kuhn–Tucker variational optimality
theorems for linear trace functionals
$\iint_{\mathbb{R}^2} \mathrm{Re}\,\mathrm{Tr}(M F)\,d\lambda\,d\mu$:

1. **Four strip and integral spectral uncertainty classes (`D_V^U`)**:
   - `ProbabilityTheory.traceStripSpectralSet`: trace bounds and trace $\mu$-integral constraints.
   - `ProbabilityTheory.diagStripSpectralSet`: diagonal entry bounds and diagonal $\mu$-integral
     constraints.
   - `ProbabilityTheory.weightedStripSpectralSet`: weighted matrix inner-product bounds and
     $\mu$-integral constraints.
   - `ProbabilityTheory.loewnerStripSpectralSet`: Loewner positive-semidefinite matrix bounds and
     entrywise matrix $\mu$-integral constraints.
2. **Four $L^2$-$\delta$-neighborhood spectral uncertainty classes (`D_{2\delta}`)**:
   - `ProbabilityTheory.traceDeltaSpectralSet`: $L^2(\mu)$ trace ball around nominal $G_1$.
   - `ProbabilityTheory.diagDeltaSpectralSet`: $L^2(\mu)$ diagonal-entry balls around $G_1$.
   - `ProbabilityTheory.weightedDeltaSpectralSet`: $L^2(\mu)$ weighted-pairing ball around $G_1$.
   - `ProbabilityTheory.entryDeltaSpectralSet`: $L^2(\mu)$ entrywise balls around $G_1$.
3. **Variational optimality theorems**: first-order KKT sufficiency theorems for linear trace
   functionals over each of the eight spectral uncertainty classes (and `PosDef` complementary
   slackness corollaries), with explicit integrability guards on every $\mu$-integral.

## Main declarations

- `ProbabilityTheory.traceStripSpectralSet`, `ProbabilityTheory.traceDeltaSpectralSet`,
  `ProbabilityTheory.diagStripSpectralSet`, `ProbabilityTheory.diagDeltaSpectralSet`,
  `ProbabilityTheory.weightedStripSpectralSet`, `ProbabilityTheory.weightedDeltaSpectralSet`,
  `ProbabilityTheory.loewnerStripSpectralSet`, `ProbabilityTheory.entryDeltaSpectralSet`.
- `ProbabilityTheory.linearSpectralFunctional`,
  `ProbabilityTheory.isMaxOn_linearSpectralFunctional_traceStrip`,
  `ProbabilityTheory.isMaxOn_linearSpectralFunctional_traceDelta`,
  `ProbabilityTheory.isMaxOn_linearSpectralFunctional_diagStrip`,
  `ProbabilityTheory.isMaxOn_linearSpectralFunctional_diagDelta`,
  `ProbabilityTheory.isMaxOn_linearSpectralFunctional_weightedStrip`,
  `ProbabilityTheory.isMaxOn_linearSpectralFunctional_weightedDelta`,
  `ProbabilityTheory.isMaxOn_linearSpectralFunctional_weightedDelta_hermitian`,
  `ProbabilityTheory.isMaxOn_linearSpectralFunctional_loewnerStrip`,
  `ProbabilityTheory.isMaxOn_linearSpectralFunctional_loewnerStrip_of_posDef`,
  `ProbabilityTheory.isMaxOn_linearSpectralFunctional_entryDelta`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix Topology

namespace ProbabilityTheory

section UncertaintySets

variable {N : ℕ}

/-- First strip class `(D_V^U)¹`: spectral densities satisfying
`Tr V(λ, μ) ≤ Tr F(λ, μ) ≤ Tr U(λ, μ)` and `(1 / (2π)) ∫ Tr F(λ, μ) dμ = p(λ)`. -/
def traceStripSpectralSet (V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : ℝ → ℝ) :
    Set (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :=
  {F | IsSpectralDensity2D F ∧
    (∀ lam mu : ℝ, (V (lam, mu)).trace.re ≤ (F (lam, mu)).trace.re ∧
      (F (lam, mu)).trace.re ≤ (U (lam, mu)).trace.re) ∧
    (∀ lam : ℝ, Integrable (fun mu : ℝ ↦ (F (lam, mu)).trace.re) volume ∧
      (1 / (2 * Real.pi)) * ∫ mu : ℝ, (F (lam, mu)).trace.re = p lam)}

/-- Definitional unfolding of `ProbabilityTheory.traceStripSpectralSet`. -/
lemma traceStripSpectralSet_def (V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : ℝ → ℝ) :
    traceStripSpectralSet V U p =
      {F | IsSpectralDensity2D F ∧
        (∀ lam mu : ℝ, (V (lam, mu)).trace.re ≤ (F (lam, mu)).trace.re ∧
          (F (lam, mu)).trace.re ≤ (U (lam, mu)).trace.re) ∧
        (∀ lam : ℝ, Integrable (fun mu : ℝ ↦ (F (lam, mu)).trace.re) volume ∧
          (1 / (2 * Real.pi)) * ∫ mu : ℝ, (F (lam, mu)).trace.re = p lam)} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.traceStripSpectralSet`. -/
@[simp, grind =] lemma mem_traceStripSpectralSet_iff
    {V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} {p : ℝ → ℝ}
    {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} :
    F ∈ traceStripSpectralSet V U p ↔
      IsSpectralDensity2D F ∧
        (∀ lam mu : ℝ, (V (lam, mu)).trace.re ≤ (F (lam, mu)).trace.re ∧
          (F (lam, mu)).trace.re ≤ (U (lam, mu)).trace.re) ∧
        (∀ lam : ℝ, Integrable (fun mu : ℝ ↦ (F (lam, mu)).trace.re) volume ∧
          (1 / (2 * Real.pi)) * ∫ mu : ℝ, (F (lam, mu)).trace.re = p lam) :=
  Iff.rfl

/-- First `L²`-ball class `D_{2δ}¹`: spectral densities satisfying
`(1 / (2π)) ∫ ‖Tr(G(λ, μ) - G₁(λ, μ))‖² dμ ≤ δ(λ)`. -/
def traceDeltaSpectralSet (G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (δ : ℝ → ℝ) :
    Set (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :=
  {G | IsSpectralDensity2D G ∧
    ∀ lam : ℝ, Integrable (fun mu : ℝ ↦ ‖(G (lam, mu) - G₁ (lam, mu)).trace‖ ^ 2) volume ∧
      (1 / (2 * Real.pi)) * ∫ mu : ℝ, ‖(G (lam, mu) - G₁ (lam, mu)).trace‖ ^ 2 ≤ δ lam}

/-- Definitional unfolding of `ProbabilityTheory.traceDeltaSpectralSet`. -/
lemma traceDeltaSpectralSet_def (G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (δ : ℝ → ℝ) :
    traceDeltaSpectralSet G₁ δ =
      {G | IsSpectralDensity2D G ∧
        ∀ lam : ℝ, Integrable (fun mu : ℝ ↦ ‖(G (lam, mu) - G₁ (lam, mu)).trace‖ ^ 2) volume ∧
          (1 / (2 * Real.pi)) * ∫ mu : ℝ, ‖(G (lam, mu) - G₁ (lam, mu)).trace‖ ^ 2 ≤ δ lam} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.traceDeltaSpectralSet`. -/
@[simp, grind =] lemma mem_traceDeltaSpectralSet_iff
    {G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} {δ : ℝ → ℝ}
    {G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} :
    G ∈ traceDeltaSpectralSet G₁ δ ↔
      IsSpectralDensity2D G ∧
        ∀ lam : ℝ, Integrable (fun mu : ℝ ↦ ‖(G (lam, mu) - G₁ (lam, mu)).trace‖ ^ 2) volume ∧
          (1 / (2 * Real.pi)) * ∫ mu : ℝ, ‖(G (lam, mu) - G₁ (lam, mu)).trace‖ ^ 2 ≤ δ lam :=
  Iff.rfl

/-- Second strip class `(D_V^U)²`: spectral densities satisfying
`v_{kk}(λ, μ) ≤ f_{kk}(λ, μ) ≤ u_{kk}(λ, μ)` and `(1 / (2π)) ∫ f_{kk}(λ, μ) dμ = p_k(λ)`. -/
def diagStripSpectralSet (V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : Fin N → ℝ → ℝ) :
    Set (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :=
  {F | IsSpectralDensity2D F ∧
    (∀ lam mu : ℝ, ∀ k : Fin N, (V (lam, mu) k k).re ≤ (F (lam, mu) k k).re ∧
      (F (lam, mu) k k).re ≤ (U (lam, mu) k k).re) ∧
    (∀ lam : ℝ, ∀ k : Fin N, Integrable (fun mu : ℝ ↦ (F (lam, mu) k k).re) volume ∧
      (1 / (2 * Real.pi)) * ∫ mu : ℝ, (F (lam, mu) k k).re = p k lam)}

/-- Definitional unfolding of `ProbabilityTheory.diagStripSpectralSet`. -/
lemma diagStripSpectralSet_def (V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : Fin N → ℝ → ℝ) :
    diagStripSpectralSet V U p =
      {F | IsSpectralDensity2D F ∧
        (∀ lam mu : ℝ, ∀ k : Fin N, (V (lam, mu) k k).re ≤ (F (lam, mu) k k).re ∧
          (F (lam, mu) k k).re ≤ (U (lam, mu) k k).re) ∧
        (∀ lam : ℝ, ∀ k : Fin N, Integrable (fun mu : ℝ ↦ (F (lam, mu) k k).re) volume ∧
          (1 / (2 * Real.pi)) * ∫ mu : ℝ, (F (lam, mu) k k).re = p k lam)} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.diagStripSpectralSet`. -/
@[simp, grind =] lemma mem_diagStripSpectralSet_iff
    {V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} {p : Fin N → ℝ → ℝ}
    {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} :
    F ∈ diagStripSpectralSet V U p ↔
      IsSpectralDensity2D F ∧
        (∀ lam mu : ℝ, ∀ k : Fin N, (V (lam, mu) k k).re ≤ (F (lam, mu) k k).re ∧
          (F (lam, mu) k k).re ≤ (U (lam, mu) k k).re) ∧
        (∀ lam : ℝ, ∀ k : Fin N, Integrable (fun mu : ℝ ↦ (F (lam, mu) k k).re) volume ∧
          (1 / (2 * Real.pi)) * ∫ mu : ℝ, (F (lam, mu) k k).re = p k lam) :=
  Iff.rfl

/-- Second `L²`-ball class `D_{2δ}²`: spectral densities satisfying
`(1 / (2π)) ∫ ‖g_{kk}(λ, μ) - g^1_{kk}(λ, μ)‖² dμ ≤ δ_k(λ)` for each `k`. -/
def diagDeltaSpectralSet (G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (δ : Fin N → ℝ → ℝ) :
    Set (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :=
  {G | IsSpectralDensity2D G ∧
    ∀ lam : ℝ, ∀ k : Fin N,
      Integrable (fun mu : ℝ ↦ ‖G (lam, mu) k k - G₁ (lam, mu) k k‖ ^ 2) volume ∧
        (1 / (2 * Real.pi)) * ∫ mu : ℝ, ‖G (lam, mu) k k - G₁ (lam, mu) k k‖ ^ 2 ≤ δ k lam}

/-- Definitional unfolding of `ProbabilityTheory.diagDeltaSpectralSet`. -/
lemma diagDeltaSpectralSet_def (G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (δ : Fin N → ℝ → ℝ) :
    diagDeltaSpectralSet G₁ δ =
      {G | IsSpectralDensity2D G ∧
        ∀ lam : ℝ, ∀ k : Fin N,
          Integrable (fun mu : ℝ ↦ ‖G (lam, mu) k k - G₁ (lam, mu) k k‖ ^ 2) volume ∧
            (1 / (2 * Real.pi)) * ∫ mu : ℝ, ‖G (lam, mu) k k - G₁ (lam, mu) k k‖ ^ 2 ≤
              δ k lam} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.diagDeltaSpectralSet`. -/
@[simp, grind =] lemma mem_diagDeltaSpectralSet_iff
    {G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} {δ : Fin N → ℝ → ℝ}
    {G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} :
    G ∈ diagDeltaSpectralSet G₁ δ ↔
      IsSpectralDensity2D G ∧
        ∀ lam : ℝ, ∀ k : Fin N,
          Integrable (fun mu : ℝ ↦ ‖G (lam, mu) k k - G₁ (lam, mu) k k‖ ^ 2) volume ∧
            (1 / (2 * Real.pi)) * ∫ mu : ℝ, ‖G (lam, mu) k k - G₁ (lam, mu) k k‖ ^ 2 ≤
              δ k lam :=
  Iff.rfl

/-- Third strip class `(D_V^U)³`: spectral densities satisfying
`Re Tr(B₁ᵀ V(λ, μ)) ≤ Re Tr(B₁ᵀ F(λ, μ)) ≤ Re Tr(B₁ᵀ U(λ, μ))` and
`(1 / (2π)) ∫ Re Tr(B₁ᵀ F(λ, μ)) dμ = p(λ)`. -/
def weightedStripSpectralSet (B₁ : Matrix (Fin N) (Fin N) ℂ)
    (V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : ℝ → ℝ) :
    Set (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :=
  {F | IsSpectralDensity2D F ∧
    (∀ lam mu : ℝ, (B₁ᵀ * V (lam, mu)).trace.re ≤ (B₁ᵀ * F (lam, mu)).trace.re ∧
      (B₁ᵀ * F (lam, mu)).trace.re ≤ (B₁ᵀ * U (lam, mu)).trace.re) ∧
    (∀ lam : ℝ, Integrable (fun mu : ℝ ↦ (B₁ᵀ * F (lam, mu)).trace.re) volume ∧
      (1 / (2 * Real.pi)) * ∫ mu : ℝ, (B₁ᵀ * F (lam, mu)).trace.re = p lam)}

/-- Definitional unfolding of `ProbabilityTheory.weightedStripSpectralSet`. -/
lemma weightedStripSpectralSet_def (B₁ : Matrix (Fin N) (Fin N) ℂ)
    (V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : ℝ → ℝ) :
    weightedStripSpectralSet B₁ V U p =
      {F | IsSpectralDensity2D F ∧
        (∀ lam mu : ℝ, (B₁ᵀ * V (lam, mu)).trace.re ≤ (B₁ᵀ * F (lam, mu)).trace.re ∧
          (B₁ᵀ * F (lam, mu)).trace.re ≤ (B₁ᵀ * U (lam, mu)).trace.re) ∧
        (∀ lam : ℝ, Integrable (fun mu : ℝ ↦ (B₁ᵀ * F (lam, mu)).trace.re) volume ∧
          (1 / (2 * Real.pi)) * ∫ mu : ℝ, (B₁ᵀ * F (lam, mu)).trace.re = p lam)} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.weightedStripSpectralSet`. -/
@[simp, grind =] lemma mem_weightedStripSpectralSet_iff
    {B₁ : Matrix (Fin N) (Fin N) ℂ} {V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} {p : ℝ → ℝ}
    {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} :
    F ∈ weightedStripSpectralSet B₁ V U p ↔
      IsSpectralDensity2D F ∧
        (∀ lam mu : ℝ, (B₁ᵀ * V (lam, mu)).trace.re ≤ (B₁ᵀ * F (lam, mu)).trace.re ∧
          (B₁ᵀ * F (lam, mu)).trace.re ≤ (B₁ᵀ * U (lam, mu)).trace.re) ∧
        (∀ lam : ℝ, Integrable (fun mu : ℝ ↦ (B₁ᵀ * F (lam, mu)).trace.re) volume ∧
          (1 / (2 * Real.pi)) * ∫ mu : ℝ, (B₁ᵀ * F (lam, mu)).trace.re = p lam) :=
  Iff.rfl

/-- Third `L²`-ball class `D_{2δ}³`: spectral densities satisfying
`(1 / (2π)) ∫ ‖Tr(B₂ᵀ (G(λ, μ) - G₁(λ, μ)))‖² dμ ≤ δ(λ)`. -/
def weightedDeltaSpectralSet (B₂ : Matrix (Fin N) (Fin N) ℂ)
    (G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (δ : ℝ → ℝ) :
    Set (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :=
  {G | IsSpectralDensity2D G ∧
    ∀ lam : ℝ, Integrable (fun mu : ℝ ↦ ‖(B₂ᵀ * (G (lam, mu) - G₁ (lam, mu))).trace‖ ^ 2) volume ∧
      (1 / (2 * Real.pi)) *
        ∫ mu : ℝ, ‖(B₂ᵀ * (G (lam, mu) - G₁ (lam, mu))).trace‖ ^ 2 ≤ δ lam}

/-- Definitional unfolding of `ProbabilityTheory.weightedDeltaSpectralSet`. -/
lemma weightedDeltaSpectralSet_def (B₂ : Matrix (Fin N) (Fin N) ℂ)
    (G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (δ : ℝ → ℝ) :
    weightedDeltaSpectralSet B₂ G₁ δ =
      {G | IsSpectralDensity2D G ∧
        ∀ lam : ℝ,
          Integrable (fun mu : ℝ ↦ ‖(B₂ᵀ * (G (lam, mu) - G₁ (lam, mu))).trace‖ ^ 2) volume ∧
            (1 / (2 * Real.pi)) *
              ∫ mu : ℝ, ‖(B₂ᵀ * (G (lam, mu) - G₁ (lam, mu))).trace‖ ^ 2 ≤ δ lam} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.weightedDeltaSpectralSet`. -/
@[simp, grind =] lemma mem_weightedDeltaSpectralSet_iff
    {B₂ : Matrix (Fin N) (Fin N) ℂ} {G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} {δ : ℝ → ℝ}
    {G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} :
    G ∈ weightedDeltaSpectralSet B₂ G₁ δ ↔
      IsSpectralDensity2D G ∧
        ∀ lam : ℝ,
          Integrable (fun mu : ℝ ↦ ‖(B₂ᵀ * (G (lam, mu) - G₁ (lam, mu))).trace‖ ^ 2) volume ∧
            (1 / (2 * Real.pi)) *
              ∫ mu : ℝ, ‖(B₂ᵀ * (G (lam, mu) - G₁ (lam, mu))).trace‖ ^ 2 ≤ δ lam :=
  Iff.rfl

/-- Fourth strip class `(D_V^U)⁴`: spectral densities satisfying the Loewner matrix bounds
`V(λ, μ) ≤ F(λ, μ) ≤ U(λ, μ)` (`(F - V).PosSemidef` and `(U - F).PosSemidef`) and entrywise
`(1 / (2π)) ∫ F(λ, μ)_{ij} dμ = P(λ)_{ij}`. -/
def loewnerStripSpectralSet (V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℂ) :
    Set (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :=
  {F | IsSpectralDensity2D F ∧
    (∀ lam mu : ℝ, (F (lam, mu) - V (lam, mu)).PosSemidef ∧
      (U (lam, mu) - F (lam, mu)).PosSemidef) ∧
    (∀ lam : ℝ, ∀ i j : Fin N, Integrable (fun mu : ℝ ↦ F (lam, mu) i j) volume ∧
      (1 / (2 * Real.pi) : ℂ) * ∫ mu : ℝ, F (lam, mu) i j = P lam i j)}

/-- Definitional unfolding of `ProbabilityTheory.loewnerStripSpectralSet`. -/
lemma loewnerStripSpectralSet_def (V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℂ) :
    loewnerStripSpectralSet V U P =
      {F | IsSpectralDensity2D F ∧
        (∀ lam mu : ℝ, (F (lam, mu) - V (lam, mu)).PosSemidef ∧
          (U (lam, mu) - F (lam, mu)).PosSemidef) ∧
        (∀ lam : ℝ, ∀ i j : Fin N, Integrable (fun mu : ℝ ↦ F (lam, mu) i j) volume ∧
          (1 / (2 * Real.pi) : ℂ) * ∫ mu : ℝ, F (lam, mu) i j = P lam i j)} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.loewnerStripSpectralSet`. -/
@[simp, grind =] lemma mem_loewnerStripSpectralSet_iff
    {V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} {P : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} :
    F ∈ loewnerStripSpectralSet V U P ↔
      IsSpectralDensity2D F ∧
        (∀ lam mu : ℝ, (F (lam, mu) - V (lam, mu)).PosSemidef ∧
          (U (lam, mu) - F (lam, mu)).PosSemidef) ∧
        (∀ lam : ℝ, ∀ i j : Fin N, Integrable (fun mu : ℝ ↦ F (lam, mu) i j) volume ∧
          (1 / (2 * Real.pi) : ℂ) * ∫ mu : ℝ, F (lam, mu) i j = P lam i j) :=
  Iff.rfl

/-- Fourth `L²`-ball class `D_{2δ}⁴`: spectral densities satisfying
`(1 / (2π)) ∫ ‖g_{ij}(λ, μ) - g^1_{ij}(λ, μ)‖² dμ ≤ δ_{ij}(λ)` for all `i, j`. -/
def entryDeltaSpectralSet (G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)
    (δ : Fin N → Fin N → ℝ → ℝ) :
    Set (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :=
  {G | IsSpectralDensity2D G ∧
    ∀ lam : ℝ, ∀ i j : Fin N,
      Integrable (fun mu : ℝ ↦ ‖G (lam, mu) i j - G₁ (lam, mu) i j‖ ^ 2) volume ∧
        (1 / (2 * Real.pi)) * ∫ mu : ℝ, ‖G (lam, mu) i j - G₁ (lam, mu) i j‖ ^ 2 ≤ δ i j lam}

/-- Definitional unfolding of `ProbabilityTheory.entryDeltaSpectralSet`. -/
lemma entryDeltaSpectralSet_def (G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)
    (δ : Fin N → Fin N → ℝ → ℝ) :
    entryDeltaSpectralSet G₁ δ =
      {G | IsSpectralDensity2D G ∧
        ∀ lam : ℝ, ∀ i j : Fin N,
          Integrable (fun mu : ℝ ↦ ‖G (lam, mu) i j - G₁ (lam, mu) i j‖ ^ 2) volume ∧
            (1 / (2 * Real.pi)) * ∫ mu : ℝ, ‖G (lam, mu) i j - G₁ (lam, mu) i j‖ ^ 2 ≤
              δ i j lam} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.entryDeltaSpectralSet`. -/
@[simp, grind =] lemma mem_entryDeltaSpectralSet_iff
    {G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} {δ : Fin N → Fin N → ℝ → ℝ}
    {G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} :
    G ∈ entryDeltaSpectralSet G₁ δ ↔
      IsSpectralDensity2D G ∧
        ∀ lam : ℝ, ∀ i j : Fin N,
          Integrable (fun mu : ℝ ↦ ‖G (lam, mu) i j - G₁ (lam, mu) i j‖ ^ 2) volume ∧
            (1 / (2 * Real.pi)) * ∫ mu : ℝ, ‖G (lam, mu) i j - G₁ (lam, mu) i j‖ ^ 2 ≤
              δ i j lam :=
  Iff.rfl

end UncertaintySets

section VariationalOptimality

variable {N : ℕ}

/-- Linear trace functional `(1 / (4π²)) ∬ Re Tr(M(p) F(p)) dp` on 2D matrix functions. -/
noncomputable def linearSpectralFunctional (M F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (1 / (4 * Real.pi ^ 2)) * ∫ p : ℝ × ℝ, (M p * F p).trace.re

/-- Definitional unfolding of `ProbabilityTheory.linearSpectralFunctional`. -/
lemma linearSpectralFunctional_def (M F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :
    linearSpectralFunctional M F =
      (1 / (4 * Real.pi ^ 2)) * ∫ p : ℝ × ℝ, (M p * F p).trace.re :=
  rfl

private lemma eq_two_pi_mul_of_div_eq {x y : ℝ} (h : (1 / (2 * Real.pi)) * x = y) :
    x = 2 * Real.pi * y := by
  calc
    x = 2 * Real.pi * ((1 / (2 * Real.pi)) * x) := by field_simp
    _ = 2 * Real.pi * y := by rw [h]

private lemma trace_diagonal_mul {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (A : Matrix n n ℂ) :
    (Matrix.diagonal d * A).trace = ∑ k, d k * A k k := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]

private lemma linearSpectralFunctional_le_of_forall_slice_integral_nonpos
    {M F F₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hIntF : Integrable (fun p : ℝ × ℝ ↦ (M p * F p).trace.re) volume)
    (hIntF₀ : Integrable (fun p : ℝ × ℝ ↦ (M p * F₀ p).trace.re) volume)
    (hslice : ∀ᵐ lam : ℝ,
      Integrable (fun mu : ℝ ↦ (M (lam, mu) * (F (lam, mu) - F₀ (lam, mu))).trace.re) volume →
      ∫ mu : ℝ, (M (lam, mu) * (F (lam, mu) - F₀ (lam, mu))).trace.re ≤ 0) :
    linearSpectralFunctional M F ≤ linearSpectralFunctional M F₀ := by
  have hdiff_int : Integrable (fun p : ℝ × ℝ ↦ (M p * (F p - F₀ p)).trace.re) volume := by
    have heq : (fun p : ℝ × ℝ ↦ (M p * (F p - F₀ p)).trace.re) =
        fun p : ℝ × ℝ ↦ (M p * F p).trace.re - (M p * F₀ p).trace.re := by
      ext p
      simp [Matrix.mul_sub]
    rw [heq]
    exact hIntF.sub hIntF₀
  have hslice_ae : ∀ᵐ lam : ℝ,
      ∫ mu : ℝ, (M (lam, mu) * (F (lam, mu) - F₀ (lam, mu))).trace.re ≤ 0 :=
    (hdiff_int.prod_right_ae).mp hslice
  have hprod_le : ∫ p : ℝ × ℝ, (M p * (F p - F₀ p)).trace.re ≤ 0 := by
    rw [MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.integral_prod _
        (by simpa [MeasureTheory.Measure.volume_eq_prod] using hdiff_int)]
    exact integral_nonpos_of_ae hslice_ae
  have heq_int : ∫ p : ℝ × ℝ, (M p * (F p - F₀ p)).trace.re =
      (∫ p : ℝ × ℝ, (M p * F p).trace.re) - ∫ p : ℝ × ℝ, (M p * F₀ p).trace.re := by
    have heq : (fun p : ℝ × ℝ ↦ (M p * (F p - F₀ p)).trace.re) =
        fun p : ℝ × ℝ ↦ (M p * F p).trace.re - (M p * F₀ p).trace.re := by
      ext p
      simp [Matrix.mul_sub]
    rw [heq, integral_sub hIntF hIntF₀]
  rw [linearSpectralFunctional_def, linearSpectralFunctional_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

private lemma real_l2_cauchy_schwarz_sub_nonpos {d d₀ : ℝ → ℝ} {δ : ℝ}
    (hd : Integrable (fun mu ↦ ‖d mu‖ ^ 2) volume)
    (hd₀ : Integrable (fun mu ↦ ‖d₀ mu‖ ^ 2) volume)
    (hd_le : (1 / (2 * Real.pi)) * ∫ mu, ‖d mu‖ ^ 2 ≤ δ)
    (hd₀_eq : (1 / (2 * Real.pi)) * ∫ mu, ‖d₀ mu‖ ^ 2 = δ)
    (hd_meas : AEStronglyMeasurable d volume)
    (hd₀_meas : AEStronglyMeasurable d₀ volume) :
    ∫ mu, d₀ mu * (d mu - d₀ mu) ≤ 0 := by
  have hd_sq : Integrable (fun mu ↦ d mu ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hd
  have hd₀_sq : Integrable (fun mu ↦ d₀ mu ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hd₀
  have hprod_int : Integrable (fun mu ↦ d₀ mu * d mu) volume := by
    refine Integrable.mono' ((hd₀_sq.add hd_sq).const_mul (1 / 2)) (hd₀_meas.mul hd_meas)
      (.of_forall fun mu ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (abs (d₀ mu) - abs (d mu)), abs_mul (d₀ mu) (d mu),
      sq_abs (d₀ mu), sq_abs (d mu)]
  have hsub_eq : (fun mu ↦ d₀ mu * (d mu - d₀ mu)) = fun mu ↦ d₀ mu * d mu - d₀ mu ^ 2 := by
    ext mu
    ring
  rw [hsub_eq, integral_sub hprod_int hd₀_sq]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hI0 : ∫ mu, d₀ mu ^ 2 = 2 * Real.pi * δ :=
    eq_two_pi_mul_of_div_eq (by simpa [Real.norm_eq_abs, sq_abs] using hd₀_eq)
  have hI : ∫ mu, d mu ^ 2 ≤ 2 * Real.pi * δ := by
    have h1 : (1 / (2 * Real.pi)) * ∫ mu, d mu ^ 2 ≤ δ := by
      simpa [Real.norm_eq_abs, sq_abs] using hd_le
    calc
      ∫ mu, d mu ^ 2 = 2 * Real.pi * ((1 / (2 * Real.pi)) * ∫ mu, d mu ^ 2) := by field_simp
      _ ≤ 2 * Real.pi * δ := mul_le_mul_of_nonneg_left h1 h2pi.le
  have hcs : ∫ mu, d₀ mu * d mu ≤ 2 * Real.pi * δ := by
    have ham : ∀ mu, d₀ mu * d mu ≤ (1 / 2) * (d₀ mu ^ 2 + d mu ^ 2) := fun mu ↦ by
      nlinarith [sq_nonneg (d₀ mu - d mu)]
    calc
      ∫ mu, d₀ mu * d mu ≤ ∫ mu, (1 / 2) * (d₀ mu ^ 2 + d mu ^ 2) :=
        integral_mono hprod_int ((hd₀_sq.add hd_sq).const_mul (1 / 2)) ham
      _ = (1 / 2) * ((∫ mu, d₀ mu ^ 2) + ∫ mu, d mu ^ 2) := by
        rw [integral_const_mul, integral_add hd₀_sq hd_sq]
      _ ≤ (1 / 2) * (2 * Real.pi * δ + 2 * Real.pi * δ) := by linarith
      _ = 2 * Real.pi * δ := by ring
  linarith

private lemma complex_l2_cauchy_schwarz_sub_nonpos {d d₀ : ℝ → ℂ} {δ : ℝ}
    (hd : Integrable (fun mu ↦ ‖d mu‖ ^ 2) volume)
    (hd₀ : Integrable (fun mu ↦ ‖d₀ mu‖ ^ 2) volume)
    (hd_le : (1 / (2 * Real.pi)) * ∫ mu, ‖d mu‖ ^ 2 ≤ δ)
    (hd₀_eq : (1 / (2 * Real.pi)) * ∫ mu, ‖d₀ mu‖ ^ 2 = δ)
    (hd_meas : AEStronglyMeasurable d volume)
    (hd₀_meas : AEStronglyMeasurable d₀ volume) :
    ∫ mu, (d₀ mu * star (d mu - d₀ mu)).re ≤ 0 := by
  have hprod_int : Integrable (fun mu ↦ (d₀ mu * star (d mu)).re) volume := by
    refine Integrable.mono' ((hd₀.add hd).const_mul (1 / 2))
      (Complex.continuous_re.comp_aestronglyMeasurable
        (hd₀_meas.mul (Complex.continuous_conj.comp_aestronglyMeasurable hd_meas)))
      (.of_forall fun mu ↦ ?_)
    rw [Pi.add_apply]
    have hnorm : ‖(d₀ mu * star (d mu)).re‖ ≤ ‖d₀ mu‖ * ‖d mu‖ := by
      calc
        ‖(d₀ mu * star (d mu)).re‖ ≤ ‖d₀ mu * star (d mu)‖ := Complex.abs_re_le_norm _
        _ = ‖d₀ mu‖ * ‖d mu‖ := by rw [norm_mul, norm_star]
    refine hnorm.trans ?_
    nlinarith [sq_nonneg (‖d₀ mu‖ - ‖d mu‖)]
  have hsub_eq : (fun mu ↦ (d₀ mu * star (d mu - d₀ mu)).re) =
      fun mu ↦ (d₀ mu * star (d mu)).re - ‖d₀ mu‖ ^ 2 := by
    ext mu
    rw [star_sub, mul_sub, Complex.sub_re, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsub_eq, integral_sub hprod_int hd₀]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hI0 : ∫ mu, ‖d₀ mu‖ ^ 2 = 2 * Real.pi * δ :=
    eq_two_pi_mul_of_div_eq hd₀_eq
  have hI : ∫ mu, ‖d mu‖ ^ 2 ≤ 2 * Real.pi * δ := by
    calc
      ∫ mu, ‖d mu‖ ^ 2 = 2 * Real.pi * ((1 / (2 * Real.pi)) * ∫ mu, ‖d mu‖ ^ 2) := by field_simp
      _ ≤ 2 * Real.pi * δ := mul_le_mul_of_nonneg_left hd_le h2pi.le
  have hcs : ∫ mu, (d₀ mu * star (d mu)).re ≤ 2 * Real.pi * δ := by
    have ham : ∀ mu, (d₀ mu * star (d mu)).re ≤ (1 / 2) * (‖d₀ mu‖ ^ 2 + ‖d mu‖ ^ 2) := fun mu ↦ by
      have h1 : (d₀ mu * star (d mu)).re ≤ ‖d₀ mu‖ * ‖d mu‖ := by
        calc
          (d₀ mu * star (d mu)).re ≤ ‖d₀ mu * star (d mu)‖ := Complex.re_le_norm _
          _ = ‖d₀ mu‖ * ‖d mu‖ := by rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖d₀ mu‖ - ‖d mu‖)]
    calc
      ∫ mu, (d₀ mu * star (d mu)).re ≤ ∫ mu, (1 / 2) * (‖d₀ mu‖ ^ 2 + ‖d mu‖ ^ 2) :=
        integral_mono hprod_int ((hd₀.add hd).const_mul (1 / 2)) ham
      _ = (1 / 2) * ((∫ mu, ‖d₀ mu‖ ^ 2) + ∫ mu, ‖d mu‖ ^ 2) := by
        rw [integral_const_mul, integral_add hd₀ hd]
      _ ≤ (1 / 2) * (2 * Real.pi * δ + 2 * Real.pi * δ) := by linarith
      _ = 2 * Real.pi * δ := by ring
  linarith

private lemma hermitian_diag_star {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (k : Fin N) : star (H k k) = H k k := by
  simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH.eq k) k

private lemma hermitian_star_trace_transpose_mul
    {B H : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) (hH : H.IsHermitian) :
    star (Bᵀ * H).trace = (Bᵀ * H).trace := by
  have hBT : Bᵀᴴ = Bᵀ := by
    ext i j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congr_fun (congr_fun hB.eq j) i
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, hBT, Matrix.trace_mul_comm]

/-- First-order KKT sufficiency for `traceStripSpectralSet`: if `F₀ ∈ traceStripSpectralSet V U p`
and `M(λ, μ) = (α(λ)² + γ₁(λ, μ) + γ₂(λ, μ)) • 1` with `γ₁ ≤ 0` (`γ₁ = 0` when
`Tr F₀ > Tr V`) and `γ₂ ≥ 0` (`γ₂ = 0` when `Tr F₀ < Tr U`), then `F₀` maximizes
`linearSpectralFunctional M` over `traceStripSpectralSet V U p`. -/
theorem isMaxOn_linearSpectralFunctional_traceStrip
    {V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} {p : ℝ → ℝ}
    {M F₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF₀ : F₀ ∈ traceStripSpectralSet V U p)
    {α : ℝ → ℝ} {γ₁ γ₂ : ℝ × ℝ → ℝ}
    (hM : ∀ lam mu : ℝ, M (lam, mu) =
      ((α lam ^ 2 + γ₁ (lam, mu) + γ₂ (lam, mu) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
    (hγ₁_nonpos : ∀ lam mu : ℝ, γ₁ (lam, mu) ≤ 0)
    (hγ₁_cs : ∀ lam mu : ℝ, (V (lam, mu)).trace.re < (F₀ (lam, mu)).trace.re → γ₁ (lam, mu) = 0)
    (hγ₂_nonneg : ∀ lam mu : ℝ, 0 ≤ γ₂ (lam, mu))
    (hγ₂_cs : ∀ lam mu : ℝ, (F₀ (lam, mu)).trace.re < (U (lam, mu)).trace.re → γ₂ (lam, mu) = 0)
    (hIntF₀ : Integrable (fun q : ℝ × ℝ ↦ (M q * F₀ q).trace.re) volume)
    {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF : F ∈ traceStripSpectralSet V U p)
    (hIntF : Integrable (fun q : ℝ × ℝ ↦ (M q * F q).trace.re) volume) :
    linearSpectralFunctional M F ≤ linearSpectralFunctional M F₀ := by
  refine linearSpectralFunctional_le_of_forall_slice_integral_nonpos hIntF hIntF₀
    (.of_forall fun lam hint_slice ↦ ?_)
  have hpw : ∀ mu : ℝ, (M (lam, mu) * (F (lam, mu) - F₀ (lam, mu))).trace.re ≤
      α lam ^ 2 * ((F (lam, mu)).trace.re - (F₀ (lam, mu)).trace.re) := by
    intro mu
    rw [hM lam mu, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Matrix.trace_sub, Complex.sub_re]
    set d := (F (lam, mu)).trace.re - (F₀ (lam, mu)).trace.re
    have h1 : γ₁ (lam, mu) * d ≤ 0 := by
      rcases lt_or_ge (V (lam, mu)).trace.re (F₀ (lam, mu)).trace.re with hlt | hge
      · rw [hγ₁_cs lam mu hlt, zero_mul]
      · have hd : 0 ≤ d := by linarith [(hF.2.1 lam mu).1]
        exact mul_nonpos_of_nonpos_of_nonneg (hγ₁_nonpos lam mu) hd
    have h2 : γ₂ (lam, mu) * d ≤ 0 := by
      rcases lt_or_ge (F₀ (lam, mu)).trace.re (U (lam, mu)).trace.re with hlt | hge
      · rw [hγ₂_cs lam mu hlt, zero_mul]
      · have hd : d ≤ 0 := by linarith [(hF.2.1 lam mu).2]
        exact mul_nonpos_of_nonneg_of_nonpos (hγ₂_nonneg lam mu) hd
    nlinarith
  have hint_rhs : Integrable (fun mu : ℝ ↦
      α lam ^ 2 * ((F (lam, mu)).trace.re - (F₀ (lam, mu)).trace.re)) volume :=
    ((hF.2.2 lam).1.sub (hF₀.2.2 lam).1).const_mul (α lam ^ 2)
  calc
    ∫ mu : ℝ, (M (lam, mu) * (F (lam, mu) - F₀ (lam, mu))).trace.re ≤
        ∫ mu : ℝ, α lam ^ 2 * ((F (lam, mu)).trace.re - (F₀ (lam, mu)).trace.re) :=
      integral_mono hint_slice hint_rhs hpw
    _ = α lam ^ 2 * ((∫ mu : ℝ, (F (lam, mu)).trace.re) -
        ∫ mu : ℝ, (F₀ (lam, mu)).trace.re) := by
      rw [integral_const_mul, integral_sub (hF.2.2 lam).1 (hF₀.2.2 lam).1]
    _ = 0 := by
      have heq1 : ∫ mu : ℝ, (F (lam, mu)).trace.re = 2 * Real.pi * p lam :=
        eq_two_pi_mul_of_div_eq (hF.2.2 lam).2
      have heq0 : ∫ mu : ℝ, (F₀ (lam, mu)).trace.re = 2 * Real.pi * p lam :=
        eq_two_pi_mul_of_div_eq (hF₀.2.2 lam).2
      rw [heq1, heq0, sub_self, mul_zero]

/-- First-order KKT sufficiency for `traceDeltaSpectralSet`: if `G₀ ∈ traceDeltaSpectralSet G₁ δ`,
`(1 / (2π)) ∫ ‖Tr(G₀(λ, μ) - G₁(λ, μ))‖² dμ = δ(λ)`, and
`M(λ, μ) = (β(λ)² * Tr(G₀(λ, μ) - G₁(λ, μ))) • 1`, then `G₀` maximizes
`linearSpectralFunctional M` over `traceDeltaSpectralSet G₁ δ`. -/
theorem isMaxOn_linearSpectralFunctional_traceDelta
    {G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    {δ : ℝ → ℝ}
    {M G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hG₀ : G₀ ∈ traceDeltaSpectralSet G₁ δ)
    (hSat : ∀ lam : ℝ,
      (1 / (2 * Real.pi)) * ∫ mu : ℝ, ‖(G₀ (lam, mu) - G₁ (lam, mu)).trace‖ ^ 2 = δ lam)
    {β : ℝ → ℝ}
    (hM : ∀ lam mu : ℝ, M (lam, mu) =
      (((β lam ^ 2 : ℝ) : ℂ) * (G₀ (lam, mu) - G₁ (lam, mu)).trace) •
        (1 : Matrix (Fin N) (Fin N) ℂ))
    (hSliceMeas : ∀ lam : ℝ,
      AEStronglyMeasurable (fun mu : ℝ ↦ (G₀ (lam, mu) - G₁ (lam, mu)).trace) volume)
    (hIntG₀ : Integrable (fun q : ℝ × ℝ ↦ (M q * G₀ q).trace.re) volume)
    {G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hG : G ∈ traceDeltaSpectralSet G₁ δ)
    (hSliceMeasG : ∀ lam : ℝ,
      AEStronglyMeasurable (fun mu : ℝ ↦ (G (lam, mu) - G₁ (lam, mu)).trace) volume)
    (hIntG : Integrable (fun q : ℝ × ℝ ↦ (M q * G q).trace.re) volume) :
    linearSpectralFunctional M G ≤ linearSpectralFunctional M G₀ := by
  refine linearSpectralFunctional_le_of_forall_slice_integral_nonpos hIntG hIntG₀
    (.of_forall fun lam _ ↦ ?_)
  have heq : (fun mu : ℝ ↦ (M (lam, mu) * (G (lam, mu) - G₀ (lam, mu))).trace.re) =
      fun mu : ℝ ↦ β lam ^ 2 *
        ((G₀ (lam, mu) - G₁ (lam, mu)).trace *
          star ((G (lam, mu) - G₁ (lam, mu)).trace - (G₀ (lam, mu) - G₁ (lam, mu)).trace)).re := by
    ext mu
    have hH : (G (lam, mu) - G₀ (lam, mu)).IsHermitian :=
      (hG.1.isHermitian (lam, mu)).sub (hG₀.1.isHermitian (lam, mu))
    have htr_star :
        star ((G (lam, mu) - G₁ (lam, mu)).trace - (G₀ (lam, mu) - G₁ (lam, mu)).trace) =
          (G (lam, mu) - G₀ (lam, mu)).trace := by
      have hsub : (G (lam, mu) - G₁ (lam, mu)).trace - (G₀ (lam, mu) - G₁ (lam, mu)).trace =
          (G (lam, mu) - G₀ (lam, mu)).trace := by
        rw [← Matrix.trace_sub]
        congr 1
        abel
      rw [hsub, ← Matrix.trace_conjTranspose, hH.eq]
    rw [hM lam mu, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      htr_star, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [heq, integral_const_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
  exact complex_l2_cauchy_schwarz_sub_nonpos (hG.2 lam).1 (hG₀.2 lam).1 (hG.2 lam).2
    (hSat lam) (hSliceMeasG lam) (hSliceMeas lam)

/-- First-order KKT sufficiency for `diagStripSpectralSet`: if `F₀ ∈ diagStripSpectralSet V U p`
and `M(λ, μ) = diag_k (α_k(λ)² + γ_{1k}(λ, μ) + γ_{2k}(λ, μ))` with `γ_{1k} ≤ 0` (`γ_{1k} = 0`
when `f⁰_{kk} > v_{kk}`) and `γ_{2k} ≥ 0` (`γ_{2k} = 0` when `f⁰_{kk} < u_{kk}`), then `F₀`
maximizes `linearSpectralFunctional M` over `diagStripSpectralSet V U p`. -/
theorem isMaxOn_linearSpectralFunctional_diagStrip
    {V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} {p : Fin N → ℝ → ℝ}
    {M F₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF₀ : F₀ ∈ diagStripSpectralSet V U p)
    {α : Fin N → ℝ → ℝ} {γ₁ γ₂ : Fin N → ℝ × ℝ → ℝ}
    (hM : ∀ lam mu : ℝ, M (lam, mu) =
      Matrix.diagonal fun k : Fin N ↦
        ((α k lam ^ 2 + γ₁ k (lam, mu) + γ₂ k (lam, mu) : ℝ) : ℂ))
    (hγ₁_nonpos : ∀ k : Fin N, ∀ lam mu : ℝ, γ₁ k (lam, mu) ≤ 0)
    (hγ₁_cs : ∀ k : Fin N, ∀ lam mu : ℝ,
      (V (lam, mu) k k).re < (F₀ (lam, mu) k k).re → γ₁ k (lam, mu) = 0)
    (hγ₂_nonneg : ∀ k : Fin N, ∀ lam mu : ℝ, 0 ≤ γ₂ k (lam, mu))
    (hγ₂_cs : ∀ k : Fin N, ∀ lam mu : ℝ,
      (F₀ (lam, mu) k k).re < (U (lam, mu) k k).re → γ₂ k (lam, mu) = 0)
    (hIntF₀ : Integrable (fun q : ℝ × ℝ ↦ (M q * F₀ q).trace.re) volume)
    {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF : F ∈ diagStripSpectralSet V U p)
    (hIntF : Integrable (fun q : ℝ × ℝ ↦ (M q * F q).trace.re) volume) :
    linearSpectralFunctional M F ≤ linearSpectralFunctional M F₀ := by
  refine linearSpectralFunctional_le_of_forall_slice_integral_nonpos hIntF hIntF₀
    (.of_forall fun lam hint_slice ↦ ?_)
  have hpw : ∀ mu : ℝ, (M (lam, mu) * (F (lam, mu) - F₀ (lam, mu))).trace.re ≤
      ∑ k : Fin N, α k lam ^ 2 * ((F (lam, mu) k k).re - (F₀ (lam, mu) k k).re) := by
    intro mu
    rw [hM lam mu, trace_diagonal_mul, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Matrix.sub_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re]
    set d := (F (lam, mu) k k).re - (F₀ (lam, mu) k k).re
    have h1 : γ₁ k (lam, mu) * d ≤ 0 := by
      rcases lt_or_ge (V (lam, mu) k k).re (F₀ (lam, mu) k k).re with hlt | hge
      · rw [hγ₁_cs k lam mu hlt, zero_mul]
      · have hd : 0 ≤ d := by linarith [(hF.2.1 lam mu k).1]
        exact mul_nonpos_of_nonpos_of_nonneg (hγ₁_nonpos k lam mu) hd
    have h2 : γ₂ k (lam, mu) * d ≤ 0 := by
      rcases lt_or_ge (F₀ (lam, mu) k k).re (U (lam, mu) k k).re with hlt | hge
      · rw [hγ₂_cs k lam mu hlt, zero_mul]
      · have hd : d ≤ 0 := by linarith [(hF.2.1 lam mu k).2]
        exact mul_nonpos_of_nonneg_of_nonpos (hγ₂_nonneg k lam mu) hd
    nlinarith
  have hint_k : ∀ k : Fin N, Integrable (fun mu : ℝ ↦
      α k lam ^ 2 * ((F (lam, mu) k k).re - (F₀ (lam, mu) k k).re)) volume :=
    fun k ↦ ((hF.2.2 lam k).1.sub (hF₀.2.2 lam k).1).const_mul (α k lam ^ 2)
  have hint_rhs : Integrable (fun mu : ℝ ↦
      ∑ k : Fin N, α k lam ^ 2 * ((F (lam, mu) k k).re - (F₀ (lam, mu) k k).re)) volume :=
    integrable_finsetSum Finset.univ fun k _ ↦ hint_k k
  calc
    ∫ mu : ℝ, (M (lam, mu) * (F (lam, mu) - F₀ (lam, mu))).trace.re ≤
        ∫ mu : ℝ, ∑ k : Fin N, α k lam ^ 2 * ((F (lam, mu) k k).re - (F₀ (lam, mu) k k).re) :=
      integral_mono hint_slice hint_rhs hpw
    _ = ∑ k : Fin N, ∫ mu : ℝ,
        α k lam ^ 2 * ((F (lam, mu) k k).re - (F₀ (lam, mu) k k).re) :=
      integral_finsetSum Finset.univ fun k _ ↦ hint_k k
    _ = ∑ k : Fin N, (0 : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, integral_sub (hF.2.2 lam k).1 (hF₀.2.2 lam k).1]
      have heq1 : ∫ mu : ℝ, (F (lam, mu) k k).re = 2 * Real.pi * p k lam :=
        eq_two_pi_mul_of_div_eq (hF.2.2 lam k).2
      have heq0 : ∫ mu : ℝ, (F₀ (lam, mu) k k).re = 2 * Real.pi * p k lam :=
        eq_two_pi_mul_of_div_eq (hF₀.2.2 lam k).2
      rw [heq1, heq0, sub_self, mul_zero]
    _ = 0 := Finset.sum_const_zero

/-- First-order KKT sufficiency for `diagDeltaSpectralSet`: if `G₀ ∈ diagDeltaSpectralSet G₁ δ`,
`(1 / (2π)) ∫ ‖g⁰_{kk}(λ, μ) - g^1_{kk}(λ, μ)‖² dμ = δ_k(λ)`, and
`M(λ, μ) = diag_k (β_k(λ)² * (g⁰_{kk}(λ, μ) - g^1_{kk}(λ, μ)))`, then `G₀` maximizes
`linearSpectralFunctional M` over `diagDeltaSpectralSet G₁ δ`. -/
theorem isMaxOn_linearSpectralFunctional_diagDelta
    {G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    {δ : Fin N → ℝ → ℝ}
    {M G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hG₀ : G₀ ∈ diagDeltaSpectralSet G₁ δ)
    (hSat : ∀ lam : ℝ, ∀ k : Fin N,
      (1 / (2 * Real.pi)) * ∫ mu : ℝ, ‖G₀ (lam, mu) k k - G₁ (lam, mu) k k‖ ^ 2 = δ k lam)
    {β : Fin N → ℝ → ℝ}
    (hM : ∀ lam mu : ℝ, M (lam, mu) =
      Matrix.diagonal fun k : Fin N ↦
        ((β k lam ^ 2 : ℝ) : ℂ) * (G₀ (lam, mu) k k - G₁ (lam, mu) k k))
    (hSliceMeas : ∀ lam : ℝ, ∀ k : Fin N,
      AEStronglyMeasurable (fun mu : ℝ ↦ G₀ (lam, mu) k k - G₁ (lam, mu) k k) volume)
    (hIntG₀ : Integrable (fun q : ℝ × ℝ ↦ (M q * G₀ q).trace.re) volume)
    {G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hG : G ∈ diagDeltaSpectralSet G₁ δ)
    (hSliceMeasG : ∀ lam : ℝ, ∀ k : Fin N,
      AEStronglyMeasurable (fun mu : ℝ ↦ G (lam, mu) k k - G₁ (lam, mu) k k) volume)
    (hIntG : Integrable (fun q : ℝ × ℝ ↦ (M q * G q).trace.re) volume) :
    linearSpectralFunctional M G ≤ linearSpectralFunctional M G₀ := by
  refine linearSpectralFunctional_le_of_forall_slice_integral_nonpos hIntG hIntG₀
    (.of_forall fun lam _ ↦ ?_)
  have hterm_int : ∀ k : Fin N, Integrable (fun mu : ℝ ↦
      β k lam ^ 2 *
        ((G₀ (lam, mu) k k - G₁ (lam, mu) k k) *
          star ((G (lam, mu) k k - G₁ (lam, mu) k k) -
            (G₀ (lam, mu) k k - G₁ (lam, mu) k k))).re) volume := by
    intro k
    refine Integrable.const_mul ?_ (β k lam ^ 2)
    have h1 := (hG₀.2 lam k).1
    have h2 := (hG.2 lam k).1
    refine Integrable.mono' ((h1.add h2).const_mul 2)
      (Complex.continuous_re.comp_aestronglyMeasurable
        ((hSliceMeas lam k).mul
          (Complex.continuous_conj.comp_aestronglyMeasurable
            ((hSliceMeasG lam k).sub (hSliceMeas lam k)))))
      (.of_forall fun mu ↦ ?_)
    rw [Pi.add_apply]
    set a := G₀ (lam, mu) k k - G₁ (lam, mu) k k
    set b := G (lam, mu) k k - G₁ (lam, mu) k k
    have hle : ‖(a * star (b - a)).re‖ ≤ ‖a‖ * ‖b - a‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have htri : ‖b - a‖ ≤ ‖b‖ + ‖a‖ := norm_sub_le b a
    have hab : ‖a‖ * (‖b‖ + ‖a‖) ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
    exact hle.trans ((mul_le_mul_of_nonneg_left htri (norm_nonneg a)).trans hab)
  have heq : (fun mu : ℝ ↦ (M (lam, mu) * (G (lam, mu) - G₀ (lam, mu))).trace.re) =
      fun mu : ℝ ↦ ∑ k : Fin N, β k lam ^ 2 *
        ((G₀ (lam, mu) k k - G₁ (lam, mu) k k) *
          star ((G (lam, mu) k k - G₁ (lam, mu) k k) -
            (G₀ (lam, mu) k k - G₁ (lam, mu) k k))).re := by
    ext mu
    rw [hM lam mu, trace_diagonal_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hH : (G (lam, mu) - G₀ (lam, mu)).IsHermitian :=
      (hG.1.isHermitian (lam, mu)).sub (hG₀.1.isHermitian (lam, mu))
    have hstar : star ((G (lam, mu) k k - G₁ (lam, mu) k k) -
        (G₀ (lam, mu) k k - G₁ (lam, mu) k k)) = (G (lam, mu) - G₀ (lam, mu)) k k := by
      have hsub : (G (lam, mu) k k - G₁ (lam, mu) k k) - (G₀ (lam, mu) k k - G₁ (lam, mu) k k) =
          (G (lam, mu) - G₀ (lam, mu)) k k := by
        rw [Matrix.sub_apply]
        ring
      rw [hsub, hermitian_diag_star hH k]
    rw [hstar, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [heq, integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  rw [integral_const_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
  exact complex_l2_cauchy_schwarz_sub_nonpos (hG.2 lam k).1 (hG₀.2 lam k).1 (hG.2 lam k).2
    (hSat lam k) (hSliceMeasG lam k) (hSliceMeas lam k)

/-- First-order KKT sufficiency for `weightedStripSpectralSet`: if
`F₀ ∈ weightedStripSpectralSet B₁ V U p` and `M(λ, μ) = (α(λ)² + γ₁(λ, μ) + γ₂(λ, μ)) • B₁ᵀ`
with `γ₁ ≤ 0` (`γ₁ = 0` when `Re Tr(B₁ᵀ F₀) > Re Tr(B₁ᵀ V)`) and `γ₂ ≥ 0` (`γ₂ = 0` when
`Re Tr(B₁ᵀ F₀) < Re Tr(B₁ᵀ U)`), then `F₀` maximizes `linearSpectralFunctional M` over
`weightedStripSpectralSet B₁ V U p`. -/
theorem isMaxOn_linearSpectralFunctional_weightedStrip
    {B₁ : Matrix (Fin N) (Fin N) ℂ}
    {V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} {p : ℝ → ℝ}
    {M F₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF₀ : F₀ ∈ weightedStripSpectralSet B₁ V U p)
    {α : ℝ → ℝ} {γ₁ γ₂ : ℝ × ℝ → ℝ}
    (hM : ∀ lam mu : ℝ, M (lam, mu) =
      ((α lam ^ 2 + γ₁ (lam, mu) + γ₂ (lam, mu) : ℝ) : ℂ) • B₁ᵀ)
    (hγ₁_nonpos : ∀ lam mu : ℝ, γ₁ (lam, mu) ≤ 0)
    (hγ₁_cs : ∀ lam mu : ℝ,
      (B₁ᵀ * V (lam, mu)).trace.re < (B₁ᵀ * F₀ (lam, mu)).trace.re → γ₁ (lam, mu) = 0)
    (hγ₂_nonneg : ∀ lam mu : ℝ, 0 ≤ γ₂ (lam, mu))
    (hγ₂_cs : ∀ lam mu : ℝ,
      (B₁ᵀ * F₀ (lam, mu)).trace.re < (B₁ᵀ * U (lam, mu)).trace.re → γ₂ (lam, mu) = 0)
    (hIntF₀ : Integrable (fun q : ℝ × ℝ ↦ (M q * F₀ q).trace.re) volume)
    {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF : F ∈ weightedStripSpectralSet B₁ V U p)
    (hIntF : Integrable (fun q : ℝ × ℝ ↦ (M q * F q).trace.re) volume) :
    linearSpectralFunctional M F ≤ linearSpectralFunctional M F₀ := by
  refine linearSpectralFunctional_le_of_forall_slice_integral_nonpos hIntF hIntF₀
    (.of_forall fun lam hint_slice ↦ ?_)
  have hpw : ∀ mu : ℝ, (M (lam, mu) * (F (lam, mu) - F₀ (lam, mu))).trace.re ≤
      α lam ^ 2 * ((B₁ᵀ * F (lam, mu)).trace.re - (B₁ᵀ * F₀ (lam, mu)).trace.re) := by
    intro mu
    rw [hM lam mu, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    set d := (B₁ᵀ * F (lam, mu)).trace.re - (B₁ᵀ * F₀ (lam, mu)).trace.re
    have h1 : γ₁ (lam, mu) * d ≤ 0 := by
      rcases lt_or_ge (B₁ᵀ * V (lam, mu)).trace.re (B₁ᵀ * F₀ (lam, mu)).trace.re with hlt | hge
      · rw [hγ₁_cs lam mu hlt, zero_mul]
      · have hd : 0 ≤ d := by linarith [(hF.2.1 lam mu).1]
        exact mul_nonpos_of_nonpos_of_nonneg (hγ₁_nonpos lam mu) hd
    have h2 : γ₂ (lam, mu) * d ≤ 0 := by
      rcases lt_or_ge (B₁ᵀ * F₀ (lam, mu)).trace.re (B₁ᵀ * U (lam, mu)).trace.re with hlt | hge
      · rw [hγ₂_cs lam mu hlt, zero_mul]
      · have hd : d ≤ 0 := by linarith [(hF.2.1 lam mu).2]
        exact mul_nonpos_of_nonneg_of_nonpos (hγ₂_nonneg lam mu) hd
    nlinarith
  have hint_rhs : Integrable (fun mu : ℝ ↦
      α lam ^ 2 * ((B₁ᵀ * F (lam, mu)).trace.re - (B₁ᵀ * F₀ (lam, mu)).trace.re)) volume :=
    ((hF.2.2 lam).1.sub (hF₀.2.2 lam).1).const_mul (α lam ^ 2)
  calc
    ∫ mu : ℝ, (M (lam, mu) * (F (lam, mu) - F₀ (lam, mu))).trace.re ≤
        ∫ mu : ℝ, α lam ^ 2 * ((B₁ᵀ * F (lam, mu)).trace.re - (B₁ᵀ * F₀ (lam, mu)).trace.re) :=
      integral_mono hint_slice hint_rhs hpw
    _ = α lam ^ 2 * ((∫ mu : ℝ, (B₁ᵀ * F (lam, mu)).trace.re) -
        ∫ mu : ℝ, (B₁ᵀ * F₀ (lam, mu)).trace.re) := by
      rw [integral_const_mul, integral_sub (hF.2.2 lam).1 (hF₀.2.2 lam).1]
    _ = 0 := by
      have heq1 : ∫ mu : ℝ, (B₁ᵀ * F (lam, mu)).trace.re = 2 * Real.pi * p lam :=
        eq_two_pi_mul_of_div_eq (hF.2.2 lam).2
      have heq0 : ∫ mu : ℝ, (B₁ᵀ * F₀ (lam, mu)).trace.re = 2 * Real.pi * p lam :=
        eq_two_pi_mul_of_div_eq (hF₀.2.2 lam).2
      rw [heq1, heq0, sub_self, mul_zero]

/-- First-order KKT sufficiency for `weightedDeltaSpectralSet` (general `star` pairing): if
`G₀ ∈ weightedDeltaSpectralSet B₂ G₁ δ`,
`(1 / (2π)) ∫ ‖Tr(B₂ᵀ(G₀(λ, μ) - G₁(λ, μ)))‖² dμ = δ(λ)`, and
`M(λ, μ) = (β(λ)² * star Tr(B₂ᵀ(G₀(λ, μ) - G₁(λ, μ)))) • B₂ᵀ`, then `G₀` maximizes
`linearSpectralFunctional M` over `weightedDeltaSpectralSet B₂ G₁ δ`. -/
theorem isMaxOn_linearSpectralFunctional_weightedDelta
    {B₂ : Matrix (Fin N) (Fin N) ℂ}
    {G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} {δ : ℝ → ℝ}
    {M G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hG₀ : G₀ ∈ weightedDeltaSpectralSet B₂ G₁ δ)
    (hSat : ∀ lam : ℝ, (1 / (2 * Real.pi)) *
      ∫ mu : ℝ, ‖(B₂ᵀ * (G₀ (lam, mu) - G₁ (lam, mu))).trace‖ ^ 2 = δ lam)
    {β : ℝ → ℝ}
    (hM : ∀ lam mu : ℝ, M (lam, mu) =
      (((β lam ^ 2 : ℝ) : ℂ) * star (B₂ᵀ * (G₀ (lam, mu) - G₁ (lam, mu))).trace) • B₂ᵀ)
    (hSliceMeas : ∀ lam : ℝ,
      AEStronglyMeasurable (fun mu : ℝ ↦ (B₂ᵀ * (G₀ (lam, mu) - G₁ (lam, mu))).trace) volume)
    (hIntG₀ : Integrable (fun q : ℝ × ℝ ↦ (M q * G₀ q).trace.re) volume)
    {G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hG : G ∈ weightedDeltaSpectralSet B₂ G₁ δ)
    (hSliceMeasG : ∀ lam : ℝ,
      AEStronglyMeasurable (fun mu : ℝ ↦ (B₂ᵀ * (G (lam, mu) - G₁ (lam, mu))).trace) volume)
    (hIntG : Integrable (fun q : ℝ × ℝ ↦ (M q * G q).trace.re) volume) :
    linearSpectralFunctional M G ≤ linearSpectralFunctional M G₀ := by
  refine linearSpectralFunctional_le_of_forall_slice_integral_nonpos hIntG hIntG₀
    (.of_forall fun lam _ ↦ ?_)
  have heq : (fun mu : ℝ ↦ (M (lam, mu) * (G (lam, mu) - G₀ (lam, mu))).trace.re) =
      fun mu : ℝ ↦ β lam ^ 2 *
        ((B₂ᵀ * (G₀ (lam, mu) - G₁ (lam, mu))).trace *
          star ((B₂ᵀ * (G (lam, mu) - G₁ (lam, mu))).trace -
            (B₂ᵀ * (G₀ (lam, mu) - G₁ (lam, mu))).trace)).re := by
    ext mu
    have hsub : (B₂ᵀ * (G (lam, mu) - G₁ (lam, mu))).trace -
        (B₂ᵀ * (G₀ (lam, mu) - G₁ (lam, mu))).trace =
        (B₂ᵀ * (G (lam, mu) - G₀ (lam, mu))).trace := by
      rw [← Matrix.trace_sub, ← Matrix.mul_sub]
      congr 2
      abel
    rw [hM lam mu, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hsub, mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hconj_re : (star (B₂ᵀ * (G₀ (lam, mu) - G₁ (lam, mu))).trace *
        (B₂ᵀ * (G (lam, mu) - G₀ (lam, mu))).trace).re =
        ((B₂ᵀ * (G₀ (lam, mu) - G₁ (lam, mu))).trace *
          star (B₂ᵀ * (G (lam, mu) - G₀ (lam, mu))).trace).re := by
      rw [← Complex.conj_re, ← Complex.star_def, star_mul', star_star, mul_comm]
    rw [hconj_re]
  rw [heq, integral_const_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
  exact complex_l2_cauchy_schwarz_sub_nonpos (hG.2 lam).1 (hG₀.2 lam).1 (hG.2 lam).2
    (hSat lam) (hSliceMeasG lam) (hSliceMeas lam)

/-- First-order KKT sufficiency for `weightedDeltaSpectralSet` when `B₂` is Hermitian:
if `B₂.IsHermitian`, `G₁` is pointwise Hermitian, `G₀ ∈ weightedDeltaSpectralSet B₂ G₁ δ`,
`(1 / (2π)) ∫ ‖Tr(B₂ᵀ(G₀(λ, μ) - G₁(λ, μ)))‖² dμ = δ(λ)`, and
`M(λ, μ) = (β(λ)² * Tr(B₂ᵀ(G₀(λ, μ) - G₁(λ, μ)))) • B₂ᵀ`, then `G₀` maximizes
`linearSpectralFunctional M` over `weightedDeltaSpectralSet B₂ G₁ δ`. -/
theorem isMaxOn_linearSpectralFunctional_weightedDelta_hermitian
    {B₂ : Matrix (Fin N) (Fin N) ℂ} (hB₂ : B₂.IsHermitian)
    {G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} (hG₁ : ∀ q, (G₁ q).IsHermitian)
    {δ : ℝ → ℝ}
    {M G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hG₀ : G₀ ∈ weightedDeltaSpectralSet B₂ G₁ δ)
    (hSat : ∀ lam : ℝ, (1 / (2 * Real.pi)) *
      ∫ mu : ℝ, ‖(B₂ᵀ * (G₀ (lam, mu) - G₁ (lam, mu))).trace‖ ^ 2 = δ lam)
    {β : ℝ → ℝ}
    (hM : ∀ lam mu : ℝ, M (lam, mu) =
      (((β lam ^ 2 : ℝ) : ℂ) * (B₂ᵀ * (G₀ (lam, mu) - G₁ (lam, mu))).trace) • B₂ᵀ)
    (hSliceMeas : ∀ lam : ℝ,
      AEStronglyMeasurable (fun mu : ℝ ↦ (B₂ᵀ * (G₀ (lam, mu) - G₁ (lam, mu))).trace) volume)
    (hIntG₀ : Integrable (fun q : ℝ × ℝ ↦ (M q * G₀ q).trace.re) volume)
    {G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hG : G ∈ weightedDeltaSpectralSet B₂ G₁ δ)
    (hSliceMeasG : ∀ lam : ℝ,
      AEStronglyMeasurable (fun mu : ℝ ↦ (B₂ᵀ * (G (lam, mu) - G₁ (lam, mu))).trace) volume)
    (hIntG : Integrable (fun q : ℝ × ℝ ↦ (M q * G q).trace.re) volume) :
    linearSpectralFunctional M G ≤ linearSpectralFunctional M G₀ := by
  refine isMaxOn_linearSpectralFunctional_weightedDelta (β := β) hG₀ hSat (fun lam mu ↦ ?_)
    hSliceMeas hIntG₀ hG hSliceMeasG hIntG
  have hH0 : (G₀ (lam, mu) - G₁ (lam, mu)).IsHermitian :=
    (hG₀.1.isHermitian (lam, mu)).sub (hG₁ (lam, mu))
  rw [hM lam mu, hermitian_star_trace_transpose_mul hB₂ hH0]

/-- First-order KKT sufficiency for `loewnerStripSpectralSet`: if
`F₀ ∈ loewnerStripSpectralSet V U P` and `M(λ, μ) = A₀(λ) + Γ₁(λ, μ) + Γ₂(λ, μ)` with
`(-Γ₁).PosSemidef` (`Tr((-Γ₁)(F₀ - V)) = 0`) and `Γ₂.PosSemidef` (`Tr(Γ₂(U - F₀)) = 0`),
then `F₀` maximizes `linearSpectralFunctional M` over `loewnerStripSpectralSet V U P`. -/
theorem isMaxOn_linearSpectralFunctional_loewnerStrip
    {V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    {P : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {M F₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF₀ : F₀ ∈ loewnerStripSpectralSet V U P)
    {A₀ : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {Γ₁ Γ₂ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ lam mu : ℝ, M (lam, mu) = A₀ lam + Γ₁ (lam, mu) + Γ₂ (lam, mu))
    (hΓ₁_nonpos : ∀ lam mu : ℝ, (-Γ₁ (lam, mu)).PosSemidef)
    (hΓ₁_cs : ∀ lam mu : ℝ, ((-Γ₁ (lam, mu)) * (F₀ (lam, mu) - V (lam, mu))).trace = 0)
    (hΓ₂_nonneg : ∀ lam mu : ℝ, (Γ₂ (lam, mu)).PosSemidef)
    (hΓ₂_cs : ∀ lam mu : ℝ, (Γ₂ (lam, mu) * (U (lam, mu) - F₀ (lam, mu))).trace = 0)
    (hIntF₀ : Integrable (fun q : ℝ × ℝ ↦ (M q * F₀ q).trace.re) volume)
    {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF : F ∈ loewnerStripSpectralSet V U P)
    (hIntF : Integrable (fun q : ℝ × ℝ ↦ (M q * F q).trace.re) volume) :
    linearSpectralFunctional M F ≤ linearSpectralFunctional M F₀ := by
  refine linearSpectralFunctional_le_of_forall_slice_integral_nonpos hIntF hIntF₀
    (.of_forall fun lam hint_slice ↦ ?_)
  have hpw : ∀ mu : ℝ, (M (lam, mu) * (F (lam, mu) - F₀ (lam, mu))).trace.re ≤
      (A₀ lam * (F (lam, mu) - F₀ (lam, mu))).trace.re := by
    intro mu
    rw [hM lam mu, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re]
    have hcs1 : (Γ₁ (lam, mu) * (F₀ (lam, mu) - V (lam, mu))).trace = 0 := by
      have hneg : Γ₁ (lam, mu) * (F₀ (lam, mu) - V (lam, mu)) =
          -((-Γ₁ (lam, mu)) * (F₀ (lam, mu) - V (lam, mu))) := by
        simp only [neg_mul, neg_neg]
      rw [hneg, Matrix.trace_neg, hΓ₁_cs lam mu, neg_zero]
    have h1 := Matrix.PosSemidef.re_trace_mul_sub_nonneg_of_trace_eq_zero
      (hΓ₁_nonpos lam mu) (hF.2.1 lam mu).1 hcs1
    have h2 := Matrix.PosSemidef.re_trace_mul_sub_nonneg_of_upper_trace_eq_zero
      (hΓ₂_nonneg lam mu) (hF.2.1 lam mu).2 (hΓ₂_cs lam mu)
    linarith
  have hint_ij : ∀ i j : Fin N, Integrable (fun mu : ℝ ↦
      A₀ lam i j * (F (lam, mu) j i - F₀ (lam, mu) j i)) volume :=
    fun i j ↦ ((hF.2.2 lam j i).1.sub (hF₀.2.2 lam j i).1).const_mul (A₀ lam i j)
  have hint_c : Integrable (fun mu : ℝ ↦
      (A₀ lam * (F (lam, mu) - F₀ (lam, mu))).trace) volume := by
    have heq : (fun mu : ℝ ↦ (A₀ lam * (F (lam, mu) - F₀ (lam, mu))).trace) =
        fun mu : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N,
          A₀ lam i j * (F (lam, mu) j i - F₀ (lam, mu) j i) := by
      ext mu
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  have hint_rhs : Integrable (fun mu : ℝ ↦
      (A₀ lam * (F (lam, mu) - F₀ (lam, mu))).trace.re) volume := hint_c.re
  have hint_c_zero : ∫ mu : ℝ, (A₀ lam * (F (lam, mu) - F₀ (lam, mu))).trace = 0 := by
    have heq : (fun mu : ℝ ↦ (A₀ lam * (F (lam, mu) - F₀ (lam, mu))).trace) =
        fun mu : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N,
          A₀ lam i j * (F (lam, mu) j i - F₀ (lam, mu) j i) := by
      ext mu
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [heq, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, integral_sub (hF.2.2 lam j i).1 (hF₀.2.2 lam j i).1]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hF_eq : ∫ mu : ℝ, F (lam, mu) j i = (2 * Real.pi : ℂ) * P lam j i := by
      have h1 := (hF.2.2 lam j i).2
      calc
        ∫ mu : ℝ, F (lam, mu) j i =
            (2 * Real.pi : ℂ) * ((1 / (2 * Real.pi) : ℂ) * ∫ mu : ℝ, F (lam, mu) j i) := by
          field_simp
        _ = (2 * Real.pi : ℂ) * P lam j i := by rw [h1]
    have hF₀_eq : ∫ mu : ℝ, F₀ (lam, mu) j i = (2 * Real.pi : ℂ) * P lam j i := by
      have h1 := (hF₀.2.2 lam j i).2
      calc
        ∫ mu : ℝ, F₀ (lam, mu) j i =
            (2 * Real.pi : ℂ) * ((1 / (2 * Real.pi) : ℂ) * ∫ mu : ℝ, F₀ (lam, mu) j i) := by
          field_simp
        _ = (2 * Real.pi : ℂ) * P lam j i := by rw [h1]
    rw [hF_eq, hF₀_eq, sub_self, mul_zero]
  have hint_re_zero : ∫ mu : ℝ, (A₀ lam * (F (lam, mu) - F₀ (lam, mu))).trace.re = 0 := by
    have hre := (integral_re hint_c).symm
    simp only [RCLike.re_to_complex] at hre
    rw [hint_c_zero, Complex.zero_re] at hre
    exact hre.symm
  exact (integral_mono hint_slice hint_rhs hpw).trans_eq hint_re_zero

/-- First-order KKT sufficiency for `loewnerStripSpectralSet` under strict Loewner gap
complementary slackness (`Γ₁ = 0` when `(F₀ - V).PosDef`, `Γ₂ = 0` when `(U - F₀).PosDef`). -/
theorem isMaxOn_linearSpectralFunctional_loewnerStrip_of_posDef
    {V U : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    {P : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {M F₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF₀ : F₀ ∈ loewnerStripSpectralSet V U P)
    {A₀ : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {Γ₁ Γ₂ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ lam mu : ℝ, M (lam, mu) = A₀ lam + Γ₁ (lam, mu) + Γ₂ (lam, mu))
    (hΓ₁_nonpos : ∀ lam mu : ℝ, (-Γ₁ (lam, mu)).PosSemidef)
    (hΓ₁_cs : ∀ lam mu : ℝ, (F₀ (lam, mu) - V (lam, mu)).PosDef → Γ₁ (lam, mu) = 0)
    (hΓ₂_nonneg : ∀ lam mu : ℝ, (Γ₂ (lam, mu)).PosSemidef)
    (hΓ₂_cs : ∀ lam mu : ℝ, (U (lam, mu) - F₀ (lam, mu)).PosDef → Γ₂ (lam, mu) = 0)
    (hGap₁ : ∀ lam mu : ℝ, ¬ (F₀ (lam, mu) - V (lam, mu)).PosDef →
      ((-Γ₁ (lam, mu)) * (F₀ (lam, mu) - V (lam, mu))).trace = 0)
    (hGap₂ : ∀ lam mu : ℝ, ¬ (U (lam, mu) - F₀ (lam, mu)).PosDef →
      (Γ₂ (lam, mu) * (U (lam, mu) - F₀ (lam, mu))).trace = 0)
    (hIntF₀ : Integrable (fun q : ℝ × ℝ ↦ (M q * F₀ q).trace.re) volume)
    {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF : F ∈ loewnerStripSpectralSet V U P)
    (hIntF : Integrable (fun q : ℝ × ℝ ↦ (M q * F q).trace.re) volume) :
    linearSpectralFunctional M F ≤ linearSpectralFunctional M F₀ := by
  refine isMaxOn_linearSpectralFunctional_loewnerStrip hF₀ hM hΓ₁_nonpos (fun lam mu ↦ ?_)
    hΓ₂_nonneg (fun lam mu ↦ ?_) hIntF₀ hF hIntF
  · by_cases hpd : (F₀ (lam, mu) - V (lam, mu)).PosDef
    · rw [hΓ₁_cs lam mu hpd, neg_zero, Matrix.zero_mul, Matrix.trace_zero]
    · exact hGap₁ lam mu hpd
  · by_cases hpd : (U (lam, mu) - F₀ (lam, mu)).PosDef
    · rw [hΓ₂_cs lam mu hpd, Matrix.zero_mul, Matrix.trace_zero]
    · exact hGap₂ lam mu hpd

/-- First-order KKT sufficiency for `entryDeltaSpectralSet`: if `G₀ ∈ entryDeltaSpectralSet G₁ δ`,
`(1 / (2π)) ∫ ‖g⁰_{ij}(λ, μ) - g^1_{ij}(λ, μ)‖² dμ = δ_{ij}(λ)` for all `i, j`, and
`M(λ, μ)_{ij} = β_{ij}(λ) * (g⁰_{ij}(λ, μ) - g^1_{ij}(λ, μ))` with `0 ≤ β_{ij}(λ)`, then `G₀`
maximizes `linearSpectralFunctional M` over `entryDeltaSpectralSet G₁ δ`. -/
theorem isMaxOn_linearSpectralFunctional_entryDelta
    {G₁ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    {δ : Fin N → Fin N → ℝ → ℝ}
    {M G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hG₀ : G₀ ∈ entryDeltaSpectralSet G₁ δ)
    (hSat : ∀ lam : ℝ, ∀ i j : Fin N,
      (1 / (2 * Real.pi)) * ∫ mu : ℝ, ‖G₀ (lam, mu) i j - G₁ (lam, mu) i j‖ ^ 2 = δ i j lam)
    {β : Fin N → Fin N → ℝ → ℝ}
    (hβ_nonneg : ∀ i j : Fin N, ∀ lam : ℝ, 0 ≤ β i j lam)
    (hM : ∀ lam mu : ℝ, M (lam, mu) =
      Matrix.of fun i j : Fin N ↦
        ((β i j lam : ℝ) : ℂ) * (G₀ (lam, mu) i j - G₁ (lam, mu) i j))
    (hSliceMeas : ∀ lam : ℝ, ∀ i j : Fin N,
      AEStronglyMeasurable (fun mu : ℝ ↦ G₀ (lam, mu) i j - G₁ (lam, mu) i j) volume)
    (hIntG₀ : Integrable (fun q : ℝ × ℝ ↦ (M q * G₀ q).trace.re) volume)
    {G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hG : G ∈ entryDeltaSpectralSet G₁ δ)
    (hSliceMeasG : ∀ lam : ℝ, ∀ i j : Fin N,
      AEStronglyMeasurable (fun mu : ℝ ↦ G (lam, mu) i j - G₁ (lam, mu) i j) volume)
    (hIntG : Integrable (fun q : ℝ × ℝ ↦ (M q * G q).trace.re) volume) :
    linearSpectralFunctional M G ≤ linearSpectralFunctional M G₀ := by
  refine linearSpectralFunctional_le_of_forall_slice_integral_nonpos hIntG hIntG₀
    (.of_forall fun lam _ ↦ ?_)
  have hterm_int : ∀ i j : Fin N, Integrable (fun mu : ℝ ↦
      β i j lam *
        ((G₀ (lam, mu) i j - G₁ (lam, mu) i j) *
          star ((G (lam, mu) i j - G₁ (lam, mu) i j) -
            (G₀ (lam, mu) i j - G₁ (lam, mu) i j))).re) volume := by
    intro i j
    refine Integrable.const_mul ?_ (β i j lam)
    have h1 := (hG₀.2 lam i j).1
    have h2 := (hG.2 lam i j).1
    refine Integrable.mono' ((h1.add h2).const_mul 2)
      (Complex.continuous_re.comp_aestronglyMeasurable
        ((hSliceMeas lam i j).mul
          (Complex.continuous_conj.comp_aestronglyMeasurable
            ((hSliceMeasG lam i j).sub (hSliceMeas lam i j)))))
      (.of_forall fun mu ↦ ?_)
    rw [Pi.add_apply]
    set a := G₀ (lam, mu) i j - G₁ (lam, mu) i j
    set b := G (lam, mu) i j - G₁ (lam, mu) i j
    have hle : ‖(a * star (b - a)).re‖ ≤ ‖a‖ * ‖b - a‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have htri : ‖b - a‖ ≤ ‖b‖ + ‖a‖ := norm_sub_le b a
    have hab : ‖a‖ * (‖b‖ + ‖a‖) ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
    exact hle.trans ((mul_le_mul_of_nonneg_left htri (norm_nonneg a)).trans hab)
  have heq : (fun mu : ℝ ↦ (M (lam, mu) * (G (lam, mu) - G₀ (lam, mu))).trace.re) =
      fun mu : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N, β i j lam *
        ((G₀ (lam, mu) i j - G₁ (lam, mu) i j) *
          star ((G (lam, mu) i j - G₁ (lam, mu) i j) -
            (G₀ (lam, mu) i j - G₁ (lam, mu) i j))).re := by
    ext mu
    rw [hM lam mu]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hH : (G (lam, mu) - G₀ (lam, mu)).IsHermitian :=
      (hG.1.isHermitian (lam, mu)).sub (hG₀.1.isHermitian (lam, mu))
    have hstar : star ((G (lam, mu) i j - G₁ (lam, mu) i j) -
        (G₀ (lam, mu) i j - G₁ (lam, mu) i j)) = (G (lam, mu) - G₀ (lam, mu)) j i := by
      have hsub : (G (lam, mu) i j - G₁ (lam, mu) i j) - (G₀ (lam, mu) i j - G₁ (lam, mu) i j) =
          (G (lam, mu) - G₀ (lam, mu)) i j := by
        rw [Matrix.sub_apply]
        ring
      rw [hsub]
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH.eq j) i
    rw [hstar, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hsum_int : ∀ i : Fin N, Integrable (fun mu : ℝ ↦ ∑ j : Fin N, β i j lam *
      ((G₀ (lam, mu) i j - G₁ (lam, mu) i j) *
        star ((G (lam, mu) i j - G₁ (lam, mu) i j) -
          (G₀ (lam, mu) i j - G₁ (lam, mu) i j))).re) volume :=
    fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ hsum_int i]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  rw [integral_const_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (hβ_nonneg i j lam) ?_
  exact complex_l2_cauchy_schwarz_sub_nonpos (hG.2 lam i j).1 (hG₀.2 lam i j).1
    (hG.2 lam i j).2 (hSat lam i j) (hSliceMeasG lam i j) (hSliceMeas lam i j)

end VariationalOptimality

end ProbabilityTheory
