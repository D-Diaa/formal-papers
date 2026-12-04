/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.DunklTransform.Core
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Dunkl Differential-Difference Operators, Dunkl Laplacian, and Laguerre Oscillator Eigenfunctions

Formalization under standard Lean axioms of positive root subsystems
`MeasureTheory.RootSystem.IsPositiveSubsystem`, the first-order Dunkl differential-difference
operators `MeasureTheory.dunklDeriv`, the Dunkl Laplacian `MeasureTheory.dunklLaplacian`, the
`a`-deformed Dunkl harmonic oscillator `MeasureTheory.dunklDeformedOscillator`, generalized Laguerre
polynomials `MeasureTheory.genLaguerrePoly`, Dunkl-harmonic homogeneous functions
`MeasureTheory.IsDunklHarmonicHomogeneous`, `(k, a)`-Dunkl Laguerre eigenfunctions
`MeasureTheory.dunklLaguerreFunction`, the spectral oscillator transform characterization
`MeasureTheory.IsDunklOscillatorTransform`, and the canonical open conjecture
`MeasureTheory.GorbachevIvanovTikhonovConjecture` on a real inner product space `E`, following Ben
Saïd–Kobayashi–Ørsted (`Compos. Math.` 148 (2012)) and Gorbachev–Ivanov–Tikhonov (`IMRN` 2016(23)).

## Main declarations

* `MeasureTheory.RootSystem.IsPositiveSubsystem`,
  `MeasureTheory.RootSystem.isPositiveSubsystem_iff`,
  `MeasureTheory.RootSystem.IsPositiveSubsystem.exists_inner_pos`,
  `MeasureTheory.RootSystem.IsPositiveSubsystem.add_mem`,
  `MeasureTheory.RootSystem.isPositiveSubsystem_empty`,
  `MeasureTheory.RootSystem.isPositiveSubsystem_filter_inner_pos`,
  `MeasureTheory.RootSystem.exists_isPositiveSubsystem`,
  `MeasureTheory.RootSystem.isPositiveSubsystem_rankOne`,
  `MeasureTheory.RootSystem.not_isPositiveSubsystem_rankOne_self`,
  `MeasureTheory.RootSystem.sum_congr_isPositiveSubsystem`: hyperplane-separated positive root
  subsystems, additive cone closure, regular-hyperplane construction, unconditional existence in
  finite dimension, concrete rank-one witnesses, and even-summand subsystem invariance.
* `MeasureTheory.dunklDeriv`, `MeasureTheory.dunklDeriv_def`,
  `MeasureTheory.dunklDeriv_zero_multiplicity`, `MeasureTheory.dunklDeriv_empty`,
  `MeasureTheory.dunklDeriv_const`, `MeasureTheory.dunklDeriv_add`,
  `MeasureTheory.dunklDeriv_smul`, `MeasureTheory.dunklDeriv_congr_isPositiveSubsystem`:
  first-order Dunkl operator (defined via direct difference quotients valid on the regular set off
  the root hyperplanes), reduction to directional Fréchet derivative at `k = 0` or `Rpos = ∅`,
  linearity on differentiable functions, and independence of the choice of positive subsystem
  `Rpos` for reflection-invariant multiplicity functions `k`.
* `MeasureTheory.dunklLaplacian`, `MeasureTheory.dunklLaplacian_def`,
  `MeasureTheory.dunklLaplacian_zero_multiplicity`,
  `MeasureTheory.dunklLaplacian_congr_isPositiveSubsystem`: Dunkl Laplacian along an orthonormal
  basis, reduction to the Euclidean Laplacian at `k = 0`, and positive-subsystem independence.
* `MeasureTheory.dunklDeformedOscillator`, `MeasureTheory.dunklDeformedOscillator_def`,
  `MeasureTheory.dunklDeformedOscillator_two`, `MeasureTheory.dunklDeformedOscillator_zero_two`,
  `MeasureTheory.dunklDeformedOscillator_congr_isPositiveSubsystem`: `a`-deformed Dunkl harmonic
  oscillator `‖x‖^{2 - a} Δ_k - ‖x‖^a`, specialization to the Dunkl harmonic oscillator at `a = 2`,
  and classical harmonic oscillator `Δ - ‖x‖²` at `k = 0, a = 2`.
* `MeasureTheory.dunklDeriv_rankOne_coord`, `MeasureTheory.dunklDeriv_rankOne_coord_ne_zero_diff`:
  explicit rank-one evaluation `T_{e₀}(κ)(x ↦ x 0) x = 1 + 2 κ` for `x ≠ 0` and nontrivial
  dependence on `κ ≠ 0`.
* `MeasureTheory.genLaguerrePoly`, `MeasureTheory.genLaguerrePoly_def`,
  `MeasureTheory.genLaguerrePoly_zero`, `MeasureTheory.genLaguerrePoly_one`,
  `MeasureTheory.continuous_genLaguerrePoly`, `MeasureTheory.exists_abs_genLaguerrePoly_le`:
  generalized Laguerre polynomials `L_j^{(α)}(t)`, degree-`0` and degree-`1` formulas, continuity,
  and polynomial growth bound `|L_j^{(α)}(t)| ≤ C (1 + t) ^ j` on `[0, ∞)`.
* `MeasureTheory.IsDunklHarmonicHomogeneous`, `MeasureTheory.isDunklHarmonicHomogeneous_def`,
  `MeasureTheory.isDunklHarmonicHomogeneous_iff`,
  `MeasureTheory.IsDunklHarmonicHomogeneous.contDiff`,
  `MeasureTheory.IsDunklHarmonicHomogeneous.homogeneous`,
  `MeasureTheory.IsDunklHarmonicHomogeneous.dunklLaplacian_eq_zero`,
  `MeasureTheory.isDunklHarmonicHomogeneous_const`,
  `MeasureTheory.isDunklHarmonicHomogeneous_inner`,
  `MeasureTheory.not_isDunklHarmonicHomogeneous_norm_sq`: smooth homogeneous Dunkl-harmonic
  eigenfunctions, constant and linear inner-product positive witnesses, and rank-one quadratic
  norm-squared negative witness.
* `MeasureTheory.dunklLaguerreFunction`, `MeasureTheory.dunklLaguerreFunction_def`,
  `MeasureTheory.dunklLaguerreFunction_apply`, `MeasureTheory.dunklLaguerreFunction_zero_zero`,
  `MeasureTheory.dunklLaguerreFunction_empty_zero_two`,
  `MeasureTheory.euclideanFourierKernel_dunklLaguerreFunction_zero_zero`: `(k, a)`-Dunkl Laguerre
  functions, ground-state `(0, 0)` radial exponential reduction, classical `(∅, 0, 2)` form, and
  ground-state Euclidean Fourier eigenfunction evaluation.
* `MeasureTheory.IsDunklOscillatorTransform`, `MeasureTheory.isDunklOscillatorTransform_def`,
  `MeasureTheory.isDunklOscillatorTransform_iff`,
  `MeasureTheory.IsDunklOscillatorTransform.isDunklTransformKernel`,
  `MeasureTheory.IsDunklOscillatorTransform.integrable_laguerre`,
  `MeasureTheory.IsDunklOscillatorTransform.laguerre_eigenfunction`,
  `MeasureTheory.GorbachevIvanovTikhonovConjecture`,
  `MeasureTheory.gorbachevIvanovTikhonovConjecture_def`,
  `MeasureTheory.gorbachevIvanovTikhonovConjecture_iff`,
  `MeasureTheory.IsDunklOscillatorTransform.norm_le_one_of_gorbachevIvanovTikhonovConjecture`,
  `MeasureTheory.dunklNormMeasure_eLpNorm_top_le_of_gorbachevIvanovTikhonovConjecture`: spectral
  Laguerre characterization of `(F_{k,a}, B_{k,a})` and the open Gorbachev–Ivanov–Tikhonov kernel
  contraction conjecture.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Set
open scoped ENNReal Real RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Positive Root Subsystems -/

namespace RootSystem

section PositiveSubsystem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite set `Rpos : Finset E` is a **positive subsystem** of a finite Euclidean root system
`R` if `Rpos ⊆ R.roots`, `Rpos` contains at most one of each opposite pair `{α, -α}`, every
root `α ∈ R.roots` lies in `Rpos` or `-Rpos`, and there exists a separating hyperplane vector
`v : E` satisfying `0 < ⟪v, α⟫` for every `α ∈ Rpos` (which enforces additive cone closure and
excludes non-planar zero-sum triples). -/
def IsPositiveSubsystem (R : RootSystem E) (Rpos : Finset E) : Prop :=
  Rpos ⊆ R.roots ∧ (∀ α ∈ Rpos, -α ∉ Rpos) ∧ (∀ α ∈ R.roots, α ∈ Rpos ∨ -α ∈ Rpos) ∧
    (∃ v : E, ∀ α ∈ Rpos, 0 < ⟪v, α⟫)

/-- Definitional unfolding of `IsPositiveSubsystem`. -/
theorem isPositiveSubsystem_def (R : RootSystem E) (Rpos : Finset E) :
    R.IsPositiveSubsystem Rpos ↔
      Rpos ⊆ R.roots ∧ (∀ α ∈ Rpos, -α ∉ Rpos) ∧ (∀ α ∈ R.roots, α ∈ Rpos ∨ -α ∈ Rpos) ∧
        (∃ v : E, ∀ α ∈ Rpos, 0 < ⟪v, α⟫) :=
  Iff.rfl

/-- Characterization of `IsPositiveSubsystem`. -/
theorem isPositiveSubsystem_iff (R : RootSystem E) (Rpos : Finset E) :
    R.IsPositiveSubsystem Rpos ↔
      Rpos ⊆ R.roots ∧ (∀ α ∈ Rpos, -α ∉ Rpos) ∧ (∀ α ∈ R.roots, α ∈ Rpos ∨ -α ∈ Rpos) ∧
        (∃ v : E, ∀ α ∈ Rpos, 0 < ⟪v, α⟫) :=
  Iff.rfl

theorem IsPositiveSubsystem.subset {R : RootSystem E} {Rpos : Finset E}
    (h : R.IsPositiveSubsystem Rpos) : Rpos ⊆ R.roots := h.1

theorem IsPositiveSubsystem.neg_notMem {R : RootSystem E} {Rpos : Finset E}
    (h : R.IsPositiveSubsystem Rpos) {α : E} (hα : α ∈ Rpos) : -α ∉ Rpos := h.2.1 α hα

theorem IsPositiveSubsystem.mem_or_neg_mem {R : RootSystem E} {Rpos : Finset E}
    (h : R.IsPositiveSubsystem Rpos) {α : E} (hα : α ∈ R.roots) : α ∈ Rpos ∨ -α ∈ Rpos :=
  h.2.2.1 α hα

theorem IsPositiveSubsystem.exists_inner_pos {R : RootSystem E} {Rpos : Finset E}
    (h : R.IsPositiveSubsystem Rpos) : ∃ v : E, ∀ α ∈ Rpos, 0 < ⟪v, α⟫ :=
  h.2.2.2

/-- **Additive cone closure**: if `Rpos` is a positive subsystem of `R` and `α, β ∈ Rpos` satisfy
`α + β ∈ R.roots`, then `α + β ∈ Rpos`. -/
theorem IsPositiveSubsystem.add_mem {R : RootSystem E} {Rpos : Finset E}
    (h : R.IsPositiveSubsystem Rpos) {α β : E} (hα : α ∈ Rpos) (hβ : β ∈ Rpos)
    (hsum : α + β ∈ R.roots) : α + β ∈ Rpos := by
  obtain ⟨v, hv⟩ := h.exists_inner_pos
  refine (h.mem_or_neg_mem hsum).resolve_right fun hneg ↦ ?_
  have hpos : 0 < ⟪v, α + β⟫ := by
    rw [inner_add_right]
    exact add_pos (hv α hα) (hv β hβ)
  have hneg_pos := hv _ hneg
  rw [inner_neg_right] at hneg_pos
  linarith

/-- The empty finset `∅` is a positive subsystem of `RootSystem.empty E`. -/
theorem isPositiveSubsystem_empty : (RootSystem.empty E).IsPositiveSubsystem ∅ := by
  refine ⟨Finset.empty_subset _, fun _ h ↦ absurd h (Finset.notMem_empty _),
    fun α hα ↦ absurd hα (Finset.notMem_empty _), ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩⟩

/-- Separating hyperplane construction: for any vector `v : E` not orthogonal to any root in `R`,
the half-space selection `{α ∈ R.roots | 0 < ⟪v, α⟫}` is a positive subsystem of `R`. -/
theorem isPositiveSubsystem_filter_inner_pos (R : RootSystem E) {v : E}
    (hv : ∀ α ∈ R.roots, ⟪v, α⟫ ≠ 0) :
    R.IsPositiveSubsystem (R.roots.filter fun α ↦ 0 < ⟪v, α⟫) := by
  refine ⟨Finset.filter_subset _ _, ?_, ?_, ⟨v, fun α hα ↦ (Finset.mem_filter.mp hα).2⟩⟩
  · intro α hα hneg
    have h1 : 0 < ⟪v, α⟫ := (Finset.mem_filter.mp hα).2
    have h2 : 0 < ⟪v, -α⟫ := (Finset.mem_filter.mp hneg).2
    rw [inner_neg_right] at h2
    linarith
  · intro α hα
    rcases lt_or_gt_of_ne (hv α hα) with hlt | hgt
    · refine Or.inr (Finset.mem_filter.mpr ⟨R.neg_mem hα, ?_⟩)
      rw [inner_neg_right]
      linarith
    · exact Or.inl (Finset.mem_filter.mpr ⟨hα, hgt⟩)

/-- Every finite Euclidean root system `R` on a finite-dimensional real inner product space `E`
admits a positive subsystem `Rpos`. -/
theorem exists_isPositiveSubsystem [FiniteDimensional ℝ E] (R : RootSystem E) :
    ∃ Rpos : Finset E, R.IsPositiveSubsystem Rpos := by
  by_cases hE : Nontrivial E
  · let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    have hball_pos : 0 < (volume : Measure E) (Metric.ball (0 : E) 1) :=
      Metric.measure_ball_pos (volume : Measure E) (0 : E) zero_lt_one
    have hcompl_pos : 0 < (volume : Measure E) (Metric.ball (0 : E) 1 \ rootHyperplaneUnion R) := by
      rwa [measure_sdiff_null (volume_rootHyperplaneUnion R)]
    have hne : (Metric.ball (0 : E) 1 \ rootHyperplaneUnion R).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hempty ↦ by simp [hempty] at hcompl_pos
    obtain ⟨v, _, hv⟩ := hne
    have hv_inner : ∀ α ∈ R.roots, ⟪v, α⟫ ≠ 0 := by
      intro α hα h0
      exact hv ((mem_rootHyperplaneUnion_iff R v).mpr ⟨α, hα, by rwa [real_inner_comm]⟩)
    exact ⟨R.roots.filter fun α ↦ 0 < ⟪v, α⟫, isPositiveSubsystem_filter_inner_pos R hv_inner⟩
  · rw [not_nontrivial_iff_subsingleton] at hE
    refine ⟨∅, Finset.empty_subset _, fun _ h ↦ absurd h (Finset.notMem_empty _), ?_,
      ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩⟩
    intro α hα
    exact absurd (Subsingleton.elim α 0 ▸ hα) R.zero_notMem

/-- Concrete positive witness: `{rankOneUnit}` is a positive subsystem of
`RootSystem.rankOne`. -/
theorem isPositiveSubsystem_rankOne :
    RootSystem.rankOne.IsPositiveSubsystem {RootSystem.rankOneUnit} := by
  have hne : -RootSystem.rankOneUnit ≠ RootSystem.rankOneUnit := by
    intro h
    have h1 : (-RootSystem.rankOneUnit) 0 = RootSystem.rankOneUnit 0 :=
      congrArg (· 0) h
    have h0 : RootSystem.rankOneUnit 0 = 1 := by
      change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
      simp [EuclideanSpace.single]
    change -(RootSystem.rankOneUnit 0) = RootSystem.rankOneUnit 0 at h1
    linarith
  refine ⟨?_, ?_, ?_, ⟨RootSystem.rankOneUnit, fun α hα ↦ ?_⟩⟩
  · intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    change RootSystem.rankOneUnit ∈
      ({RootSystem.rankOneUnit, -RootSystem.rankOneUnit} : Finset _)
    simp
  · intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    rw [Finset.mem_singleton]
    exact hne
  · intro α hα
    change α ∈ ({RootSystem.rankOneUnit, -RootSystem.rankOneUnit} : Finset _) at hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · exact Or.inl (Finset.mem_singleton_self _)
    · exact Or.inr (by simp)
  · rw [Finset.mem_singleton] at hα
    subst hα
    rw [real_inner_self_eq_norm_sq, RootSystem.norm_rankOneUnit]
    norm_num

/-- Concrete negative witness: the full root finset `RootSystem.rankOne.roots` is not a
positive subsystem of `RootSystem.rankOne`, since it contains both `e₀` and `-e₀`. -/
theorem not_isPositiveSubsystem_rankOne_self :
    ¬ RootSystem.rankOne.IsPositiveSubsystem RootSystem.rankOne.roots := by
  intro h
  have he : RootSystem.rankOneUnit ∈ RootSystem.rankOne.roots := by
    change RootSystem.rankOneUnit ∈
      ({RootSystem.rankOneUnit, -RootSystem.rankOneUnit} : Finset _)
    simp
  exact h.neg_notMem he (RootSystem.rankOne.neg_mem he)

/-- For any positive subsystem `Rpos` of `R`, the canonical negation-preserving map
`α ↦ if α ∈ Rpos₂ then α else -α` identifies sums over `Rpos₁` and `Rpos₂` for any even root
summand `g` satisfying `g (-α) = g α` on `R.roots`. -/
theorem sum_congr_isPositiveSubsystem {M : Type*} [AddCommMonoid M]
    {R : RootSystem E} {Rpos₁ Rpos₂ : Finset E}
    (h₁ : R.IsPositiveSubsystem Rpos₁) (h₂ : R.IsPositiveSubsystem Rpos₂)
    {g : E → M} (hg : ∀ α ∈ R.roots, g (-α) = g α) :
    ∑ α ∈ Rpos₁, g α = ∑ α ∈ Rpos₂, g α := by
  classical
  refine Finset.sum_bij (fun α _ ↦ if α ∈ Rpos₂ then α else -α) ?_ ?_ ?_ ?_
  · intro α hα
    by_cases hmem : α ∈ Rpos₂
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      exact (h₂.mem_or_neg_mem (h₁.subset hα)).resolve_left hmem
  · intro α₁ hα₁ α₂ hα₂ heq
    by_cases h1 : α₁ ∈ Rpos₂ <;> by_cases h2 : α₂ ∈ Rpos₂
    · simpa [h1, h2] using heq
    · simp only [h1, h2, ↓reduceIte] at heq
      have hneg : -α₁ = α₂ := by rw [heq, neg_neg]
      exact absurd (hneg ▸ hα₂) (h₁.neg_notMem hα₁)
    · simp only [h1, h2, ↓reduceIte] at heq
      exact absurd (heq ▸ hα₂) (h₁.neg_notMem hα₁)
    · simp only [h1, h2, ↓reduceIte] at heq
      exact neg_injective heq
  · intro β hβ
    by_cases hmem : β ∈ Rpos₁
    · exact ⟨β, hmem, by simp [hβ]⟩
    · have hneg₁ : -β ∈ Rpos₁ := (h₁.mem_or_neg_mem (h₂.subset hβ)).resolve_left hmem
      have hneg₂ : -β ∉ Rpos₂ := h₂.neg_notMem hβ
      exact ⟨-β, hneg₁, by simp [hneg₂]⟩
  · intro α hα
    by_cases hmem : α ∈ Rpos₂
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      exact (hg α (h₁.subset hα)).symm

end PositiveSubsystem

end RootSystem

/-! ### 2. Dunkl Operator, Dunkl Laplacian, and `a`-Deformed Oscillator -/

section DunklOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **first-order Dunkl differential-difference operator** in direction `ξ : E` associated with
a positive root set `Rpos : Finset E` and multiplicity function `k : E → ℝ`:
`T_ξ(k) f x = D f(x) ξ + ∑_{α ∈ Rpos} k(α) ⟪α, ξ⟫ (f x - f (r_α x)) / ⟪α, x⟫`.

This definition divides directly by `⟪α, x⟫` (using division by zero returning `0` in `ℂ` rather
than taking the removable-singularity limit), so it agrees with the classical Dunkl operator on the
regular set `{x | ∀ α ∈ Rpos, ⟪α, x⟫ ≠ 0}` off the root hyperplanes. -/
def dunklDeriv (Rpos : Finset E) (k : E → ℝ) (ξ : E) (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ f x ξ +
    ∑ α ∈ Rpos, ((k α * ⟪α, ξ⟫ : ℝ) : ℂ) *
      ((f x - f (RootSystem.rootReflection α x)) / ((⟪α, x⟫ : ℝ) : ℂ))

/-- Definitional unfolding of `dunklDeriv`. -/
theorem dunklDeriv_def (Rpos : Finset E) (k : E → ℝ) (ξ : E) (f : E → ℂ) (x : E) :
    dunklDeriv Rpos k ξ f x =
      fderiv ℝ f x ξ +
        ∑ α ∈ Rpos, ((k α * ⟪α, ξ⟫ : ℝ) : ℂ) *
          ((f x - f (RootSystem.rootReflection α x)) / ((⟪α, x⟫ : ℝ) : ℂ)) := rfl

/-- At zero multiplicity `k = 0`, `dunklDeriv` reduces to the directional Fréchet derivative
`fderiv ℝ f x ξ`. -/
@[simp, grind =]
theorem dunklDeriv_zero_multiplicity (Rpos : Finset E) (ξ : E) (f : E → ℂ) (x : E) :
    dunklDeriv Rpos 0 ξ f x = fderiv ℝ f x ξ := by
  simp [dunklDeriv_def]

/-- For the empty positive subsystem `∅`, `dunklDeriv` reduces to `fderiv ℝ f x ξ`. -/
@[simp, grind =]
theorem dunklDeriv_empty (k : E → ℝ) (ξ : E) (f : E → ℂ) (x : E) :
    dunklDeriv ∅ k ξ f x = fderiv ℝ f x ξ := by
  simp [dunklDeriv_def]

/-- Every constant function lies in the kernel of `dunklDeriv`. -/
@[simp]
theorem dunklDeriv_const (Rpos : Finset E) (k : E → ℝ) (ξ : E) (c : ℂ) (x : E) :
    dunklDeriv Rpos k ξ (fun _ ↦ c) x = 0 := by
  simp [dunklDeriv_def]

/-- Additivity of `dunklDeriv` on functions differentiable at `x`. -/
theorem dunklDeriv_add (Rpos : Finset E) (k : E → ℝ) (ξ : E)
    {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dunklDeriv Rpos k ξ (fun y ↦ f y + g y) x =
      dunklDeriv Rpos k ξ f x + dunklDeriv Rpos k ξ g x := by
  rw [dunklDeriv_def, dunklDeriv_def, dunklDeriv_def]
  have hfd : fderiv ℝ (fun y ↦ f y + g y) x ξ = fderiv ℝ f x ξ + fderiv ℝ g x ξ := by
    have := fderiv_add hf hg
    exact congrArg (fun L : E →L[ℝ] ℂ ↦ L ξ) this
  rw [hfd]
  have hsum :
      ∑ α ∈ Rpos, ((k α * ⟪α, ξ⟫ : ℝ) : ℂ) *
        (((f x + g x) -
            (f (RootSystem.rootReflection α x) + g (RootSystem.rootReflection α x))) /
          ((⟪α, x⟫ : ℝ) : ℂ)) =
      (∑ α ∈ Rpos, ((k α * ⟪α, ξ⟫ : ℝ) : ℂ) *
        ((f x - f (RootSystem.rootReflection α x)) / ((⟪α, x⟫ : ℝ) : ℂ))) +
      (∑ α ∈ Rpos, ((k α * ⟪α, ξ⟫ : ℝ) : ℂ) *
        ((g x - g (RootSystem.rootReflection α x)) / ((⟪α, x⟫ : ℝ) : ℂ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Complex scalar homogeneity of `dunklDeriv` on functions differentiable at `x`. -/
theorem dunklDeriv_smul (Rpos : Finset E) (k : E → ℝ) (ξ : E) (c : ℂ)
    {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) :
    dunklDeriv Rpos k ξ (fun y ↦ c * f y) x = c * dunklDeriv Rpos k ξ f x := by
  rw [dunklDeriv_def, dunklDeriv_def]
  have hfd : fderiv ℝ (fun y ↦ c * f y) x ξ = c * fderiv ℝ f x ξ := by
    have h1 := ((ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] ℂ ↦ L ξ) h1
  rw [hfd, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

/-- **Independence of positive root subsystem**: when `k` is `R`-reflection-invariant,
`dunklDeriv Rpos k ξ f x` is independent of the choice of positive subsystem `Rpos`. -/
theorem dunklDeriv_congr_isPositiveSubsystem {R : RootSystem E} {Rpos₁ Rpos₂ : Finset E}
    {k : E → ℝ} (hk : R.IsReflectionInvariant k)
    (h₁ : R.IsPositiveSubsystem Rpos₁) (h₂ : R.IsPositiveSubsystem Rpos₂)
    (ξ : E) (f : E → ℂ) (x : E) :
    dunklDeriv Rpos₁ k ξ f x = dunklDeriv Rpos₂ k ξ f x := by
  rw [dunklDeriv_def, dunklDeriv_def]
  congr 1
  refine RootSystem.sum_congr_isPositiveSubsystem h₁ h₂ fun α hα ↦ ?_
  rw [hk.neg_eq hα, inner_neg_left, inner_neg_left, RootSystem.rootReflection_neg, mul_neg,
    Complex.ofReal_neg, Complex.ofReal_neg, div_neg, neg_mul_neg]

/-- The **Dunkl Laplacian** `Δ_k f x = ∑ i, T_{b i}(k) (T_{b i}(k) f) x` relative to an
orthonormal basis `b : OrthonormalBasis ι ℝ E`. As an iteration of `dunklDeriv`, this pointwise
formula agrees with the classical Dunkl Laplacian on the regular set
`{x | ∀ α ∈ Rpos, ⟪α, x⟫ ≠ 0}` off the root hyperplanes. -/
def dunklLaplacian (Rpos : Finset E) (k : E → ℝ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℂ) (x : E) : ℂ :=
  ∑ i : ι, dunklDeriv Rpos k (b i) (dunklDeriv Rpos k (b i) f) x

/-- Definitional unfolding of `dunklLaplacian`. -/
theorem dunklLaplacian_def (Rpos : Finset E) (k : E → ℝ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℂ) (x : E) :
    dunklLaplacian Rpos k b f x =
      ∑ i : ι, dunklDeriv Rpos k (b i) (dunklDeriv Rpos k (b i) f) x := rfl

/-- At zero multiplicity `k = 0`, `dunklLaplacian` reduces to the classical Euclidean Laplacian
`∑ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)`. -/
@[simp, grind =]
theorem dunklLaplacian_zero_multiplicity (Rpos : Finset E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℂ) (x : E) :
    dunklLaplacian Rpos 0 b f x =
      ∑ i : ι, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) := by
  simp only [dunklLaplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : dunklDeriv Rpos 0 (b i) f = fun y ↦ fderiv ℝ f y (b i) :=
    funext fun y ↦ dunklDeriv_zero_multiplicity Rpos (b i) f y
  rw [hinner, dunklDeriv_zero_multiplicity]

/-- Positive-subsystem independence of `dunklLaplacian` when `k` is `R`-reflection-invariant. -/
theorem dunklLaplacian_congr_isPositiveSubsystem {R : RootSystem E} {Rpos₁ Rpos₂ : Finset E}
    {k : E → ℝ} (hk : R.IsReflectionInvariant k)
    (h₁ : R.IsPositiveSubsystem Rpos₁) (h₂ : R.IsPositiveSubsystem Rpos₂)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℂ) (x : E) :
    dunklLaplacian Rpos₁ k b f x = dunklLaplacian Rpos₂ k b f x := by
  rw [dunklLaplacian_def, dunklLaplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : dunklDeriv Rpos₁ k (b i) f = dunklDeriv Rpos₂ k (b i) f :=
    funext fun y ↦ dunklDeriv_congr_isPositiveSubsystem hk h₁ h₂ (b i) f y
  rw [hinner, dunklDeriv_congr_isPositiveSubsystem hk h₁ h₂]

/-- The **`a`-deformed Dunkl harmonic oscillator**:
`Δ_{k,a} f x = ‖x‖ ^ (2 - a) * Δ_k f x - ‖x‖ ^ a * f x`. Defined via `dunklLaplacian`, it agrees
with the classical `a`-deformed Dunkl harmonic oscillator on the regular set
`{x | ∀ α ∈ Rpos, ⟪α, x⟫ ≠ 0}` off the root hyperplanes. -/
def dunklDeformedOscillator (Rpos : Finset E) (k : E → ℝ) (a : ℝ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℂ) (x : E) : ℂ :=
  ((‖x‖ ^ (2 - a) : ℝ) : ℂ) * dunklLaplacian Rpos k b f x - ((‖x‖ ^ a : ℝ) : ℂ) * f x

/-- Definitional unfolding of `dunklDeformedOscillator`. -/
theorem dunklDeformedOscillator_def (Rpos : Finset E) (k : E → ℝ) (a : ℝ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℂ) (x : E) :
    dunklDeformedOscillator Rpos k a b f x =
      ((‖x‖ ^ (2 - a) : ℝ) : ℂ) * dunklLaplacian Rpos k b f x -
        ((‖x‖ ^ a : ℝ) : ℂ) * f x := rfl

/-- At `a = 2`, `dunklDeformedOscillator` reduces to the Dunkl harmonic oscillator
`Δ_k f x - ‖x‖ ^ 2 * f x`. -/
@[simp, grind =]
theorem dunklDeformedOscillator_two (Rpos : Finset E) (k : E → ℝ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℂ) (x : E) :
    dunklDeformedOscillator Rpos k 2 b f x =
      dunklLaplacian Rpos k b f x - ((‖x‖ ^ (2 : ℝ) : ℝ) : ℂ) * f x := by
  simp [dunklDeformedOscillator_def]

/-- At `k = 0` and `a = 2`, `dunklDeformedOscillator` reduces to the classical Euclidean harmonic
oscillator `Δ f x - ‖x‖ ^ 2 * f x`. -/
theorem dunklDeformedOscillator_zero_two (Rpos : Finset E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℂ) (x : E) :
    dunklDeformedOscillator Rpos 0 2 b f x =
      (∑ i : ι, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) -
        ((‖x‖ ^ (2 : ℝ) : ℝ) : ℂ) * f x := by
  rw [dunklDeformedOscillator_two, dunklLaplacian_zero_multiplicity]

/-- Positive-subsystem independence of `dunklDeformedOscillator` for reflection-invariant `k`. -/
theorem dunklDeformedOscillator_congr_isPositiveSubsystem {R : RootSystem E}
    {Rpos₁ Rpos₂ : Finset E} {k : E → ℝ} (hk : R.IsReflectionInvariant k) (a : ℝ)
    (h₁ : R.IsPositiveSubsystem Rpos₁) (h₂ : R.IsPositiveSubsystem Rpos₂)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℂ) (x : E) :
    dunklDeformedOscillator Rpos₁ k a b f x = dunklDeformedOscillator Rpos₂ k a b f x := by
  rw [dunklDeformedOscillator_def, dunklDeformedOscillator_def,
    dunklLaplacian_congr_isPositiveSubsystem hk h₁ h₂]

end DunklOperators

/-! ### 3. Concrete Rank-One Witness -/

section RankOneWitness

/-- Explicit rank-one evaluation: on `EuclideanSpace ℝ (Fin 1)` with positive root set
`Rpos = {RootSystem.rankOneUnit}` and constant multiplicity `κ`, the Dunkl derivative of the
linear coordinate `x ↦ (x 0 : ℂ)` in direction `e₀` equals `1 + 2 * κ` at every `x ≠ 0`. -/
theorem dunklDeriv_rankOne_coord (κ : ℝ) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    dunklDeriv {RootSystem.rankOneUnit} (fun _ ↦ κ) RootSystem.rankOneUnit
      (fun y ↦ ((y 0 : ℝ) : ℂ)) x = ((1 + 2 * κ : ℝ) : ℂ) := by
  have hx0 : x 0 ≠ 0 := by
    intro h0
    apply hx
    ext i
    fin_cases i
    exact h0
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 1))
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0 : ℝ) : ℂ)) = L := funext fun _ ↦ rfl
  have hinner_self : ⟪RootSystem.rankOneUnit, RootSystem.rankOneUnit⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, RootSystem.norm_rankOneUnit, one_pow]
  have hinner_x : ⟪RootSystem.rankOneUnit, x⟫ = x 0 := by
    change ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), x⟫ = x 0
    simp [EuclideanSpace.inner_single_left]
  have hL_unit : L RootSystem.rankOneUnit = 1 := by
    change ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 : ℝ) : ℂ) = 1
    simp [EuclideanSpace.single]
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0 : ℝ) : ℂ)) x
      RootSystem.rankOneUnit = 1 := by
    rw [hfun, L.fderiv, hL_unit]
  rw [dunklDeriv_def, hfd, Finset.sum_singleton, hinner_self, mul_one, hinner_x,
    RootSystem.rootReflection_rankOneUnit]
  have hneg_apply : (-x) 0 = -(x 0) := rfl
  rw [hneg_apply, Complex.ofReal_neg, sub_neg_eq_add]
  have hx0c : ((x 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hfrac : (((x 0 : ℝ) : ℂ) + ((x 0 : ℝ) : ℂ)) / ((x 0 : ℝ) : ℂ) = 2 := by
    field_simp [hx0c]
    ring
  rw [hfrac]
  push_cast
  ring

/-- Nontriviality witness: for `κ ≠ 0` and `x ≠ 0` in `EuclideanSpace ℝ (Fin 1)`, the rank-one
Dunkl derivative of `y ↦ (y 0 : ℂ)` differs strictly from its ordinary Euclidean derivative. -/
theorem dunklDeriv_rankOne_coord_ne_zero_diff {κ : ℝ} (hκ : κ ≠ 0)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    dunklDeriv {RootSystem.rankOneUnit} (fun _ ↦ κ) RootSystem.rankOneUnit
      (fun y ↦ ((y 0 : ℝ) : ℂ)) x ≠
    dunklDeriv {RootSystem.rankOneUnit} 0 RootSystem.rankOneUnit
      (fun y ↦ ((y 0 : ℝ) : ℂ)) x := by
  have h1 := dunklDeriv_rankOne_coord κ hx
  have h0 : dunklDeriv {RootSystem.rankOneUnit} 0 RootSystem.rankOneUnit
      (fun y ↦ ((y 0 : ℝ) : ℂ)) x = 1 := by
    have hz : (0 : EuclideanSpace ℝ (Fin 1) → ℝ) = fun _ ↦ 0 := rfl
    rw [hz, dunklDeriv_rankOne_coord 0 hx]
    norm_num
  rw [h1, h0]
  intro heq
  have hreal : 1 + 2 * κ = 1 := Complex.ofReal_injective (by simpa using heq)
  exact hκ (by linarith)

end RankOneWitness

/-! ### 4. Generalized Laguerre Polynomials and Dunkl-Harmonic Eigenfunctions -/

section GenLaguerrePoly

/-- The **generalized Laguerre polynomial** `L_j^{(α)}(t)` of degree `j : ℕ` and parameter
`α : ℝ`:
`L_j^{(α)}(t) = ∑_{r=0}^j ((-1)^r / r!) * (∏_{i=0}^{j - r - 1} (j + α - i) / (i + 1)) * t^r`. -/
def genLaguerrePoly (j : ℕ) (α t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (j + 1),
    ((-1 : ℝ) ^ r / (r.factorial : ℝ)) *
      (∏ i ∈ Finset.range (j - r), ((j : ℝ) + α - (i : ℝ)) / ((i : ℝ) + 1)) * t ^ r

/-- Definitional unfolding of `genLaguerrePoly`. -/
theorem genLaguerrePoly_def (j : ℕ) (α t : ℝ) :
    genLaguerrePoly j α t =
      ∑ r ∈ Finset.range (j + 1),
        ((-1 : ℝ) ^ r / (r.factorial : ℝ)) *
          (∏ i ∈ Finset.range (j - r), ((j : ℝ) + α - (i : ℝ)) / ((i : ℝ) + 1)) *
          t ^ r := rfl

/-- Degree-zero generalized Laguerre polynomial: `L_0^{(α)}(t) = 1`. -/
@[simp, grind =]
theorem genLaguerrePoly_zero (α t : ℝ) :
    genLaguerrePoly 0 α t = 1 := by
  simp [genLaguerrePoly_def]

/-- Degree-one generalized Laguerre polynomial: `L_1^{(α)}(t) = α + 1 - t`. -/
theorem genLaguerrePoly_one (α t : ℝ) :
    genLaguerrePoly 1 α t = α + 1 - t := by
  rw [genLaguerrePoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp
  ring

/-- Continuity of `t ↦ genLaguerrePoly j α t` on `ℝ`. -/
theorem continuous_genLaguerrePoly (j : ℕ) (α : ℝ) :
    Continuous (genLaguerrePoly j α) := by
  have hfun : genLaguerrePoly j α = fun t ↦
      ∑ r ∈ Finset.range (j + 1),
        (((-1 : ℝ) ^ r / (r.factorial : ℝ)) *
          (∏ i ∈ Finset.range (j - r), ((j : ℝ) + α - (i : ℝ)) / ((i : ℝ) + 1))) * t ^ r :=
    funext (genLaguerrePoly_def j α)
  rw [hfun]
  exact continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_pow r)

/-- Polynomial growth bound on `[0, ∞)`: for every `j : ℕ` and `α : ℝ`, there exists `C > 0`
such that `|genLaguerrePoly j α t| ≤ C * (1 + t) ^ j` for all `0 ≤ t`. -/
theorem exists_abs_genLaguerrePoly_le (j : ℕ) (α : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → |genLaguerrePoly j α t| ≤ C * (1 + t) ^ j := by
  let coeff : ℕ → ℝ := fun r ↦
    ((-1 : ℝ) ^ r / (r.factorial : ℝ)) *
      (∏ i ∈ Finset.range (j - r), ((j : ℝ) + α - (i : ℝ)) / ((i : ℝ) + 1))
  refine ⟨1 + ∑ r ∈ Finset.range (j + 1), |coeff r|, by positivity, fun t ht ↦ ?_⟩
  rw [genLaguerrePoly_def]
  have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range (j + 1), |coeff r| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1t : 1 ≤ 1 + t := by linarith
  have hpow_nonneg : 0 ≤ (1 + t) ^ j := pow_nonneg (by linarith) j
  calc
    |∑ r ∈ Finset.range (j + 1), coeff r * t ^ r|
        ≤ ∑ r ∈ Finset.range (j + 1), |coeff r * t ^ r| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.range (j + 1), |coeff r| * t ^ r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg ht r)]
    _ ≤ ∑ r ∈ Finset.range (j + 1), |coeff r| * (1 + t) ^ j := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have htr : t ^ r ≤ (1 + t) ^ r := pow_le_pow_left₀ ht (by linarith) r
        have hrj_pow : (1 + t) ^ r ≤ (1 + t) ^ j := pow_le_pow_right₀ h1t hrj
        exact mul_le_mul_of_nonneg_left (htr.trans hrj_pow) (abs_nonneg _)
    _ = (∑ r ∈ Finset.range (j + 1), |coeff r|) * (1 + t) ^ j := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + ∑ r ∈ Finset.range (j + 1), |coeff r|) * (1 + t) ^ j :=
        mul_le_mul_of_nonneg_right (by linarith) hpow_nonneg

end GenLaguerrePoly

section DunklHarmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A **Dunkl-harmonic homogeneous polynomial** of degree `m : ℕ` for `(R, k)`: a smooth
(`ContDiff ℝ (⊤ : WithTop ℕ∞)`) map `p : E → ℂ` that is homogeneous of degree `m`
(`p (c • x) = c ^ m * p x`) and annihilated by `dunklLaplacian Rpos k b` off the root hyperplanes
`⋃ α ∈ R.roots, {x | ⟪α, x⟫ = 0}` for every positive subsystem `Rpos` and every orthonormal basis
`b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E`. -/
def IsDunklHarmonicHomogeneous (R : RootSystem E) (k : E → ℝ)
    (m : ℕ) (p : E → ℂ) : Prop :=
  ContDiff ℝ (⊤ : WithTop ℕ∞) p ∧
    (∀ (c : ℝ) (x : E), p (c • x) = ((c : ℂ) ^ m) * p x) ∧
    (∀ (Rpos : Finset E), R.IsPositiveSubsystem Rpos →
      ∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (x : E),
        (∀ α ∈ R.roots, ⟪α, x⟫ ≠ 0) → dunklLaplacian Rpos k b p x = 0)

/-- Definitional unfolding of `IsDunklHarmonicHomogeneous`. -/
theorem isDunklHarmonicHomogeneous_def (R : RootSystem E)
    (k : E → ℝ) (m : ℕ) (p : E → ℂ) :
    IsDunklHarmonicHomogeneous R k m p ↔
      ContDiff ℝ (⊤ : WithTop ℕ∞) p ∧
        (∀ (c : ℝ) (x : E), p (c • x) = ((c : ℂ) ^ m) * p x) ∧
        (∀ (Rpos : Finset E), R.IsPositiveSubsystem Rpos →
          ∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (x : E),
            (∀ α ∈ R.roots, ⟪α, x⟫ ≠ 0) → dunklLaplacian Rpos k b p x = 0) :=
  Iff.rfl

/-- Characterization of `IsDunklHarmonicHomogeneous`. -/
theorem isDunklHarmonicHomogeneous_iff (R : RootSystem E)
    (k : E → ℝ) (m : ℕ) (p : E → ℂ) :
    IsDunklHarmonicHomogeneous R k m p ↔
      ContDiff ℝ (⊤ : WithTop ℕ∞) p ∧
        (∀ (c : ℝ) (x : E), p (c • x) = ((c : ℂ) ^ m) * p x) ∧
        (∀ (Rpos : Finset E), R.IsPositiveSubsystem Rpos →
          ∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (x : E),
            (∀ α ∈ R.roots, ⟪α, x⟫ ≠ 0) → dunklLaplacian Rpos k b p x = 0) :=
  Iff.rfl

theorem IsDunklHarmonicHomogeneous.contDiff {R : RootSystem E}
    {k : E → ℝ} {m : ℕ} {p : E → ℂ} (h : IsDunklHarmonicHomogeneous R k m p) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) p :=
  h.1

theorem IsDunklHarmonicHomogeneous.homogeneous {R : RootSystem E}
    {k : E → ℝ} {m : ℕ} {p : E → ℂ} (h : IsDunklHarmonicHomogeneous R k m p) (c : ℝ) (x : E) :
    p (c • x) = ((c : ℂ) ^ m) * p x :=
  h.2.1 c x

theorem IsDunklHarmonicHomogeneous.dunklLaplacian_eq_zero
    {R : RootSystem E} {k : E → ℝ} {m : ℕ} {p : E → ℂ}
    (h : IsDunklHarmonicHomogeneous R k m p) {Rpos : Finset E}
    (hRpos : R.IsPositiveSubsystem Rpos)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) {x : E}
    (hx : ∀ α ∈ R.roots, ⟪α, x⟫ ≠ 0) :
    dunklLaplacian Rpos k b p x = 0 :=
  h.2.2 Rpos hRpos b x hx

/-- Concrete degree-`0` witness: every constant function `fun _ ↦ c` is Dunkl-harmonic
homogeneous of degree `0` for any `(R, k)`. -/
theorem isDunklHarmonicHomogeneous_const (R : RootSystem E)
    (k : E → ℝ) (c : ℂ) :
    IsDunklHarmonicHomogeneous R k 0 (fun _ ↦ c) := by
  refine ⟨contDiff_const, fun _ _ ↦ by simp, fun Rpos _ b x _ ↦ ?_⟩
  rw [dunklLaplacian_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hinner : dunklDeriv Rpos k (b i) (fun _ ↦ c) = fun _ ↦ 0 :=
    funext fun y ↦ dunklDeriv_const Rpos k (b i) c y
  rw [hinner, dunklDeriv_const]

private lemma dunklDeriv_inner_eq_const (Rpos : Finset E) (k : E → ℝ) (ξ v : E) {x : E}
    (hx : ∀ α ∈ Rpos, ⟪α, x⟫ ≠ 0) :
    dunklDeriv Rpos k ξ (fun y ↦ ((⟪v, y⟫ : ℝ) : ℂ)) x =
      ((⟪v, ξ⟫ : ℝ) : ℂ) +
        ∑ α ∈ Rpos, ((k α * ⟪α, ξ⟫ : ℝ) : ℂ) * ((2 * ⟪v, α⟫ / ‖α‖ ^ 2 : ℝ) : ℂ) := by
  let L : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ v)
  have hfun : (fun y : E ↦ ((⟪v, y⟫ : ℝ) : ℂ)) = L := funext fun _ ↦ rfl
  have hfd : fderiv ℝ (fun y : E ↦ ((⟪v, y⟫ : ℝ) : ℂ)) x ξ = ((⟪v, ξ⟫ : ℝ) : ℂ) := by
    rw [hfun, L.fderiv]
    rfl
  rw [dunklDeriv_def, hfd]
  congr 1
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  congr 1
  have hdiff : ⟪v, x⟫ - ⟪v, RootSystem.rootReflection α x⟫ =
      ⟪α, x⟫ * (2 * ⟪v, α⟫ / ‖α‖ ^ 2) := by
    rw [RootSystem.rootReflection_apply, inner_sub_right, inner_smul_right]
    ring
  have hdiff_c : ((⟪v, x⟫ : ℝ) : ℂ) - ((⟪v, RootSystem.rootReflection α x⟫ : ℝ) : ℂ) =
      ((⟪α, x⟫ : ℝ) : ℂ) * ((2 * ⟪v, α⟫ / ‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, hdiff]
  rw [hdiff_c, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (hx α hα))]

/-- Concrete degree-`1` witness: for every `v : E`, the complexified inner-product linear form
`x ↦ (⟪v, x⟫ : ℂ)` is Dunkl-harmonic homogeneous of degree `1` for every `(R, k)`. -/
theorem isDunklHarmonicHomogeneous_inner (R : RootSystem E)
    (k : E → ℝ) (v : E) :
    IsDunklHarmonicHomogeneous R k 1 (fun x ↦ ((⟪v, x⟫ : ℝ) : ℂ)) := by
  let L : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ v)
  have hfun : (fun x : E ↦ ((⟪v, x⟫ : ℝ) : ℂ)) = L := funext fun _ ↦ rfl
  refine ⟨by rw [hfun]; exact L.contDiff, fun c x ↦ ?_, fun Rpos hRpos b x hx ↦ ?_⟩
  · simp [inner_smul_right]
  · rw [dunklLaplacian_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let cdir : ℂ := ((⟪v, b i⟫ : ℝ) : ℂ) +
      ∑ α ∈ Rpos, ((k α * ⟪α, b i⟫ : ℝ) : ℂ) * ((2 * ⟪v, α⟫ / ‖α‖ ^ 2 : ℝ) : ℂ)
    have hconst_on : ∀ y ∈ (rootHyperplaneUnion R)ᶜ,
        dunklDeriv Rpos k (b i) (fun z ↦ ((⟪v, z⟫ : ℝ) : ℂ)) y = cdir := by
      intro y hy
      have hy' : ∀ α ∈ R.roots, ⟪α, y⟫ ≠ 0 := by
        intro α hα h0
        exact hy ((mem_rootHyperplaneUnion_iff R y).mpr ⟨α, hα, h0⟩)
      exact dunklDeriv_inner_eq_const Rpos k (b i) v fun α hα ↦ hy' α (hRpos.subset hα)
    have hx_compl : x ∈ (rootHyperplaneUnion R)ᶜ := by
      rw [Set.mem_compl_iff, mem_rootHyperplaneUnion_iff]
      rintro ⟨α, hα, h0⟩
      exact hx α hα h0
    have hev : dunklDeriv Rpos k (b i) (fun z ↦ ((⟪v, z⟫ : ℝ) : ℂ)) =ᶠ[𝓝 x]
        fun _ ↦ cdir :=
      Filter.eventually_of_mem ((isClosed_rootHyperplaneUnion R).isOpen_compl.mem_nhds hx_compl)
        hconst_on
    have hfd_zero : fderiv ℝ (dunklDeriv Rpos k (b i) (fun z ↦ ((⟪v, z⟫ : ℝ) : ℂ))) x = 0 := by
      rw [hev.fderiv_eq, fderiv_const_apply]
    rw [dunklDeriv_def, hfd_zero, zero_apply, zero_add]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hrx_compl : RootSystem.rootReflection α x ∈ (rootHyperplaneUnion R)ᶜ := by
      rw [Set.mem_compl_iff, mem_rootHyperplaneUnion_iff]
      rintro ⟨β, hβ, h0⟩
      have hrefl_mem : RootSystem.rootReflection α β ∈ R.roots :=
        R.reflection_mem (hRpos.subset hα) hβ
      have hinner_eq : ⟪RootSystem.rootReflection α β, x⟫ = 0 := by
        calc
          ⟪RootSystem.rootReflection α β, x⟫
              = ⟪RootSystem.rootReflection α (RootSystem.rootReflection α β),
                  RootSystem.rootReflection α x⟫ :=
                ((RootSystem.rootReflection α).inner_map_map _ _).symm
          _ = ⟪β, RootSystem.rootReflection α x⟫ := by
                rw [RootSystem.rootReflection_involutive]
          _ = 0 := h0
      exact hx _ hrefl_mem hinner_eq
    rw [hconst_on x hx_compl, hconst_on _ hrx_compl, sub_self, zero_div, mul_zero]

private lemma dunklLaplacian_empty_zero_norm_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (x : E) :
    dunklLaplacian ∅ 0 b (fun y ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) x = 2 * (Fintype.card ι : ℂ) := by
  rw [dunklLaplacian_zero_multiplicity]
  have hfirst : ∀ (i : ι) (y : E),
      fderiv ℝ (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) y (b i) =
        (Complex.ofRealCLM.comp ((2 : ℝ) • innerSL ℝ (b i))) y := by
    intro i y
    have hfd : HasFDerivAt (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((2 : ℝ) • innerSL ℝ y)) y := by
      have hnorm : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
        simpa [two_smul] using (hasStrictFDerivAt_norm_sq y).hasFDerivAt
      exact Complex.ofRealCLM.hasFDerivAt.comp y hnorm
    rw [hfd.fderiv]
    change ((2 * ⟪y, b i⟫ : ℝ) : ℂ) = ((2 * ⟪b i, y⟫ : ℝ) : ℂ)
    rw [real_inner_comm]
  have hterm : ∀ i : ι,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) y (b i)) x (b i) =
        (2 : ℂ) := by
    intro i
    have hfun : (fun y ↦ fderiv ℝ (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) y (b i)) =
        Complex.ofRealCLM.comp ((2 : ℝ) • innerSL ℝ (b i)) :=
      funext (hfirst i)
    rw [hfun, ContinuousLinearMap.fderiv]
    have hbb : ⟪b i, b i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    change ((2 * ⟪b i, b i⟫ : ℝ) : ℂ) = 2
    rw [hbb, mul_one, Complex.ofReal_ofNat]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Concrete negative witness on `[Nontrivial]` `EuclideanSpace ℝ (Fin 1)`: the quadratic norm
square `x ↦ (‖x‖ ^ 2 : ℂ)` fails to be Dunkl-harmonic homogeneous for
`(RootSystem.empty _, 0, 2)`, since its Euclidean Laplacian equals `2 ≠ 0` at `x = 0`. -/
theorem not_isDunklHarmonicHomogeneous_norm_sq :
    ¬ IsDunklHarmonicHomogeneous (RootSystem.empty (EuclideanSpace ℝ (Fin 1))) 0 2
      (fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  intro h
  let b : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hx : ∀ α ∈ (RootSystem.empty (EuclideanSpace ℝ (Fin 1))).roots, ⟪α, (0 : _)⟫ ≠ 0 :=
    fun _ hα ↦ absurd hα (Finset.notMem_empty _)
  have hzero := h.dunklLaplacian_eq_zero RootSystem.isPositiveSubsystem_empty b hx
  rw [dunklLaplacian_empty_zero_norm_sq b 0, Fintype.card_fin, finrank_euclideanSpace_fin] at hzero
  norm_num at hzero

/-- The **`(k, a)`-Dunkl Laguerre function** associated with degree `j : ℕ` and a degree-`m`
Dunkl-harmonic factor `p : E → ℂ`:
`Φ_{j,m}(x) = L_j^{((2m + 2⟨k⟩ + d - 2)/a)}((2/a) ‖x‖^a) * exp(-‖x‖^a / a) * p x`. -/
def dunklLaguerreFunction (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (j m : ℕ) (p : E → ℂ) (x : E) : ℂ :=
  ((genLaguerrePoly j
      ((2 * (m : ℝ) + 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ) - 2) / a)
      (2 / a * ‖x‖ ^ a) *
    Real.exp (-(‖x‖ ^ a / a)) : ℝ) : ℂ) * p x

/-- Function-level unfolding of `dunklLaguerreFunction`. -/
theorem dunklLaguerreFunction_def (R : RootSystem E) (k : E → ℝ)
    (a : ℝ) (j m : ℕ) (p : E → ℂ) :
    dunklLaguerreFunction R k a j m p = fun x ↦
      ((genLaguerrePoly j
          ((2 * (m : ℝ) + 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ) - 2) / a)
          (2 / a * ‖x‖ ^ a) *
        Real.exp (-(‖x‖ ^ a / a)) : ℝ) : ℂ) * p x := rfl

/-- Pointwise evaluation formula for `dunklLaguerreFunction`. -/
@[simp, grind =]
theorem dunklLaguerreFunction_apply (R : RootSystem E) (k : E → ℝ)
    (a : ℝ) (j m : ℕ) (p : E → ℂ) (x : E) :
    dunklLaguerreFunction R k a j m p x =
      ((genLaguerrePoly j
          ((2 * (m : ℝ) + 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ) - 2) / a)
          (2 / a * ‖x‖ ^ a) *
        Real.exp (-(‖x‖ ^ a / a)) : ℝ) : ℂ) * p x := rfl

/-- Ground-state `(j = 0, m = 0)` evaluation: `dunklLaguerreFunction R k a 0 0 (fun _ ↦ 1) x`
reduces to the deformed Gaussian `exp (-‖x‖ ^ a / a)`. -/
theorem dunklLaguerreFunction_zero_zero (R : RootSystem E) (k : E → ℝ)
    (a : ℝ) (x : E) :
    dunklLaguerreFunction R k a 0 0 (fun _ ↦ 1) x = ((Real.exp (-(‖x‖ ^ a / a)) : ℝ) : ℂ) := by
  simp

/-- Classical Euclidean specialization of `dunklLaguerreFunction` at `R = RootSystem.empty E`,
`k = 0`, and `a = 2`. -/
theorem dunklLaguerreFunction_empty_zero_two (j m : ℕ) (p : E → ℂ)
    (x : E) :
    dunklLaguerreFunction (RootSystem.empty E) 0 2 j m p x =
      ((genLaguerrePoly j ((m : ℝ) + (Module.finrank ℝ E : ℝ) / 2 - 1) (‖x‖ ^ 2) *
        Real.exp (-(‖x‖ ^ 2 / 2)) : ℝ) : ℂ) * p x := by
  rw [dunklLaguerreFunction_apply, RootSystem.multiplicityIndex_empty, Real.rpow_two]
  have hα : (2 * (m : ℝ) + 2 * 0 + (Module.finrank ℝ E : ℝ) - 2) / 2 =
      (m : ℝ) + (Module.finrank ℝ E : ℝ) / 2 - 1 := by ring
  have ht : 2 / 2 * ‖x‖ ^ 2 = ‖x‖ ^ 2 := by ring
  rw [hα, ht]

end DunklHarmonic

/-! ### 5. Spectral Oscillator Transform Predicate and Gorbachev–Ivanov–Tikhonov Conjecture -/

section OscillatorTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Predicate asserting that `(U, B)` is a **`(k, a)`-Dunkl oscillator transform pair** on
`L²(dunklMeasure R k a)`: `(U, B)` satisfies `IsDunklTransformKernel R k a U B` and for every
`(k, a)`-Dunkl Laguerre eigenfunction `dunklLaguerreFunction R k a j m p` (where `p` satisfies
`IsDunklHarmonicHomogeneous R k m p`) and every `ξ : E`, the kernel-eigenfunction product
`x ↦ B ξ x * dunklLaguerreFunction R k a j m p x` is `μ_{k,a}`-integrable and `B` transforms
it with exact spectral eigenvalue `(-1) ^ j * exp (-I * π * m / a)` (Ben Saïd–Kobayashi–Ørsted,
*Compos. Math.* 148 (2012), Theorem 5.1, eq. (5.2)). -/
def IsDunklOscillatorTransform (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a))
    (B : E → E → ℂ) : Prop :=
  IsDunklTransformKernel R k a U B ∧
    ∀ (j m : ℕ) (p : E → ℂ), IsDunklHarmonicHomogeneous R k m p →
      ∀ ξ : E,
        Integrable (fun x ↦ B ξ x * dunklLaguerreFunction R k a j m p x)
          (dunklMeasure R k a) ∧
        (dunklNormConst R k a : ℂ) *
            ∫ x, B ξ x * dunklLaguerreFunction R k a j m p x ∂(dunklMeasure R k a) =
          (-1 : ℂ) ^ j * Complex.exp (-Complex.I * Real.pi * (m : ℂ) / (a : ℂ)) *
            dunklLaguerreFunction R k a j m p ξ

/-- Definitional unfolding of `IsDunklOscillatorTransform`. -/
theorem isDunklOscillatorTransform_def (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a))
    (B : E → E → ℂ) :
    IsDunklOscillatorTransform R k a U B ↔
      IsDunklTransformKernel R k a U B ∧
        ∀ (j m : ℕ) (p : E → ℂ), IsDunklHarmonicHomogeneous R k m p →
          ∀ ξ : E,
            Integrable (fun x ↦ B ξ x * dunklLaguerreFunction R k a j m p x)
              (dunklMeasure R k a) ∧
            (dunklNormConst R k a : ℂ) *
                ∫ x, B ξ x * dunklLaguerreFunction R k a j m p x ∂(dunklMeasure R k a) =
              (-1 : ℂ) ^ j * Complex.exp (-Complex.I * Real.pi * (m : ℂ) / (a : ℂ)) *
                dunklLaguerreFunction R k a j m p ξ := Iff.rfl

/-- Characterization of `IsDunklOscillatorTransform`. -/
theorem isDunklOscillatorTransform_iff (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a))
    (B : E → E → ℂ) :
    IsDunklOscillatorTransform R k a U B ↔
      IsDunklTransformKernel R k a U B ∧
        ∀ (j m : ℕ) (p : E → ℂ), IsDunklHarmonicHomogeneous R k m p →
          ∀ ξ : E,
            Integrable (fun x ↦ B ξ x * dunklLaguerreFunction R k a j m p x)
              (dunklMeasure R k a) ∧
            (dunklNormConst R k a : ℂ) *
                ∫ x, B ξ x * dunklLaguerreFunction R k a j m p x ∂(dunklMeasure R k a) =
              (-1 : ℂ) ^ j * Complex.exp (-Complex.I * Real.pi * (m : ℂ) / (a : ℂ)) *
                dunklLaguerreFunction R k a j m p ξ := Iff.rfl

/-- Projection from `IsDunklOscillatorTransform` to `IsDunklTransformKernel`. -/
theorem IsDunklOscillatorTransform.isDunklTransformKernel
    {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklOscillatorTransform R k a U B) : IsDunklTransformKernel R k a U B :=
  h.1

/-- Integrability of the kernel–Laguerre eigenfunction product extracted from
`IsDunklOscillatorTransform`. -/
theorem IsDunklOscillatorTransform.integrable_laguerre
    {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklOscillatorTransform R k a U B) {j m : ℕ} {p : E → ℂ}
    (hp : IsDunklHarmonicHomogeneous R k m p) (ξ : E) :
    Integrable (fun x ↦ B ξ x * dunklLaguerreFunction R k a j m p x) (dunklMeasure R k a) :=
  (h.2 j m p hp ξ).1

/-- Spectral Dunkl–Laguerre eigenfunction identity extracted from `IsDunklOscillatorTransform`. -/
theorem IsDunklOscillatorTransform.laguerre_eigenfunction
    {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklOscillatorTransform R k a U B) {j m : ℕ} {p : E → ℂ}
    (hp : IsDunklHarmonicHomogeneous R k m p) (ξ : E) :
    (dunklNormConst R k a : ℂ) *
        ∫ x, B ξ x * dunklLaguerreFunction R k a j m p x ∂(dunklMeasure R k a) =
      (-1 : ℂ) ^ j * Complex.exp (-Complex.I * Real.pi * (m : ℂ) / (a : ℂ)) *
        dunklLaguerreFunction R k a j m p ξ :=
  (h.2 j m p hp ξ).2

/-- **Ground-state Euclidean Laguerre eigenfunction check**: at `(RootSystem.empty E, 0, 2)`,
`euclideanFourierKernel` transforms every constant ground-state `(j = 0, m = 0)` Dunkl–Laguerre
function `x ↦ c * exp (-‖x‖² / 2)` into itself across all `ξ : E`. -/
theorem euclideanFourierKernel_dunklLaguerreFunction_zero_zero (c : ℂ) (ξ : E) :
    (dunklNormConst (RootSystem.empty E) 0 2 : ℂ) *
        ∫ x, euclideanFourierKernel ξ x *
          dunklLaguerreFunction (RootSystem.empty E) 0 2 0 0 (fun _ ↦ c) x
          ∂(dunklMeasure (RootSystem.empty E) 0 2) =
      dunklLaguerreFunction (RootSystem.empty E) 0 2 0 0 (fun _ ↦ c) ξ := by
  rw [dunklNormConst_empty_zero_two, dunklMeasure_empty_zero_two]
  have hpoint : (fun x : E ↦ euclideanFourierKernel ξ x *
      dunklLaguerreFunction (RootSystem.empty E) 0 2 0 0 (fun _ ↦ c) x) =
      fun x : E ↦ c * Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + (-Complex.I) * (⟪ξ, x⟫ : ℂ)) := by
    ext x
    rw [euclideanFourierKernel_def, dunklLaguerreFunction_apply, genLaguerrePoly_zero, one_mul,
      Real.rpow_two, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add, mul_comm _ c,
      real_inner_comm]
    congr 2
    push_cast
    ring
  rw [hpoint, MeasureTheory.integral_const_mul]
  have hb : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb (-Complex.I) ξ]
  have hpi : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) =
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    have hexp : ((Module.finrank ℝ E : ℂ) / 2) = (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hdiv, hexp, Complex.ofReal_cpow Real.two_pi_pos.le]
  have hsq : (-Complex.I) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)) =
      -((-(‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) * (-1) := by
    simp only [neg_sq, Complex.I_sq]
    push_cast
    ring
  have hexp_ξ : Complex.exp ((-Complex.I) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ))) =
      ((Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [hsq, mul_neg_one, neg_neg, Complex.ofReal_exp]
  have hcancel : (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos]
    have hzero : -(Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
    rw [hzero, Real.rpow_zero, Complex.ofReal_one]
  rw [hpi, hexp_ξ, dunklLaguerreFunction_apply, genLaguerrePoly_zero, one_mul, Real.rpow_two]
  calc (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          (c * ((((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
            ((Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℝ) : ℂ)))
      = ((((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ)) *
          (((Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℝ) : ℂ) * c) := by ring
    _ = ((Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℝ) : ℂ) * c := by rw [hcancel, one_mul]

end OscillatorTransform

section Conjecture

universe u

/-- **Gorbachev–Ivanov–Tikhonov conjecture** (D. V. Gorbachev, V. I. Ivanov, and S. Yu. Tikhonov,
*Pitt's inequalities and uncertainty principle for generalized Fourier transform*, Int. Math. Res.
Not. IMRN **2016**, no. 23, 7179–7200, Section 6): for every nontrivial finite-dimensional real
inner product space `E`, every admissible `(k, a)`-Dunkl parameter triple `(R, k, a)` with
`a = 2 / n` (`n : ℕ`, `0 < n`) and `3 ≤ a + 2 ⟨k⟩ + dim_ℝ E`, and every `(k, a)`-Dunkl oscillator
transform pair `(U, B)`, the kernel `B` satisfies the sharp uniform contraction bound
`‖B ξ x‖ ≤ 1` for all `ξ, x : E`. -/
def GorbachevIvanovTikhonovConjecture : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (R : RootSystem E) (k : E → ℝ) (a : ℝ),
    IsAdmissibleDunklParam R k a →
    (∃ n : ℕ, 0 < n ∧ a = 2 / (n : ℝ)) →
    3 ≤ a + 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ) →
    ∀ (U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)) (B : E → E → ℂ),
    IsDunklOscillatorTransform R k a U B → ∀ ξ x : E, ‖B ξ x‖ ≤ 1

/-- Definitional unfolding of `GorbachevIvanovTikhonovConjecture`. -/
theorem gorbachevIvanovTikhonovConjecture_def :
    GorbachevIvanovTikhonovConjecture.{u} ↔
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
        (R : RootSystem E) (k : E → ℝ) (a : ℝ),
        IsAdmissibleDunklParam R k a →
        (∃ n : ℕ, 0 < n ∧ a = 2 / (n : ℝ)) →
        3 ≤ a + 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ) →
        ∀ (U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)) (B : E → E → ℂ),
        IsDunklOscillatorTransform R k a U B → ∀ ξ x : E, ‖B ξ x‖ ≤ 1 := Iff.rfl

/-- Characterization of `GorbachevIvanovTikhonovConjecture`. -/
theorem gorbachevIvanovTikhonovConjecture_iff :
    GorbachevIvanovTikhonovConjecture.{u} ↔
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
        (R : RootSystem E) (k : E → ℝ) (a : ℝ),
        IsAdmissibleDunklParam R k a →
        (∃ n : ℕ, 0 < n ∧ a = 2 / (n : ℝ)) →
        3 ≤ a + 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ) →
        ∀ (U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)) (B : E → E → ℂ),
        IsDunklOscillatorTransform R k a U B → ∀ ξ x : E, ‖B ξ x‖ ≤ 1 := Iff.rfl

/-- Conditional pointwise norm bound `‖B ξ x‖ ≤ 1` deduced from
`GorbachevIvanovTikhonovConjecture`. -/
theorem IsDunklOscillatorTransform.norm_le_one_of_gorbachevIvanovTikhonovConjecture
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (hGIT : GorbachevIvanovTikhonovConjecture.{u}) (hadm : IsAdmissibleDunklParam R k a)
    (ha : ∃ n : ℕ, 0 < n ∧ a = 2 / (n : ℝ))
    (hd : 3 ≤ a + 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ))
    (hU : IsDunklOscillatorTransform R k a U B) (ξ x : E) : ‖B ξ x‖ ≤ 1 :=
  hGIT R k a hadm ha hd U B hU ξ x

/-- Conditional `L¹ → L^∞` contraction (`M = 1`) on `dunklNormMeasure R k a` under
`GorbachevIvanovTikhonovConjecture`. -/
theorem dunklNormMeasure_eLpNorm_top_le_of_gorbachevIvanovTikhonovConjecture
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (hGIT : GorbachevIvanovTikhonovConjecture.{u}) (hadm : IsAdmissibleDunklParam R k a)
    (ha : ∃ n : ℕ, 0 < n ∧ a = 2 / (n : ℝ))
    (hd : 3 ≤ a + 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ))
    (hU : IsDunklOscillatorTransform R k a U B) (f : Lp ℂ 2 (dunklNormMeasure R k a))
    (hf : Integrable (f : E → ℂ) (dunklNormMeasure R k a)) :
    eLpNorm ((((dunklMeasureNormEquiv R k a (dunklNormConst_pos hadm)).symm.trans
        (U.trans (dunklMeasureNormEquiv R k a (dunklNormConst_pos hadm)))) f) : E → ℂ) ∞
        (dunklNormMeasure R k a) ≤
      eLpNorm (f : E → ℂ) 1 (dunklNormMeasure R k a) := by
  simpa using dunklNormMeasure_eLpNorm_top_le hU.isDunklTransformKernel (dunklNormConst_pos hadm)
    (hU.norm_le_one_of_gorbachevIvanovTikhonovConjecture hGIT hadm ha hd) f hf

end Conjecture

end MeasureTheory
