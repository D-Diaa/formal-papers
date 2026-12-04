/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.PDE.CauchyKovalevskaya
public import Mathlib.Analysis.Analytic.Basic

import PaperLib.Analysis.PDE.BivariateCauchyKovalevskaya.PowerSeries
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bivariate Linear Real-Analytic Cauchy–Kovalevskaya Existence and Uniqueness

This module proves local existence, local germ uniqueness, and global uniqueness on preconnected
open domains under standard Lean axioms for the general planar bivariate real-analytic linear
second-order Cauchy–Kovalevskaya PDE
$$\partial_t^2 u(s, t) = a_{20}(s, t)\,\partial_s^2 u(s, t)
  + a_{01}(s, t)\,\partial_t u(s, t) + a_{10}(s, t)\,\partial_s u(s, t)
  + a_{00}(s, t)\,u(s, t) + f(s, t)$$
with Cauchy data $u(s, t_0) = \varphi(s)$ and $\partial_t u(s, t_0) = \psi(s)$ near $(s_0, t_0)$.

## Main declarations

* `PDE.IsBivariateCauchyKovalevskayaSolOn`, `isBivariateCauchyKovalevskayaSolOn_def`,
  `isBivariateCauchyKovalevskayaSolOn_iff`, `.mono`, `.zero`, `.add`, `.neg`, `.sub`, `.smul`,
  `.smul_inhomog`, `isLinearCauchyKovalevskayaSolOn_iff_bivariate`, and
  `isLinearCauchyKovalevskayaSolOn_toBivariate`: solution predicate and algebraic closures.
* `PDE.exists_isBivariateCauchyKovalevskayaSolOn`: constructive bivariate existence on an
  open rectangle `Ioo (s₀ - r₁) (s₀ + r₁) ×ˢ Ioo (t₀ - r₂) (t₀ + r₂)`.
* `PDE.eventuallyEq_of_isBivariateCauchyKovalevskayaSolOn`,
  `PDE.eqOn_of_isBivariateCauchyKovalevskayaSolOn`, and their real-analytic /
  1D-coefficient specializations: local germ uniqueness and global uniqueness on preconnected open
  sets `U`.
* Positive bivariate-coefficient polynomial/exponential witnesses and negative characteristic /
  Fuchsian counterexamples demonstrating failure of uniqueness and existence when `∂_t^2` is absent
  or degenerate.
-/

@[expose] public section

open Filter Set Topology TauCeti.PDE
open scoped ContDiff ENNReal NNReal

namespace PDE

/-! ### 1. Solution Predicate and Linear Closure Properties -/

section SolutionPredicate

/-- A planar function `u : ℝ × ℝ → ℝ` is a real-analytic solution on `U` to the bivariate linear
second-order Cauchy–Kovalevskaya PDE
`∂_t² u = a₂₀ ∂_s² u + a₀₁ ∂_t u + a₁₀ ∂_s u + a₀₀ u + f`. -/
def IsBivariateCauchyKovalevskayaSolOn (a₂₀ a₀₁ a₁₀ a₀₀ f u : ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) : Prop :=
  AnalyticOnNhd ℝ u U ∧
    ∀ p ∈ U, partialSnd (partialSnd u) p =
      a₂₀ p * partialFst (partialFst u) p + a₀₁ p * partialSnd u p +
        a₁₀ p * partialFst u p + a₀₀ p * u p + f p

/-- Definitional unfolding of `IsBivariateCauchyKovalevskayaSolOn`. -/
theorem isBivariateCauchyKovalevskayaSolOn_def (a₂₀ a₀₁ a₁₀ a₀₀ f u : ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) :
    IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u U =
      (AnalyticOnNhd ℝ u U ∧
        ∀ p ∈ U, partialSnd (partialSnd u) p =
          a₂₀ p * partialFst (partialFst u) p + a₀₁ p * partialSnd u p +
            a₁₀ p * partialFst u p + a₀₀ p * u p + f p) := rfl

/-- Characterization of `IsBivariateCauchyKovalevskayaSolOn` as neighborhood analyticity and the
pointwise PDE identity on `U`. -/
@[simp, grind =]
theorem isBivariateCauchyKovalevskayaSolOn_iff (a₂₀ a₀₁ a₁₀ a₀₀ f u : ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) :
    IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u U ↔
      AnalyticOnNhd ℝ u U ∧
        ∀ p ∈ U, partialSnd (partialSnd u) p =
          a₂₀ p * partialFst (partialFst u) p + a₀₁ p * partialSnd u p +
            a₁₀ p * partialFst u p + a₀₀ p * u p + f p := Iff.rfl

private lemma analyticAt_partialFst_biv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : AnalyticAt ℝ u p) :
    AnalyticAt ℝ (partialFst u) p :=
  (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).analyticAt _).comp hu.fderiv).congr
    (hu.eventually_analyticAt.mono fun _ hq ↦ hq.differentiableAt.hasFDerivAt.partialFst_eq.symm)

private lemma analyticAt_partialSnd_biv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : AnalyticAt ℝ u p) :
    AnalyticAt ℝ (partialSnd u) p :=
  (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).analyticAt _).comp hu.fderiv).congr
    (hu.eventually_analyticAt.mono fun _ hq ↦ hq.differentiableAt.hasFDerivAt.partialSnd_eq.symm)

private lemma partialFst_add_of_analyticAt {u₁ u₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h₁ : AnalyticAt ℝ u₁ p) (h₂ : AnalyticAt ℝ u₂ p) :
    partialFst (u₁ + u₂) p = partialFst u₁ p + partialFst u₂ p :=
  partialFst_add h₁.differentiableAt.hasFDerivAt.hasDerivAt_fst.differentiableAt
    h₂.differentiableAt.hasFDerivAt.hasDerivAt_fst.differentiableAt

private lemma partialSnd_add_of_analyticAt {u₁ u₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h₁ : AnalyticAt ℝ u₁ p) (h₂ : AnalyticAt ℝ u₂ p) :
    partialSnd (u₁ + u₂) p = partialSnd u₁ p + partialSnd u₂ p :=
  partialSnd_add h₁.differentiableAt.hasFDerivAt.hasDerivAt_snd.differentiableAt
    h₂.differentiableAt.hasFDerivAt.hasDerivAt_snd.differentiableAt

private lemma partialFst_partialFst_add_of_analyticAt_biv {u₁ u₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h₁ : AnalyticAt ℝ u₁ p) (h₂ : AnalyticAt ℝ u₂ p) :
    partialFst (partialFst (u₁ + u₂)) p =
      partialFst (partialFst u₁) p + partialFst (partialFst u₂) p := by
  have hev : (fun x ↦ partialFst (u₁ + u₂) (x, p.2)) =ᶠ[𝓝 p.1]
      fun x ↦ (partialFst u₁ + partialFst u₂) (x, p.2) :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      (h₁.eventually_analyticAt.and h₂.eventually_analyticAt)).mono fun _ hx ↦
      partialFst_add_of_analyticAt hx.1 hx.2
  rw [partialFst_congr_of_eventuallyEq hev]
  exact partialFst_add_of_analyticAt (analyticAt_partialFst_biv h₁) (analyticAt_partialFst_biv h₂)

private lemma partialSnd_partialSnd_add_of_analyticAt_biv {u₁ u₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h₁ : AnalyticAt ℝ u₁ p) (h₂ : AnalyticAt ℝ u₂ p) :
    partialSnd (partialSnd (u₁ + u₂)) p =
      partialSnd (partialSnd u₁) p + partialSnd (partialSnd u₂) p := by
  have hev : (fun y ↦ partialSnd (u₁ + u₂) (p.1, y)) =ᶠ[𝓝 p.2]
      fun y ↦ (partialSnd u₁ + partialSnd u₂) (p.1, y) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually
      (h₁.eventually_analyticAt.and h₂.eventually_analyticAt)).mono fun _ hy ↦
      partialSnd_add_of_analyticAt hy.1 hy.2
  rw [partialSnd_congr_of_eventuallyEq hev]
  exact partialSnd_add_of_analyticAt (analyticAt_partialSnd_biv h₁) (analyticAt_partialSnd_biv h₂)

/-- Restricting a bivariate Cauchy–Kovalevskaya solution from `U` to `V ⊆ U` yields a solution
on `V`. -/
theorem IsBivariateCauchyKovalevskayaSolOn.mono {a₂₀ a₀₁ a₁₀ a₀₀ f u : ℝ × ℝ → ℝ}
    {U V : Set (ℝ × ℝ)} (h : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u U)
    (hVU : V ⊆ U) : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u V :=
  ⟨h.1.mono hVU, fun p hp ↦ h.2 p (hVU hp)⟩

/-- The zero function solves the homogeneous bivariate Cauchy–Kovalevskaya PDE on any domain
`U`. -/
theorem IsBivariateCauchyKovalevskayaSolOn.zero (a₂₀ a₀₁ a₁₀ a₀₀ : ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) :
    IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ (0 : ℝ × ℝ → ℝ) (0 : ℝ × ℝ → ℝ) U := by
  refine ⟨analyticOnNhd_const, fun p _ ↦ ?_⟩
  rw [show partialFst (0 : ℝ × ℝ → ℝ) = fun _ ↦ 0 from funext (partialFst_const 0),
    show partialSnd (0 : ℝ × ℝ → ℝ) = fun _ ↦ 0 from funext (partialSnd_const 0),
    partialFst_const, partialSnd_const, Pi.zero_apply]; ring

/-- Sums of bivariate Cauchy–Kovalevskaya solutions satisfy the PDE with summed forcing. -/
theorem IsBivariateCauchyKovalevskayaSolOn.add {a₂₀ a₀₁ a₁₀ a₀₀ f₁ f₂ u₁ u₂ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (h₁ : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f₁ u₁ U)
    (h₂ : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f₂ u₂ U) :
    IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ (f₁ + f₂) (u₁ + u₂) U := by
  refine ⟨h₁.1.add h₂.1, fun p hp ↦ ?_⟩
  have h1p := h₁.1 p hp
  have h2p := h₂.1 p hp
  rw [partialSnd_partialSnd_add_of_analyticAt_biv h1p h2p,
    partialFst_partialFst_add_of_analyticAt_biv h1p h2p,
    partialSnd_add_of_analyticAt h1p h2p, partialFst_add_of_analyticAt h1p h2p,
    Pi.add_apply, Pi.add_apply, h₁.2 p hp, h₂.2 p hp]
  ring

/-- Negation of a bivariate Cauchy–Kovalevskaya solution solves the PDE with negated forcing. -/
theorem IsBivariateCauchyKovalevskayaSolOn.neg {a₂₀ a₀₁ a₁₀ a₀₀ f u : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (h : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u U) :
    IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ (-f) (-u) U := by
  refine ⟨h.1.neg, fun p hp ↦ ?_⟩
  have hfst : partialFst (-u) = fun q ↦ -partialFst u q := funext (partialFst_neg u)
  have hsnd : partialSnd (-u) = fun q ↦ -partialSnd u q := funext (partialSnd_neg u)
  rw [hsnd, partialSnd_neg, hfst, partialFst_neg, Pi.neg_apply, Pi.neg_apply, h.2 p hp]; ring

/-- Differences of bivariate Cauchy–Kovalevskaya solutions with the same forcing `f` solve the
homogeneous PDE with zero forcing. -/
theorem IsBivariateCauchyKovalevskayaSolOn.sub {a₂₀ a₀₁ a₁₀ a₀₀ f u₁ u₂ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (h₁ : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u₁ U)
    (h₂ : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u₂ U) :
    IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ (0 : ℝ × ℝ → ℝ) (u₁ - u₂) U := by
  simpa only [sub_eq_add_neg, add_neg_cancel] using h₁.add h₂.neg

/-- Scalar multiples of homogeneous bivariate Cauchy–Kovalevskaya solutions are homogeneous
solutions. -/
theorem IsBivariateCauchyKovalevskayaSolOn.smul {a₂₀ a₀₁ a₁₀ a₀₀ u : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (c : ℝ)
    (h : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ (0 : ℝ × ℝ → ℝ) u U) :
    IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ (0 : ℝ × ℝ → ℝ) (c • u) U := by
  refine ⟨(analyticOnNhd_const (v := c)).smul h.1, fun p hp ↦ ?_⟩
  rw [show partialFst (c • u) = fun q ↦ c • partialFst u q from
      funext (partialFst_const_smul c u),
    show partialSnd (c • u) = fun q ↦ c • partialSnd u q from
      funext (partialSnd_const_smul c u),
    partialFst_const_smul, partialSnd_const_smul, Pi.smul_apply, Pi.zero_apply]
  simp only [smul_eq_mul, h.2 p hp, Pi.zero_apply]; ring

/-- Scalar multiples of inhomogeneous bivariate Cauchy–Kovalevskaya solutions scale the forcing
term `f` by `c`. -/
theorem IsBivariateCauchyKovalevskayaSolOn.smul_inhomog {a₂₀ a₀₁ a₁₀ a₀₀ f u : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (c : ℝ)
    (h : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u U) :
    IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ (c • f) (c • u) U := by
  refine ⟨(analyticOnNhd_const (v := c)).smul h.1, fun p hp ↦ ?_⟩
  rw [show partialFst (c • u) = fun q ↦ c • partialFst u q from
      funext (partialFst_const_smul c u),
    show partialSnd (c • u) = fun q ↦ c • partialSnd u q from
      funext (partialSnd_const_smul c u),
    partialFst_const_smul, partialSnd_const_smul, Pi.smul_apply, Pi.smul_apply]
  simp only [smul_eq_mul, h.2 p hp]; ring

/-- Equivalence between the 1D-coefficient `IsLinearCauchyKovalevskayaSolOn` and its embedding into
`IsBivariateCauchyKovalevskayaSolOn`. -/
theorem isLinearCauchyKovalevskayaSolOn_iff_bivariate (a b d : ℝ → ℝ) (B : ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) :
    IsLinearCauchyKovalevskayaSolOn a b d B U ↔
      IsBivariateCauchyKovalevskayaSolOn (fun p ↦ b p.2) (fun p ↦ a p.2) 0 (fun p ↦ d p.2) 0 B
        U := by
  simp only [isLinearCauchyKovalevskayaSolOn_iff, isBivariateCauchyKovalevskayaSolOn_iff,
    Pi.zero_apply, zero_mul, add_zero]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Embedding a 1D-coefficient `IsLinearCauchyKovalevskayaSolOn` solution into
`IsBivariateCauchyKovalevskayaSolOn`. -/
theorem isLinearCauchyKovalevskayaSolOn_toBivariate {a b d : ℝ → ℝ} {B : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (h : IsLinearCauchyKovalevskayaSolOn a b d B U) :
    IsBivariateCauchyKovalevskayaSolOn (fun p ↦ b p.2) (fun p ↦ a p.2) 0 (fun p ↦ d p.2) 0 B U :=
  (isLinearCauchyKovalevskayaSolOn_iff_bivariate a b d B U).mp h

end SolutionPredicate

/-! ### 2. General Bivariate Real-Analytic Cauchy–Kovalevskaya Existence -/

section BivariateExistence

open BivariateCK

/-- **General planar bivariate real-analytic Cauchy–Kovalevskaya existence theorem.**
Given planar functions `a₂₀, a₀₁, a₁₀, a₀₀, f : ℝ × ℝ → ℝ` real-analytic at `(s₀, t₀)` and Cauchy
data `φ, ψ : ℝ → ℝ` real-analytic at `s₀`, there exist radii `r₁ > 0`, `r₂ > 0` and a function
`u : ℝ × ℝ → ℝ` solving
`∂_t² u = a₂₀ ∂_s² u + a₀₁ ∂_t u + a₁₀ ∂_s u + a₀₀ u + f`
real-analytically on `Ioo (s₀ - r₁) (s₀ + r₁) ×ˢ Ioo (t₀ - r₂) (t₀ + r₂)` with
`u(s, t₀) = φ(s)` and `∂_t u(s, t₀) = ψ(s)` for all `s ∈ Ioo (s₀ - r₁) (s₀ + r₁)`. -/
theorem exists_isBivariateCauchyKovalevskayaSolOn {a₂₀ a₀₁ a₁₀ a₀₀ f : ℝ × ℝ → ℝ}
    {φ ψ : ℝ → ℝ} {s₀ t₀ : ℝ}
    (ha₂₀ : AnalyticAt ℝ a₂₀ (s₀, t₀)) (ha₀₁ : AnalyticAt ℝ a₀₁ (s₀, t₀))
    (ha₁₀ : AnalyticAt ℝ a₁₀ (s₀, t₀)) (ha₀₀ : AnalyticAt ℝ a₀₀ (s₀, t₀))
    (hf : AnalyticAt ℝ f (s₀, t₀)) (hφ : AnalyticAt ℝ φ s₀) (hψ : AnalyticAt ℝ ψ s₀) :
    ∃ (r₁ r₂ : ℝ) (u : ℝ × ℝ → ℝ), 0 < r₁ ∧ 0 < r₂ ∧
      IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u
        (Ioo (s₀ - r₁) (s₀ + r₁) ×ˢ Ioo (t₀ - r₂) (t₀ + r₂)) ∧
      (∀ s ∈ Ioo (s₀ - r₁) (s₀ + r₁), u (s, t₀) = φ s) ∧
      (∀ s ∈ Ioo (s₀ - r₁) (s₀ + r₁), partialSnd u (s, t₀) = ψ s) := by
  obtain ⟨a₂₀S, a₀₁S, a₁₀S, a₀₀S, fS, φS, ψS, M, K, R, hM_pos, hK_pos, hR_pos,
    ha₂₀_bd, ha₀₁_bd, ha₁₀_bd, ha₀₀_bd, hf_bd, hφ_bd, hψ_bd,
    ha₂₀_val, ha₀₁_val, ha₁₀_val, ha₀₀_val, hf_val, hφ_val, hψ_val⟩ :=
    exists_common_bivar_data ha₂₀ ha₀₁ ha₁₀ ha₀₀ hf hφ hψ
  let α : ℝ := max (2 * R⁻¹) 1
  have hα_one : 1 ≤ α := le_max_right _ _
  have hα_R : 2 * R⁻¹ ≤ α := le_max_left _ _
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_one
  let β : ℝ := max (2 * R⁻¹) (max 1 (8 * M * (α ^ 2 + α + 2)))
  have hβ_R : 2 * R⁻¹ ≤ β := le_max_left _ _
  have hβ_one : 1 ≤ β := (le_max_left _ _).trans (le_max_right _ _)
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ_one
  let c : ℕ → ℕ → ℝ := bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS
  have hc_geom : ∀ j i, |c j i| ≤ K * (2 * α) ^ i * (2 * β) ^ j :=
    fun j i ↦ abs_bivCkCoeff_geom_bound
      (abs_bivCkCoeff_le hM_pos hK_pos hR_pos ha₂₀_bd ha₀₁_bd ha₁₀_bd ha₀₀_bd hf_bd hφ_bd hψ_bd
        hα_one hα_R hβ_one hβ_R ((le_max_right _ _).trans (le_max_right _ _)))
      hK_pos.le (by positivity) (by positivity) j i
  let r₁ : ℝ := (64 * α)⁻¹
  let r₂ : ℝ := (64 * β)⁻¹
  have hr₁_pos : 0 < r₁ := inv_pos.mpr (by positivity)
  have hr₂_pos : 0 < r₂ := inv_pos.mpr (by positivity)
  have hr₁_lt_R : r₁ < R := by
    simpa only [r₁, inv_inv] using (inv_lt_inv₀ (by positivity) (inv_pos.mpr hR_pos)).mpr
      (by linarith [inv_pos.mpr hR_pos] : R⁻¹ < 64 * α)
  have hr₂_lt_R : r₂ < R := by
    simpa only [r₂, inv_inv] using (inv_lt_inv₀ (by positivity) (inv_pos.mpr hR_pos)).mpr
      (by linarith [inv_pos.mpr hR_pos] : R⁻¹ < 64 * β)
  have hr₁_2α : r₁ * (2 * α) = 1 / 32 := by dsimp [r₁]; field_simp [hα_pos.ne']; norm_num
  have hr₂_2β : r₂ * (2 * β) = 1 / 32 := by dsimp [r₂]; field_simp [hβ_pos.ne']; norm_num
  let u : ℝ × ℝ → ℝ := fun p ↦ ∑' q : ℕ × ℕ, c q.2 q.1 * (p.1 - s₀) ^ q.1 * (p.2 - t₀) ^ q.2
  let G : ℝ → ℕ → ℝ := fun s j ↦ ∑' i : ℕ, c j i * (s - s₀) ^ i
  let G₁ : ℝ → ℕ → ℝ := fun s j ↦ ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * c j (i + 1) * (s - s₀) ^ i
  let G₂ : ℝ → ℕ → ℝ := fun s j ↦
    ∑' i : ℕ, ((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c j (i + 2) * (s - s₀) ^ i
  have hu_summable : ∀ s ∈ Ioo (s₀ - r₁) (s₀ + r₁), ∀ t ∈ Ioo (t₀ - r₂) (t₀ + r₂),
      Summable fun q : ℕ × ℕ ↦ c q.2 q.1 * (s - s₀) ^ q.1 * (t - t₀) ^ q.2 := fun s hs t ht ↦ by
    have hs_abs : |s - s₀| ≤ r₁ := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht_abs : |t - t₀| ≤ r₂ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine Summable.of_norm_bounded (summable_prod_geometric (C := K)
      (by norm_num : (0 : ℝ) ≤ 1 / 32) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 32)
      (by norm_num)) fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
    calc
      |c q.2 q.1| * |s - s₀| ^ q.1 * |t - t₀| ^ q.2
          ≤ (K * (2 * α) ^ q.1 * (2 * β) ^ q.2) * r₁ ^ q.1 * r₂ ^ q.2 := by
            gcongr; exact hc_geom q.2 q.1
      _ = K * (r₁ * (2 * α)) ^ q.1 * (r₂ * (2 * β)) ^ q.2 := by
            rw [mul_pow r₁ (2 * α), mul_pow r₂ (2 * β)]; ring
      _ = K * (1 / 32 : ℝ) ^ q.1 * (1 / 32 : ℝ) ^ q.2 := by rw [hr₁_2α, hr₂_2β]
  have hG_bd : ∀ s ∈ Ioo (s₀ - r₁) (s₀ + r₁), ∀ j, |G s j| ≤ (2 * K) * (2 * β) ^ j :=
    fun s hs j ↦ by
      have hs_abs : |s - s₀| ≤ r₁ := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have := abs_tsum_powerSeries_le (C := K * (2 * β) ^ j) (A := 2 * α) (t := s - s₀)
        (by positivity) (by positivity) (fun i ↦ by rw [mul_right_comm]; exact hc_geom j i)
        hs_abs (by linarith [hr₁_2α])
      linarith
  have hG1_bd : ∀ s ∈ Ioo (s₀ - r₁) (s₀ + r₁), ∀ j,
      |((j + 1 : ℕ) : ℝ) * G s (j + 1)| ≤ (4 * K * β) * (4 * β) ^ j := fun s hs j ↦ by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hG_bd s hs (j + 1)) (Nat.cast_nonneg _)).trans
      (pow_two_shift_mul_le hK_pos.le hβ_pos.le j)
  have hu_eq_G : ∀ s ∈ Ioo (s₀ - r₁) (s₀ + r₁), ∀ t ∈ Ioo (t₀ - r₂) (t₀ + r₂),
      u (s, t) = ∑' j : ℕ, G s j * (t - t₀) ^ j := fun s hs t ht ↦ by
    have hs_sum := hu_summable s hs t ht
    change (∑' q : ℕ × ℕ, c q.2 q.1 * (s - s₀) ^ q.1 * (t - t₀) ^ q.2) = _
    rw [tsum_prod_eq_fst hs_sum, tsum_comm_of_summable hs_sum]
    exact tsum_congr fun _ ↦ by dsimp [G]; rw [tsum_mul_right]
  have hu_eq_H : ∀ s ∈ Ioo (s₀ - r₁) (s₀ + r₁), ∀ t ∈ Ioo (t₀ - r₂) (t₀ + r₂),
      u (s, t) = ∑' i : ℕ, (∑' j : ℕ, c j i * (t - t₀) ^ j) * (s - s₀) ^ i := fun s hs t ht ↦ by
    change (∑' q : ℕ × ℕ, c q.2 q.1 * (s - s₀) ^ q.1 * (t - t₀) ^ q.2) = _
    rw [tsum_prod_eq_fst (hu_summable s hs t ht)]
    exact tsum_congr fun _ ↦ by rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring
  have hpSnd_eq : ∀ s ∈ Ioo (s₀ - r₁) (s₀ + r₁), ∀ t ∈ Ioo (t₀ - r₂) (t₀ + r₂),
      partialSnd u (s, t) = ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * G s (j + 1) * (t - t₀) ^ j :=
    fun s hs t ht ↦ deriv_eq_powerSeries_of_eqOn (by positivity) (by positivity) hr₂_pos
      (hG_bd s hs) (by linarith [hr₂_2β]) ht (fun y hy ↦ hu_eq_G s hs y hy)
  have hpSnd2_eq : ∀ s ∈ Ioo (s₀ - r₁) (s₀ + r₁), ∀ t ∈ Ioo (t₀ - r₂) (t₀ + r₂),
      partialSnd (partialSnd u) (s, t) =
        ∑' j : ℕ, ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) * G s (j + 2) * (t - t₀) ^ j :=
    fun s hs t ht ↦ by
      rw [partialSnd_def, deriv_eq_powerSeries_of_eqOn (by positivity) (by positivity) hr₂_pos
        (hG1_bd s hs) (by linarith [hr₂_2β]) ht (fun y hy ↦ hpSnd_eq s hs y hy)]
      exact tsum_congr fun _ ↦ by push_cast; ring
  refine ⟨r₁, r₂, u, hr₁_pos, hr₂_pos, ?_, ?_, ?_⟩
  · refine ⟨analyticOnNhd_bivariate_tsum hα_pos hβ_pos
      ((inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith))
      ((inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)) hc_geom, ?_⟩
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hs_abs : |s - s₀| < r₁ := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht_abs : |t - t₀| < r₂ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hfst_pair := biv_fst_deriv_eq hK_pos hα_pos hβ_pos hr₁_pos hr₁_2α hr₂_2β hc_geom hs ht
      (fun x hx ↦ hu_eq_H x hx t ht)
    have hpfst_eq : partialFst u (s, t) = ∑' j : ℕ, G₁ s j * (t - t₀) ^ j := hfst_pair.1
    have hpfst2_eq : partialFst (partialFst u) (s, t) = ∑' j : ℕ, G₂ s j * (t - t₀) ^ j :=
      hfst_pair.2
    have hL₁_pos : 0 < 8 * α := by positivity
    have hL₂_pos : 0 < max R⁻¹ (4 * β) := lt_of_lt_of_le (inv_pos.mpr hR_pos) (le_max_left _ _)
    have hr₁_16α : r₁ * (2 * (8 * α)) < 1 := by
      rw [show r₁ * (2 * (8 * α)) = 8 * (r₁ * (2 * α)) by ring, hr₁_2α]; norm_num
    have hr₂_2L₂ : r₂ * (2 * max R⁻¹ (4 * β)) < 1 := by
      have hmax : max R⁻¹ (4 * β) ≤ 4 * β := max_le (by linarith) le_rfl
      have hmul : r₂ * (2 * max R⁻¹ (4 * β)) ≤ r₂ * (2 * (4 * β)) := by gcongr
      have h8 : r₂ * (2 * (4 * β)) = 4 * (r₂ * (2 * β)) := by ring
      linarith [hr₂_2β]
    let L₁ : ℝ := 8 * α
    let L₂ : ℝ := max R⁻¹ (4 * β)
    have ha_le : ∀ {A : ℕ → ℕ → ℝ}, (∀ p q, |A p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q) →
        ∀ p q, |A p q| ≤ M * L₁ ^ p * L₂ ^ q := fun hA p q ↦ by
      have hR8 : R⁻¹ ≤ L₁ := by dsimp [L₁]; linarith
      have hRm : R⁻¹ ≤ L₂ := le_max_left _ _
      exact (hA p q).trans (by gcongr)
    let D₂₀ : ℕ → ℕ → ℝ := fun i j ↦ ((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c j (i + 2)
    let D₀₁ : ℕ → ℕ → ℝ := fun i j ↦ ((j + 1 : ℕ) : ℝ) * c (j + 1) i
    let D₁₀ : ℕ → ℕ → ℝ := fun i j ↦ ((i + 1 : ℕ) : ℝ) * c j (i + 1)
    let D₀₀ : ℕ → ℕ → ℝ := fun i j ↦ c j i
    have hD₂₀_bd : ∀ i j, |D₂₀ i j| ≤ (2 * K * (2 * α) ^ 2) * L₁ ^ i * L₂ ^ j := fun i j ↦ by
      have hbd := ck_second_deriv_shift_bound (C := K * (2 * β) ^ j) (A := 2 * α)
        (fun k ↦ (hc_geom j k).trans_eq (by ring)) (by positivity) (by positivity) i
      have h2β : 2 * β ≤ L₂ := (by linarith : 2 * β ≤ 4 * β).trans (le_max_right _ _)
      dsimp [D₂₀, L₁]
      calc
        |((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c j (i + 2)|
            ≤ (2 * (K * (2 * β) ^ j) * (2 * α) ^ 2) * (4 * (2 * α)) ^ i := hbd
        _ = (2 * K * (2 * α) ^ 2) * (8 * α) ^ i * (2 * β) ^ j := by
              rw [show (4 * (2 * α) : ℝ) = 8 * α by ring]; ring
        _ ≤ (2 * K * (2 * α) ^ 2) * (8 * α) ^ i * L₂ ^ j := by gcongr
    have hD₀₁_bd : ∀ i j, |D₀₁ i j| ≤ (2 * K * β) * L₁ ^ i * L₂ ^ j := fun i j ↦ by
      have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by
        exact_mod_cast Nat.succ_le_of_lt j.lt_two_pow_self
      have h2α : 2 * α ≤ L₁ := by dsimp [L₁]; linarith
      have h4β : 4 * β ≤ L₂ := le_max_right _ _
      dsimp [D₀₁]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        ((j + 1 : ℕ) : ℝ) * |c (j + 1) i|
            ≤ (2 : ℝ) ^ j * (K * (2 * α) ^ i * (2 * β) ^ (j + 1)) := by
              gcongr; exact hc_geom (j + 1) i
        _ = (2 * K * β) * (2 * α) ^ i * (4 * β) ^ j := by
              rw [pow_succ (2 * β) j, show (4 * β : ℝ) = 2 * (2 * β) by ring,
                mul_pow (2 : ℝ) (2 * β) j]
              ring
        _ ≤ (2 * K * β) * L₁ ^ i * L₂ ^ j := by gcongr
    have hD₁₀_bd : ∀ i j, |D₁₀ i j| ≤ (2 * K * α) * L₁ ^ i * L₂ ^ j := fun i j ↦ by
      have hbd := ck_deriv_shift_bound (C := K * (2 * β) ^ j) (A := 2 * α)
        (fun k ↦ (hc_geom j k).trans_eq (by ring)) (by positivity) (by positivity) i
      have h4α : 4 * α ≤ L₁ := by dsimp [L₁]; linarith
      have h2β : 2 * β ≤ L₂ := (by linarith : 2 * β ≤ 4 * β).trans (le_max_right _ _)
      dsimp [D₁₀]
      calc
        |((i + 1 : ℕ) : ℝ) * c j (i + 1)|
            ≤ (K * (2 * β) ^ j * (2 * α)) * (2 * (2 * α)) ^ i := hbd
        _ = (2 * K * α) * (4 * α) ^ i * (2 * β) ^ j := by
              rw [show (2 * (2 * α) : ℝ) = 4 * α by ring]; ring
        _ ≤ (2 * K * α) * L₁ ^ i * L₂ ^ j := by gcongr
    have hD₀₀_bd : ∀ i j, |D₀₀ i j| ≤ K * L₁ ^ i * L₂ ^ j := fun i j ↦ by
      have h2α : 2 * α ≤ L₁ := by dsimp [L₁]; linarith
      have h2β : 2 * β ≤ L₂ := (by linarith : 2 * β ≤ 4 * β).trans (le_max_right _ _)
      exact (hc_geom j i).trans (by gcongr)
    have hprod20 := summable_bivar_product_series hM_pos.le (by positivity) hL₁_pos hL₂_pos
      hr₁_16α hr₂_2L₂ hs_abs ht_abs (ha_le ha₂₀_bd) hD₂₀_bd
    have hprod01 := summable_bivar_product_series hM_pos.le (by positivity) hL₁_pos hL₂_pos
      hr₁_16α hr₂_2L₂ hs_abs ht_abs (ha_le ha₀₁_bd) hD₀₁_bd
    have hprod10 := summable_bivar_product_series hM_pos.le (by positivity) hL₁_pos hL₂_pos
      hr₁_16α hr₂_2L₂ hs_abs ht_abs (ha_le ha₁₀_bd) hD₁₀_bd
    have hprod00 := summable_bivar_product_series hM_pos.le hK_pos.le hL₁_pos hL₂_pos
      hr₁_16α hr₂_2L₂ hs_abs ht_abs (ha_le ha₀₀_bd) hD₀₀_bd
    have hs_prod20 := biv_product_summable_t hM_pos.le (by positivity) hL₁_pos hL₂_pos
      hr₁_16α hr₂_2L₂ hs_abs ht_abs (ha_le ha₂₀_bd) hD₂₀_bd
    have hs_prod01 := biv_product_summable_t hM_pos.le (by positivity) hL₁_pos hL₂_pos
      hr₁_16α hr₂_2L₂ hs_abs ht_abs (ha_le ha₀₁_bd) hD₀₁_bd
    have hs_prod10 := biv_product_summable_t hM_pos.le (by positivity) hL₁_pos hL₂_pos
      hr₁_16α hr₂_2L₂ hs_abs ht_abs (ha_le ha₁₀_bd) hD₁₀_bd
    have hs_prod00 := biv_product_summable_t hM_pos.le hK_pos.le hL₁_pos hL₂_pos
      hr₁_16α hr₂_2L₂ hs_abs ht_abs (ha_le ha₀₀_bd) hD₀₀_bd
    have hs_f : Summable fun j : ℕ ↦ (∑' i : ℕ, fS i j * (s - s₀) ^ i) * (t - t₀) ^ j := by
      have hr₁_R : r₁ * R⁻¹ < 1 := by
        have : r₁ * R⁻¹ ≤ r₁ * (2 * α) := mul_le_mul_of_nonneg_left (by linarith) hr₁_pos.le
        linarith [hr₁_2α]
      have hr₂_R : r₂ * R⁻¹ < 1 := by
        have : r₂ * R⁻¹ ≤ r₂ * (2 * β) := mul_le_mul_of_nonneg_left (by linarith) hr₂_pos.le
        linarith [hr₂_2β]
      have hf_row : ∀ j, |∑' i : ℕ, fS i j * (s - s₀) ^ i| ≤ K * (1 - r₁ * R⁻¹)⁻¹ * R⁻¹ ^ j :=
        fun j ↦ by
          have hbd : ∀ i, ‖fS i j * (s - s₀) ^ i‖ ≤ (K * R⁻¹ ^ j) * (r₁ * R⁻¹) ^ i := fun i ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            have hfij := hf_bd i j
            calc
              |fS i j| * |s - s₀| ^ i ≤ (K * R⁻¹ ^ i * R⁻¹ ^ j) * r₁ ^ i := by gcongr
              _ = (K * R⁻¹ ^ j) * (r₁ * R⁻¹) ^ i := by rw [mul_pow]; ring
          exact (abs_tsum_le_of_norm_le_geom (mul_nonneg hr₁_pos.le (inv_nonneg.mpr hR_pos.le))
            hr₁_R hbd).trans_eq (by ring)
      exact (summable_powerSeries_norm (mul_nonneg hK_pos.le (inv_nonneg.mpr (by linarith)))
        (inv_pos.mpr hR_pos) hf_row hr₂_R ht_abs).of_norm
    have hpSnd_rew : partialSnd u (s, t) = ∑' j : ℕ, (∑' i : ℕ, D₀₁ i j * (s - s₀) ^ i) *
        (t - t₀) ^ j := by
      rw [hpSnd_eq s hs t ht]
      refine tsum_congr fun j ↦ ?_
      dsimp [G, D₀₁]
      rw [← tsum_mul_left]
      exact congrArg (· * (t - t₀) ^ j) (tsum_congr fun i ↦ by ring)
    have hpfst_rew : partialFst u (s, t) = ∑' j : ℕ, (∑' i : ℕ, D₁₀ i j * (s - s₀) ^ i) *
        (t - t₀) ^ j := hpfst_eq
    have hpfst2_rew : partialFst (partialFst u) (s, t) =
        ∑' j : ℕ, (∑' i : ℕ, D₂₀ i j * (s - s₀) ^ i) * (t - t₀) ^ j := hpfst2_eq
    have hu_rew : u (s, t) = ∑' j : ℕ, (∑' i : ℕ, D₀₀ i j * (s - s₀) ^ i) * (t - t₀) ^ j :=
      hu_eq_G s hs t ht
    rw [hpSnd2_eq s hs t ht,
      ha₂₀_val s t (hs_abs.trans hr₁_lt_R) (ht_abs.trans hr₂_lt_R),
      ha₀₁_val s t (hs_abs.trans hr₁_lt_R) (ht_abs.trans hr₂_lt_R),
      ha₁₀_val s t (hs_abs.trans hr₁_lt_R) (ht_abs.trans hr₂_lt_R),
      ha₀₀_val s t (hs_abs.trans hr₁_lt_R) (ht_abs.trans hr₂_lt_R),
      hf_val s t (hs_abs.trans hr₁_lt_R) (ht_abs.trans hr₂_lt_R),
      hpfst2_rew, hpSnd_rew, hpfst_rew, hu_rew,
      hprod20, hprod01, hprod10, hprod00]
    rw [← hs_prod20.tsum_add hs_prod01, ← (hs_prod20.add hs_prod01).tsum_add hs_prod10,
      ← ((hs_prod20.add hs_prod01).add hs_prod10).tsum_add hs_prod00,
      ← (((hs_prod20.add hs_prod01).add hs_prod10).add hs_prod00).tsum_add hs_f]
    refine tsum_congr fun j ↦ ?_
    have hid := biv_pde_coeff_identity hM_pos hK_pos hR_pos hα_pos hβ_pos (by linarith) hr₁_2α
      ha₂₀_bd ha₀₁_bd ha₁₀_bd ha₀₀_bd hf_bd hc_geom hs_abs j
    dsimp only [D₂₀, D₀₁, D₁₀, D₀₀]
    rw [show (((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) * G s (j + 2)) * (t - t₀) ^ j =
        (((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) * G s (j + 2)) * (t - t₀) ^ j from rfl]
    rw [hid]; ring
  · intro s hs
    rw [hu_eq_G s hs t₀ ⟨by linarith, by linarith⟩,
      tsum_eq_single 0 (fun j hj ↦ by simp [zero_pow hj]), sub_self, pow_zero, mul_one,
      hφ_val s ((abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans hr₁_lt_R)]
    dsimp [G, c]; exact tsum_congr fun i ↦ by rw [bivCkCoeff_zero]
  · intro s hs
    rw [hpSnd_eq s hs t₀ ⟨by linarith, by linarith⟩,
      tsum_eq_single 0 (fun j hj ↦ by simp [zero_pow hj]), Nat.zero_add, Nat.cast_one, one_mul,
      sub_self, pow_zero, mul_one,
      hψ_val s ((abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans hr₁_lt_R)]
    dsimp [G, c]; exact tsum_congr fun i ↦ by rw [bivCkCoeff_one]

end BivariateExistence

/-! ### 3. Local Germ and Global Preconnected-Domain Uniqueness -/

section BivariateUniqueness

open BivariateCK

private lemma partialSnd_eqOn_congr {V : Set (ℝ × ℝ)} (hV : IsOpen V) :
    ∀ (k : ℕ) {H₁ H₂ : ℝ × ℝ → ℝ}, EqOn H₁ H₂ V →
      EqOn (partialSnd^[k] H₁) (partialSnd^[k] H₂) V
  | 0, _, _, hEq, _, hp => hEq hp
  | k + 1, H₁, H₂, hEq, p, hp => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact partialSnd_congrOn hV hp (partialSnd_eqOn_congr hV k hEq)

private lemma contDiffOn_iterate_partialSnd {V : Set (ℝ × ℝ)} (hV : IsOpen V) :
    ∀ (k : ℕ) {n : WithTop ℕ∞} {H : ℝ × ℝ → ℝ},
      ContDiffOn ℝ (n + k) H V → ContDiffOn ℝ n (partialSnd^[k] H) V
  | 0, _, _, hH => by simpa using hH
  | k + 1, n, H, hH => by
    rw [Function.iterate_succ_apply']
    have hk : (n + ((k + 1 : ℕ) : WithTop ℕ∞)) = (n + 1) + (k : WithTop ℕ∞) := by
      push_cast; ac_rfl
    exact (contDiffOn_iterate_partialSnd hV k (hk ▸ hH)).partialSnd hV

private lemma contDiffOn_iterate_partialSnd_infty {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (k : ℕ) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ ∞ H V) :
    ContDiffOn ℝ ∞ (partialSnd^[k] H) V := by
  have hk : ((∞ : WithTop ℕ∞) + (k : WithTop ℕ∞)) = (∞ : WithTop ℕ∞) := by
    exact_mod_cast top_add (k : ℕ∞)
  exact contDiffOn_iterate_partialSnd hV k (hk ▸ hH)

private lemma partialSnd_add_eqOn {V : Set (ℝ × ℝ)} (hV : IsOpen V) :
    ∀ (k : ℕ) {H₁ H₂ : ℝ × ℝ → ℝ}, ContDiffOn ℝ k H₁ V → ContDiffOn ℝ k H₂ V →
      EqOn (partialSnd^[k] (H₁ + H₂)) (partialSnd^[k] H₁ + partialSnd^[k] H₂) V
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, H₁, H₂, h₁, h₂, p, hp => by
    have h1 : (1 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hk1 : ((k : WithTop ℕ∞) + 1) = ((k + 1 : ℕ) : WithTop ℕ∞) := by push_cast; rfl
    have hadd : EqOn (partialSnd (H₁ + H₂)) (partialSnd H₁ + partialSnd H₂) V := fun q hq ↦
      partialSnd_add (h₁.differentiableAt_snd hV h1 hq) (h₂.differentiableAt_snd hV h1 hq)
    have h_congr := partialSnd_eqOn_congr hV k hadd hp
    have h_ih := partialSnd_add_eqOn hV k ((hk1 ▸ h₁).partialSnd hV)
      ((hk1 ▸ h₂).partialSnd hV) hp
    simpa only [Function.iterate_succ_apply] using h_congr.trans h_ih

private lemma partialSnd_leibniz_vanish {V : Set (ℝ × ℝ)} (hV : IsOpen V) (s₀ t₀ r : ℝ)
    (hrV : ∀ s ∈ Ioo (s₀ - r) (s₀ + r), (s, t₀) ∈ V) :
    ∀ (k : ℕ) {F G : ℝ × ℝ → ℝ}, ContDiffOn ℝ k F V → ContDiffOn ℝ ∞ G V →
      (∀ m ≤ k, ∀ s ∈ Ioo (s₀ - r) (s₀ + r), partialSnd^[m] G (s, t₀) = 0) →
      ∀ s ∈ Ioo (s₀ - r) (s₀ + r), partialSnd^[k] (fun p ↦ F p * G p) (s, t₀) = 0
  | 0, F, _, _, _, hG0, s, hs => by
    simpa only [Function.iterate_zero, id_eq] using
      mul_eq_zero_of_right (F (s, t₀)) (hG0 0 le_rfl s hs)
  | k + 1, F, G, hF, hG, hG0, s, hs => by
    have h1 : (1 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hprod_eq : EqOn (partialSnd (fun p ↦ F p * G p))
        (fun p ↦ partialSnd F p * G p + F p * partialSnd G p) V := fun p hp ↦
      partialSnd_mul (hF.differentiableAt_snd hV h1 hp)
        (hG.differentiableAt_snd hV (by simp) hp)
    have hk1 : ((k : WithTop ℕ∞) + 1) = ((k + 1 : ℕ) : WithTop ℕ∞) := by push_cast; rfl
    have hFsnd : ContDiffOn ℝ k (partialSnd F) V := (hk1 ▸ hF).partialSnd hV
    have hGsnd : ContDiffOn ℝ ∞ (partialSnd G) V :=
      (contDiffOn_iterate_partialSnd_infty hV 1 hG)
    have hterm1 : ContDiffOn ℝ k (fun p ↦ partialSnd F p * G p) V :=
      hFsnd.mul (hG.of_le (by simp))
    have hterm2 : ContDiffOn ℝ k (fun p ↦ F p * partialSnd G p) V :=
      (hF.of_le (by exact_mod_cast Nat.le_succ k)).mul (hGsnd.of_le (by simp))
    have hsV : (s, t₀) ∈ V := hrV s hs
    have hcongr := partialSnd_eqOn_congr hV k hprod_eq hsV
    have hadd := partialSnd_add_eqOn hV k hterm1 hterm2 hsV
    have hih1 : partialSnd^[k] (fun p ↦ partialSnd F p * G p) (s, t₀) = 0 :=
      partialSnd_leibniz_vanish hV s₀ t₀ r hrV k hFsnd hG
        (fun m hm x hx ↦ hG0 m (Nat.le_succ_of_le hm) x hx) s hs
    have hih2 : partialSnd^[k] (fun p ↦ F p * partialSnd G p) (s, t₀) = 0 :=
      partialSnd_leibniz_vanish hV s₀ t₀ r hrV k
        (hF.of_le (by exact_mod_cast Nat.le_succ k)) hGsnd
        (fun m hm x hx ↦ by
          rw [← Function.iterate_succ_apply partialSnd m G]
          exact hG0 (m + 1) (Nat.succ_le_succ hm) x hx) s hs
    rw [Function.iterate_succ_apply, hcongr]
    change partialSnd^[k] ((fun p ↦ partialSnd F p * G p) +
      fun p ↦ F p * partialSnd G p) (s, t₀) = 0
    rw [hadd, Pi.add_apply, hih1, hih2, add_zero]

private lemma partialSnd_comm_partialFst {V : Set (ℝ × ℝ)} (hV : IsOpen V) :
    ∀ (m : ℕ) {H : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ H V →
      EqOn (partialSnd^[m] (partialFst H)) (partialFst (partialSnd^[m] H)) V
  | 0, _, _, _, _ => rfl
  | m + 1, H, hH, p, hp => by
    have hcomm := partialSnd_comm_partialFst hV m hH
    have h1 : EqOn (partialSnd^[m + 1] (partialFst H))
        (partialSnd (partialFst (partialSnd^[m] H))) V := fun q hq ↦ by
      rw [Function.iterate_succ_apply']
      exact partialSnd_congrOn hV hq hcomm
    have h2 : EqOn (partialSnd (partialFst (partialSnd^[m] H)))
        (partialFst (partialSnd (partialSnd^[m] H))) V := fun q hq ↦
      (partialFst_partialSnd_eq_partialSnd_partialFst hV
        ((contDiffOn_iterate_partialSnd_infty hV m hH).of_le (by simp)) hq).symm
    have h3 : EqOn (partialFst (partialSnd (partialSnd^[m] H)))
        (partialFst (partialSnd^[m + 1] H)) V := fun q hq ↦ by
      rw [Function.iterate_succ_apply']
    exact (h1 hp).trans ((h2 hp).trans (h3 hp))

private lemma partialSnd_comm_partialFst_two {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (m : ℕ) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ ∞ H V) :
    EqOn (partialSnd^[m] (partialFst (partialFst H)))
      (partialFst (partialFst (partialSnd^[m] H))) V := by
  have hFstH : ContDiffOn ℝ ∞ (partialFst H) V := by
    have h1 : ((∞ : WithTop ℕ∞) + 1) = (∞ : WithTop ℕ∞) := by simp
    exact (h1 ▸ hH).partialFst hV
  have h1 := partialSnd_comm_partialFst hV m hFstH
  have h2 : EqOn (partialFst (partialSnd^[m] (partialFst H)))
      (partialFst (partialFst (partialSnd^[m] H))) V := fun q hq ↦
    partialFst_congrOn hV hq (partialSnd_comm_partialFst hV m hH)
  exact fun q hq ↦ (h1 hq).trans (h2 hq)

private lemma partialFst_slice_vanish {s₀ t₀ r : ℝ} (_hr : 0 < r)
    {g : ℝ × ℝ → ℝ} (hg : ∀ s ∈ Ioo (s₀ - r) (s₀ + r), g (s, t₀) = 0)
    (s : ℝ) (hs : s ∈ Ioo (s₀ - r) (s₀ + r)) :
    partialFst g (s, t₀) = 0 := by
  have hev : (fun x ↦ g (x, t₀)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hg
  rw [partialFst_def, hev.deriv_eq, deriv_const]

private lemma transverse_vanishing_of_homogeneous {a₂₀ a₀₁ a₁₀ a₀₀ w : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {s₀ t₀ : ℝ} (hU : U ∈ 𝓝 (s₀, t₀))
    (ha₂₀ : ContDiffAt ℝ ∞ a₂₀ (s₀, t₀)) (ha₀₁ : ContDiffAt ℝ ∞ a₀₁ (s₀, t₀))
    (ha₁₀ : ContDiffAt ℝ ∞ a₁₀ (s₀, t₀)) (ha₀₀ : ContDiffAt ℝ ∞ a₀₀ (s₀, t₀))
    (hw : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ 0 w U)
    (hφ : (fun s ↦ w (s, t₀)) =ᶠ[𝓝 s₀] 0)
    (hψ : (fun s ↦ partialSnd w (s, t₀)) =ᶠ[𝓝 s₀] 0) :
    ∀ k : ℕ, (fun s ↦ partialSnd^[k] w (s, t₀)) =ᶠ[𝓝 s₀] 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa only [Function.iterate_zero, id_eq] using hφ
    | 1 => simpa only [Function.iterate_one] using hψ
    | k + 2 =>
      obtain ⟨V₀, hV₀U, hV₀_open, hV₀_mem⟩ := mem_nhds_iff.mp hU
      have hV_nhds : V₀ ∈ 𝓝 (s₀, t₀) := hV₀_open.mem_nhds hV₀_mem
      have hk_le : ((k : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
        exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
      have ha₂₀' : ∀ᶠ p in 𝓝 (s₀, t₀), ContDiffAt ℝ (k : WithTop ℕ∞) a₂₀ p :=
        (ha₂₀.of_le hk_le).eventually (by simp)
      have ha₀₁' : ∀ᶠ p in 𝓝 (s₀, t₀), ContDiffAt ℝ (k : WithTop ℕ∞) a₀₁ p :=
        (ha₀₁.of_le hk_le).eventually (by simp)
      have ha₁₀' : ∀ᶠ p in 𝓝 (s₀, t₀), ContDiffAt ℝ (k : WithTop ℕ∞) a₁₀ p :=
        (ha₁₀.of_le hk_le).eventually (by simp)
      have ha₀₀' : ∀ᶠ p in 𝓝 (s₀, t₀), ContDiffAt ℝ (k : WithTop ℕ∞) a₀₀ p :=
        (ha₀₀.of_le hk_le).eventually (by simp)
      have h_all : {p : ℝ × ℝ | p ∈ V₀ ∧ ContDiffAt ℝ (k : WithTop ℕ∞) a₂₀ p ∧
          ContDiffAt ℝ (k : WithTop ℕ∞) a₀₁ p ∧ ContDiffAt ℝ (k : WithTop ℕ∞) a₁₀ p ∧
          ContDiffAt ℝ (k : WithTop ℕ∞) a₀₀ p} ∈ 𝓝 (s₀, t₀) :=
        Filter.inter_mem hV_nhds (Filter.inter_mem ha₂₀'
          (Filter.inter_mem ha₀₁' (Filter.inter_mem ha₁₀' ha₀₀')))
      obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp h_all
      have hVU : V ⊆ U := hV_sub.trans (fun _ hp ↦ hV₀U hp.1)
      have ha₂₀V : ContDiffOn ℝ k a₂₀ V := fun p hp ↦ (hV_sub hp).2.1.contDiffWithinAt
      have ha₀₁V : ContDiffOn ℝ k a₀₁ V := fun p hp ↦ (hV_sub hp).2.2.1.contDiffWithinAt
      have ha₁₀V : ContDiffOn ℝ k a₁₀ V := fun p hp ↦ (hV_sub hp).2.2.2.1.contDiffWithinAt
      have ha₀₀V : ContDiffOn ℝ k a₀₀ V := fun p hp ↦ (hV_sub hp).2.2.2.2.contDiffWithinAt
      have hwV : ContDiffOn ℝ ∞ w V := fun p hp ↦ (hw.1 p (hVU hp)).contDiffAt.contDiffWithinAt
      have hm_all : ∀ᶠ s in 𝓝 s₀, (s, t₀) ∈ V ∧
          ∀ m ≤ k + 1, partialSnd^[m] w (s, t₀) = 0 := by
        have hV_s : ∀ᶠ s in 𝓝 s₀, (s, t₀) ∈ V :=
          (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
            (hV_open.mem_nhds hV_mem)
        have hm_ev : ∀ m ∈ Finset.range (k + 2), ∀ᶠ s in 𝓝 s₀, partialSnd^[m] w (s, t₀) = 0 :=
          fun m hm ↦ ih m (Finset.mem_range.mp hm)
        rw [← Filter.eventually_all_finset] at hm_ev
        refine hV_s.and (hm_ev.mono fun s hs m hm ↦ hs m (Finset.mem_range.mpr (by omega)))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hm_all
      have hIoo : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), (s, t₀) ∈ V ∧
          ∀ m ≤ k + 1, partialSnd^[m] w (s, t₀) = 0 := fun s hs ↦
        hδ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hpdeV : EqOn (partialSnd (partialSnd w))
          (fun p ↦ a₂₀ p * partialFst (partialFst w) p + a₀₁ p * partialSnd w p +
            a₁₀ p * partialFst w p + a₀₀ p * w p) V := fun p hp ↦ by
        have hpde := hw.2 p (hVU hp)
        simp only [Pi.zero_apply, add_zero] at hpde
        exact hpde
      have hG20_cd : ContDiffOn ℝ ∞ (partialFst (partialFst w)) V := by
        have h1 : ((∞ : WithTop ℕ∞) + 1 + 1) = (∞ : WithTop ℕ∞) := by simp
        exact ((h1 ▸ hwV).partialFst hV_open).partialFst hV_open
      have hG01_cd : ContDiffOn ℝ ∞ (partialSnd w) V :=
        contDiffOn_iterate_partialSnd_infty hV_open 1 hwV
      have hG10_cd : ContDiffOn ℝ ∞ (partialFst w) V := by
        have h1 : ((∞ : WithTop ℕ∞) + 1) = (∞ : WithTop ℕ∞) := by simp
        exact (h1 ▸ hwV).partialFst hV_open
      have hprod20_cd : ContDiffOn ℝ k (fun p ↦ a₂₀ p * partialFst (partialFst w) p) V :=
        ha₂₀V.mul (hG20_cd.of_le (by simp))
      have hprod01_cd : ContDiffOn ℝ k (fun p ↦ a₀₁ p * partialSnd w p) V :=
        ha₀₁V.mul (hG01_cd.of_le (by simp))
      have hprod10_cd : ContDiffOn ℝ k (fun p ↦ a₁₀ p * partialFst w p) V :=
        ha₁₀V.mul (hG10_cd.of_le (by simp))
      have hprod00_cd : ContDiffOn ℝ k (fun p ↦ a₀₀ p * w p) V :=
        ha₀₀V.mul (hwV.of_le (by simp))
      have hG20_van : ∀ m ≤ k, ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
          partialSnd^[m] (partialFst (partialFst w)) (s, t₀) = 0 := fun m hm s hs ↦ by
        rw [partialSnd_comm_partialFst_two hV_open m hwV (hIoo s hs).1]
        refine partialFst_slice_vanish hδ_pos (fun x hx ↦ ?_) s hs
        exact partialFst_slice_vanish hδ_pos
          (fun y hy ↦ (hIoo y hy).2 m (Nat.le_trans hm (by omega))) x hx
      have hG01_van : ∀ m ≤ k, ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
          partialSnd^[m] (partialSnd w) (s, t₀) = 0 := fun m hm s hs ↦ by
        rw [← Function.iterate_succ_apply partialSnd m w]
        exact (hIoo s hs).2 (m + 1) (by omega)
      have hG10_van : ∀ m ≤ k, ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
          partialSnd^[m] (partialFst w) (s, t₀) = 0 := fun m hm s hs ↦ by
        rw [partialSnd_comm_partialFst hV_open m hwV (hIoo s hs).1]
        exact partialFst_slice_vanish hδ_pos
          (fun x hx ↦ (hIoo x hx).2 m (Nat.le_trans hm (by omega))) s hs
      have hG00_van : ∀ m ≤ k, ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
          partialSnd^[m] w (s, t₀) = 0 := fun m hm s hs ↦
        (hIoo s hs).2 m (Nat.le_trans hm (by omega))
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
          s₀ ∈ Ioo (s₀ - δ) (s₀ + δ))) fun s hs ↦ ?_
      have hsV : (s, t₀) ∈ V := (hIoo s hs).1
      have h_iter : partialSnd^[k + 2] w (s, t₀) =
          partialSnd^[k] (partialSnd (partialSnd w)) (s, t₀) := by
        rw [Function.iterate_add_apply]
        rfl
      change partialSnd^[k + 2] w (s, t₀) = 0
      rw [h_iter, partialSnd_eqOn_congr hV_open k hpdeV hsV]
      have hadd_four {H₁ H₂ H₃ H₄ : ℝ × ℝ → ℝ}
          (h₁ : ContDiffOn ℝ k H₁ V) (h₂ : ContDiffOn ℝ k H₂ V)
          (h₃ : ContDiffOn ℝ k H₃ V) (h₄ : ContDiffOn ℝ k H₄ V) :
          partialSnd^[k] (fun p ↦ H₁ p + H₂ p + H₃ p + H₄ p) (s, t₀) =
            partialSnd^[k] H₁ (s, t₀) + partialSnd^[k] H₂ (s, t₀) +
              partialSnd^[k] H₃ (s, t₀) + partialSnd^[k] H₄ (s, t₀) := by
        have h₁₂ : ContDiffOn ℝ k (H₁ + H₂) V := h₁.add h₂
        have h₁₂₃ : ContDiffOn ℝ k ((H₁ + H₂) + H₃) V := h₁₂.add h₃
        change partialSnd^[k] (((H₁ + H₂) + H₃) + H₄) (s, t₀) = _
        rw [partialSnd_add_eqOn hV_open k h₁₂₃ h₄ hsV, Pi.add_apply,
          partialSnd_add_eqOn hV_open k h₁₂ h₃ hsV, Pi.add_apply,
          partialSnd_add_eqOn hV_open k h₁ h₂ hsV, Pi.add_apply]
      have hv20 := partialSnd_leibniz_vanish hV_open s₀ t₀ δ (fun x hx ↦ (hIoo x hx).1)
        k ha₂₀V hG20_cd hG20_van s hs
      have hv01 := partialSnd_leibniz_vanish hV_open s₀ t₀ δ (fun x hx ↦ (hIoo x hx).1)
        k ha₀₁V hG01_cd hG01_van s hs
      have hv10 := partialSnd_leibniz_vanish hV_open s₀ t₀ δ (fun x hx ↦ (hIoo x hx).1)
        k ha₁₀V hG10_cd hG10_van s hs
      have hv00 := partialSnd_leibniz_vanish hV_open s₀ t₀ δ (fun x hx ↦ (hIoo x hx).1)
        k ha₀₀V hwV hG00_van s hs
      rw [hadd_four hprod20_cd hprod01_cd hprod10_cd hprod00_cd, hv20, hv01, hv10, hv00]
      ring

private lemma partialSnd_eq_iteratedDeriv_slice (w : ℝ × ℝ → ℝ) (s : ℝ) :
    ∀ (j : ℕ) (t : ℝ), partialSnd^[j] w (s, t) = iteratedDeriv j (fun y ↦ w (s, y)) t
  | 0, t => by simp [iteratedDeriv_zero]
  | j + 1, t => by
    rw [Function.iterate_succ_apply', partialSnd_def, iteratedDeriv_succ]
    refine Filter.EventuallyEq.deriv_eq (Filter.Eventually.of_forall fun y ↦ ?_)
    exact partialSnd_eq_iteratedDeriv_slice w s j y

private lemma hasFPowerSeriesOnBall_of_coeff_bound {h : ℝ → ℝ} {a : ℕ → ℝ} {x₀ C A r : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A) (hr_pos : 0 < r) (hrA : r * A < 1)
    (ha_bd : ∀ k, |a k| ≤ C * A ^ k)
    (hh_val : ∀ x, |x| < r → h (x₀ + x) = ∑' k : ℕ, a k * x ^ k) :
    HasFPowerSeriesOnBall h (FormalMultilinearSeries.ofScalars ℝ a) x₀ (ENNReal.ofReal r) := by
  let r_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hofReal : ENNReal.ofReal r = (r_nn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr_pos.le]; rfl
  refine
    { r_le := by
        rw [hofReal]
        refine FormalMultilinearSeries.le_radius_of_bound _ C (r := r_nn) fun k ↦ ?_
        rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
        have hrA_le : ((r_nn : ℝ≥0) : ℝ) * A ≤ 1 := by change r * A ≤ 1; exact hrA.le
        calc
          |a k| * ((r_nn : ℝ≥0) : ℝ) ^ k ≤ (C * A ^ k) * ((r_nn : ℝ≥0) : ℝ) ^ k := by
            gcongr; exact ha_bd k
          _ = C * (((r_nn : ℝ≥0) : ℝ) * A) ^ k := by rw [mul_pow]; ring
          _ ≤ C * 1 ^ k := by gcongr
          _ = C := by simp
      r_pos := ENNReal.ofReal_pos.mpr hr_pos
      hasSum := fun {x} hx ↦ ?_ }
  have hx_abs : |x| < r := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff hr_pos] at hx
    exact hx
  have hs_norm : Summable fun k : ℕ ↦ ‖a k * x ^ k‖ := by
    simpa only [sub_zero] using
      summable_powerSeries_norm (x₀ := (0 : ℝ)) hC hA ha_bd hrA (by simpa [sub_zero] using hx_abs)
  have hts : HasSum (fun k : ℕ ↦ a k * x ^ k) (h (x₀ + x)) := by
    rw [hh_val x hx_abs]
    exact hs_norm.of_norm.hasSum
  refine hts.congr_fun fun k ↦ ?_
  simp [FormalMultilinearSeries.ofScalars, smul_eq_mul]

private lemma coeff_eq_zero_of_bivar_vanish {w : ℝ × ℝ → ℝ} {s₀ t₀ M R : ℝ}
    {c : ℕ → ℕ → ℝ} (hM : 0 < M) (hR : 0 < R)
    (hbd : ∀ i j, |c i j| ≤ M * R⁻¹ ^ i * R⁻¹ ^ j)
    (hval : ∀ s t, |s - s₀| < R → |t - t₀| < R →
      w (s, t) = ∑' j : ℕ, (∑' i : ℕ, c i j * (s - s₀) ^ i) * (t - t₀) ^ j)
    (hvan : ∀ j : ℕ, (fun s ↦ partialSnd^[j] w (s, t₀)) =ᶠ[𝓝 s₀] 0) :
    ∀ i j : ℕ, c i j = 0 := by
  let r : ℝ := min (R / 4) 1
  have hr_pos : 0 < r := lt_min (by positivity) one_pos
  have hr_lt_R : r < R := (min_le_left _ _).trans_lt (by linarith)
  have hr_lt_half : r * R⁻¹ < 1 / 2 := by
    have hr4 : r ≤ R / 4 := min_le_left _ _
    have hmul : r * R⁻¹ ≤ (R / 4) * R⁻¹ := mul_le_mul_of_nonneg_right hr4 (inv_nonneg.mpr hR.le)
    have h4 : (R / 4) * R⁻¹ = 1 / 4 := by field_simp [hR.ne']
    linarith
  have hr_lt_one : r * R⁻¹ < 1 := by linarith
  let G : ℝ → ℕ → ℝ := fun s j ↦ ∑' i : ℕ, c i j * (s - s₀) ^ i
  have hG_bd : ∀ s ∈ Ioo (s₀ - r) (s₀ + r), ∀ j, |G s j| ≤ (2 * M) * R⁻¹ ^ j := fun s hs j ↦ by
    have hs_abs : |s - s₀| ≤ r := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have := abs_tsum_powerSeries_le (C := M * R⁻¹ ^ j) (A := R⁻¹) (t := s - s₀)
      (by positivity) (by positivity) (fun i ↦ (hbd i j).trans_eq (by ring))
      hs_abs hr_lt_half.le
    linarith
  have hw_eq_G : ∀ s ∈ Ioo (s₀ - r) (s₀ + r), ∀ t ∈ Ioo (t₀ - r) (t₀ + r),
      w (s, t) = ∑' j : ℕ, G s j * (t - t₀) ^ j := fun s hs t ht ↦
    hval s t ((abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans hr_lt_R)
      ((abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans hr_lt_R)
  have hG_zero : ∀ j : ℕ, ∀ᶠ s in 𝓝 s₀, G s j = 0 := by
    intro j
    have hmem : Ioo (s₀ - r) (s₀ + r) ∈ 𝓝 s₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    refine ((hvan j).and hmem).mono fun s ⟨hs0, hsI⟩ ↦ ?_
    have hpow := hasFPowerSeriesOnBall_of_coeff_bound (h := fun y ↦ w (s, y)) (a := G s)
      (x₀ := t₀) (C := 2 * M) (A := R⁻¹) (r := r) (by positivity) (inv_pos.mpr hR) hr_pos
      hr_lt_one (hG_bd s hsI) fun y hy ↦ by
        obtain ⟨hy1, hy2⟩ := abs_lt.mp hy
        simpa [add_sub_cancel_left] using hw_eq_G s hsI (t₀ + y) ⟨by linarith, by linarith⟩
    have hfact := hpow.factorial_smul (1 : ℝ) j
    have hiter : iteratedFDeriv ℝ j (fun y ↦ w (s, y)) t₀ (fun _ ↦ (1 : ℝ)) =
        iteratedDeriv j (fun y ↦ w (s, y)) t₀ := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
    have hs0' : partialSnd^[j] w (s, t₀) = 0 := hs0
    rw [hiter, ← partialSnd_eq_iteratedDeriv_slice w s j t₀, hs0'] at hfact
    simp only [FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const_one,
      smul_eq_mul, mul_one, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at hfact
    exact hfact.resolve_left (Nat.factorial_ne_zero j)
  intro i j
  have hpow_G := hasFPowerSeriesOnBall_of_coeff_bound (h := fun s ↦ G s j) (a := fun k ↦ c k j)
    (x₀ := s₀) (C := M * R⁻¹ ^ j) (A := R⁻¹) (r := r) (by positivity) (inv_pos.mpr hR) hr_pos
    hr_lt_one (fun k ↦ (hbd k j).trans_eq (by ring)) fun x _ ↦ by
      simp [G, add_sub_cancel_left]
  have hzero_fms := hpow_G.hasFPowerSeriesAt.eq_zero_of_eventually (hG_zero j)
  have hci := congrArg (fun p ↦ p i (fun _ ↦ (1 : ℝ))) hzero_fms
  simpa [FormalMultilinearSeries.ofScalars] using hci

private lemma bivar_series_vanish_of_iterated_derivs {w : ℝ × ℝ → ℝ} {s₀ t₀ : ℝ}
    (hw : AnalyticAt ℝ w (s₀, t₀))
    (hvan : ∀ j : ℕ, (fun s ↦ partialSnd^[j] w (s, t₀)) =ᶠ[𝓝 s₀] 0) :
    w =ᶠ[𝓝 (s₀, t₀)] 0 := by
  obtain ⟨c, M, R, hM_pos, hR_pos, hbd, hval⟩ := exists_bivar_powerSeries_of_analyticAt hw
  have hczero := coeff_eq_zero_of_bivar_vanish hM_pos hR_pos hbd hval hvan
  have hrect : Ioo (s₀ - R) (s₀ + R) ×ˢ Ioo (t₀ - R) (t₀ + R) ∈ 𝓝 (s₀, t₀) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine Filter.eventually_of_mem hrect ?_
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  have hs_abs : |s - s₀| < R := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht_abs : |t - t₀| < R := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  change w (s, t) = 0
  rw [hval s t hs_abs ht_abs]
  simp [hczero]

/-- **Local germ uniqueness for the planar bivariate Cauchy–Kovalevskaya PDE.**
If `a₂₀, a₀₁, a₁₀, a₀₀ : ℝ × ℝ → ℝ` are `C^∞` at `(s₀, t₀)` and two real-analytic solutions
`u₁, u₂` on a neighborhood `U` of `(s₀, t₀)` with the same forcing `f` agree in Cauchy data
`u₁(s, t₀) = u₂(s, t₀)` and `∂_t u₁(s, t₀) = ∂_t u₂(s, t₀)` on neighborhoods of `s₀`, then
`u₁ = u₂` on a planar neighborhood of `(s₀, t₀)`. -/
theorem eventuallyEq_of_isBivariateCauchyKovalevskayaSolOn
    {a₂₀ a₀₁ a₁₀ a₀₀ f u₁ u₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {s₀ t₀ : ℝ}
    (hU : U ∈ 𝓝 (s₀, t₀))
    (ha₂₀ : ContDiffAt ℝ ∞ a₂₀ (s₀, t₀)) (ha₀₁ : ContDiffAt ℝ ∞ a₀₁ (s₀, t₀))
    (ha₁₀ : ContDiffAt ℝ ∞ a₁₀ (s₀, t₀)) (ha₀₀ : ContDiffAt ℝ ∞ a₀₀ (s₀, t₀))
    (hu₁ : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u₁ U)
    (hu₂ : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u₂ U)
    (hφ : (fun s ↦ u₁ (s, t₀)) =ᶠ[𝓝 s₀] fun s ↦ u₂ (s, t₀))
    (hψ : (fun s ↦ partialSnd u₁ (s, t₀)) =ᶠ[𝓝 s₀] fun s ↦ partialSnd u₂ (s, t₀)) :
    u₁ =ᶠ[𝓝 (s₀, t₀)] u₂ := by
  have hw := hu₁.sub hu₂
  have hw_at : AnalyticAt ℝ (u₁ - u₂) (s₀, t₀) := hw.1 (s₀, t₀) (mem_of_mem_nhds hU)
  have hφ_w : (fun s ↦ (u₁ - u₂) (s, t₀)) =ᶠ[𝓝 s₀] 0 := hφ.mono fun s hs ↦ by simp [hs]
  have hψ_w : (fun s ↦ partialSnd (u₁ - u₂) (s, t₀)) =ᶠ[𝓝 s₀] 0 := by
    have h_ev : ∀ᶠ s in 𝓝 s₀, (s, t₀) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hU
    refine (hψ.and h_ev).mono fun s ⟨hs, hsU⟩ ↦ ?_
    have h1 := (hu₁.1 (s, t₀) hsU).differentiableAt.hasFDerivAt.hasDerivAt_snd.differentiableAt
    have h2 := (hu₂.1 (s, t₀) hsU).differentiableAt.hasFDerivAt.hasDerivAt_snd.differentiableAt
    change partialSnd (u₁ - u₂) (s, t₀) = 0
    rw [show u₁ - u₂ = fun q ↦ u₁ q - u₂ q from rfl, partialSnd_sub h1 h2]
    exact sub_eq_zero.mpr hs
  have hvan := transverse_vanishing_of_homogeneous hU ha₂₀ ha₀₁ ha₁₀ ha₀₀ hw hφ_w hψ_w
  exact (bivar_series_vanish_of_iterated_derivs hw_at hvan).mono fun p hp ↦ sub_eq_zero.mp hp

/-- **Global uniqueness on preconnected open sets for the planar bivariate Cauchy–Kovalevskaya
PDE.** If `U` is an open preconnected planar set containing `(s₀, t₀)`, the coefficients
`a₂₀, a₀₁, a₁₀, a₀₀` are `C^∞` at `(s₀, t₀)`, and two real-analytic solutions `u₁, u₂` on `U`
with the same forcing `f` agree in Cauchy data on neighborhoods of `s₀` along `t = t₀`, then
`u₁ = u₂` everywhere on `U`. -/
theorem eqOn_of_isBivariateCauchyKovalevskayaSolOn
    {a₂₀ a₀₁ a₁₀ a₀₀ f u₁ u₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {s₀ t₀ : ℝ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (h₀ : (s₀, t₀) ∈ U)
    (ha₂₀ : ContDiffAt ℝ ∞ a₂₀ (s₀, t₀)) (ha₀₁ : ContDiffAt ℝ ∞ a₀₁ (s₀, t₀))
    (ha₁₀ : ContDiffAt ℝ ∞ a₁₀ (s₀, t₀)) (ha₀₀ : ContDiffAt ℝ ∞ a₀₀ (s₀, t₀))
    (hu₁ : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u₁ U)
    (hu₂ : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u₂ U)
    (hφ : (fun s ↦ u₁ (s, t₀)) =ᶠ[𝓝 s₀] fun s ↦ u₂ (s, t₀))
    (hψ : (fun s ↦ partialSnd u₁ (s, t₀)) =ᶠ[𝓝 s₀] fun s ↦ partialSnd u₂ (s, t₀)) :
    EqOn u₁ u₂ U :=
  hu₁.1.eqOn_of_preconnected_of_eventuallyEq hu₂.1 hU_conn h₀
    (eventuallyEq_of_isBivariateCauchyKovalevskayaSolOn (hU_open.mem_nhds h₀)
      ha₂₀ ha₀₁ ha₁₀ ha₀₀ hu₁ hu₂ hφ hψ)

/-- Local germ uniqueness specialization for real-analytic coefficients `a₂₀, a₀₁, a₁₀, a₀₀` at
`(s₀, t₀)`. -/
theorem eventuallyEq_of_isBivariateCauchyKovalevskayaSolOn_analyticAt
    {a₂₀ a₀₁ a₁₀ a₀₀ f u₁ u₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {s₀ t₀ : ℝ}
    (hU : U ∈ 𝓝 (s₀, t₀))
    (ha₂₀ : AnalyticAt ℝ a₂₀ (s₀, t₀)) (ha₀₁ : AnalyticAt ℝ a₀₁ (s₀, t₀))
    (ha₁₀ : AnalyticAt ℝ a₁₀ (s₀, t₀)) (ha₀₀ : AnalyticAt ℝ a₀₀ (s₀, t₀))
    (hu₁ : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u₁ U)
    (hu₂ : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u₂ U)
    (hφ : (fun s ↦ u₁ (s, t₀)) =ᶠ[𝓝 s₀] fun s ↦ u₂ (s, t₀))
    (hψ : (fun s ↦ partialSnd u₁ (s, t₀)) =ᶠ[𝓝 s₀] fun s ↦ partialSnd u₂ (s, t₀)) :
    u₁ =ᶠ[𝓝 (s₀, t₀)] u₂ :=
  eventuallyEq_of_isBivariateCauchyKovalevskayaSolOn hU
    ha₂₀.contDiffAt ha₀₁.contDiffAt ha₁₀.contDiffAt ha₀₀.contDiffAt hu₁ hu₂ hφ hψ

/-- Global preconnected-open uniqueness specialization for real-analytic coefficients
`a₂₀, a₀₁, a₁₀, a₀₀` at `(s₀, t₀)`. -/
theorem eqOn_of_isBivariateCauchyKovalevskayaSolOn_analyticAt
    {a₂₀ a₀₁ a₁₀ a₀₀ f u₁ u₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {s₀ t₀ : ℝ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (h₀ : (s₀, t₀) ∈ U)
    (ha₂₀ : AnalyticAt ℝ a₂₀ (s₀, t₀)) (ha₀₁ : AnalyticAt ℝ a₀₁ (s₀, t₀))
    (ha₁₀ : AnalyticAt ℝ a₁₀ (s₀, t₀)) (ha₀₀ : AnalyticAt ℝ a₀₀ (s₀, t₀))
    (hu₁ : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u₁ U)
    (hu₂ : IsBivariateCauchyKovalevskayaSolOn a₂₀ a₀₁ a₁₀ a₀₀ f u₂ U)
    (hφ : (fun s ↦ u₁ (s, t₀)) =ᶠ[𝓝 s₀] fun s ↦ u₂ (s, t₀))
    (hψ : (fun s ↦ partialSnd u₁ (s, t₀)) =ᶠ[𝓝 s₀] fun s ↦ partialSnd u₂ (s, t₀)) :
    EqOn u₁ u₂ U :=
  eqOn_of_isBivariateCauchyKovalevskayaSolOn hU_open hU_conn h₀
    ha₂₀.contDiffAt ha₀₁.contDiffAt ha₁₀.contDiffAt ha₀₀.contDiffAt hu₁ hu₂ hφ hψ

/-- Global preconnected-open uniqueness for the 1D-coefficient `IsLinearCauchyKovalevskayaSolOn`
when `a, b, d` are `C^∞` at `t₀`. -/
theorem eqOn_of_isLinearCauchyKovalevskayaSolOn
    {a b d : ℝ → ℝ} {B₁ B₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {s₀ t₀ : ℝ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (h₀ : (s₀, t₀) ∈ U)
    (ha : ContDiffAt ℝ ∞ a t₀) (hb : ContDiffAt ℝ ∞ b t₀) (hd : ContDiffAt ℝ ∞ d t₀)
    (hB₁ : IsLinearCauchyKovalevskayaSolOn a b d B₁ U)
    (hB₂ : IsLinearCauchyKovalevskayaSolOn a b d B₂ U)
    (hφ : (fun s ↦ B₁ (s, t₀)) =ᶠ[𝓝 s₀] fun s ↦ B₂ (s, t₀))
    (hψ : (fun s ↦ partialSnd B₁ (s, t₀)) =ᶠ[𝓝 s₀] fun s ↦ partialSnd B₂ (s, t₀)) :
    EqOn B₁ B₂ U :=
  eqOn_of_isBivariateCauchyKovalevskayaSolOn hU_open hU_conn h₀
    (hb.comp (s₀, t₀) contDiffAt_snd) (ha.comp (s₀, t₀) contDiffAt_snd) contDiffAt_const
    (hd.comp (s₀, t₀) contDiffAt_snd)
    (isLinearCauchyKovalevskayaSolOn_toBivariate hB₁)
    (isLinearCauchyKovalevskayaSolOn_toBivariate hB₂) hφ hψ

end BivariateUniqueness

/-! ### 4. Bivariate Positive Witnesses and Characteristic Failure Counterexamples -/

section Witnesses

/-- **Positive inhomogeneous bivariate-coefficient witness**: `u(s, t) = s^2 * t^2 + s * t` solves
`∂_t² u = s^2 ∂_s² u + t ∂_t u - s ∂_s u - 2 u + (2 s^2 + 2 s t)` globally on `ℝ × ℝ`. -/
theorem isBivariateCauchyKovalevskayaSolOn_poly_witness :
    IsBivariateCauchyKovalevskayaSolOn
      (fun p : ℝ × ℝ ↦ p.1 ^ 2) (fun p : ℝ × ℝ ↦ p.2) (fun p : ℝ × ℝ ↦ -p.1)
      (fun _ : ℝ × ℝ ↦ -2) (fun p : ℝ × ℝ ↦ 2 * p.1 ^ 2 + 2 * p.1 * p.2)
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2 + p.1 * p.2) univ := by
  have han : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2 + p.1 * p.2) univ :=
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd univ).pow 2).mul
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd univ).pow 2)).add
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd univ).mul
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd univ))
  refine ⟨han, fun p _ ↦ ?_⟩
  have hfst : partialFst (fun q : ℝ × ℝ ↦ q.1 ^ 2 * q.2 ^ 2 + q.1 * q.2) =
      fun q ↦ 2 * q.1 * q.2 ^ 2 + q.2 := by
    ext q; rw [partialFst_def]
    exact ((((hasDerivAt_pow 2 q.1).mul_const (q.2 ^ 2)).add
      ((hasDerivAt_id q.1).mul_const q.2)).congr_deriv (by simp)).deriv
  have hsnd : partialSnd (fun q : ℝ × ℝ ↦ q.1 ^ 2 * q.2 ^ 2 + q.1 * q.2) =
      fun q ↦ 2 * q.1 ^ 2 * q.2 + q.1 := by
    ext q; rw [partialSnd_def]
    exact ((((hasDerivAt_pow 2 q.2).const_mul (q.1 ^ 2)).add
      ((hasDerivAt_id q.2).const_mul q.1)).congr_deriv (by simp; ring)).deriv
  have hfst2 : partialFst (fun q : ℝ × ℝ ↦ 2 * q.1 * q.2 ^ 2 + q.2) p = 2 * p.2 ^ 2 := by
    rw [partialFst_def]
    exact ((((hasDerivAt_id p.1).const_mul 2).mul_const (p.2 ^ 2)).add
      (hasDerivAt_const p.1 p.2)).deriv.trans (by ring)
  have hsnd2 : partialSnd (fun q : ℝ × ℝ ↦ 2 * q.1 ^ 2 * q.2 + q.1) p = 2 * p.1 ^ 2 := by
    rw [partialSnd_def]
    exact (((hasDerivAt_id p.2).const_mul (2 * p.1 ^ 2)).add
      (hasDerivAt_const p.2 p.1)).deriv.trans (by ring)
  rw [hfst, hsnd, hfst2, hsnd2]
  ring

/-- **Negative witness**: `v(s, t) = t^2` fails the polynomial bivariate PDE above at `(0, 0)`. -/
theorem not_isBivariateCauchyKovalevskayaSolOn_snd_sq :
    ¬ IsBivariateCauchyKovalevskayaSolOn
      (fun p : ℝ × ℝ ↦ p.1 ^ 2) (fun p : ℝ × ℝ ↦ p.2) (fun p : ℝ × ℝ ↦ -p.1)
      (fun _ : ℝ × ℝ ↦ -2) (fun p : ℝ × ℝ ↦ 2 * p.1 ^ 2 + 2 * p.1 * p.2)
      (fun p : ℝ × ℝ ↦ p.2 ^ 2) univ := by
  intro h
  have hp := h.2 (0, 0) trivial
  rw [show partialFst (fun q : ℝ × ℝ ↦ q.2 ^ 2) = fun _ ↦ 0 from
      funext fun q ↦ partialFst_comp_snd (fun y ↦ y ^ 2) q,
    show partialSnd (fun q : ℝ × ℝ ↦ q.2 ^ 2) = fun q ↦ 2 * q.2 by
      ext q; rw [partialSnd_def]; simp,
    partialFst_const,
    show partialSnd (fun q : ℝ × ℝ ↦ 2 * q.2) (0, 0) = 2 by rw [partialSnd_def]; simp] at hp
  norm_num at hp

/-- **Positive homogeneous exponential bivariate-coefficient witness**: `u(s, t) = exp (s * t)`
is everywhere positive and solves
`∂_t² u = s^2 ∂_s² u + t^2 ∂_t u - s t ∂_s u + s^2 (1 - t^2) u` on `ℝ × ℝ`. -/
theorem isBivariateCauchyKovalevskayaSolOn_exp_witness :
    IsBivariateCauchyKovalevskayaSolOn
      (fun p : ℝ × ℝ ↦ p.1 ^ 2) (fun p : ℝ × ℝ ↦ p.2 ^ 2) (fun p : ℝ × ℝ ↦ -(p.1 * p.2))
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 * (1 - p.2 ^ 2)) 0 (fun p : ℝ × ℝ ↦ Real.exp (p.1 * p.2)) univ := by
  have han : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ Real.exp (p.1 * p.2)) univ := fun p _ ↦
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p)).rexp'
  refine ⟨han, fun p _ ↦ ?_⟩
  have hfst : partialFst (fun q : ℝ × ℝ ↦ Real.exp (q.1 * q.2)) =
      fun q ↦ q.2 * Real.exp (q.1 * q.2) := by
    ext q; rw [partialFst_def]
    exact ((((hasDerivAt_id q.1).mul_const q.2).exp).congr_deriv (by simp; ring)).deriv
  have hsnd : partialSnd (fun q : ℝ × ℝ ↦ Real.exp (q.1 * q.2)) =
      fun q ↦ q.1 * Real.exp (q.1 * q.2) := by
    ext q; rw [partialSnd_def]
    exact ((((hasDerivAt_id q.2).const_mul q.1).exp).congr_deriv (by simp; ring)).deriv
  have hfst2 : partialFst (fun q : ℝ × ℝ ↦ q.2 * Real.exp (q.1 * q.2)) p =
      p.2 ^ 2 * Real.exp (p.1 * p.2) := by
    rw [partialFst_def]
    exact (((((hasDerivAt_id p.1).mul_const p.2).exp).const_mul p.2).congr_deriv
      (by simp; ring)).deriv
  have hsnd2 : partialSnd (fun q : ℝ × ℝ ↦ q.1 * Real.exp (q.1 * q.2)) p =
      p.1 ^ 2 * Real.exp (p.1 * p.2) := by
    rw [partialSnd_def]
    exact (((((hasDerivAt_id p.2).const_mul p.1).exp).const_mul p.1).congr_deriv
      (by simp; ring)).deriv
  rw [hfst, hsnd, hfst2, hsnd2, Pi.zero_apply]
  ring

/-- **Negative characteristic Cauchy non-uniqueness witness**: if `∂_t²` is absent and replaced by
the characteristic equation `∂_s² u = 0` along `t = 0`, two distinct globally real-analytic
functions `u₁(s, t) = 0` and `u₂(s, t) = t^2` both solve `∂_s² u = 0` on `ℝ × ℝ` and have
identical Cauchy data `u_k(s, 0) = 0` and `∂_t u_k(s, 0) = 0` for all `s`, yet `u₁ ≠ u₂`. -/
theorem not_unique_characteristic_cauchy_witness :
    ∃ (u₁ u₂ : ℝ × ℝ → ℝ),
      AnalyticOnNhd ℝ u₁ univ ∧ AnalyticOnNhd ℝ u₂ univ ∧
      (∀ p : ℝ × ℝ, partialFst (partialFst u₁) p = 0) ∧
      (∀ p : ℝ × ℝ, partialFst (partialFst u₂) p = 0) ∧
      (∀ s : ℝ, u₁ (s, 0) = u₂ (s, 0)) ∧
      (∀ s : ℝ, partialSnd u₁ (s, 0) = partialSnd u₂ (s, 0)) ∧
      u₁ (0, 1) ≠ u₂ (0, 1) := by
  refine ⟨fun _ ↦ 0, fun p ↦ p.2 ^ 2, analyticOnNhd_const,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd univ).pow 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; rw [show partialFst (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from
      funext (partialFst_const 0), partialFst_const]
  · intro p; rw [show partialFst (fun q : ℝ × ℝ ↦ q.2 ^ 2) = fun _ ↦ 0 from
      funext fun q ↦ partialFst_comp_snd (fun y ↦ y ^ 2) q, partialFst_const]
  · intro _; norm_num
  · intro s; rw [partialSnd_const, show partialSnd (fun q : ℝ × ℝ ↦ q.2 ^ 2) (s, 0) = 0 by
      rw [partialSnd_def]; simp]
  · norm_num

/-- **Negative characteristic Cauchy non-existence witness**: for the characteristic operator
`∂_s² u = 0` with analytic Cauchy datum `u(s, 0) = s^2`, no function `u : ℝ × ℝ → ℝ` can satisfy
`∂_s² u = 0` on any neighborhood of `(0, 0)` while matching `u(s, 0) = s^2` near `0`. -/
theorem not_exists_characteristic_cauchy_witness :
    ¬ ∃ (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ), (0, 0) ∈ U ∧ IsOpen U ∧
      (∀ p ∈ U, partialFst (partialFst u) p = 0) ∧
      (fun s ↦ u (s, 0)) =ᶠ[𝓝 0] fun s ↦ s ^ 2 := by
  rintro ⟨U, u, h0U, _hU_open, hpde, hφ⟩
  have h1 : (fun s ↦ partialFst u (s, 0)) =ᶠ[𝓝 0] fun s ↦ 2 * s := by
    filter_upwards [hφ.eventually_nhds] with s hs
    have hs' : (fun x ↦ u (x, 0)) =ᶠ[𝓝 s] fun x ↦ x ^ 2 := hs
    rw [partialFst_def, hs'.deriv_eq]
    exact ((hasDerivAt_pow 2 s).congr_deriv (by simp)).deriv
  have h2 : partialFst (partialFst u) (0, 0) = 2 := by
    rw [partialFst_def, h1.deriv_eq]
    exact ((hasDerivAt_id (0 : ℝ)).const_mul 2).deriv.trans (by norm_num)
  have h0 := hpde (0, 0) h0U
  linarith

/-- **Negative degenerate Fuchsian non-existence witness**: when the principal coefficient of
`∂_t² u` vanishes along `t = 0` as in `t ∂_t² u = u`, no function `u : ℝ × ℝ → ℝ` satisfies the
equation at `(0, 0)` with Cauchy datum `u(0, 0) = 1`. -/
theorem not_exists_degenerate_fuchsian_witness :
    ¬ ∃ (u : ℝ × ℝ → ℝ), u (0, 0) = 1 ∧ (0 : ℝ) * partialSnd (partialSnd u) (0, 0) = u (0, 0) := by
  rintro ⟨u, hu1, hpde⟩
  linarith

end Witnesses

end PDE
