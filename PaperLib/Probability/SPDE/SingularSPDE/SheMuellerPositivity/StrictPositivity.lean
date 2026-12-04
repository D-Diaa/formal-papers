/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.BarrierChaining
import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.Comparison
import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.WedgePositivity
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardNarrowWedge
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardSubexp

/-!
# Unconditional Mueller Strict Positivity for Whole-Line and Narrow-Wedge Mild SHE

Assembles Mueller's (1991) unconditional strict positivity theorems under standard Lean axioms on
any causal space-time white-noise Walsh integral space `IsLineWalshIntegralFor μ ℱ T W J`:

* `PaperLib.ProbabilityTheory.SheCore.wholeLine_mildShe_strict_positivity`: for every diffusivity
  $\alpha > 0$, horizon $T > 0$, coupling $\lambda \in \mathbb{R}$, and nonnegative
  not-identically-zero continuous sub-exponential initial datum $z_0 \in C(\mathbb{R})$, every
  whole-line mild SHE solution `Z` satisfies
  $\mathrm{IsStrictPositivePath}(\mathrm{restrictContinuousToPos}\,T\,(Z(\omega)))$ almost surely.
* `PaperLib.ProbabilityTheory.SheCore.narrowWedge_mildShe_strict_positivity`: for every
  $\alpha > 0$, $T > 0$, and $\lambda \in \mathbb{R}$, every narrow-wedge ($\delta_0$) mild SHE
  solution `Z_nw` satisfies $\mathrm{IsStrictPositivePath}(Z_{\mathrm{nw}}(\omega))$ almost surely.

Also provides canonical-space existence-and-positivity packaging theorems, `[Nontrivial]`
unit-coupling existence examples at $\lambda = 1$, and sharpness counterexamples under standard
Lean axioms showing that nonnegativity of $z_0$ is necessary.

## Main results

* `PaperLib.ProbabilityTheory.SheCore.wholeLine_mildShe_strict_positivity`
* `PaperLib.ProbabilityTheory.SheCore.narrowWedge_mildShe_strict_positivity`
* `PaperLib.ProbabilityTheory.SheCore.exists_canonical_wholeLine_mildShe_strict_positivity`
* `PaperLib.ProbabilityTheory.SheCore.exists_canonical_narrowWedge_mildShe_strict_positivity`
* `exists_wholeLine_mildShe_strict_positivity_unit_coupling_nontrivial` (in
  `PaperLib.ProbabilityTheory.SheCore`)
* `exists_narrowWedge_mildShe_strict_positivity_unit_coupling_nontrivial` (in
  `PaperLib.ProbabilityTheory.SheCore`)
* `PaperLib.ProbabilityTheory.SheCore.not_wholeLine_strict_positivity_of_neg_init`

## References

* C. Mueller, *On the support of solutions to the heat equation with noise* (1991),
  Stochastics and Stochastics Reports 37, 225–245.
* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

stochastic heat equation, Mueller strict positivity, Walsh integral, narrow wedge, SPDE
-/

public section

open MeasureTheory Set Filter ProbabilityTheory ProbabilityTheory.SheCore
open scoped Topology

namespace PaperLib.ProbabilityTheory.SheCore

section MuellerStrictPositivity

/-- **Mueller's Strict Positivity Theorem (Whole-Line Mild SHE)**: for any diffusivity
$\alpha > 0$, horizon $T > 0$, causal space-time Walsh integral `hJ`, coupling
$\lambda \in \mathbb{R}$, nonnegative not identically zero continuous sub-exponential initial datum
$z_0$, and whole-line mild SHE solution `Z`, the restriction of `Z ω` to $(0, T] \times \mathbb{R}$
is almost surely strictly positive (`IsStrictPositivePath`). -/
theorem wholeLine_mildShe_strict_positivity.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀_sub : HasSubexpGrowth z₀) (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x)
    (hz₀_pos : ∃ x₀ : ℝ, 0 < z₀ x₀)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    ∀ᵐ ω ∂μ, IsStrictPositivePath (restrictContinuousToPos T (Z ω)) :=
  wholeLine_mildShe_strict_positivity_of_comparison.{u} hα hT hJ hz₀_sub hz₀_nn hz₀_pos hZ
    fun {_ _ _ _} hJ' hτ' {_} hu₀ _ {_} hU {_ _} hZ' hL4 _ {_} hA hcomp ↦
      mildSheRandomInit_lower_barrier_comparison.{u} hJ' hα hτ'.le lam hu₀ hU hZ' hL4 hA hcomp

/-- **Mueller's Strict Positivity Theorem (Narrow-Wedge Mild SHE)**: for any diffusivity
$\alpha > 0$, horizon $T > 0$, causal space-time Walsh integral `hJ`, coupling
$\lambda \in \mathbb{R}$, and narrow-wedge ($\delta_0$) mild SHE solution `Z_nw`, we have
$\mathrm{IsStrictPositivePath}(Z_{\mathrm{nw}}(\omega))$ almost surely. -/
theorem narrowWedge_mildShe_strict_positivity.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J) (lam : ℝ)
    {Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_nw : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw) :
    ∀ᵐ ω ∂μ, IsStrictPositivePath (Z_nw ω) :=
  narrowWedge_mildShe_strict_positivity_of_barriers.{u} hα hT hJ lam hZ_nw
    (fun t x ↦ (narrowWedge_nonneg_ae hJ hα hT lam hZ_nw).mono fun _ hω ↦ hω t x)
    (fun {_ _ _ _} hτ hJ' {_ _ _ _ _} hu₀ _ hU hZ' hL4 hE hdom s x ↦
      (mildSheRandomInit_lower_barrier_comparison.{u} hJ' hα hτ.le lam hu₀ hU hZ' hL4 hE
        hdom).mono fun _ hω hωE ↦ hω hωE s x)
    (fun {_ _ _ _} hτ hJ' {_ _} hu₀ hu₀_nn hu₀_pos hU ↦
      wholeLine_mildShe_strict_positivity.{u} hα hτ hJ' hu₀ hu₀_nn hu₀_pos hU)

/-- **Canonical-Space Whole-Line Mild SHE Existence with Mueller Strict Positivity**: for any
$\alpha > 0$, $\lambda \in \mathbb{R}$, $T > 0$, and nonnegative nontrivial sub-exponential initial
datum `z₀`, there exists a canonical `[Nontrivial]` space-time white-noise probability space
carrying a whole-line mild SHE solution `Z` that is almost surely strictly positive on
$(0, T] \times \mathbb{R}$. -/
theorem exists_canonical_wholeLine_mildShe_strict_positivity.{u}
    (α lam T : ℝ) (hα : 0 < α) (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀_sub : HasSubexpGrowth z₀)
    (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x) (hz₀_pos : ∃ x₀ : ℝ, 0 < z₀ x₀) :
    ∃ (Ω : Type u) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ T W J ∧
      IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z ∧
      ∀ᵐ ω ∂μ, IsStrictPositivePath (restrictContinuousToPos T (Z ω)) := by
  obtain ⟨Ω, hnt, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{u} T
  obtain ⟨Z, hZ, _⟩ := exists_isWholeLineMildSheSolution hT.le hJ hα lam hz₀_sub
  exact ⟨Ω, hnt, mΩ, μ, ℱ, W, J, Z, hJ, hZ,
    wholeLine_mildShe_strict_positivity.{u} hα hT hJ hz₀_sub hz₀_nn hz₀_pos hZ⟩

/-- **Canonical-Space Narrow-Wedge Mild SHE Existence with Mueller Strict Positivity**: for any
$\alpha > 0$, $\lambda \in \mathbb{R}$, and $T > 0$, there exists a canonical `[Nontrivial]`
space-time white-noise probability space carrying a narrow-wedge mild SHE solution `Z_nw` that is
almost surely strictly positive on $(0, T] \times \mathbb{R}$. -/
theorem exists_canonical_narrowWedge_mildShe_strict_positivity.{u}
    (α lam T : ℝ) (hα : 0 < α) (hT : 0 < T) :
    ∃ (Ω : Type u) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ T W J ∧
      IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw ∧
      ∀ᵐ ω ∂μ, IsStrictPositivePath (Z_nw ω) := by
  obtain ⟨Ω, hnt, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{u} T
  obtain ⟨Z_nw, hZ_nw, _⟩ := exists_isNarrowWedgeMildSheSolution hα hT hJ lam
  exact ⟨Ω, hnt, mΩ, μ, ℱ, W, J, Z_nw, hJ, hZ_nw,
    narrowWedge_mildShe_strict_positivity.{u} hα hT hJ lam hZ_nw⟩

end MuellerStrictPositivity

/-! ### Non-Vacuity and Sharpness Examples under Standard Lean Axioms -/

section StandardAxiomsWitnesses

/-- **Non-Vacuity Example (Unit Coupling, Compactly Supported Bump)**: under standard Lean axioms,
on the canonical `[Nontrivial]` space-time white-noise probability space at
$\alpha = T = \lambda = 1$, the compactly supported bump
$z_0 = \mathrm{trapezoidBump}\,0\,1\,(1/2)$ (which vanishes outside $(-1, 1)$ yet equals $1$ at
$0$) admits a whole-line mild SHE solution `Z` that is almost surely strictly positive on
$(0, 1] \times \mathbb{R}$. -/
theorem exists_wholeLine_mildShe_strict_positivity_unit_coupling_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (z₀ : C(ℝ, ℝ)) (Z : Ω → C(Icc (0 : ℝ) 1, C(ℝ, ℝ))),
      HasSubexpGrowth z₀ ∧ (∀ x : ℝ, 0 ≤ z₀ x) ∧ (∃ x₀ : ℝ, 0 < z₀ x₀) ∧ (∃ x₁ : ℝ, z₀ x₁ = 0) ∧
      IsLineWalshIntegralFor μ ℱ 1 W J ∧
      IsWholeLineMildSheSolution μ ℱ 1 J 1 1 z₀ Z ∧
      ∀ᵐ ω ∂μ, IsStrictPositivePath (restrictContinuousToPos 1 (Z ω)) := by
  let z₀ : C(ℝ, ℝ) := trapezoidBump 0 1 (1 / 2)
  have hz₀_sub : HasSubexpGrowth z₀ := hasSubexpGrowth_trapezoidBump 0 1 (1 / 2)
  have hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x := trapezoidBump_nonneg 0 1 (1 / 2)
  have hz₀_pos : ∃ x₀ : ℝ, 0 < z₀ x₀ := ⟨0, by
    rw [show z₀ 0 = 1 from trapezoidBump_eq_one_of_abs_le (by norm_num) (by norm_num)]
    exact zero_lt_one⟩
  have hz₀_zero : ∃ x₁ : ℝ, z₀ x₁ = 0 := ⟨2, trapezoidBump_eq_zero_of_abs_ge (by norm_num)⟩
  obtain ⟨Ω, hnt, mΩ, μ, ℱ, W, J, Z, hJ, hZ, hpos⟩ :=
    exists_canonical_wholeLine_mildShe_strict_positivity.{0} 1 1 1 zero_lt_one zero_lt_one
      hz₀_sub hz₀_nn hz₀_pos
  exact ⟨Ω, hnt, mΩ, μ, ℱ, W, J, z₀, Z, hz₀_sub, hz₀_nn, hz₀_pos, hz₀_zero, hJ, hZ, hpos⟩

/-- **Non-Vacuity Example (Unit Coupling, Narrow Wedge)**: under standard Lean axioms, on the
canonical `[Nontrivial]` space-time white-noise probability space at $\alpha = T = \lambda = 1$,
there exists a narrow-wedge mild SHE solution `Z_nw` that is almost surely strictly positive on
$(0, 1] \times \mathbb{R}$. -/
theorem exists_narrowWedge_mildShe_strict_positivity_unit_coupling_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z_nw : Ω → C(Ioc (0 : ℝ) 1, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ 1 W J ∧
      IsNarrowWedgeMildSheSolution μ ℱ 1 J 1 1 Z_nw ∧
      ∀ᵐ ω ∂μ, IsStrictPositivePath (Z_nw ω) :=
  exists_canonical_narrowWedge_mildShe_strict_positivity.{0} 1 1 1 zero_lt_one zero_lt_one

/-- **Sharpness Example (Nonnegativity Required for Strict Positivity)**: under standard Lean
axioms, relaxing the nonnegativity hypothesis `∀ x, 0 ≤ z₀ x` to $z_0 \equiv -1$ breaks strict
positivity on $(0, T] \times \mathbb{R}$ for every sample path $\omega \in \Omega$, because path
continuity at $t = 0$ forces $Z(\omega, t, 0) < 0$ for all sufficiently small $t \in (0, T]$. -/
theorem not_wholeLine_strict_positivity_of_neg_init
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} (hT : 0 < T) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (lam : ℝ)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam (ContinuousMap.const ℝ (-1)) Z) :
    ¬ (∀ᵐ ω ∂μ, IsStrictPositivePath (restrictContinuousToPos T (Z ω))) := by
  have hprob : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  intro hpos
  obtain ⟨ω, hω⟩ := hpos.exists
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hcont : Continuous (fun t : Icc (0 : ℝ) T ↦ Z ω t 0) :=
    (continuous_eval_const (0 : ℝ)).comp (Z ω).continuous
  have hval0 : Z ω ⟨0, h0⟩ 0 = -1 := by
    rw [hZ.init h0 ω 0, ContinuousMap.const_apply]
  have hneg_nhds : ∀ᶠ t : Icc (0 : ℝ) T in 𝓝 ⟨0, h0⟩, Z ω t 0 < 0 :=
    hcont.continuousAt.eventually (Iio_mem_nhds (by linarith : Z ω ⟨0, h0⟩ 0 < 0))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hneg_nhds
  let s : ℝ := min T (δ / 2)
  have hs_pos : 0 < s := lt_min hT (half_pos hδ_pos)
  have hs_le : s ≤ T := min_le_left _ _
  have hs_lt : dist (⟨s, ⟨hs_pos.le, hs_le⟩⟩ : Icc (0 : ℝ) T) ⟨0, h0⟩ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hlt0 : Z ω ⟨s, ⟨hs_pos.le, hs_le⟩⟩ 0 < 0 := hδ hs_lt
  have hgt0 : 0 < Z ω ⟨s, ⟨hs_pos.le, hs_le⟩⟩ 0 := by
    simpa only [restrictContinuousToPos_apply] using hω.1 ⟨s, hs_pos, hs_le⟩ 0
  linarith

end StandardAxiomsWitnesses

end PaperLib.ProbabilityTheory.SheCore
