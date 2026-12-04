/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.DualHaar
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.QuotientOperator

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemFourierInversion
import TauCeti.MeasureTheory.Measure.Count.Topology
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags

/-!
# Distributional Poisson Summation on Hausdorff Locally Compact Abelian Groups

This module establishes the **Distributional Poisson Summation Theorem** on arbitrary Hausdorff
locally compact abelian groups `G` and closed subgroups `k ≤ G`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a Hausdorff locally compact abelian Borel group `G`, a closed subgroup `k ≤ G`, a Haar
measure `μG` on `G`, and a regular Haar measure `μk` on `k` determining the unique Weil quotient
Haar measure `μQ` on `G ⧸ k` (`IsWeilQuotientMeasure μG μk μQ`, realized by
`weilQuotientMeasure hk μG μk`), the fiber-averaging operator
`quotientAverageCLM hk μk : LCASchwartzBruhatSpace G →L[ℂ] LCASchwartzBruhatSpace (G ⧸ k)`
satisfies:
1. Continuity, `ℂ`-linearity, pointwise fiber-integral evaluation
   `quotientAverageCLM hk μk ϕ (x : G ⧸ k) = ∫ h : k, ϕ (h.1 * x) ∂μk`, everywhere fiber
   integrability, surjectivity onto `LCASchwartzBruhatSpace (G ⧸ k)` without second countability,
   and both the open-map and topological-quotient-map properties when `G` is second-countable.
2. The Fourier–Weil identities on `LCASchwartzBruhatSpace G`:
   `pontryaginFourier μQ (quotientAverageCLM hk μk ϕ) ψ = pontryaginFourier μG ϕ (e ψ).1`
   and
   `pontryaginFourierPos μQ (quotientAverageCLM hk μk ϕ) ψ = pontryaginFourierPos μG ϕ (e ψ).1`,
   where `e := quotientDualContinuousMulEquiv k : PontryaginDual (G ⧸ k) ≃ₜ* k^⊥`.
3. The **Distributional Poisson Summation Formulas** on `PontryaginDual.dualAnnihilator k` against
   `annihilatorDualHaarMeasure hk μQ` and on `PontryaginDual (G ⧸ k)` against `dualHaarMeasure μQ`,
   in both the conjugate and positive character conventions, together with an explicit
   non-degenerate realization on `Multiplicative ℝ` modulo
   `Subgroup.zpowers (Multiplicative.ofAdd 1)`.

## Main results

* `PaperLib.SchwartzBruhat.quotientAverageCLM_apply_mk`: pointwise fiber-integral evaluation of
  `quotientAverageCLM`.
* `PaperLib.SchwartzBruhat.quotientAverageCLM_pontryaginFourier` and
  `PaperLib.SchwartzBruhat.quotientAverageCLM_pontryaginFourierPos`: Fourier–Weil identities on
  `LCASchwartzBruhatSpace G` in conjugate and positive character conventions.
* `PaperLib.SchwartzBruhat.poissonSummation_quotient`,
  `PaperLib.SchwartzBruhat.poissonSummationPos_quotient`,
  `PaperLib.SchwartzBruhat.poissonSummation_quotient_fiber`, and
  `PaperLib.SchwartzBruhat.poissonSummationPos_quotient_fiber`: distributional Poisson summation
  formulas over `PontryaginDual (G ⧸ k)`.
* `PaperLib.SchwartzBruhat.poissonSummation`,
  `PaperLib.SchwartzBruhat.poissonSummationPos`,
  `PaperLib.SchwartzBruhat.poissonSummation_fiber`, and
  `PaperLib.SchwartzBruhat.poissonSummationPos_fiber`: distributional Poisson summation formulas
  over `PontryaginDual.dualAnnihilator k`.
* `PaperLib.SchwartzBruhat.distributionalPoissonSummation_theorem`: packaged existence and
  uniqueness of the Weil quotient measure together with fiber integrability, both Poisson summation
  identities, surjectivity, and second-countable open/quotient mapping properties.
* `PaperLib.SchwartzBruhat.poissonSummation_real_quotient_zpowers`: concrete non-degenerate
  realization on `Multiplicative ℝ ⧸ Subgroup.zpowers (Multiplicative.ofAdd 1)` with Gaussian
  test function `x ↦ exp (-x ^ 2)`.

## References

* [N. Bourbaki, *Topological vector spaces. Chapters 1--5*][bourbaki1987] (1987), Springer-Verlag,
  Berlin, Chapters II–III, doi:10.1007/978-3-642-61715-7, ISBN 3-540-13627-4, MR910295.
* [W. Rudin, *Functional analysis*][rudin1991] (1991), New York, NY: McGraw-Hill, Chapters 6–7,
  ISBN 0-07-054236-8, Zbl 0867.46001.
* [L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*][hormander2003] (2003), Springer, Berlin, Chapter 7,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.
* [D. L. Cohn, *Measure Theory*][cohn2013measure] (2013), Birkhäuser Advanced Texts Basler
  Lehrbücher, Chapter 9, doi:10.1007/978-1-4614-6956-8, ISBN 9781461469551.

## Tags

distributional Poisson summation, Schwartz–Bruhat space, Weil quotient measure, Pontryagin duality,
locally compact abelian group
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology SchwartzBruhat
open scoped ENNReal NNReal Pointwise

namespace PaperLib.SchwartzBruhat

/-! ### 1. Fourier–Weil identities on `LCASchwartzBruhatSpace G` -/

section FourierWeil

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Pointwise evaluation of `quotientAverageCLM` at a coset `(x : G ⧸ k)` as a `k`-fiber
integral. -/
theorem quotientAverageCLM_apply_mk {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsHaarMeasure] (ϕ : LCASchwartzBruhatSpace G) (x : G) :
    quotientAverageCLM hk μk ϕ (x : G ⧸ k) = ∫ h : k, ϕ (h.1 * x) ∂μk := by
  rw [quotientAverageCLM_apply, quotientAverage_mk]

/-- **Fourier–Weil identity on `LCASchwartzBruhatSpace G` (positive character convention)**: for any
Weil quotient measure `μQ` of `(μG, μk)` on `G ⧸ k`, the positive Fourier transform of
`quotientAverageCLM hk μk ϕ` at `ψ : PontryaginDual (G ⧸ k)` equals the positive Fourier transform
of `ϕ` at `(quotientDualContinuousMulEquiv k ψ).1`. -/
theorem quotientAverageCLM_pontryaginFourierPos {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μk : Measure k} [μk.IsHaarMeasure]
    {μQ : Measure (G ⧸ k)} (hW : IsWeilQuotientMeasure μG μk μQ)
    (ϕ : LCASchwartzBruhatSpace G) (ψ : PontryaginDual (G ⧸ k)) :
    pontryaginFourierPos μQ (quotientAverageCLM hk μk ϕ) ψ =
      pontryaginFourierPos μG ϕ (quotientDualContinuousMulEquiv k ψ).1 := by
  have hcoe : (⇑(quotientAverageCLM hk μk ϕ) : G ⧸ k → ℂ) = quotientAverage μk ϕ :=
    funext fun q ↦ quotientAverageCLM_apply hk μk ϕ q
  rw [hcoe]
  exact hW.pontryaginFourierPos_quotientAverage hk ϕ.continuous (ϕ.integrable μG)
    ϕ.exists_sigmaCompact_support ψ

/-- **Fourier–Weil identity on `LCASchwartzBruhatSpace G` (conjugate character convention)**: for
any Weil quotient measure `μQ` of `(μG, μk)` on `G ⧸ k`, the conjugate Fourier transform of
`quotientAverageCLM hk μk ϕ` at `ψ : PontryaginDual (G ⧸ k)` equals the conjugate Fourier
transform of `ϕ` at `(quotientDualContinuousMulEquiv k ψ).1`. -/
theorem quotientAverageCLM_pontryaginFourier {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μk : Measure k} [μk.IsHaarMeasure]
    {μQ : Measure (G ⧸ k)} (hW : IsWeilQuotientMeasure μG μk μQ)
    (ϕ : LCASchwartzBruhatSpace G) (ψ : PontryaginDual (G ⧸ k)) :
    pontryaginFourier μQ (quotientAverageCLM hk μk ϕ) ψ =
      pontryaginFourier μG ϕ (quotientDualContinuousMulEquiv k ψ).1 := by
  have hcoe : (⇑(quotientAverageCLM hk μk ϕ) : G ⧸ k → ℂ) = quotientAverage μk ϕ :=
    funext fun q ↦ quotientAverageCLM_apply hk μk ϕ q
  rw [hcoe]
  exact hW.pontryaginFourier_quotientAverage hk ϕ.continuous (ϕ.integrable μG)
    ϕ.exists_sigmaCompact_support ψ

end FourierWeil

/-! ### 2. Distributional Poisson Summation Formulas -/

section PoissonSummation

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Distributional Poisson Summation on `PontryaginDual (G ⧸ k)` (conjugate character
convention)**: for a Weil quotient measure `μQ` on `G ⧸ k`,
`quotientAverageCLM hk μk ϕ (x : G ⧸ k) = ∫ ψ, pontryaginFourier μG ϕ (e ψ).1 * (ψ x : ℂ) ∂ν`.
-/
theorem poissonSummation_quotient {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μk : Measure k} [μk.IsHaarMeasure]
    {μQ : Measure (G ⧸ k)} [μQ.IsHaarMeasure] (hW : IsWeilQuotientMeasure μG μk μQ)
    (ϕ : LCASchwartzBruhatSpace G) (x : G) :
    quotientAverageCLM hk μk ϕ (x : G ⧸ k) =
      ∫ ψ : PontryaginDual (G ⧸ k),
        pontryaginFourier μG ϕ (quotientDualContinuousMulEquiv k ψ).1 * (ψ (x : G ⧸ k) : ℂ)
          ∂dualHaarMeasure μQ := by
  have _ : T2Space (G ⧸ k) := inferInstance
  have hinv := pontryaginFourier_inversion μQ (quotientAverageCLM hk μk ϕ) (x : G ⧸ k)
  have hfw : (fun ψ : PontryaginDual (G ⧸ k) ↦
        pontryaginFourier μQ (quotientAverageCLM hk μk ϕ) ψ * (ψ (x : G ⧸ k) : ℂ)) =
      fun ψ ↦ pontryaginFourier μG ϕ (quotientDualContinuousMulEquiv k ψ).1 *
        (ψ (x : G ⧸ k) : ℂ) :=
    funext fun ψ ↦ by rw [quotientAverageCLM_pontryaginFourier hk hW ϕ ψ]
  rw [hfw] at hinv
  exact hinv.symm

/-- **Distributional Poisson Summation on `PontryaginDual (G ⧸ k)` (positive character
convention)**: `quotientAverageCLM hk μk ϕ (x : G ⧸ k)` equals
`∫ ψ, pontryaginFourierPos μG ϕ (e ψ).1 * star (ψ x : ℂ) ∂dualHaarMeasure μQ`. -/
theorem poissonSummationPos_quotient {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μk : Measure k} [μk.IsHaarMeasure]
    {μQ : Measure (G ⧸ k)} [μQ.IsHaarMeasure] (hW : IsWeilQuotientMeasure μG μk μQ)
    (ϕ : LCASchwartzBruhatSpace G) (x : G) :
    quotientAverageCLM hk μk ϕ (x : G ⧸ k) =
      ∫ ψ : PontryaginDual (G ⧸ k),
        pontryaginFourierPos μG ϕ (quotientDualContinuousMulEquiv k ψ).1 *
          star (ψ (x : G ⧸ k) : ℂ) ∂dualHaarMeasure μQ := by
  have _ : T2Space (G ⧸ k) := inferInstance
  have hinv := pontryaginFourierPos_inversion μQ (quotientAverageCLM hk μk ϕ) (x : G ⧸ k)
  have hfw : (fun ψ : PontryaginDual (G ⧸ k) ↦
        pontryaginFourierPos μQ (quotientAverageCLM hk μk ϕ) ψ *
          star (ψ (x : G ⧸ k) : ℂ)) =
      fun ψ ↦ pontryaginFourierPos μG ϕ (quotientDualContinuousMulEquiv k ψ).1 *
        star (ψ (x : G ⧸ k) : ℂ) :=
    funext fun ψ ↦ by rw [quotientAverageCLM_pontryaginFourierPos hk hW ϕ ψ]
  rw [hfw] at hinv
  exact hinv.symm

/-- **Distributional Poisson Summation on `k^⊥` (conjugate character convention)**: for any Weil
quotient measure `μQ` of `(μG, μk)`, `quotientAverageCLM hk μk ϕ (x : G ⧸ k)` equals
`∫ χ : k^⊥, pontryaginFourier μG ϕ χ.1 * (χ.1 x : ℂ) ∂annihilatorDualHaarMeasure hk μQ`. -/
theorem poissonSummation {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    [MeasurableSpace (PontryaginDual.dualAnnihilator k)]
    [BorelSpace (PontryaginDual.dualAnnihilator k)]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μk : Measure k} [μk.IsHaarMeasure]
    {μQ : Measure (G ⧸ k)} [μQ.IsHaarMeasure] (hW : IsWeilQuotientMeasure μG μk μQ)
    (ϕ : LCASchwartzBruhatSpace G) (x : G) :
    quotientAverageCLM hk μk ϕ (x : G ⧸ k) =
      ∫ χ : PontryaginDual.dualAnnihilator k,
        pontryaginFourier μG ϕ χ.1 * (χ.1 x : ℂ) ∂annihilatorDualHaarMeasure hk μQ := by
  have _ : T2Space (G ⧸ k) := inferInstance
  rw [integral_annihilatorDualHaarMeasure hk μQ]
  simpa only [quotientDualContinuousMulEquiv_apply_apply] using
    poissonSummation_quotient hk hW ϕ x

/-- **Distributional Poisson Summation on `k^⊥` (positive character convention)**: for any Weil
quotient measure `μQ` of `(μG, μk)`, `quotientAverageCLM hk μk ϕ (x : G ⧸ k)` equals
`∫ χ : k^⊥, pontryaginFourierPos μG ϕ χ.1 * star (χ.1 x : ℂ) ∂annihilatorDualHaarMeasure hk μQ`.
-/
theorem poissonSummationPos {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    [MeasurableSpace (PontryaginDual.dualAnnihilator k)]
    [BorelSpace (PontryaginDual.dualAnnihilator k)]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μk : Measure k} [μk.IsHaarMeasure]
    {μQ : Measure (G ⧸ k)} [μQ.IsHaarMeasure] (hW : IsWeilQuotientMeasure μG μk μQ)
    (ϕ : LCASchwartzBruhatSpace G) (x : G) :
    quotientAverageCLM hk μk ϕ (x : G ⧸ k) =
      ∫ χ : PontryaginDual.dualAnnihilator k,
        pontryaginFourierPos μG ϕ χ.1 * star (χ.1 x : ℂ) ∂annihilatorDualHaarMeasure hk μQ := by
  have _ : T2Space (G ⧸ k) := inferInstance
  rw [integral_annihilatorDualHaarMeasure hk μQ]
  simpa only [quotientDualContinuousMulEquiv_apply_apply] using
    poissonSummationPos_quotient hk hW ϕ x

/-- **Fiber-integral form of Distributional Poisson Summation on `k^⊥` (conjugate convention)**:
`∫ h : k, ϕ (h.1 * x) ∂μk = ∫ χ : k^⊥, pontryaginFourier μG ϕ χ.1 * (χ.1 x : ℂ) ∂μ_{k^⊥}`. -/
theorem poissonSummation_fiber {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    [MeasurableSpace (PontryaginDual.dualAnnihilator k)]
    [BorelSpace (PontryaginDual.dualAnnihilator k)]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μk : Measure k} [μk.IsHaarMeasure]
    {μQ : Measure (G ⧸ k)} [μQ.IsHaarMeasure] (hW : IsWeilQuotientMeasure μG μk μQ)
    (ϕ : LCASchwartzBruhatSpace G) (x : G) :
    ∫ h : k, ϕ (h.1 * x) ∂μk =
      ∫ χ : PontryaginDual.dualAnnihilator k,
        pontryaginFourier μG ϕ χ.1 * (χ.1 x : ℂ) ∂annihilatorDualHaarMeasure hk μQ := by
  rw [← quotientAverageCLM_apply_mk hk μk ϕ x]
  exact poissonSummation hk hW ϕ x

/-- **Fiber-integral form of Distributional Poisson Summation on `k^⊥` (positive convention)**:
`∫ h : k, ϕ (h.1 * x) ∂μk = ∫ χ : k^⊥, pontryaginFourierPos μG ϕ χ.1 * star (χ.1 x : ℂ) ∂μ_{k^⊥}`.
-/
theorem poissonSummationPos_fiber {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    [MeasurableSpace (PontryaginDual.dualAnnihilator k)]
    [BorelSpace (PontryaginDual.dualAnnihilator k)]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μk : Measure k} [μk.IsHaarMeasure]
    {μQ : Measure (G ⧸ k)} [μQ.IsHaarMeasure] (hW : IsWeilQuotientMeasure μG μk μQ)
    (ϕ : LCASchwartzBruhatSpace G) (x : G) :
    ∫ h : k, ϕ (h.1 * x) ∂μk =
      ∫ χ : PontryaginDual.dualAnnihilator k,
        pontryaginFourierPos μG ϕ χ.1 * star (χ.1 x : ℂ) ∂annihilatorDualHaarMeasure hk μQ := by
  rw [← quotientAverageCLM_apply_mk hk μk ϕ x]
  exact poissonSummationPos hk hW ϕ x

/-- **Fiber-integral form of Distributional Poisson Summation on `PontryaginDual (G ⧸ k)`
(conjugate convention)**. -/
theorem poissonSummation_quotient_fiber {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μk : Measure k} [μk.IsHaarMeasure]
    {μQ : Measure (G ⧸ k)} [μQ.IsHaarMeasure] (hW : IsWeilQuotientMeasure μG μk μQ)
    (ϕ : LCASchwartzBruhatSpace G) (x : G) :
    ∫ h : k, ϕ (h.1 * x) ∂μk =
      ∫ ψ : PontryaginDual (G ⧸ k),
        pontryaginFourier μG ϕ (quotientDualContinuousMulEquiv k ψ).1 * (ψ (x : G ⧸ k) : ℂ)
          ∂dualHaarMeasure μQ := by
  rw [← quotientAverageCLM_apply_mk hk μk ϕ x]
  exact poissonSummation_quotient hk hW ϕ x

/-- **Fiber-integral form of Distributional Poisson Summation on `PontryaginDual (G ⧸ k)`
(positive convention)**. -/
theorem poissonSummationPos_quotient_fiber {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μk : Measure k} [μk.IsHaarMeasure]
    {μQ : Measure (G ⧸ k)} [μQ.IsHaarMeasure] (hW : IsWeilQuotientMeasure μG μk μQ)
    (ϕ : LCASchwartzBruhatSpace G) (x : G) :
    ∫ h : k, ϕ (h.1 * x) ∂μk =
      ∫ ψ : PontryaginDual (G ⧸ k),
        pontryaginFourierPos μG ϕ (quotientDualContinuousMulEquiv k ψ).1 *
          star (ψ (x : G ⧸ k) : ℂ) ∂dualHaarMeasure μQ := by
  rw [← quotientAverageCLM_apply_mk hk μk ϕ x]
  exact poissonSummationPos_quotient hk hW ϕ x

/-- **Distributional Poisson Summation Theorem**: packages the existence and uniqueness of the
Weil quotient Haar measure `μQ` on `G ⧸ k` associated to `(μG, μk)` (for regular `μk`), the
associated continuous `ℂ`-linear fiber-averaging operator
`Φ_k = quotientAverageCLM hk μk : LCASchwartzBruhatSpace G →L[ℂ] LCASchwartzBruhatSpace (G ⧸ k)`,
everywhere fiber integrability and pointwise fiber evaluation, the conjugate- and
positive-convention Poisson summation formulas on `k^⊥` with respect to
`annihilatorDualHaarMeasure hk μQ`, surjectivity without second countability, and the open-map and
topological-quotient-map properties under `[SecondCountableTopology G]`. -/
theorem distributionalPoissonSummation_theorem {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    [MeasurableSpace (PontryaginDual.dualAnnihilator k)]
    [BorelSpace (PontryaginDual.dualAnnihilator k)]
    (μG : Measure G) [μG.IsHaarMeasure]
    (μk : Measure k) [μk.IsHaarMeasure] [μk.Regular] :
    ∃! μQ : Measure (G ⧸ k),
      IsWeilQuotientMeasure μG μk μQ ∧
      (∀ (ϕ : LCASchwartzBruhatSpace G) (x : G),
        Integrable (fun h : k ↦ ϕ (h.1 * x)) μk ∧
        quotientAverageCLM hk μk ϕ (x : G ⧸ k) = ∫ h : k, ϕ (h.1 * x) ∂μk) ∧
      (∀ [μQ.IsHaarMeasure] (ϕ : LCASchwartzBruhatSpace G) (x : G),
        quotientAverageCLM hk μk ϕ (x : G ⧸ k) =
          ∫ χ : PontryaginDual.dualAnnihilator k,
            pontryaginFourier μG ϕ χ.1 * (χ.1 x : ℂ) ∂annihilatorDualHaarMeasure hk μQ ∧
        quotientAverageCLM hk μk ϕ (x : G ⧸ k) =
          ∫ χ : PontryaginDual.dualAnnihilator k,
            pontryaginFourierPos μG ϕ χ.1 * star (χ.1 x : ℂ)
              ∂annihilatorDualHaarMeasure hk μQ) ∧
      Function.Surjective (quotientAverageCLM hk μk) ∧
      (SecondCountableTopology G →
        IsOpenMap (quotientAverageCLM hk μk) ∧
        Topology.IsQuotientMap (quotientAverageCLM hk μk)) := by
  have hW := weilQuotientMeasure_spec hk μG μk
  have _ : (weilQuotientMeasure hk μG μk).IsHaarMeasure := hW.1
  refine ⟨weilQuotientMeasure hk μG μk, ⟨hW, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ϕ x
    exact ⟨quotientAverage_integrable_fiber hk μk ϕ x, quotientAverageCLM_apply_mk hk μk ϕ x⟩
  · intro _ ϕ x
    exact ⟨poissonSummation hk hW ϕ x, poissonSummationPos hk hW ϕ x⟩
  · exact quotientAverageCLM_surjective hk μk
  · intro _
    exact ⟨quotientAverageCLM_isOpenMap hk μk, quotientAverageCLM_isQuotientMap hk μk⟩
  · rintro μQ ⟨hW', -, -, -, -⟩
    exact hW'.eq_weilQuotientMeasure hk

end PoissonSummation

/-! ### 3. Concrete Non-Degenerate Realization on `Multiplicative ℝ ⧸ ℤ` -/

section ConcreteRealization

private lemma zpowers_one_real_eq_toSubgroup :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)) =
      (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup := by
  ext x
  change x ∈ (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)) : Set (Multiplicative ℝ)) ↔
    x.toAdd ∈ AddSubgroup.zmultiples (1 : ℝ)
  rw [← ofAdd_image_zmultiples_eq_zpowers_ofAdd, Set.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
    fun hx ↦ ⟨x.toAdd, hx, ofAdd_toAdd x⟩⟩

private lemma discrete_zpowers_one_real :
    DiscreteTopology (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) := by
  let e : (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup ≃ₜ
      Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)) :=
    { toFun := fun x ↦ ⟨x.1, zpowers_one_real_eq_toSubgroup.symm ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, zpowers_one_real_eq_toSubgroup ▸ y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have _ : DiscreteTopology (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup :=
    (AddSubgroup.zmultiples (1 : ℝ)).toSubgroupContinuousMulEquiv.toHomeomorph.discreteTopology
  exact e.discreteTopology

private lemma isClosed_zpowers_one_real :
    IsClosed (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)) : Set (Multiplicative ℝ)) := by
  have hcl : IsClosed (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) := by
    refine (AddSubgroup.zmultiples (1 : ℝ)).isClosed_of_isDiscrete ?_
    rw [SetLike.isDiscrete_iff_discreteTopology]
    infer_instance
  rw [zpowers_one_real_eq_toSubgroup]
  exact hcl.preimage continuous_toAdd

private lemma isHaarMeasure_map_ofAdd_real :
    (Measure.map Multiplicative.ofAdd (volume : Measure ℝ)).IsHaarMeasure := by
  let μG : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
  have _ : μG.IsMulLeftInvariant := ⟨fun g ↦ by
    have hcomm : (g * ·) ∘ (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) =
        Multiplicative.ofAdd ∘ (g.toAdd + ·) := funext fun x ↦ rfl
    rw [Measure.map_map (continuous_const_mul g).measurable continuous_ofAdd.measurable, hcomm,
      ← Measure.map_map continuous_ofAdd.measurable (continuous_const_add g.toAdd).measurable,
      map_add_left_eq_self]⟩
  have _ : IsFiniteMeasureOnCompacts μG := ⟨fun K hK ↦ by
    let eH : ℝ ≃ₜ Multiplicative ℝ :=
      { toFun := Multiplicative.ofAdd
        invFun := Multiplicative.toAdd
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_ofAdd
        continuous_invFun := continuous_toAdd }
    dsimp only [μG]
    rw [Measure.map_apply continuous_ofAdd.measurable hK.measurableSet]
    exact (eH.isCompact_preimage.mpr hK).measure_lt_top⟩
  have _ : μG.IsOpenPosMeasure := ⟨fun U hU ⟨x, hx⟩ ↦ by
    rw [Measure.map_apply continuous_ofAdd.measurable hU.measurableSet]
    exact (hU.preimage continuous_ofAdd).measure_ne_zero volume ⟨x.toAdd, hx⟩⟩
  exact {}

private def realToMulEquiv :
    Multiplicative ℝ ≃ₜ* Multiplicative (ElemLieModel 1 0 0 PUnit.{1}) where
  toFun g := Multiplicative.ofAdd
    (((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ g.toAdd), 0, 0, PUnit.unit)
  invFun y := Multiplicative.ofAdd (y.toAdd.1 0)
  left_inv g := by apply Multiplicative.toAdd.injective; simp
  right_inv y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    rcases y.toAdd with ⟨x, t, z, a⟩
    refine Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (Subsingleton.elim _ _)))
    · ext i
      simp [Fin.eq_zero i]
    · funext i
      exact i.elim0
  map_mul' g₁ g₂ := by
    apply Multiplicative.toAdd.injective
    ext i <;> simp
  continuous_toFun := by
    refine continuous_ofAdd.comp ?_
    exact ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_toAdd)).prodMk
      (continuous_const.prodMk (continuous_const.prodMk continuous_const))
  continuous_invFun := continuous_ofAdd.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (continuous_fst.comp continuous_toAdd))

private noncomputable def realGaussianSchwartzBruhat : LCASchwartzBruhatSpace (Multiplicative ℝ) :=
  (LCASchwartzBruhatSpace.elemEquiv realToMulEquiv) elemGaussianSchwartz

private lemma realGaussianSchwartzBruhat_apply (x : ℝ) :
    realGaussianSchwartzBruhat (Multiplicative.ofAdd x) = Complex.exp (-x ^ 2) := by
  dsimp only [realGaussianSchwartzBruhat]
  rw [LCASchwartzBruhatSpace.elemEquiv_apply]
  have hnorm : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ : Fin 1 ↦ x)‖ = |x| := by
    rw [EuclideanSpace.norm_eq]
    simp [Finset.univ_unique, Fin.default_eq_zero, Real.sqrt_sq_eq_abs]
  rw [elemGaussianSchwartz_apply]
  have htoAdd : (realToMulEquiv (Multiplicative.ofAdd x)).toAdd =
      (((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ x), 0, 0, PUnit.unit) := by
    simp [realToMulEquiv]
  rw [htoAdd]
  simp only [and_self, ↓reduceIte, hnorm]
  rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]

/-- **Concrete non-degenerate realization on `ℝ / ℤ`**: on `G := Multiplicative ℝ` with the
non-compact, non-open discrete lattice `k := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)) ≅ ℤ`
(quotient `G ⧸ k ≅ UnitAddCircle`), Lebesgue Haar measure on `G` and counting Haar measure on `k`
satisfy every hypothesis of `distributionalPoissonSummation_theorem`, and the Gaussian test function
`ϕ(eˣ) = exp(-x²)` achieves a nonzero quotient fiber average at `1 ∈ G ⧸ k` matching the dual
Fourier–Poisson integral on `k^⊥`. -/
theorem poissonSummation_real_quotient_zpowers :
    let G := Multiplicative ℝ
    let k : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
    let μG : Measure G := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
    let μk : Measure k := Measure.count
    ∃ (hk : IsClosed (k : Set G)) (_ : μG.IsHaarMeasure) (_ : μk.IsHaarMeasure)
      (_ : μk.Regular),
      (∀ [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
         [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
         [MeasurableSpace (PontryaginDual.dualAnnihilator k)]
         [BorelSpace (PontryaginDual.dualAnnihilator k)],
        ∃ (μQ : Measure (G ⧸ k)) (_ : μQ.IsHaarMeasure) (ϕ : LCASchwartzBruhatSpace G),
          IsWeilQuotientMeasure μG μk μQ ∧
          quotientAverageCLM hk μk ϕ (1 : G ⧸ k) ≠ 0 ∧
          quotientAverageCLM hk μk ϕ (1 : G ⧸ k) = ∫ h : k, ϕ (h.1 * 1) ∂μk ∧
          quotientAverageCLM hk μk ϕ (1 : G ⧸ k) =
            ∫ χ : PontryaginDual.dualAnnihilator k,
              pontryaginFourier μG ϕ χ.1 * (χ.1 (1 : G) : ℂ)
                ∂annihilatorDualHaarMeasure hk μQ ∧
          quotientAverageCLM hk μk ϕ (1 : G ⧸ k) =
            ∫ χ : PontryaginDual.dualAnnihilator k,
              pontryaginFourierPos μG ϕ χ.1 * star (χ.1 (1 : G) : ℂ)
                ∂annihilatorDualHaarMeasure hk μQ) ∧
      SecondCountableTopology G ∧
      IsOpenMap (quotientAverageCLM hk μk) ∧
      Topology.IsQuotientMap (quotientAverageCLM hk μk) := by
  -- Step 1: Verify closedness, Haar measure, and regularity hypotheses on `(G, k)`.
  let G := Multiplicative ℝ
  let k : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  have hk : IsClosed (k : Set G) := isClosed_zpowers_one_real
  have _ : DiscreteTopology k := discrete_zpowers_one_real
  have _ : SecondCountableTopology G := inferInstance
  have _ : SigmaCompactSpace k := inferInstance
  have _ : SecondCountableTopology k := inferInstance
  let μG : Measure G := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
  have hμG : μG.IsHaarMeasure := isHaarMeasure_map_ofAdd_real
  let μk : Measure k := Measure.count
  have hμk : μk.IsHaarMeasure := inferInstance
  have hμk_reg : μk.Regular := inferInstance
  refine ⟨hk, hμG, hμk, hμk_reg, ?_, inferInstance,
    quotientAverageCLM_isOpenMap hk μk, quotientAverageCLM_isQuotientMap hk μk⟩
  -- Step 2: Construct the Weil quotient measure `μQ` and Gaussian test function.
  intro _ _ _ _ _ _
  let μQ := weilQuotientMeasure hk μG μk
  have hW := weilQuotientMeasure_spec hk μG μk
  have _ : μQ.IsHaarMeasure := hW.1
  refine ⟨μQ, hW.1, realGaussianSchwartzBruhat, hW, ?_, ?_, ?_, ?_⟩
  -- Step 3: Prove positivity of the quotient fiber average at `1` and Poisson summation.
  · have hfib : quotientAverageCLM hk μk realGaussianSchwartzBruhat (1 : G ⧸ k) =
        ∫ h : k, realGaussianSchwartzBruhat (h.1 * 1) ∂μk :=
      quotientAverageCLM_apply_mk hk μk realGaussianSchwartzBruhat (1 : G)
    rw [hfib]
    have hint := quotientAverage_integrable_fiber hk μk realGaussianSchwartzBruhat (1 : G)
    have hre : (∫ h : k, realGaussianSchwartzBruhat (h.1 * 1) ∂μk).re =
        ∫ h : k, (realGaussianSchwartzBruhat (h.1 * 1)).re ∂μk :=
      (Complex.reCLM.integral_comp_comm hint).symm
    have hre_val (h : k) :
        (realGaussianSchwartzBruhat (h.1 * 1)).re = Real.exp (-h.1.toAdd ^ 2) := by
      have hh : h.1 * (1 : G) = Multiplicative.ofAdd h.1.toAdd := by rw [mul_one, ofAdd_toAdd]
      rw [hh, realGaussianSchwartzBruhat_apply, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    have hpos : 0 < ∫ h : k, Real.exp (-h.1.toAdd ^ 2) ∂μk := by
      have hint_re : Integrable (fun h : k ↦ Real.exp (-h.1.toAdd ^ 2)) μk := by
        simpa only [← hre_val, Complex.reCLM_apply] using Complex.reCLM.integrable_comp hint
      rw [← setIntegral_univ]
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun h ↦ (Real.exp_pos _).le) hint_re.integrableOn).mpr ?_
      have hsub : ({(1 : k)} : Set k) ⊆ Function.support (fun h : k ↦ Real.exp (-h.1.toAdd ^ 2)) ∩
          Set.univ := by
        intro h hh
        rw [Set.mem_singleton_iff.mp hh]
        exact ⟨ne_of_gt (Real.exp_pos _), Set.mem_univ _⟩
      exact lt_of_lt_of_le (by simp [μk]) (measure_mono hsub)
    intro h0
    have h0re : (∫ h : k, realGaussianSchwartzBruhat (h.1 * 1) ∂μk).re = 0 := by
      rw [h0]; rfl
    rw [hre] at h0re
    simp_rw [hre_val] at h0re
    exact hpos.ne' h0re
  · exact quotientAverageCLM_apply_mk hk μk realGaussianSchwartzBruhat (1 : G)
  · exact poissonSummation hk hW realGaussianSchwartzBruhat (1 : G)
  · exact poissonSummationPos hk hW realGaussianSchwartzBruhat (1 : G)

private example :
    let G := Multiplicative ℝ
    let k : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
    let _ : MeasurableSpace (G ⧸ k) := borel _
    have _ : BorelSpace (G ⧸ k) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (G ⧸ k)) := borel _
    have _ : BorelSpace (PontryaginDual (G ⧸ k)) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual.dualAnnihilator k) := borel _
    have _ : BorelSpace (PontryaginDual.dualAnnihilator k) := ⟨rfl⟩
    ∃ μQ : Measure (G ⧸ k), IsWeilQuotientMeasure
      (Measure.map Multiplicative.ofAdd (volume : Measure ℝ))
      (Measure.count : Measure k) μQ := by
  let G := Multiplicative ℝ
  let k : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  let _ : MeasurableSpace (G ⧸ k) := borel _
  have _ : BorelSpace (G ⧸ k) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (G ⧸ k)) := borel _
  have _ : BorelSpace (PontryaginDual (G ⧸ k)) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual.dualAnnihilator k) := borel _
  have _ : BorelSpace (PontryaginDual.dualAnnihilator k) := ⟨rfl⟩
  obtain ⟨hk, hμG, hμk, hμk_reg, hall, _⟩ := poissonSummation_real_quotient_zpowers
  obtain ⟨μQ, _, _, hW, _⟩ := hall
  exact ⟨μQ, hW⟩

end ConcreteRealization

end PaperLib.SchwartzBruhat
