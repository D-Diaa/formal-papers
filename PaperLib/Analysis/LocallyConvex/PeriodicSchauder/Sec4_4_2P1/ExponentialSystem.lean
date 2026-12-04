/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.CompactSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.DiscreteSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.ModulatedGroup
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.QuotientMeasure
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.SmoothPeriodic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exponential System, Isotypic Subspaces, and Special Case $G = \mathbb{R}_{>0}$

This module develops the exponential-system Schauder basis on the compact quotient
Bruhat–Schwartz space $S(G / \gamma^{\mathbb{Z}})$, proves the normalized quotient Haar integral
representation of Fourier coefficients, constructs the $\omega$-isotypic closed subspaces and their
continuous projections and topological isomorphisms with $C^\infty(\mathrm{AddCircle}\;L,
\mathbb{C})$, and specializes to the positive real line $G = \mathbb{R}_{>0}$ with $\chi = 1$,
bridging the quotient topology directly to Euler derivatives $(t\partial_t)^k$.

## Main declarations

* **Exponential system on $S(G / \gamma^{\mathbb{Z}})$**:
  - `expSystemElem`, `expSystemElem_apply_mk`: the exponential-system characters as elements of
    `CompactSchwartz (G ⧸ gammaSubgroup γ)`.
  - `quotientFourierCLE`, `quotientFourierCLE_apply`: topological linear isomorphism
    `CompactSchwartz (G ⧸ gammaSubgroup γ) ≃L[ℂ] DiscreteSchwartz (gammaPerp γ)`.
  - `expSystemCoeff`, `expSystemCoeff_eq_compactFourierCoeff`: quotient Haar integral formula for
    the exponential-system coefficients with normalization
    $(\log |\gamma| \cdot \mu_1(G^1))^{-1}$.
  - `hasSum_expSystemElem_smul`, `unique_expSystem_expansion`,
    `isDiscreteMultiplier_seminorm_expSystemElem`, `summable_norm_expSystemCoeff_mul_seminorm`,
    `expSystemAbsSeminorm`, `le_expSystemAbsSeminorm`, `continuous_expSystemAbsSeminorm`:
    unconditional and absolute Schauder basis of $S(G / \gamma^{\mathbb{Z}})$ and seminorm
    domination.
* **$\omega$-isotypic closed subspaces and continuous projections**:
  - `isotypicSubspace`, `mem_isotypicSubspace_iff`, `mem_isotypicSubspace_iff_fourierCoeff`,
    `isClosed_isotypicSubspace`, `expSystemElem_mem_isotypicSubspace`.
  - `isotypicProjCLM`, `isotypicProjCLM_mem`, `isotypicProjCLM_eq_self_of_mem`,
    `isotypicProjCLM_idempotent`, `isotypicProjCLM_apply_integral`.
  - `hasSum_expSystemElem_of_mem_isotypicSubspace`, `isotypicSubspaceCLE`,
    `isotypicSubspaceCLE_expSystemElem`: isomorphism of the $\omega$-isotypic subspace with
    `SmoothPeriodic (Real.log (normVal mod γ))`.
* **Special case $G = \mathbb{R}_{>0}$, $\chi = 1$**:
  - `posRealQuotEquivAddCircle`, `posRealQuotSchwartzCLE`, `posRealQuotSchwartzCLE_expSystemElem`,
    `expSystemChar_posReal_one_eq_posRealExpChar`,
    `derivSeminorm_posRealQuotSchwartzCLE_eq_eulerSupSeminorm`,
    `pow_mul_eulerSupSeminorm_zero_le_expSystemElem`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace LocallyConvex.PeriodicSchauder

/-! ### Exponential System and Absolute Schauder Basis on $S(G / \gamma^{\mathbb{Z}})$ -/

section ExponentialSystem

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The `(χ, m)` exponential-system character viewed as an element of
`CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
def expSystemElem (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) (m : ℤ) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ) :=
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  CompactSchwartz.charElem (expSystemQuotChar mod γ hγ χ m)

/-- Evaluation of `expSystemElem` on a coset `(x : G ⧸ gammaSubgroup γ)`. -/
@[simp]
theorem expSystemElem_apply_mk (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] {γ : G}
    (hγ : 1 < normVal mod γ) (χ : PontryaginDual G) (m : ℤ) (x : G) :
    expSystemElem mod hγ χ m (x : G ⧸ gammaSubgroup γ) =
      (expSystemChar mod γ hγ χ m x : ℂ) := by
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  rw [expSystemElem, CompactSchwartz.charElem_apply, expSystemQuotChar_mk]

/-- Topological linear isomorphism
`CompactSchwartz (G ⧸ gammaSubgroup γ) ≃L[ℂ] DiscreteSchwartz (gammaPerp γ)` identifying the
quotient Bruhat–Schwartz space with rapidly decaying functions on the annihilator `(γ^ℤ)⊥`. -/
def quotientFourierCLE (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] {γ : G} (hγ : 1 < normVal mod γ) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    CompactSchwartz (G ⧸ gammaSubgroup γ) ≃L[ℂ] DiscreteSchwartz (gammaPerp γ) :=
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  compactFourierCLE.trans (CompactSchwartz.discreteSchwartzCongrCLE (quotientDualEquivGammaPerp γ))

/-- Evaluation of `quotientFourierCLE` at `ψ : gammaPerp γ`. -/
@[simp]
theorem quotientFourierCLE_apply (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] {γ : G}
    (hγ : 1 < normVal mod γ)
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ))
    (ψ : gammaPerp γ) :
    quotientFourierCLE mod hγ φ ψ =
      let _ := borelSpace_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
      compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ)
        ((quotientDualEquivGammaPerp γ).symm ψ) := by
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ; rfl

/-- Normalized quotient Haar integral formula for the `(χ, m)` Fourier coefficient:
`B⁻¹ * ∫ q, φ q * star (expSystemQuotChar mod γ hγ χ m q) ∂quotientHaarMeasure`
where `B = log (normVal mod γ) * μ₁.real Set.univ`. -/
def expSystemCoeff (mod : G →ₜ* ℝ≥0ˣ)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) (m : ℤ) (φ : G ⧸ gammaSubgroup γ → ℂ) : ℂ :=
  (((Real.log (normVal mod γ) * μ₁.real Set.univ)⁻¹ : ℝ) : ℂ) *
    ∫ q : G ⧸ gammaSubgroup γ, φ q * star (expSystemQuotChar mod γ hγ χ m q : ℂ)
      ∂(quotientHaarMeasure mod τ hτ μ₁ γ)

/-- `expSystemCoeff` equals the probability-Haar Fourier coefficient
`compactFourierCoeff φ (expSystemQuotChar mod γ hγ χ m)`. -/
theorem expSystemCoeff_eq_compactFourierCoeff (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) (m : ℤ) (φ : G ⧸ gammaSubgroup γ → ℂ) :
    let _ := borelSpace_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    expSystemCoeff mod τ hτ μ₁ hγ χ m φ =
      compactFourierCoeff φ (expSystemQuotChar mod γ hγ χ m) := by
  let _ := borelSpace_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  dsimp only
  rw [compactFourierCoeff_def, ← real_smul_quotientHaarMeasure_eq_haarProb mod τ hτ μ₁ hγ,
    integral_smul_measure, ENNReal.toReal_ofReal (by
      have hB : 0 < Real.log (normVal mod γ) * μ₁.real Set.univ :=
        mul_pos (Real.log_pos hγ)
          (ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top μ₁ Set.univ))
      exact (inv_pos.mpr hB).le),
    Complex.real_smul, expSystemCoeff]

/-- **Unconditional Schauder basis of $S(G / \gamma^{\mathbb{Z}})$**: every
`φ : CompactSchwartz (G ⧸ gammaSubgroup γ)` is the unconditional sum of its exponential-system
expansion indexed by `PontryaginDual (normOneSubgroup mod) × ℤ`. -/
theorem hasSum_expSystemElem_smul (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    {γ : G} (hγ : 1 < normVal mod γ)
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ)) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    HasSum (fun p : PontryaginDual (normOneSubgroup mod) × ℤ ↦
      compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ)
        (expSystemQuotChar mod γ hγ (χLift p.1) p.2) •
        expSystemElem mod hγ (χLift p.1) p.2) φ := by
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  exact ((quotientDualParamEquiv mod τ hτ χLift hχ hγ).hasSum_iff).mpr
    (CompactSchwartz.hasSum_charElem_smul φ)

/-- **Uniqueness of the exponential-system expansion**: if `∑' (ω, m), c ω m • e_{ω, m} = φ`
unconditionally in `CompactSchwartz (G ⧸ gammaSubgroup γ)`, then `c ω m` equals the Fourier
coefficient `compactFourierCoeff φ (expSystemQuotChar mod γ hγ (χLift ω) m)`. -/
theorem unique_expSystem_expansion (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    {γ : G} (hγ : 1 < normVal mod γ)
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ))
    (c : PontryaginDual (normOneSubgroup mod) → ℤ → ℂ)
    (hsum : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
            let _ := borelSpace_gammaQuotient mod hγ
            HasSum (fun p : PontryaginDual (normOneSubgroup mod) × ℤ ↦
              c p.1 p.2 • expSystemElem mod hγ (χLift p.1) p.2) φ)
    (ω : PontryaginDual (normOneSubgroup mod)) (m : ℤ) :
    let _ := borelSpace_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    c ω m = compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ)
      (expSystemQuotChar mod γ hγ (χLift ω) m) := by
  classical
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  let η : PontryaginDual (G ⧸ gammaSubgroup γ) := expSystemQuotChar mod γ hγ (χLift ω) m
  let ev : CompactSchwartz (G ⧸ gammaSubgroup γ) →L[ℂ] ℂ :=
    (DiscreteSchwartz.coordCLM η).comp compactFourierCLE.toContinuousLinearMap
  have hev := ev.hasSum hsum
  have hev_elem : ∀ p : PontryaginDual (normOneSubgroup mod) × ℤ,
      ev (c p.1 p.2 • expSystemElem mod hγ (χLift p.1) p.2) =
        c p.1 p.2 * DiscreteSchwartz.delta (expSystemQuotChar mod γ hγ (χLift p.1) p.2) η :=
    fun p ↦ by
      rw [map_smul, smul_eq_mul]
      change c p.1 p.2 * compactFourierCLE (CompactSchwartz.charElem _) η = _
      rw [CompactSchwartz.compactFourierCLE_charElem]
  have hval : ev (c ω m • expSystemElem mod hγ (χLift ω) m) = c ω m := by
    rw [hev_elem (ω, m), DiscreteSchwartz.delta_apply]; simp [η]
  have hsingle : HasSum (fun p : PontryaginDual (normOneSubgroup mod) × ℤ ↦
      ev (c p.1 p.2 • expSystemElem mod hγ (χLift p.1) p.2)) (c ω m) := by
    rw [← hval]
    refine hasSum_single (ω, m) fun p hp ↦ ?_
    rw [hev_elem p, DiscreteSchwartz.delta_apply]
    have hne : expSystemQuotChar mod γ hγ (χLift p.1) p.2 ≠ η := fun hEq ↦
      hp ((quotientDualParamEquiv mod τ hτ χLift hχ hγ).injective hEq)
    simp [Ne.symm hne]
  exact hsingle.unique hev

/-- **Seminorm-on-basis multiplier theorem on `(γ^ℤ)⊥`**: for every continuous
`ℂ`-seminorm `q` on `CompactSchwartz (G ⧸ gammaSubgroup γ)`, the function
`ψ ↦ q (charElem ((quotientDualEquivGammaPerp γ).symm ψ))` lies in `O_M((γ^ℤ)⊥)`. -/
theorem isDiscreteMultiplier_seminorm_expSystemElem (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    {γ : G} (hγ : 1 < normVal mod γ)
    {q : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ
         Seminorm ℂ (CompactSchwartz (G ⧸ gammaSubgroup γ))}
    (hq : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
          let _ := borelSpace_gammaQuotient mod hγ; Continuous q) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    IsDiscreteMultiplier (fun ψ : gammaPerp γ ↦
      (q (CompactSchwartz.charElem ((quotientDualEquivGammaPerp γ).symm ψ)) : ℂ)) := by
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  let qD : Seminorm ℂ (DiscreteSchwartz (gammaPerp γ)) :=
    q.comp (quotientFourierCLE mod hγ).symm.toLinearMap
  have hqD : Continuous qD := hq.comp (quotientFourierCLE mod hγ).symm.continuous
  have hmul := isDiscreteMultiplier_seminorm_delta hqD
  have hfun : (fun ψ : gammaPerp γ ↦ (qD (DiscreteSchwartz.delta ψ) : ℂ)) =
      fun ψ : gammaPerp γ ↦
        (q (CompactSchwartz.charElem ((quotientDualEquivGammaPerp γ).symm ψ)) : ℂ) := by
    funext ψ
    have hdelta : (quotientFourierCLE mod hγ).symm (DiscreteSchwartz.delta ψ) =
        CompactSchwartz.charElem ((quotientDualEquivGammaPerp γ).symm ψ) := by
      apply (quotientFourierCLE mod hγ).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      refine DiscreteSchwartz.ext_of_forall fun ψ' ↦ ?_
      classical
      rw [DiscreteSchwartz.delta_apply, quotientFourierCLE_apply]
      dsimp only
      change (if ψ' = ψ then 1 else 0) =
        compactFourierCLE (CompactSchwartz.charElem ((quotientDualEquivGammaPerp γ).symm ψ))
          ((quotientDualEquivGammaPerp γ).symm ψ')
      rw [CompactSchwartz.compactFourierCLE_charElem, DiscreteSchwartz.delta_apply]
      simp [(quotientDualEquivGammaPerp γ).symm.injective.eq_iff]
    exact congrArg (fun x ↦ (q x : ℂ)) hdelta
  rwa [← hfun]

/-- **Absolute Schauder basis of $S(G / \gamma^{\mathbb{Z}})$**: for every
continuous `ℂ`-seminorm `q` and every `φ : CompactSchwartz (G ⧸ gammaSubgroup γ)`, the series
`∑' (ω, m), ‖compactFourierCoeff φ (expSystemQuotChar mod γ hγ (χLift ω) m)‖ * q (e_{ω, m})`
is summable. -/
theorem summable_norm_expSystemCoeff_mul_seminorm (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    {γ : G} (hγ : 1 < normVal mod γ)
    {q : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ
         Seminorm ℂ (CompactSchwartz (G ⧸ gammaSubgroup γ))}
    (hq : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
          let _ := borelSpace_gammaQuotient mod hγ; Continuous q)
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ)) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    Summable (fun p : PontryaginDual (normOneSubgroup mod) × ℤ ↦
      ‖compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ)
        (expSystemQuotChar mod γ hγ (χLift p.1) p.2)‖ *
        q (expSystemElem mod hγ (χLift p.1) p.2)) := by
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  exact ((quotientDualParamEquiv mod τ hτ χLift hχ hγ).summable_iff).mpr
    (CompactSchwartz.summable_norm_compactFourierCoeff_mul_seminorm hq φ)

/-- The absolute exponential-system majorant seminorm on `CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
def expSystemAbsSeminorm (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] {γ : G} (hγ : 1 < normVal mod γ)
    (q : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ
         Seminorm ℂ (CompactSchwartz (G ⧸ gammaSubgroup γ)))
    (hq : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
          let _ := borelSpace_gammaQuotient mod hγ; Continuous q) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    Seminorm ℂ (CompactSchwartz (G ⧸ gammaSubgroup γ)) :=
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  CompactSchwartz.compactAbsSeminorm q hq

/-- Series formula for `expSystemAbsSeminorm` in the `(ω, m)` exponential-system coordinates. -/
theorem expSystemAbsSeminorm_apply (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    {γ : G} (hγ : 1 < normVal mod γ)
    (q : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ
         Seminorm ℂ (CompactSchwartz (G ⧸ gammaSubgroup γ)))
    (hq : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
          let _ := borelSpace_gammaQuotient mod hγ; Continuous q)
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ)) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    expSystemAbsSeminorm mod hγ q hq φ =
      ∑' p : PontryaginDual (normOneSubgroup mod) × ℤ,
        ‖compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ)
          (expSystemQuotChar mod γ hγ (χLift p.1) p.2)‖ *
          q (expSystemElem mod hγ (χLift p.1) p.2) := by
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  rw [expSystemAbsSeminorm, CompactSchwartz.compactAbsSeminorm_apply]
  exact ((quotientDualParamEquiv mod τ hτ χLift hχ hγ).tsum_eq fun η ↦
    ‖compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η‖ * q (CompactSchwartz.charElem η)).symm

/-- Every continuous seminorm `q` on `CompactSchwartz (G ⧸ gammaSubgroup γ)` is dominated by
`expSystemAbsSeminorm mod hγ q hq`. -/
theorem le_expSystemAbsSeminorm (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    {γ : G} (hγ : 1 < normVal mod γ)
    (q : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ
         Seminorm ℂ (CompactSchwartz (G ⧸ gammaSubgroup γ)))
    (hq : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
          let _ := borelSpace_gammaQuotient mod hγ; Continuous q) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    q ≤ expSystemAbsSeminorm mod hγ q hq := by
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  exact CompactSchwartz.le_compactAbsSeminorm q hq

/-- `expSystemAbsSeminorm mod hγ q hq` is continuous on `CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
theorem continuous_expSystemAbsSeminorm (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    {γ : G} (hγ : 1 < normVal mod γ)
    (q : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ
         Seminorm ℂ (CompactSchwartz (G ⧸ gammaSubgroup γ)))
    (hq : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
          let _ := borelSpace_gammaQuotient mod hγ; Continuous q) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    Continuous (expSystemAbsSeminorm mod hγ q hq) := by
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  exact CompactSchwartz.continuous_compactAbsSeminorm q hq

end ExponentialSystem

/-! ### $\omega$-Isotypic Closed Subspaces, Continuous Projections, and `SmoothPeriodic` Iso -/

section IsotypicSubspace

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Auxiliary lemma: `quotientDualEquivGammaPerp γ (expSystemQuotChar mod γ hγ χ m)` equals
`expSystemChar mod γ hγ χ m` as a `PontryaginDual G`. -/
private lemma coe_quotientDualEquivGammaPerp_expSystemQuotChar (mod : G →ₜ* ℝ≥0ˣ) {γ : G}
    (hγ : 1 < normVal mod γ) (χ : PontryaginDual G) (m : ℤ) :
    (quotientDualEquivGammaPerp γ (expSystemQuotChar mod γ hγ χ m) : PontryaginDual G) =
      expSystemChar mod γ hγ χ m :=
  PontryaginDual.ext fun x ↦ by
    rw [quotientDualEquivGammaPerp_apply, expSystemQuotChar_mk]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Auxiliary lemma: `expSystemQuotChar mod γ hγ χ m = expSystemQuotChar mod γ hγ χ 0 *
(expSystemQuotChar mod γ hγ 1 1) ^ m`. -/
private lemma expSystemQuotChar_eq_mul_zpow (mod : G →ₜ* ℝ≥0ˣ) {γ : G}
    (hγ : 1 < normVal mod γ) (χ : PontryaginDual G) (m : ℤ) :
    expSystemQuotChar mod γ hγ χ m =
      expSystemQuotChar mod γ hγ χ 0 * (expSystemQuotChar mod γ hγ 1 1) ^ m := by
  have hlog : 0 < Real.log (normVal mod γ) := Real.log_pos hγ
  have ht0_1 : t0Char mod γ hγ 1 = 0 :=
    (t0Char_unique mod γ hγ 1 (t₀ := 0) ⟨le_rfl, div_pos (by positivity) hlog⟩ (by simp)).symm
  have hzpow_eval : ∀ (η : PontryaginDual (G ⧸ gammaSubgroup γ)) (k : ℤ)
      (q : G ⧸ gammaSubgroup γ), (η ^ k) q = (η q) ^ k := fun η k q ↦ by
    have hnat : ∀ n : ℕ, (η ^ n) q = (η q) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, PontryaginDual.mul_apply, ih]
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      rw [zpow_negSucc, zpow_negSucc, PontryaginDual.inv_apply, hnat (n + 1)]
  apply PontryaginDual.ext; intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [PontryaginDual.mul_apply, hzpow_eval, expSystemQuotChar_mk,
    expSystemQuotChar_mk, expSystemQuotChar_mk]
  change (χ * PontryaginDual.map mod (posRealChar (-(t0Char mod γ hγ χ) +
      2 * Real.pi * m / Real.log (normVal mod γ)))) x =
    (χ * PontryaginDual.map mod (posRealChar (-(t0Char mod γ hγ χ) +
      2 * Real.pi * (0 : ℤ) / Real.log (normVal mod γ)))) x *
    ((1 * PontryaginDual.map mod (posRealChar (-(t0Char mod γ hγ 1) +
      2 * Real.pi * (1 : ℤ) / Real.log (normVal mod γ)))) x) ^ m
  simp only [ht0_1, neg_zero, zero_add, Int.cast_zero, mul_zero, zero_div, add_zero,
    Int.cast_one, mul_one, one_mul, PontryaginDual.mul_apply, PontryaginDual.map_apply,
    posRealChar_apply]
  rw [← Circle.exp_zsmul, mul_assoc (χ x), ← Circle.exp_add]
  congr 2; rw [zsmul_eq_mul]; ring

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Auxiliary lemma: `wordLen` comparison between `S₀ = {ofAdd 1}` in `Multiplicative ℤ` and any
finite generating set `S` of `PontryaginDual (G ⧸ gammaSubgroup γ)`. -/
private lemma exists_wordLen_int_le_step (mod : G →ₜ* ℝ≥0ˣ)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (χ : PontryaginDual G)
    (S : Finset (PontryaginDual (G ⧸ gammaSubgroup γ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℤ, expSystemQuotChar mod γ hγ χ m ∈ fgSubgroup S →
      1 + (wordLen ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ))
        (Multiplicative.ofAdd m) : ℝ) ≤
        K * (1 + (wordLen S (expSystemQuotChar mod γ hγ χ m) : ℝ)) := by
  classical
  let η₀ := expSystemQuotChar mod γ hγ χ 0
  let ζ := expSystemQuotChar mod γ hγ 1 1
  have hζ_inj : Function.Injective (fun m : ℤ ↦ ζ ^ m) := fun m₁ m₂ h ↦ by
    let ω₀ := restrictNormOne mod χ
    let χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G :=
      fun ω ↦ if ω = ω₀ then χ else extendNormOneChar mod τ hτ ω
    have hχLift : ∀ ω, restrictNormOne mod (χLift ω) = ω := fun ω ↦ by
      dsimp only [χLift]; split_ifs with h0
      · exact h0.symm
      · exact restrictNormOne_extendNormOneChar mod τ hτ ω
    let e := quotientDualParamEquiv mod τ hτ χLift hχLift hγ
    have h1 : expSystemQuotChar mod γ hγ χ m₁ = expSystemQuotChar mod γ hγ χ m₂ := by
      rw [expSystemQuotChar_eq_mul_zpow mod hγ χ m₁, expSystemQuotChar_eq_mul_zpow mod hγ χ m₂]
      exact congrArg (η₀ * ·) h
    have h2 : e (ω₀, m₁) = e (ω₀, m₂) := by simpa [e, χLift] using h1
    exact congrArg Prod.snd (e.injective h2)
  let S' : Finset (PontryaginDual (G ⧸ gammaSubgroup γ)) := insert η₀ (insert ζ S)
  have hS_le : fgSubgroup S ≤ fgSubgroup S' :=
    fgSubgroup_mono (Finset.subset_insert _ _ |>.trans (Finset.subset_insert _ _))
  have hζ_le : fgSubgroup ({ζ} : Finset _) ≤ fgSubgroup S' :=
    fgSubgroup_mono (fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨C₁, hC₁_ge, hC₁⟩ := exists_one_add_wordLen_le_of_fgSubgroup_le hζ_le
  obtain ⟨C₂, _, hC₂⟩ := exists_wordLen_le_const_mul_of_fgSubgroup_le hS_le
  have hwl_ζ : ∀ m : ℤ, wordLen ({ζ} : Finset _) (ζ ^ m) = m.natAbs := fun m ↦ by
    let u : ({ζ} : Finset _) := ⟨ζ, Finset.mem_singleton_self _⟩
    have hu : ∀ s : ({ζ} : Finset _), s = u := fun s ↦ Subtype.ext (Finset.mem_singleton.mp s.2)
    apply le_antisymm
    · refine (wordLen_le_of_eq (fun _ ↦ m) ?_).trans_eq ?_
      · rw [Finset.prod_eq_single u (fun s _ hs ↦ absurd (hu s) hs)
          (fun h ↦ absurd (Finset.mem_univ u) h)]
      · rw [Finset.sum_eq_single u (fun s _ hs ↦ absurd (hu s) hs)
          (fun h ↦ absurd (Finset.mem_univ u) h)]
    · obtain ⟨c, hprod, hsum⟩ := exists_coeff_wordLen (S := ({ζ} : Finset _)) (γ := ζ ^ m)
        (Subgroup.zpow_mem _ (subset_fgSubgroup (Finset.mem_singleton_self _)) m)
      rw [Finset.prod_eq_single u (fun s _ hs ↦ absurd (hu s) hs)
        (fun h ↦ absurd (Finset.mem_univ u) h)] at hprod
      rw [Finset.sum_eq_single u (fun s _ hs ↦ absurd (hu s) hs)
        (fun h ↦ absurd (Finset.mem_univ u) h)] at hsum
      rw [← hsum, hζ_inj hprod]
  have hC₁_nn : 0 ≤ C₁ := by linarith
  refine ⟨C₁ * (2 + (C₂ : ℝ)), by positivity, fun m hmem ↦ ?_⟩
  have hζm_mem : ζ ^ m ∈ fgSubgroup ({ζ} : Finset _) :=
    Subgroup.zpow_mem _ (subset_fgSubgroup (Finset.mem_singleton_self _)) m
  have hη₀_mem : η₀ ∈ fgSubgroup S' := subset_fgSubgroup (Finset.mem_insert_self _ _)
  have hη₀_len : wordLen S' η₀ ≤ 1 := wordLen_mem_self (Finset.mem_insert_self _ _)
  have hζm_eq : ζ ^ m = η₀⁻¹ * expSystemQuotChar mod γ hγ χ m := by
    rw [expSystemQuotChar_eq_mul_zpow mod hγ χ m, inv_mul_cancel_left]
  have hwl_tri : wordLen S' (ζ ^ m) ≤ 1 + C₂ * wordLen S (expSystemQuotChar mod γ hγ χ m) := by
    calc wordLen S' (ζ ^ m)
        = wordLen S' (η₀⁻¹ * expSystemQuotChar mod γ hγ χ m) := by rw [hζm_eq]
      _ ≤ wordLen S' η₀⁻¹ + wordLen S' (expSystemQuotChar mod γ hγ χ m) :=
          wordLen_mul_le (Subgroup.inv_mem _ hη₀_mem) (hS_le hmem)
      _ = wordLen S' η₀ + wordLen S' (expSystemQuotChar mod γ hγ χ m) := by
          rw [wordLen_inv hη₀_mem]
      _ ≤ 1 + C₂ * wordLen S (expSystemQuotChar mod γ hγ χ m) :=
          Nat.add_le_add hη₀_len (hC₂ _ hmem)
  have htriR : (wordLen S' (ζ ^ m) : ℝ) ≤
      1 + (C₂ : ℝ) * (wordLen S (expSystemQuotChar mod γ hγ χ m) : ℝ) := by exact_mod_cast hwl_tri
  have hC₁_step := hC₁ (ζ ^ m) hζm_mem
  have hwS_nn : (0 : ℝ) ≤ (wordLen S (expSystemQuotChar mod γ hγ χ m) : ℝ) := Nat.cast_nonneg _
  have hC₂_nn : (0 : ℝ) ≤ (C₂ : ℝ) := Nat.cast_nonneg _
  rw [wordLen_singleton_one_int m, ← hwl_ζ m]
  calc 1 + (wordLen ({ζ} : Finset _) (ζ ^ m) : ℝ)
      ≤ C₁ * (1 + (wordLen S' (ζ ^ m) : ℝ)) := hC₁_step
    _ ≤ C₁ * (1 + (1 + (C₂ : ℝ) *
          (wordLen S (expSystemQuotChar mod γ hγ χ m) : ℝ))) := by nlinarith
    _ ≤ C₁ * (2 + (C₂ : ℝ)) *
          (1 + (wordLen S (expSystemQuotChar mod γ hγ χ m) : ℝ)) := by nlinarith

/-- The `ω`-isotypic (i.e. `normOneSubgroup mod`-homogeneous of weight `ω`) `ℂ`-submodule of
`CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
def isotypicSubspace (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] {γ : G} (hγ : 1 < normVal mod γ)
    (ω : PontryaginDual (normOneSubgroup mod)) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    Submodule ℂ (CompactSchwartz (G ⧸ gammaSubgroup γ)) :=
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  { carrier := {φ | ∀ (h : normOneSubgroup mod) (q : G ⧸ gammaSubgroup γ),
      φ (((h : G) : G ⧸ gammaSubgroup γ) * q) = (ω h : ℂ) * φ q}
    add_mem' := fun {φ₁ φ₂} h₁ h₂ h q ↦ by
      simp only [CompactSchwartz.coe_add, h₁ h q, h₂ h q, mul_add]
    zero_mem' := fun _ _ ↦ by simp
    smul_mem' := fun c {φ} hφ h q ↦ by
      simp only [CompactSchwartz.coe_smul, smul_eq_mul, hφ h q]; ring }

/-- Membership characterization for `isotypicSubspace`. -/
@[simp]
theorem mem_isotypicSubspace_iff (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] {γ : G}
    (hγ : 1 < normVal mod γ) (ω : PontryaginDual (normOneSubgroup mod))
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ)) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    φ ∈ isotypicSubspace mod hγ ω ↔
      ∀ (h : normOneSubgroup mod) (q : G ⧸ gammaSubgroup γ),
        φ (((h : G) : G ⧸ gammaSubgroup γ) * q) = (ω h : ℂ) * φ q :=
  Iff.rfl

/-- Fourier-side characterization of `isotypicSubspace mod hγ ω`: `φ` is `ω`-homogeneous if and
only if its Fourier coefficients vanish on all quotient characters whose restriction to
`normOneSubgroup mod` differs from `ω`. -/
theorem mem_isotypicSubspace_iff_fourierCoeff (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    {γ : G} (hγ : 1 < normVal mod γ) (ω : PontryaginDual (normOneSubgroup mod))
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ)) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    φ ∈ isotypicSubspace mod hγ ω ↔
      ∀ η : PontryaginDual (G ⧸ gammaSubgroup γ),
        restrictNormOne mod (quotientDualEquivGammaPerp γ η : PontryaginDual G) ≠ ω →
          compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η = 0 := by
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  constructor
  · intro hφ η hne
    have hex : ∃ h : normOneSubgroup mod, η ((h : G) : G ⧸ gammaSubgroup γ) ≠ ω h := by
      by_contra hall; push Not at hall
      exact hne (PontryaginDual.ext fun h ↦ by
        rw [restrictNormOne_apply, quotientDualEquivGammaPerp_apply]; exact hall h)
    obtain ⟨h, hh⟩ := hex
    have htr : CompactSchwartz.translateCLM ((h : G) : G ⧸ gammaSubgroup γ) φ = (ω h : ℂ) • φ :=
      CompactSchwartz.ext_of_forall fun q ↦ by
        rw [CompactSchwartz.translateCLM_apply, CompactSchwartz.coe_smul, smul_eq_mul]; exact hφ h q
    have hcoeff : (η ((h : G) : G ⧸ gammaSubgroup γ) : ℂ) *
        compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η =
        (ω h : ℂ) * compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η := by
      have h1 := CompactSchwartz.compactFourierCoeff_translateCLM
        ((h : G) : G ⧸ gammaSubgroup γ) φ η
      rw [htr] at h1
      have h2 : compactFourierCoeff (((ω h : ℂ) • φ : CompactSchwartz (G ⧸ gammaSubgroup γ)) :
          G ⧸ gammaSubgroup γ → ℂ) η =
          (ω h : ℂ) * compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η :=
        compactFourierCoeff_smul (ω h : ℂ) (φ : G ⧸ gammaSubgroup γ → ℂ) η
      exact h1.symm.trans h2
    have hsub : ((η ((h : G) : G ⧸ gammaSubgroup γ) : ℂ) - (ω h : ℂ)) *
        compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η = 0 := by linear_combination hcoeff
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun heq ↦ hh (Subtype.ext heq))
  · intro hvan h q
    have htr : CompactSchwartz.translateCLM ((h : G) : G ⧸ gammaSubgroup γ) φ = (ω h : ℂ) • φ := by
      apply compactFourierCLE.injective
      refine DiscreteSchwartz.ext_of_forall fun η ↦ ?_
      rw [compactFourierCLE_apply, CompactSchwartz.compactFourierCoeff_translateCLM,
        map_smul, DiscreteSchwartz.coe_smul, smul_eq_mul, compactFourierCLE_apply]
      by_cases heq : restrictNormOne mod (quotientDualEquivGammaPerp γ η : PontryaginDual G) = ω
      · have hηh : η ((h : G) : G ⧸ gammaSubgroup γ) = ω h := by
          have := DFunLike.congr_fun heq h
          rwa [restrictNormOne_apply, quotientDualEquivGammaPerp_apply] at this
        rw [hηh]
      · rw [hvan η heq, mul_zero, mul_zero]
    have hq := congrArg (fun ψ : CompactSchwartz (G ⧸ gammaSubgroup γ) ↦ ψ q) htr
    simpa only [CompactSchwartz.translateCLM_apply, CompactSchwartz.coe_smul, smul_eq_mul] using hq

/-- `isotypicSubspace mod hγ ω` is a closed subspace of `CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
theorem isClosed_isotypicSubspace (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    {γ : G} (hγ : 1 < normVal mod γ) (ω : PontryaginDual (normOneSubgroup mod)) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    IsClosed (isotypicSubspace mod hγ ω : Set (CompactSchwartz (G ⧸ gammaSubgroup γ))) := by
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  dsimp only
  have hset : (isotypicSubspace mod hγ ω : Set (CompactSchwartz (G ⧸ gammaSubgroup γ))) =
      ⋂ η : {η : PontryaginDual (G ⧸ gammaSubgroup γ) //
          restrictNormOne mod (quotientDualEquivGammaPerp γ η : PontryaginDual G) ≠ ω},
        ((DiscreteSchwartz.coordCLM η.1).comp compactFourierCLE.toContinuousLinearMap) ⁻¹' {0} := by
    ext φ
    simp only [SetLike.mem_coe, mem_iInter, mem_preimage, mem_singleton_iff, Subtype.forall]
    exact mem_isotypicSubspace_iff_fourierCoeff mod hγ ω φ
  rw [hset]
  exact isClosed_iInter fun η ↦ isClosed_singleton.preimage
    ((DiscreteSchwartz.coordCLM η.1).comp compactFourierCLE.toContinuousLinearMap).continuous

/-- Every exponential-system element `expSystemElem mod hγ χ m` belongs to the
`(restrictNormOne mod χ)`-isotypic subspace. -/
theorem expSystemElem_mem_isotypicSubspace (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    {γ : G} (hγ : 1 < normVal mod γ) (χ : PontryaginDual G) (m : ℤ) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    expSystemElem mod hγ χ m ∈ isotypicSubspace mod hγ (restrictNormOne mod χ) := by
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  dsimp only
  intro h q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change expSystemElem mod hγ χ m (((h : G) * x : G) : G ⧸ gammaSubgroup γ) =
    (restrictNormOne mod χ h : ℂ) * expSystemElem mod hγ χ m (x : G ⧸ gammaSubgroup γ)
  rw [expSystemElem_apply_mk, expSystemElem_apply_mk, map_mul, Circle.coe_mul]
  have hh : expSystemChar mod γ hγ χ m (h : G) = restrictNormOne mod χ h := by
    rw [← restrictNormOne_expSystemChar mod γ hγ χ m, restrictNormOne_apply]
  rw [hh]

/-- Indicator multiplier on `PontryaginDual (G ⧸ gammaSubgroup γ)` selecting characters whose
restriction to `normOneSubgroup mod` equals `ω`. -/
def isotypicIndicator (mod : G →ₜ* ℝ≥0ˣ) (γ : G)
    (ω : PontryaginDual (normOneSubgroup mod))
    (η : PontryaginDual (G ⧸ gammaSubgroup γ)) : ℂ := by
  classical
  exact if restrictNormOne mod (quotientDualEquivGammaPerp γ η : PontryaginDual G) = ω then 1
    else 0

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- `isotypicIndicator mod γ ω` is bounded by `1`, hence belongs to `O_M((G / γ^ℤ)^)`. -/
theorem isDiscreteMultiplier_isotypicIndicator (mod : G →ₜ* ℝ≥0ˣ) (γ : G)
    (ω : PontryaginDual (normOneSubgroup mod)) :
    IsDiscreteMultiplier (isotypicIndicator mod γ ω) :=
  isDiscreteMultiplier_iff_polyGrowth.mpr fun S ↦
    ⟨0, 1, fun η _ ↦ by classical rw [pow_zero, mul_one, isotypicIndicator]; split_ifs <;> simp⟩

/-- Continuous linear `ω`-isotypic projection on `CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
def isotypicProjCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] {γ : G} (hγ : 1 < normVal mod γ)
    (ω : PontryaginDual (normOneSubgroup mod)) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    CompactSchwartz (G ⧸ gammaSubgroup γ) →L[ℂ] CompactSchwartz (G ⧸ gammaSubgroup γ) :=
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  compactFourierCLE.symm.toContinuousLinearMap.comp <|
    (mulByMultiplierCLM (isDiscreteMultiplier_isotypicIndicator mod γ ω)).comp
      compactFourierCLE.toContinuousLinearMap

/-- Fourier coefficient formula for `isotypicProjCLM`. -/
theorem compactFourierCoeff_isotypicProjCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    {γ : G} (hγ : 1 < normVal mod γ) (ω : PontryaginDual (normOneSubgroup mod))
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ))
    (η : PontryaginDual (G ⧸ gammaSubgroup γ)) :
    let _ := borelSpace_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    compactFourierCoeff (isotypicProjCLM mod hγ ω φ : G ⧸ gammaSubgroup γ → ℂ) η =
      isotypicIndicator mod γ ω η * compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η := by
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  change compactFourierCLE (isotypicProjCLM mod hγ ω φ) η = _
  simp only [isotypicProjCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, mulByMultiplierCLM_apply, compactFourierCLE_apply]

/-- `isotypicProjCLM mod hγ ω φ` always lands in `isotypicSubspace mod hγ ω`. -/
theorem isotypicProjCLM_mem (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    {γ : G} (hγ : 1 < normVal mod γ) (ω : PontryaginDual (normOneSubgroup mod))
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ)) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    isotypicProjCLM mod hγ ω φ ∈ isotypicSubspace mod hγ ω := by
  classical
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  exact (mem_isotypicSubspace_iff_fourierCoeff mod hγ ω (isotypicProjCLM mod hγ ω φ)).mpr
    fun η hne ↦ by rw [compactFourierCoeff_isotypicProjCLM, isotypicIndicator]; simp [hne]

/-- `isotypicProjCLM mod hγ ω` fixes every element of `isotypicSubspace mod hγ ω`. -/
theorem isotypicProjCLM_eq_self_of_mem (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    {γ : G} (hγ : 1 < normVal mod γ) (ω : PontryaginDual (normOneSubgroup mod))
    {φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ)}
    (hφ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
          let _ := borelSpace_gammaQuotient mod hγ; φ ∈ isotypicSubspace mod hγ ω) :
    isotypicProjCLM mod hγ ω φ = φ := by
  classical
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  apply compactFourierCLE.injective
  refine DiscreteSchwartz.ext_of_forall fun η ↦ ?_
  rw [compactFourierCLE_apply, compactFourierCoeff_isotypicProjCLM, compactFourierCLE_apply,
    isotypicIndicator]
  split_ifs with heq
  · rw [one_mul]
  · rw [zero_mul, ((mem_isotypicSubspace_iff_fourierCoeff mod hγ ω φ).mp hφ) η heq]

/-- `isotypicProjCLM mod hγ ω` is idempotent. -/
theorem isotypicProjCLM_idempotent (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    {γ : G} (hγ : 1 < normVal mod γ) (ω : PontryaginDual (normOneSubgroup mod))
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ)) :
    isotypicProjCLM mod hγ ω (isotypicProjCLM mod hγ ω φ) = isotypicProjCLM mod hγ ω φ :=
  isotypicProjCLM_eq_self_of_mem mod hγ ω (isotypicProjCLM_mem mod hγ ω φ)

/-- **Integral representation of the isotypic projection**: `isotypicProjCLM mod hγ ω φ` is given
pointwise by averaging `star (ω h) * φ (h * q)` over the compact norm-one subgroup
`normOneSubgroup mod` against any Haar measure `μ₁`. -/
theorem isotypicProjCLM_apply_integral (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {γ : G} (hγ : 1 < normVal mod γ) (ω : PontryaginDual (normOneSubgroup mod))
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ))
    (q : G ⧸ gammaSubgroup γ) :
    isotypicProjCLM mod hγ ω φ q =
      (μ₁.real Set.univ)⁻¹ •
        ∫ h : normOneSubgroup mod,
          star (ω h : ℂ) * φ (((h : G) : G ⧸ gammaSubgroup γ) * q) ∂μ₁ := by
  classical
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  have hprob : (μ₁ Set.univ)⁻¹ • μ₁ = TauCeti.haarProb (normOneSubgroup mod) := by
    have hfin : μ₁ Set.univ ≠ ⊤ := measure_ne_top μ₁ Set.univ
    have hne0 : μ₁ Set.univ ≠ 0 := NeZero.ne _
    have : ((μ₁ Set.univ)⁻¹ • μ₁).IsHaarMeasure :=
      Measure.IsHaarMeasure.smul μ₁ (ENNReal.inv_ne_zero.mpr hfin) (ENNReal.inv_ne_top.mpr hne0)
    have : IsProbabilityMeasure ((μ₁ Set.univ)⁻¹ • μ₁) :=
      ⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne0 hfin]⟩
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  have havg : (μ₁.real Set.univ)⁻¹ •
      ∫ h : normOneSubgroup mod,
        star (ω h : ℂ) * φ (((h : G) : G ⧸ gammaSubgroup γ) * q) ∂μ₁ =
      ∫ h : normOneSubgroup mod,
        star (ω h : ℂ) * φ (((h : G) : G ⧸ gammaSubgroup γ) * q)
        ∂(TauCeti.haarProb (normOneSubgroup mod)) := by
    rw [← hprob, integral_smul_measure, ENNReal.toReal_inv, Measure.real]
  rw [havg]
  have hpt : ∀ h : normOneSubgroup mod,
      star (ω h : ℂ) * φ (((h : G) : G ⧸ gammaSubgroup γ) * q) =
        ∑' η : PontryaginDual (G ⧸ gammaSubgroup γ),
          compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η *
            (η q : ℂ) * ((η ((h : G) : G ⧸ gammaSubgroup γ) : ℂ) * star (ω h : ℂ)) := fun h ↦ by
    have hφ_eq : φ (((h : G) : G ⧸ gammaSubgroup γ) * q) =
        ∑' η : PontryaginDual (G ⧸ gammaSubgroup γ),
          compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η *
            (η (((h : G) : G ⧸ gammaSubgroup γ) * q) : ℂ) :=
      congrArg (fun ψ : CompactSchwartz (G ⧸ gammaSubgroup γ) ↦
        ψ (((h : G) : G ⧸ gammaSubgroup γ) * q)) (compactFourierCLE.symm_apply_apply φ).symm
    rw [hφ_eq, ← tsum_mul_left]
    refine tsum_congr fun η ↦ ?_; rw [map_mul, Circle.coe_mul]; ring
  simp_rw [hpt]
  obtain ⟨S, hS⟩ := (compactFourierCLE φ).isSchwartz
  have hcount : Countable (fgSubgroup S) := by
    refine Set.countable_univ_iff.mp ?_
    have huniv : (Set.univ : Set (fgSubgroup S)) =
        ⋃ R : ℕ, {g : fgSubgroup S | wordLen S (g : PontryaginDual (G ⧸ gammaSubgroup γ)) ≤ R} := by
      ext g; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]; exact ⟨_, le_rfl⟩
    rw [huniv]; exact Set.countable_iUnion fun R ↦ (finite_wordLen_le S R).countable
  have hvan_S : ∀ η : PontryaginDual (G ⧸ gammaSubgroup γ), η ∉ fgSubgroup S →
      compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η = 0 := fun η hnot ↦ hS.1 η hnot
  have hsupp_h : ∀ h : normOneSubgroup mod,
      Function.support (fun η : PontryaginDual (G ⧸ gammaSubgroup γ) ↦
        compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η * (η q : ℂ) *
          ((η ((h : G) : G ⧸ gammaSubgroup γ) : ℂ) * star (ω h : ℂ))) ⊆
        (fgSubgroup S : Set (PontryaginDual (G ⧸ gammaSubgroup γ))) := fun h η hη ↦ by
    by_contra hnot
    exact hη (by
      change compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η * _ * _ = 0
      rw [hvan_S η hnot, zero_mul, zero_mul])
  have hred : ∀ h : normOneSubgroup mod,
      (∑' η : PontryaginDual (G ⧸ gammaSubgroup γ),
        compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η * (η q : ℂ) *
          ((η ((h : G) : G ⧸ gammaSubgroup γ) : ℂ) * star (ω h : ℂ))) =
      ∑' η : fgSubgroup S,
        compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η.1 * (η.1 q : ℂ) *
          ((η.1 ((h : G) : G ⧸ gammaSubgroup γ) : ℂ) * star (ω h : ℂ)) := fun h ↦ by
    rw [← tsum_subtype_eq_of_support_subset (hsupp_h h)]; rfl
  simp_rw [hred]
  have hint : ∀ η : fgSubgroup S,
      Integrable (fun h : normOneSubgroup mod ↦
        compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η.1 * (η.1 q : ℂ) *
          ((η.1 ((h : G) : G ⧸ gammaSubgroup γ) : ℂ) * star (ω h : ℂ)))
        (TauCeti.haarProb (normOneSubgroup mod)) := fun η ↦ by
    have hcont : Continuous (fun h : normOneSubgroup mod ↦
        (η.1 ((h : G) : G ⧸ gammaSubgroup γ) : ℂ)) :=
      continuous_subtype_val.comp (η.1.continuous.comp
        (QuotientGroup.continuous_mk.comp continuous_subtype_val))
    exact (continuous_const.mul (hcont.mul
      (continuous_star.comp (continuous_subtype_val.comp
        ω.continuous)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm_sum : Summable (fun η : fgSubgroup S ↦
      ∫ h : normOneSubgroup mod,
        ‖compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η.1 * (η.1 q : ℂ) *
          ((η.1 ((h : G) : G ⧸ gammaSubgroup γ) : ℂ) * star (ω h : ℂ))‖
        ∂(TauCeti.haarProb (normOneSubgroup mod))) := by
    have hconst : (fun η : fgSubgroup S ↦
        ∫ h : normOneSubgroup mod,
          ‖compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η.1 * (η.1 q : ℂ) *
            ((η.1 ((h : G) : G ⧸ gammaSubgroup γ) : ℂ) * star (ω h : ℂ))‖
          ∂(TauCeti.haarProb (normOneSubgroup mod))) =
        fun η : fgSubgroup S ↦ ‖compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η.1‖ := by
      funext η
      have hpt' : (fun h : normOneSubgroup mod ↦
          ‖compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η.1 * (η.1 q : ℂ) *
            ((η.1 ((h : G) : G ⧸ gammaSubgroup γ) : ℂ) * star (ω h : ℂ))‖) =
          fun _ ↦ ‖compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η.1‖ := funext fun h ↦ by
        simp [Circle.norm_coe]
      rw [hpt']; simp
    rw [hconst]; exact (compactFourierCLE φ).summable_norm.subtype _
  rw [← integral_tsum_of_summable_integral_norm hint hnorm_sum]
  have heval : ∀ η : fgSubgroup S,
      ∫ h : normOneSubgroup mod,
        compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η.1 * (η.1 q : ℂ) *
          ((η.1 ((h : G) : G ⧸ gammaSubgroup γ) : ℂ) * star (ω h : ℂ))
        ∂(TauCeti.haarProb (normOneSubgroup mod)) =
      (isotypicIndicator mod γ ω η.1 * compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η.1) *
        (η.1 q : ℂ) := fun η ↦ by
    rw [integral_const_mul]
    have hres : (fun h : normOneSubgroup mod ↦
        (η.1 ((h : G) : G ⧸ gammaSubgroup γ) : ℂ) * star (ω h : ℂ)) =
        fun h : normOneSubgroup mod ↦
          (restrictNormOne mod (quotientDualEquivGammaPerp γ η.1 : PontryaginDual G) h : ℂ) *
            star (ω h : ℂ) := funext fun h ↦ by
      rw [restrictNormOne_apply, quotientDualEquivGammaPerp_apply]
    rw [hres, integral_mul_star_pontryaginDual_compact, isotypicIndicator]
    split_ifs <;> ring
  simp_rw [heval]
  have hsupp_proj : Function.support (fun η : PontryaginDual (G ⧸ gammaSubgroup γ) ↦
      (isotypicIndicator mod γ ω η * compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η) *
        (η q : ℂ)) ⊆
      (fgSubgroup S : Set (PontryaginDual (G ⧸ gammaSubgroup γ))) := fun η hη ↦ by
    by_contra hnot
    have h0 : (isotypicIndicator mod γ ω η *
        compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η) * (η q : ℂ) = 0 := by
      rw [hvan_S η hnot, mul_zero, zero_mul]
    exact hη h0
  have htsum_eq :
      (∑' η : fgSubgroup S,
        (isotypicIndicator mod γ ω η.1 * compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η.1) *
          (η.1 q : ℂ)) =
      ∑' η : PontryaginDual (G ⧸ gammaSubgroup γ),
        (isotypicIndicator mod γ ω η * compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) η) *
          (η q : ℂ) :=
    tsum_subtype_eq_of_support_subset hsupp_proj
  exact htsum_eq.symm

/-- **Unconditional Schauder basis of the `ω`-isotypic subspace**: every
`φ ∈ isotypicSubspace mod hγ (restrictNormOne mod χ)` is the unconditional sum of its
`ℤ`-indexed exponential series `∑' m : ℤ, c_m • expSystemElem mod hγ χ m`. -/
theorem hasSum_expSystemElem_of_mem_isotypicSubspace (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (χ : PontryaginDual G)
    {φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ)}
    (hφ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
          let _ := borelSpace_gammaQuotient mod hγ
          φ ∈ isotypicSubspace mod hγ (restrictNormOne mod χ)) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    HasSum (fun m : ℤ ↦
      compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ) (expSystemQuotChar mod γ hγ χ m) •
        expSystemElem mod hγ χ m) φ := by
  classical
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  let ω₀ := restrictNormOne mod χ
  let χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G :=
    fun ω ↦ if ω = ω₀ then χ else extendNormOneChar mod τ hτ ω
  have hχLift : ∀ ω, restrictNormOne mod (χLift ω) = ω := fun ω ↦ by
    dsimp only [χLift]; split_ifs with h
    · exact h.symm
    · exact restrictNormOne_extendNormOneChar mod τ hτ ω
  have hfull := hasSum_expSystemElem_smul mod τ hτ χLift hχLift hγ φ
  let F : PontryaginDual (normOneSubgroup mod) × ℤ → CompactSchwartz (G ⧸ gammaSubgroup γ) :=
    fun p ↦ compactFourierCoeff (φ : G ⧸ gammaSubgroup γ → ℂ)
      (expSystemQuotChar mod γ hγ (χLift p.1) p.2) • expSystemElem mod hγ (χLift p.1) p.2
  have hvan : ∀ p : PontryaginDual (normOneSubgroup mod) × ℤ, p.1 ≠ ω₀ → F p = 0 := fun p hp ↦ by
    have hres : restrictNormOne mod
        (quotientDualEquivGammaPerp γ (expSystemQuotChar mod γ hγ (χLift p.1) p.2) :
          PontryaginDual G) ≠ ω₀ := by
      rw [coe_quotientDualEquivGammaPerp_expSystemQuotChar, restrictNormOne_expSystemChar,
        hχLift p.1]
      exact hp
    dsimp only [F]
    rw [((mem_isotypicSubspace_iff_fourierCoeff mod hγ ω₀ φ).mp hφ) _ hres, zero_smul]
  have hsub : HasSum (fun m : ℤ ↦ F (ω₀, m)) φ := by
    rw [HasSum, SummationFilter.unconditional_filter] at hfull ⊢
    rw [Filter.tendsto_atTop'] at hfull ⊢
    intro U hU
    obtain ⟨s₀, hs₀⟩ := hfull U hU
    refine ⟨s₀.image Prod.snd, fun t ht ↦ ?_⟩
    let s : Finset (PontryaginDual (normOneSubgroup mod) × ℤ) :=
      s₀ ∪ t.image (fun m : ℤ ↦ (ω₀, m))
    have hs_ge : s₀ ≤ s := Finset.subset_union_left
    have hsum_eq : ∑ p ∈ s, F p = ∑ m ∈ t, F (ω₀, m) := by
      have hsub1 : t.image (fun m : ℤ ↦ (ω₀, m)) ⊆ s := Finset.subset_union_right
      have hzero : ∀ p ∈ s, p ∉ t.image (fun m : ℤ ↦ (ω₀, m)) → F p = 0 := fun p hp hnot ↦ by
        by_cases h1 : p.1 = ω₀
        · exfalso
          have hps₀ : p ∈ s₀ := (Finset.mem_union.mp hp).resolve_right hnot
          have hp2 : p.2 ∈ t := ht (Finset.mem_image_of_mem Prod.snd hps₀)
          exact hnot (Finset.mem_image.mpr ⟨p.2, hp2, Prod.ext h1.symm rfl⟩)
        · exact hvan p h1
      rw [← Finset.sum_subset hsub1 hzero,
        Finset.sum_image (fun m₁ _ m₂ _ h ↦ congrArg Prod.snd h)]
    rw [← hsum_eq]
    exact hs₀ s hs_ge
  simpa [F, χLift] using hsub

/-- **Topological linear isomorphism `isotypicSubspace mod hγ (restrictNormOne mod χ) ≃L[ℂ]
SmoothPeriodic (Real.log (normVal mod γ))`**: sends each `ω`-isotypic smooth function on
`G ⧸ gammaSubgroup γ` to the smooth `(log |γ|)`-periodic function with the same `ℤ`-indexed
exponential-system Fourier coefficients. -/
def isotypicSubspaceCLE (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (χ : PontryaginDual G) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    let _ : Fact (0 < Real.log (normVal mod γ)) := ⟨Real.log_pos hγ⟩
    isotypicSubspace mod hγ (restrictNormOne mod χ) ≃L[ℂ]
      SmoothPeriodic (Real.log (normVal mod γ)) := by
  classical
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  let _ : Fact (0 < Real.log (normVal mod γ)) := ⟨Real.log_pos hγ⟩
  set L : ℝ := Real.log (normVal mod γ)
  let ω₀ := restrictNormOne mod χ
  let χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G :=
    fun ω ↦ if ω = ω₀ then χ else extendNormOneChar mod τ hτ ω
  have hχLift : ∀ ω, restrictNormOne mod (χLift ω) = ω := fun ω ↦ by
    dsimp only [χLift]; split_ifs with h
    · exact h.symm
    · exact restrictNormOne_extendNormOneChar mod τ hτ ω
  let e : PontryaginDual (normOneSubgroup mod) × ℤ ≃ PontryaginDual (G ⧸ gammaSubgroup γ) :=
    quotientDualParamEquiv mod τ hτ χLift hχLift hγ
  let S₀ : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  have hstep_bound : ∀ (S : Finset (PontryaginDual (G ⧸ gammaSubgroup γ))),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : DiscreteSchwartzStep S) (k : ℕ) (n : Multiplicative ℤ),
        (1 + (wordLen S₀ n : ℝ)) ^ k *
          ‖a (expSystemQuotChar mod γ hγ χ (Multiplicative.toAdd n))‖ ≤
          K ^ k * stepSeminorm S k a := fun S ↦ by
    obtain ⟨K, hK_nn, hK⟩ := exists_wordLen_int_le_step mod τ hτ hγ χ S
    refine ⟨K, hK_nn, fun a k n ↦ ?_⟩
    set m : ℤ := Multiplicative.toAdd n
    by_cases hmem : expSystemQuotChar mod γ hγ χ m ∈ fgSubgroup S
    · have hpow : (1 + (wordLen S₀ n : ℝ)) ^ k ≤
          K ^ k * (1 + (wordLen S (expSystemQuotChar mod γ hγ χ m) : ℝ)) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hK m hmem) k
      calc (1 + (wordLen S₀ n : ℝ)) ^ k * ‖a (expSystemQuotChar mod γ hγ χ m)‖
          ≤ (K ^ k * (1 + (wordLen S (expSystemQuotChar mod γ hγ χ m) : ℝ)) ^ k) *
              ‖a (expSystemQuotChar mod γ hγ χ m)‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = K ^ k * ((1 + (wordLen S (expSystemQuotChar mod γ hγ χ m) : ℝ)) ^ k *
              ‖a (expSystemQuotChar mod γ hγ χ m)‖) := by ring
        _ ≤ K ^ k * stepSeminorm S k a := mul_le_mul_of_nonneg_left
              (weight_mul_norm_le_stepSeminorm S k a ⟨_, hmem⟩) (pow_nonneg hK_nn k)
    · rw [a.apply_eq_zero_of_notMem hmem, norm_zero, mul_zero]
      exact mul_nonneg (pow_nonneg hK_nn k) (apply_nonneg _ _)
  let fullLin : DiscreteSchwartz (PontryaginDual (G ⧸ gammaSubgroup γ)) →ₗ[ℂ]
      DiscreteSchwartz (Multiplicative ℤ) :=
    { toFun := fun a ↦
        ⟨fun n ↦ a (expSystemQuotChar mod γ hγ χ (Multiplicative.toAdd n)), by
          obtain ⟨S, hS⟩ := a.isSchwartz
          obtain ⟨K, _, hKb⟩ := hstep_bound S
          let aS : DiscreteSchwartzStep S := ⟨a.toFun, hS⟩
          exact ⟨S₀, fun _ hnot ↦
              absurd (by rw [fgSubgroup_singleton_one_int_eq_top]; trivial) hnot,
            fun k ↦ ⟨K ^ k * stepSeminorm S k aS, fun n _ ↦ hKb aS k n⟩⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ DiscreteSchwartz.ext_of_forall fun _ ↦ rfl }
  have hfull_cont : Continuous fullLin :=
    (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun S : Finset (PontryaginDual (G ⧸ gammaSubgroup γ)) ↦
        (DiscreteSchwartz.ofStep S).restrictScalars ℝ) fullLin).mpr fun S ↦ by
      obtain ⟨K, hK_nn, hKb⟩ := hstep_bound S
      let stepMap : DiscreteSchwartzStep S →ₗ[ℂ] DiscreteSchwartzStep S₀ :=
        { toFun := fun a ↦
            ⟨fun n ↦ a (expSystemQuotChar mod γ hγ χ (Multiplicative.toAdd n)),
              fun _ hnot ↦ absurd (by rw [fgSubgroup_singleton_one_int_eq_top]; trivial) hnot,
              fun k ↦ ⟨K ^ k * stepSeminorm S k a, fun n _ ↦ hKb a k n⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ rfl }
      have hstep_cont : Continuous stepMap :=
        (DiscreteSchwartzStep.withSeminorms_stepSeminorm S).continuous_of_isBounded
          (DiscreteSchwartzStep.withSeminorms_stepSeminorm S₀) stepMap fun k ↦
          ⟨{k}, ⟨K ^ k, pow_nonneg hK_nn k⟩, fun a ↦ by
            simp only [Seminorm.comp_apply, Finset.sup_singleton]
            change stepSeminorm S₀ k (stepMap a) ≤ K ^ k * stepSeminorm S k a
            rw [stepSeminorm_apply]; refine ciSup_le fun n ↦ hKb a k n.1⟩
      exact ((DiscreteSchwartz.ofStepCLM S₀).continuous.comp hstep_cont).congr fun _ ↦
        DiscreteSchwartz.ext_of_forall fun _ ↦ rfl
  let fwdInt : isotypicSubspace mod hγ ω₀ →L[ℂ] DiscreteSchwartz (Multiplicative ℤ) :=
    { toFun := fun φ ↦ fullLin (compactFourierCLE φ.1)
      map_add' := fun φ₁ φ₂ ↦ by rw [Submodule.coe_add, map_add, map_add]
      map_smul' := fun c φ ↦ by rw [Submodule.coe_smul, map_smul, map_smul]; rfl
      cont := hfull_cont.comp (compactFourierCLE.continuous.comp continuous_subtype_val) }
  let η₀ := expSystemQuotChar mod γ hγ χ 0
  let ζ := expSystemQuotChar mod γ hγ 1 1
  let S_iso : Finset (PontryaginDual (G ⧸ gammaSubgroup γ)) := {η₀, ζ}
  have hmem_S_iso : ∀ m : ℤ, expSystemQuotChar mod γ hγ χ m ∈ fgSubgroup S_iso := fun m ↦ by
    rw [expSystemQuotChar_eq_mul_zpow mod hγ χ m]
    exact Subgroup.mul_mem _ (subset_fgSubgroup (Finset.mem_insert_self _ _))
      (Subgroup.zpow_mem _ (subset_fgSubgroup (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))) m)
  have hwl_S_iso : ∀ m : ℤ,
      wordLen S_iso (expSystemQuotChar mod γ hγ χ m) ≤ 1 + m.natAbs := fun m ↦ by
    rw [expSystemQuotChar_eq_mul_zpow mod hγ χ m]
    have hη₀_mem : η₀ ∈ fgSubgroup S_iso := subset_fgSubgroup (Finset.mem_insert_self _ _)
    have hζ_mem : ζ ∈ fgSubgroup S_iso :=
      subset_fgSubgroup (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hζ_le : wordLen S_iso ζ ≤ 1 :=
      wordLen_mem_self (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hzpow_le : ∀ k : ℤ, wordLen S_iso (ζ ^ k) ≤ k.natAbs := fun k ↦ by
      have hnat : ∀ n : ℕ, wordLen S_iso (ζ ^ n) ≤ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ]
          exact (wordLen_mul_le (Subgroup.pow_mem _ hζ_mem n) hζ_mem).trans
            (Nat.add_le_add ih hζ_le)
      cases k with
      | ofNat n => simpa using hnat n
      | negSucc n =>
        rw [zpow_negSucc, Int.natAbs_negSucc, wordLen_inv (Subgroup.pow_mem _ hζ_mem (n + 1))]
        exact hnat (n + 1)
    exact (wordLen_mul_le hη₀_mem (Subgroup.zpow_mem _ hζ_mem m)).trans
      (Nat.add_le_add (wordLen_mem_self (Finset.mem_insert_self _ _)) (hzpow_le m))
  have hbwd_bound : ∀ (a : DiscreteSchwartzStep S₀) (k : ℕ)
      (η : PontryaginDual (G ⧸ gammaSubgroup γ)),
      (1 + (wordLen S_iso η : ℝ)) ^ k *
        ‖if (e.symm η).1 = ω₀ then a (Multiplicative.ofAdd (e.symm η).2) else 0‖ ≤
        (2 : ℝ) ^ k * stepSeminorm S₀ k a := fun a k η ↦ by
    split_ifs with h
    · set m : ℤ := (e.symm η).2
      have hη : η = expSystemQuotChar mod γ hγ χ m := by
        have := e.apply_symm_apply η
        have he1 : e (e.symm η) = expSystemQuotChar mod γ hγ (χLift (e.symm η).1) m := rfl
        rw [h] at he1; simpa [χLift] using this.symm.trans he1
      have hlen : 1 + (wordLen S_iso η : ℝ) ≤
          2 * (1 + (wordLen S₀ (Multiplicative.ofAdd m) : ℝ)) := by
        rw [hη, wordLen_singleton_one_int m]
        have h1 : (wordLen S_iso (expSystemQuotChar mod γ hγ χ m) : ℝ) ≤ 1 + (m.natAbs : ℝ) := by
          exact_mod_cast hwl_S_iso m
        linarith
      have hpow : (1 + (wordLen S_iso η : ℝ)) ^ k ≤
          (2 : ℝ) ^ k * (1 + (wordLen S₀ (Multiplicative.ofAdd m) : ℝ)) ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlen k
      have hm_mem : Multiplicative.ofAdd m ∈ fgSubgroup S₀ := by
        rw [fgSubgroup_singleton_one_int_eq_top]; trivial
      calc (1 + (wordLen S_iso η : ℝ)) ^ k * ‖a (Multiplicative.ofAdd m)‖
          ≤ ((2 : ℝ) ^ k * (1 + (wordLen S₀ (Multiplicative.ofAdd m) : ℝ)) ^ k) *
              ‖a (Multiplicative.ofAdd m)‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = (2 : ℝ) ^ k * ((1 + (wordLen S₀ (Multiplicative.ofAdd m) : ℝ)) ^ k *
              ‖a (Multiplicative.ofAdd m)‖) := by ring
        _ ≤ (2 : ℝ) ^ k * stepSeminorm S₀ k a := mul_le_mul_of_nonneg_left
              (weight_mul_norm_le_stepSeminorm S₀ k a ⟨_, hm_mem⟩) (by positivity)
    · rw [norm_zero, mul_zero]; exact mul_nonneg (by positivity) (apply_nonneg _ _)
  let bwdStep : DiscreteSchwartzStep S₀ →L[ℂ] DiscreteSchwartzStep S_iso :=
    let g : DiscreteSchwartzStep S₀ →ₗ[ℂ] DiscreteSchwartzStep S_iso :=
      { toFun := fun a ↦
          ⟨fun η ↦ if (e.symm η).1 = ω₀ then a (Multiplicative.ofAdd (e.symm η).2) else 0,
            fun η hnot ↦ by
              dsimp only; split_ifs with h
              · exfalso
                have hη : η = expSystemQuotChar mod γ hγ χ (e.symm η).2 := by
                  have := e.apply_symm_apply η
                  have he1 : e (e.symm η) =
                      expSystemQuotChar mod γ hγ (χLift (e.symm η).1) (e.symm η).2 := rfl
                  rw [h] at he1; simpa [χLift] using this.symm.trans he1
                exact hnot (hη ▸ hmem_S_iso (e.symm η).2)
              · rfl,
            fun k ↦ ⟨(2 : ℝ) ^ k * stepSeminorm S₀ k a, fun η _ ↦ hbwd_bound a k η⟩⟩
        map_add' := fun a b ↦ DiscreteSchwartzStep.ext_of_forall fun η ↦ by
          change (if (e.symm η).1 = ω₀ then
              a (Multiplicative.ofAdd (e.symm η).2) + b (Multiplicative.ofAdd (e.symm η).2)
            else 0) =
            (if (e.symm η).1 = ω₀ then a (Multiplicative.ofAdd (e.symm η).2) else 0) +
            (if (e.symm η).1 = ω₀ then b (Multiplicative.ofAdd (e.symm η).2) else 0)
          split_ifs <;> simp
        map_smul' := fun c a ↦ DiscreteSchwartzStep.ext_of_forall fun η ↦ by
          change (if (e.symm η).1 = ω₀ then c * a (Multiplicative.ofAdd (e.symm η).2) else 0) =
            c * (if (e.symm η).1 = ω₀ then a (Multiplicative.ofAdd (e.symm η).2) else 0)
          split_ifs <;> simp }
    { __ := g
      cont := (DiscreteSchwartzStep.withSeminorms_stepSeminorm S₀).continuous_of_isBounded
        (DiscreteSchwartzStep.withSeminorms_stepSeminorm S_iso) g fun k ↦
        ⟨{k}, ⟨(2 : ℝ) ^ k, by positivity⟩, fun a ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton]
          change stepSeminorm S_iso k (g a) ≤ (2 : ℝ) ^ k * stepSeminorm S₀ k a
          rw [stepSeminorm_apply]; refine ciSup_le fun η ↦ hbwd_bound a k η.1⟩ }
  let fullStepInv : DiscreteSchwartz (Multiplicative ℤ) →L[ℂ] DiscreteSchwartzStep S₀ :=
    let invLin : DiscreteSchwartz (Multiplicative ℤ) →ₗ[ℂ] DiscreteSchwartzStep S₀ :=
      { toFun := fun a ↦
          stepInclCLM (by rw [fgSubgroup_singleton_one_int_eq_top]; exact le_top)
            (⟨a.toFun, a.isSchwartz.choose_spec⟩ : DiscreteSchwartzStep a.isSchwartz.choose)
        map_add' := fun _ _ ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ rfl
        map_smul' := fun _ _ ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ rfl }
    { __ := invLin
      cont := (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
        (fun S : Finset (Multiplicative ℤ) ↦ (DiscreteSchwartz.ofStep S).restrictScalars ℝ)
        invLin).mpr fun S ↦
        (stepInclCLM (S₁ := S) (S₂ := S₀)
          (by rw [fgSubgroup_singleton_one_int_eq_top]; exact le_top)).continuous.congr
          fun _ ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ rfl }
  let bwdRaw : DiscreteSchwartz (Multiplicative ℤ) →L[ℂ] CompactSchwartz (G ⧸ gammaSubgroup γ) :=
    compactFourierCLE.symm.toContinuousLinearMap.comp <|
      (DiscreteSchwartz.ofStepCLM S_iso).comp (bwdStep.comp fullStepInv)
  have hbwd_mem : ∀ a : DiscreteSchwartz (Multiplicative ℤ),
      bwdRaw a ∈ isotypicSubspace mod hγ ω₀ := fun a ↦
    (mem_isotypicSubspace_iff_fourierCoeff mod hγ ω₀ (bwdRaw a)).mpr fun η hne ↦ by
      change compactFourierCLE (bwdRaw a) η = 0
      have hcoeff : compactFourierCLE (bwdRaw a) η =
          if (e.symm η).1 = ω₀ then a (Multiplicative.ofAdd (e.symm η).2) else 0 := by
        simp only [bwdRaw, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, DiscreteSchwartz.ofStepCLM_apply]; rfl
      rw [hcoeff]; split_ifs with hEq
      · exfalso
        have hη : η = expSystemQuotChar mod γ hγ χ (e.symm η).2 := by
          have := e.apply_symm_apply η
          have he1 : e (e.symm η) =
              expSystemQuotChar mod γ hγ (χLift (e.symm η).1) (e.symm η).2 := rfl
          rw [hEq] at he1; simpa [χLift] using this.symm.trans he1
        apply hne
        rw [hη, coe_quotientDualEquivGammaPerp_expSystemQuotChar, restrictNormOne_expSystemChar]
      · rfl
  let bwdInt : DiscreteSchwartz (Multiplicative ℤ) →L[ℂ] isotypicSubspace mod hγ ω₀ :=
    { toFun := fun a ↦ ⟨bwdRaw a, hbwd_mem a⟩
      map_add' := fun a b ↦ Subtype.ext (map_add bwdRaw a b)
      map_smul' := fun c a ↦ Subtype.ext (map_smul bwdRaw c a)
      cont := bwdRaw.continuous.subtype_mk hbwd_mem }
  let isoInt : isotypicSubspace mod hγ ω₀ ≃L[ℂ] DiscreteSchwartz (Multiplicative ℤ) :=
    { toLinearEquiv :=
        { toFun := fwdInt
          invFun := bwdInt
          map_add' := fwdInt.map_add
          map_smul' := fwdInt.map_smul
          left_inv := fun φ ↦ Subtype.ext <| compactFourierCLE.injective <|
            DiscreteSchwartz.ext_of_forall fun η ↦ by
              change compactFourierCLE (bwdRaw (fwdInt φ)) η = compactFourierCLE φ.1 η
              have hcoeff : compactFourierCLE (bwdRaw (fwdInt φ)) η =
                  if (e.symm η).1 = ω₀ then
                    (fwdInt φ) (Multiplicative.ofAdd (e.symm η).2)
                  else 0 := by
                simp only [bwdRaw, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
                  ContinuousLinearEquiv.apply_symm_apply, DiscreteSchwartz.ofStepCLM_apply]; rfl
              rw [hcoeff]; split_ifs with hEq
              · have hη : η = expSystemQuotChar mod γ hγ χ (e.symm η).2 := by
                  have := e.apply_symm_apply η
                  have he1 : e (e.symm η) =
                      expSystemQuotChar mod γ hγ (χLift (e.symm η).1) (e.symm η).2 := rfl
                  rw [hEq] at he1; simpa [χLift] using this.symm.trans he1
                have hfwd : (fwdInt φ) (Multiplicative.ofAdd (e.symm η).2) =
                    compactFourierCLE φ.1 (expSystemQuotChar mod γ hγ χ (e.symm η).2) := rfl
                rw [hfwd, ← hη]
              · have hne : restrictNormOne mod
                    (quotientDualEquivGammaPerp γ η : PontryaginDual G) ≠ ω₀ := by
                  have hη : η =
                      expSystemQuotChar mod γ hγ (χLift (e.symm η).1) (e.symm η).2 :=
                    (e.apply_symm_apply η).symm
                  rw [hη, coe_quotientDualEquivGammaPerp_expSystemQuotChar,
                    restrictNormOne_expSystemChar, hχLift]
                  exact hEq
                exact (((mem_isotypicSubspace_iff_fourierCoeff mod hγ ω₀ φ.1).mp φ.2) η hne).symm
          right_inv := fun a ↦ DiscreteSchwartz.ext_of_forall fun n ↦ by
            set m : ℤ := Multiplicative.toAdd n
            change compactFourierCLE (bwdRaw a) (expSystemQuotChar mod γ hγ χ m) = a n
            have hcoeff : compactFourierCLE (bwdRaw a) (expSystemQuotChar mod γ hγ χ m) =
                if (e.symm (expSystemQuotChar mod γ hγ χ m)).1 = ω₀ then
                  a (Multiplicative.ofAdd (e.symm (expSystemQuotChar mod γ hγ χ m)).2)
                else 0 := by
              simp only [bwdRaw, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
                ContinuousLinearEquiv.apply_symm_apply, DiscreteSchwartz.ofStepCLM_apply]; rfl
            have hsymm : e.symm (expSystemQuotChar mod γ hγ χ m) = (ω₀, m) := by
              apply e.injective; rw [e.apply_symm_apply]; simp [e, χLift]
            rw [hcoeff, hsymm]; simp [m] }
      continuous_toFun := fwdInt.continuous
      continuous_invFun := bwdInt.continuous }
  exact (isoInt.trans discreteSchwartzIntCLE).trans (smoothPeriodicFourierCLE L).symm

/-- `isotypicSubspaceCLE` sends the `m`-th exponential-system element to
`fourierElem (log |γ|) m`. -/
@[simp]
theorem isotypicSubspaceCLE_expSystemElem (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (χ : PontryaginDual G) (m : ℤ) :
    let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    let _ : Fact (0 < Real.log (normVal mod γ)) := ⟨Real.log_pos hγ⟩
    isotypicSubspaceCLE mod τ hτ hγ χ
      ⟨expSystemElem mod hγ χ m, expSystemElem_mem_isotypicSubspace mod hγ χ m⟩ =
      fourierElem (Real.log (normVal mod γ)) m := by
  classical
  let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  let _ : Fact (0 < Real.log (normVal mod γ)) := ⟨Real.log_pos hγ⟩
  apply (smoothPeriodicFourierCLE (Real.log (normVal mod γ))).injective
  rw [smoothPeriodicFourierCLE_fourierElem]
  refine KotheSeqSpace.ext_of_forall fun k ↦ ?_
  rw [KotheSeqSpace.single_apply]
  have h1 : (smoothPeriodicFourierCLE (Real.log (normVal mod γ)))
      (isotypicSubspaceCLE mod τ hτ hγ χ
        ⟨expSystemElem mod hγ χ m, expSystemElem_mem_isotypicSubspace mod hγ χ m⟩) k =
      compactFourierCoeff (expSystemElem mod hγ χ m : G ⧸ gammaSubgroup γ → ℂ)
        (expSystemQuotChar mod γ hγ χ k) := by
    simp only [isotypicSubspaceCLE, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply, discreteSchwartzIntCLE_apply]; rfl
  rw [h1]
  change compactFourierCLE (CompactSchwartz.charElem (expSystemQuotChar mod γ hγ χ m))
    (expSystemQuotChar mod γ hγ χ k) = if k = m then 1 else 0
  rw [CompactSchwartz.compactFourierCLE_charElem, DiscreteSchwartz.delta_apply]
  have hinj : expSystemQuotChar mod γ hγ χ k = expSystemQuotChar mod γ hγ χ m ↔ k = m := by
    let ω₀ := restrictNormOne mod χ
    let χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G :=
      fun ω ↦ if ω = ω₀ then χ else extendNormOneChar mod τ hτ ω
    have hχLift : ∀ ω, restrictNormOne mod (χLift ω) = ω := fun ω ↦ by
      dsimp only [χLift]; split_ifs with h
      · exact h.symm
      · exact restrictNormOne_extendNormOneChar mod τ hτ ω
    let e := quotientDualParamEquiv mod τ hτ χLift hχLift hγ
    exact ⟨fun hEq ↦ congrArg Prod.snd (e.injective (by simpa [e, χLift] using hEq :
      e (ω₀, k) = e (ω₀, m))), fun h ↦ by rw [h]⟩
  simp [hinj]

end IsotypicSubspace

/-! ### Special Case $G = \mathbb{R}_{>0}$, $\chi = 1$ -/

section PosRealSpecialCase

/-- `ℝ≥0ˣ` is a Borel space. -/
theorem borelSpace_posReal : BorelSpace ℝ≥0ˣ :=
  ⟨by rw [Units.isEmbedding_val₀.eq_induced, borel_comap, ← BorelSpace.measurable_eq]; rfl⟩

/-- Topological group isomorphism
`(ℝ≥0ˣ ⧸ gammaSubgroup γ) ≃ₜ* Multiplicative (AddCircle (Real.log ((γ : ℝ≥0) : ℝ)))`
sending the coset of `t : ℝ≥0ˣ` to `Multiplicative.ofAdd (Real.log (t : ℝ) : AddCircle (log γ))`. -/
def posRealQuotEquivAddCircle {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) :
    (ℝ≥0ˣ ⧸ gammaSubgroup γ) ≃ₜ* Multiplicative (AddCircle (Real.log ((γ : ℝ≥0) : ℝ))) := by
  have hlog_pos : 0 < Real.log ((γ : ℝ≥0) : ℝ) := Real.log_pos hγ
  set L : ℝ := Real.log ((γ : ℝ≥0) : ℝ)
  let φ : ℝ≥0ˣ →* Multiplicative (AddCircle L) :=
    { toFun := fun t ↦ Multiplicative.ofAdd ((Real.log ((t : ℝ≥0) : ℝ) : ℝ) : AddCircle L)
      map_one' := by simp
      map_mul' := fun s t ↦ by
        have hs : ((s : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (Units.ne_zero s).bot_lt).ne'
        have ht : ((t : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt).ne'
        simp only [Units.val_mul, NNReal.coe_mul, Real.log_mul hs ht, QuotientAddGroup.mk_add,
          ofAdd_add] }
  have hker : gammaSubgroup γ ≤ φ.ker := fun x hx ↦ by
    obtain ⟨k, rfl⟩ := (mem_gammaSubgroup_iff γ x).mp hx
    change Multiplicative.ofAdd ((Real.log (((γ ^ k : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℝ) : AddCircle L) = 1
    apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd, toAdd_one]
    have hlog_pow : Real.log (((γ ^ k : ℝ≥0ˣ) : ℝ≥0) : ℝ) = (k : ℝ) * L := by
      rw [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, Real.log_zpow]
    rw [hlog_pow, AddCircle.coe_eq_zero_iff]; exact ⟨k, by simp [zsmul_eq_mul]⟩
  let toHom := QuotientGroup.lift (gammaSubgroup γ) φ hker
  have hbij : Function.Bijective toHom := by
    constructor
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro q hq
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
      change toHom (t : ℝ≥0ˣ ⧸ gammaSubgroup γ) = 1 at hq
      rw [QuotientGroup.lift_mk] at hq
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := L)).mp (Multiplicative.ofAdd.injective hq)
      have hlog_eq : Real.log ((t : ℝ≥0) : ℝ) = (k : ℝ) * L := by simpa [zsmul_eq_mul] using hk.symm
      have ht_eq : t = γ ^ k := by
        apply Units.ext; apply NNReal.coe_injective
        have ht_pos : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt
        rw [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, ← Real.exp_log ht_pos, hlog_eq,
          ← Real.log_zpow, Real.exp_log (zpow_pos (zero_lt_one.trans hγ) k)]
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      exact (mem_gammaSubgroup_iff γ t).mpr ⟨k, ht_eq.symm⟩
    · intro y; obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y)
      refine ⟨(posRealExpEquiv (Multiplicative.ofAdd u) : ℝ≥0ˣ ⧸ gammaSubgroup γ), ?_⟩
      rw [QuotientGroup.lift_mk]; apply Multiplicative.toAdd.injective
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, coe_posRealExpEquiv_apply,
        Real.log_exp, hu]
  let mulEq := MulEquiv.ofBijective toHom hbij
  have hcont : Continuous mulEq := by
    rw [(QuotientGroup.isQuotientMap_mk (gammaSubgroup γ)).continuous_iff]
    exact continuous_ofAdd.comp ((AddCircle.continuous_mk' L).comp
      (Real.continuousOn_log.comp_continuous (NNReal.continuous_coe.comp Units.continuous_val)
        fun t ↦ (NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt).ne'))
  have hcont_inv : Continuous mulEq.symm := by
    have := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    have := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    have : Fact (0 < L) := ⟨hlog_pos⟩
    exact (hcont.homeoOfEquivCompactToT2 (f := mulEq.toEquiv)).symm.continuous
  exact { toMulEquiv := mulEq, continuous_toFun := hcont, continuous_invFun := hcont_inv }

/-- Evaluation of `posRealQuotEquivAddCircle` on cosets. -/
@[simp]
theorem posRealQuotEquivAddCircle_mk {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) (t : ℝ≥0ˣ) :
    posRealQuotEquivAddCircle hγ (t : ℝ≥0ˣ ⧸ gammaSubgroup γ) =
      Multiplicative.ofAdd ((Real.log ((t : ℝ≥0) : ℝ) : ℝ) :
        AddCircle (Real.log ((γ : ℝ≥0) : ℝ))) :=
  rfl

/-- Inverse evaluation of `posRealQuotEquivAddCircle` on cosets in `AddCircle (log γ)`. -/
@[simp]
theorem posRealQuotEquivAddCircle_symm_ofAdd {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) (u : ℝ) :
    (posRealQuotEquivAddCircle hγ).symm
        (Multiplicative.ofAdd ((u : ℝ) : AddCircle (Real.log ((γ : ℝ≥0) : ℝ)))) =
      (posRealExpEquiv (Multiplicative.ofAdd u) : ℝ≥0ˣ ⧸ gammaSubgroup γ) := by
  apply (posRealQuotEquivAddCircle hγ).injective
  rw [ContinuousMulEquiv.apply_symm_apply, posRealQuotEquivAddCircle_mk,
    coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp]

/-- `ℝ≥0ˣ` has a second-countable topology. -/
theorem secondCountableTopology_posReal : SecondCountableTopology ℝ≥0ˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

/-- Canonical Borel space instance on `ℝ≥0ˣ ⧸ gammaSubgroup γ` for `1 < γ`. -/
theorem borelSpace_posRealQuot {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) :
    BorelSpace (ℝ≥0ˣ ⧸ gammaSubgroup γ) :=
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  borelSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ

/-- `Fact (0 < Real.log ((γ : ℝ≥0) : ℝ))` when `1 < γ`. -/
theorem fact_log_pos {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) :
    Fact (0 < Real.log ((γ : ℝ≥0) : ℝ)) := ⟨Real.log_pos hγ⟩

/-- **Positive-real quotient Schwartz topological linear isomorphism**:
`CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ) ≃L[ℂ] SmoothPeriodic (Real.log ((γ : ℝ≥0) : ℝ))`. -/
def posRealQuotSchwartzCLE {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) :
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ; let _ := fact_log_pos hγ
    CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ) ≃L[ℂ] SmoothPeriodic (Real.log ((γ : ℝ≥0) : ℝ)) :=
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ; let _ := fact_log_pos hγ
  (CompactSchwartz.congrCLE (posRealQuotEquivAddCircle hγ)).trans
    (compactSchwartzAddCircleCLE (Real.log ((γ : ℝ≥0) : ℝ)))

/-- Pointwise evaluation of `posRealQuotSchwartzCLE hγ φ` at `(u : AddCircle (log γ))`. -/
@[simp]
theorem posRealQuotSchwartzCLE_apply_coe {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ))
    (φ : let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := borelSpace_posRealQuot hγ; CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)) (u : ℝ) :
    posRealQuotSchwartzCLE hγ φ ((u : ℝ) : AddCircle (Real.log ((γ : ℝ≥0) : ℝ))) =
      φ (posRealExpEquiv (Multiplicative.ofAdd u) : ℝ≥0ˣ ⧸ gammaSubgroup γ) := by
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ; let _ := fact_log_pos hγ
  simp only [posRealQuotSchwartzCLE, ContinuousLinearEquiv.trans_apply,
    compactSchwartzAddCircleCLE_apply, CompactSchwartz.congrCLE_apply,
    posRealQuotEquivAddCircle_symm_ofAdd]

/-- On `G = ℝ≥0ˣ` with `χ = 1`, `expSystemChar` evaluates to
`posRealExpChar ((γ : ℝ≥0) : ℝ) (-m)`. -/
theorem expSystemChar_posReal_one_eq_posRealExpChar {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ))
    (m : ℤ) (t : ℝ≥0ˣ) :
    (expSystemChar (ContinuousMonoidHom.id ℝ≥0ˣ) γ hγ 1 m t : ℂ) =
      posRealExpChar ((γ : ℝ≥0) : ℝ) (-m) ((t : ℝ≥0) : ℝ) := by
  have ht0 : t0Char (ContinuousMonoidHom.id ℝ≥0ˣ) γ hγ 1 = 0 :=
    (t0Char_unique (ContinuousMonoidHom.id ℝ≥0ˣ) γ hγ 1 (t₀ := 0)
      ⟨le_rfl, div_pos (by positivity) (Real.log_pos hγ)⟩ (by simp)).symm
  change ((1 * PontryaginDual.map (ContinuousMonoidHom.id ℝ≥0ˣ)
      (posRealChar (-(t0Char (ContinuousMonoidHom.id ℝ≥0ˣ) γ hγ 1) +
        2 * Real.pi * m / Real.log (normVal (ContinuousMonoidHom.id ℝ≥0ˣ) γ)))) t : ℂ) =
    Complex.exp (-(2 * Real.pi * Complex.I * (-m : ℤ) / Real.log ((γ : ℝ≥0) : ℝ)) *
      Real.log ((t : ℝ≥0) : ℝ))
  rw [ht0, neg_zero, zero_add, one_mul, PontryaginDual.map_apply]
  change (posRealChar (2 * Real.pi * (m : ℝ) / Real.log ((γ : ℝ≥0) : ℝ)) t : ℂ) = _
  rw [coe_posRealChar_apply]; congr 1; push_cast; ring

/-- `posRealQuotSchwartzCLE hγ` sends the `m`-th exponential-system element on `ℝ≥0ˣ ⧸ γ^ℤ` to
`fourierElem (Real.log ((γ : ℝ≥0) : ℝ)) m`. -/
@[simp]
theorem posRealQuotSchwartzCLE_expSystemElem {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) (m : ℤ) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    posRealQuotSchwartzCLE hγ (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m) =
      fourierElem (Real.log ((γ : ℝ≥0) : ℝ)) m := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  refine SmoothPeriodic.ext_of_forall (QuotientAddGroup.mk_surjective.forall.mpr fun u ↦ ?_)
  rw [posRealQuotSchwartzCLE_apply_coe]
  have heval : expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ)
        (hγ : 1 < normVal (ContinuousMonoidHom.id ℝ≥0ˣ) γ) 1 m
        (posRealExpEquiv (Multiplicative.ofAdd u) : ℝ≥0ˣ ⧸ gammaSubgroup γ) =
      (expSystemChar (ContinuousMonoidHom.id ℝ≥0ˣ) γ hγ 1 m
        (posRealExpEquiv (Multiplicative.ofAdd u)) : ℂ) :=
    expSystemElem_apply_mk (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m _
  rw [heval, expSystemChar_posReal_one_eq_posRealExpChar hγ m, fourierElem_apply, fourier_coe_apply]
  change Complex.exp (-(2 * Real.pi * Complex.I * (-m : ℤ) / Real.log ((γ : ℝ≥0) : ℝ)) *
      Real.log ((posRealExpEquiv (Multiplicative.ofAdd u) : ℝ≥0) : ℝ)) = _
  rw [coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp]
  congr 1; simp only [Int.cast_neg]; ring

/-- Auxiliary lifting of a function on `ℝ≥0ˣ ⧸ gammaSubgroup γ` to `ℝ → ℂ`, supported on
`(0, ∞)`. -/
def liftPosRealQuotFun {γ : ℝ≥0ˣ} (φ : ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ) (t : ℝ) : ℂ :=
  if ht : 0 < t then
    φ ((Units.mk0 (⟨t, ht.le⟩ : ℝ≥0) (fun h ↦ ht.ne' (congrArg NNReal.toReal h)) : ℝ≥0ˣ) :
      ℝ≥0ˣ ⧸ gammaSubgroup γ)
  else 0

/-- **Euler derivative seminorm bridge**: the `k`-th derivative seminorm of
`posRealQuotSchwartzCLE hγ φ` equals the `k`-th Euler supremum seminorm of
`liftPosRealQuotFun φ`. -/
theorem derivSeminorm_posRealQuotSchwartzCLE_eq_eulerSupSeminorm {γ : ℝ≥0ˣ}
    (hγ : 1 < ((γ : ℝ≥0) : ℝ)) (k : ℕ)
    (φ : let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := borelSpace_posRealQuot hγ; CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)) :
    let _ : Fact (0 < Real.log ((γ : ℝ≥0) : ℝ)) := ⟨Real.log_pos hγ⟩
    derivSeminorm (Real.log ((γ : ℝ≥0) : ℝ)) k (posRealQuotSchwartzCLE hγ φ) =
      eulerSupSeminorm k (liftPosRealQuotFun (φ : ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ)) := by
  let _ : Fact (0 < Real.log ((γ : ℝ≥0) : ℝ)) := ⟨Real.log_pos hγ⟩
  set g : SmoothPeriodic (Real.log ((γ : ℝ≥0) : ℝ)) := posRealQuotSchwartzCLE hγ φ
  let gLift : ℝ → ℂ := fun u ↦ g (u : AddCircle (Real.log ((γ : ℝ≥0) : ℝ)))
  have hagree : ∀ t : ℝ, 0 < t →
      liftPosRealQuotFun (φ : ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ) t = gLift (Real.log t) := fun t ht ↦ by
    rw [liftPosRealQuotFun]; simp only [ht, ↓reduceDIte]
    dsimp only [gLift, g]; rw [posRealQuotSchwartzCLE_apply_coe]
    congr 2; apply Units.ext; apply NNReal.coe_injective
    rw [coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.exp_log ht]; rfl
  have hiter : ∀ j : ℕ, ∀ t : ℝ, 0 < t →
      iteratedEulerDeriv j (liftPosRealQuotFun (φ : ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ)) t =
        iteratedDeriv j gLift (Real.log t) := by
    intro j
    induction j with
    | zero => exact fun t ht ↦ by simpa using hagree t ht
    | succ j ih =>
      intro t ht
      rw [iteratedEulerDeriv_succ]
      have heq_nhds :
          iteratedEulerDeriv j (liftPosRealQuotFun (φ : ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ)) =ᶠ[𝓝 t]
            iteratedEulerDeriv j (fun y ↦ gLift (Real.log y)) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
        rw [ih x hx, iteratedEulerDeriv_comp_log j g.smooth_lift hx]
      have hderiv : deriv (iteratedEulerDeriv j
          (liftPosRealQuotFun (φ : ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ))) t =
          deriv (iteratedEulerDeriv j (fun y ↦ gLift (Real.log y))) t := heq_nhds.deriv_eq
      change (t : ℂ) * deriv (iteratedEulerDeriv j
          (liftPosRealQuotFun (φ : ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ))) t = _
      rw [hderiv]; exact iteratedEulerDeriv_comp_log (j + 1) g.smooth_lift ht
  dsimp only; rw [derivSeminorm_apply]
  change (⨆ u : ℝ, ‖iteratedDeriv k gLift u‖) =
    ⨆ t : ℝ≥0ˣ, ‖iteratedEulerDeriv k (liftPosRealQuotFun (φ : ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ))
      ((t : ℝ≥0) : ℝ)‖
  let eExp : ℝ ≃ ℝ≥0ˣ := (Multiplicative.ofAdd : ℝ ≃ Multiplicative ℝ).trans posRealExpEquiv.toEquiv
  rw [← eExp.iSup_comp]; refine iSup_congr fun u ↦ ?_
  have ht : (0 : ℝ) < ((eExp u : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.ne_zero _).bot_lt
  rw [hiter k _ ht]
  have hlog : Real.log ((eExp u : ℝ≥0) : ℝ) = u := by
    change Real.log ((posRealExpEquiv (Multiplicative.ofAdd u) : ℝ≥0) : ℝ) = u
    rw [coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp]
  rw [hlog]

/-- **Euler seminorm frequency-power lower bound on exponential-system elements**:
`(2π |m| / log γ)^k * eulerSupSeminorm 0 (e_m) ≤ eulerSupSeminorm k (e_m)`. -/
theorem pow_mul_eulerSupSeminorm_zero_le_expSystemElem {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ))
    (k : ℕ) (m : ℤ) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    (2 * Real.pi * |(m : ℝ)| / Real.log ((γ : ℝ≥0) : ℝ)) ^ k *
        eulerSupSeminorm 0
          (liftPosRealQuotFun (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m :
            ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ)) ≤
      eulerSupSeminorm k
        (liftPosRealQuotFun (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m :
          ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ)) := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ : Fact (0 < Real.log ((γ : ℝ≥0) : ℝ)) := ⟨Real.log_pos hγ⟩
  dsimp only
  have h0 := derivSeminorm_posRealQuotSchwartzCLE_eq_eulerSupSeminorm hγ 0
    (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m)
  have hk := derivSeminorm_posRealQuotSchwartzCLE_eq_eulerSupSeminorm hγ k
    (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m)
  rw [← h0, ← hk, posRealQuotSchwartzCLE_expSystemElem hγ m,
    derivSeminorm_fourierElem, derivSeminorm_fourierElem, pow_zero, mul_one]

end PosRealSpecialCase

end LocallyConvex.PeriodicSchauder
