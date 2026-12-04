/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic

import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Conditional Quantile Couplings and Uniform Domination along Product Kernels

This module constructs conditional Rosenblatt–quantile couplings of real-valued Markov kernels
and lifts fiberwise first-order stochastic dominance across independent `n`-fold product samples of
covariate-response laws `μ ⊗ₘ κ`, proved unconditionally under standard Lean axioms:

1. **Fiberwise conditional quantile kernel (`PaperLib.ProbabilityTheory.condQuantileKernel`)**:
   - for any Markov kernel `κ : Kernel 𝒳 ℝ` on an arbitrary measurable space `𝒳`, pushing forward
     the open-unit-interval Lebesgue law `volume.restrict (Ioo (0 : ℝ) 1)` along the conditional
     quantile `(x, u) ↦ (κ x).quantile u` defines a jointly measurable Markov kernel that equals
     `κ x` for every `x : 𝒳` (`condQuantileKernel_apply`) and `κ` globally
     (`condQuantileKernel_eq`), requiring zero topological or standard-Borel hypotheses on `𝒳`.
2. **Fiberwise monotone kernel coupling
   (`PaperLib.ProbabilityTheory.condQuantileCouplingKernel`)**:
   - given two real-valued Markov kernels `κ₀, κ₁ : Kernel 𝒳 ℝ`, reading both conditional quantile
     functions off a shared uniform variable `U ∈ Ioo (0 : ℝ) 1` produces a Markov kernel on
     `ℝ × ℝ` whose fiber at every `x : 𝒳` equals the canonical quantile coupling
     `(κ₀ x).quantileCoupling (κ₁ x)` (`condQuantileCouplingKernel_apply`).
   - whenever `IsStochasticallyDominated (κ₀ x) (κ₁ x)` holds at `x : 𝒳`, almost every pair
     `(y₀, y₁)` drawn from `condQuantileCouplingKernel κ₀ κ₁ x` satisfies `y₀ ≤ y₁`.
   - when `κ₀ x` is dominated by a fixed reference probability measure `ν` on `ℝ` for `μ`-almost
     every `x : 𝒳` (uniform conditional stochastic domination), coupling `κ₀` with the constant
     kernel `Kernel.const 𝒳 ν` yields a joint probability measure `Q` on `𝒳 × (ℝ × ℝ)` whose
     `(X, Y₀)` marginal equals `μ ⊗ₘ κ₀`, whose `(X, Z)` marginal equals the independent product
     `μ.prod ν`, and under which `Y₀ ≤ Z` holds `Q`-almost everywhere.
3. **`n`-fold product sample coordinatewise monotone coupling**:
   - for `n` i.i.d. observations `(X_i, Y_i)` from `μ ⊗ₘ κ₀` vs. `μ ⊗ₘ κ₁` where `κ₀ x` is
     stochastically dominated by `κ₁ x` for `μ`-almost every `x`, the `n`-fold product of the
     coupled disintegration `Q := μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁` realizes both sample laws
     on one probability space `(Fin n → 𝒳 × (ℝ × ℝ))` with identical covariate vectors and
     coordinatewise ordered responses `(ω i).2.1 ≤ (ω i).2.2` almost everywhere; consequently,
     every coordinatewise-response-monotone integrable observable `ψ : (Fin n → 𝒳 × ℝ) → ℝ`
     satisfies
     `∫ z, ψ z ∂(Measure.pi fun _ ↦ μ ⊗ₘ κ₀) ≤ ∫ z, ψ z ∂(Measure.pi fun _ ↦ μ ⊗ₘ κ₁)`.

## Main definitions

* `PaperLib.ProbabilityTheory.condQuantileKernel`: inverse-transform-sampling representation of
  a real-valued Markov kernel `κ : Kernel 𝒳 ℝ`.
* `PaperLib.ProbabilityTheory.condQuantileCouplingKernel`: shared-uniform fiberwise quantile
  coupling kernel of two real-valued Markov kernels `κ₀, κ₁ : Kernel 𝒳 ℝ`.
* `PaperLib.ProbabilityTheory.piCoupledSampleFst`,
  `PaperLib.ProbabilityTheory.piCoupledSampleSnd`: first and second covariate-response sample
  projections on `Fin n → 𝒳 × (ℝ × ℝ)`.

## Main results

* `PaperLib.ProbabilityTheory.measurable_quantile_kernel_Ioo`,
  `PaperLib.ProbabilityTheory.measurable_dite_quantile_kernel`: joint measurability of kernel
  conditional quantiles without standard-Borel assumptions on `𝒳`.
* `PaperLib.ProbabilityTheory.condQuantileKernel_apply`,
  `PaperLib.ProbabilityTheory.condQuantileKernel_eq`: pointwise and global inverse transform
  sampling identities for Markov kernels.
* `PaperLib.ProbabilityTheory.condQuantileCouplingKernel_apply`,
  `PaperLib.ProbabilityTheory.isCoupling_condQuantileCouplingKernel`,
  `PaperLib.ProbabilityTheory.map_swap_condQuantileCouplingKernel`,
  `PaperLib.ProbabilityTheory.isMonotoneCoupling_condQuantileCouplingKernel`,
  `PaperLib.ProbabilityTheory.ae_le_condQuantileCouplingKernel`: fiberwise quantile coupling,
  marginal/swap identities, and monotone coupling under stochastic dominance.
* `PaperLib.ProbabilityTheory.isCoupling_map_compProd_condQuantileCouplingKernel`,
  `PaperLib.ProbabilityTheory.ae_le_compProd_condQuantileCouplingKernel`,
  `PaperLib.ProbabilityTheory.exists_independent_dominating_response`: coupled disintegration on
  `𝒳 × (ℝ × ℝ)` and independent dominating response under uniform conditional domination.
* `PaperLib.ProbabilityTheory.isCoupling_map_pi_compProd_condQuantileCouplingKernel`,
  `PaperLib.ProbabilityTheory.exists_pi_compProd_monotone_realization`,
  `PaperLib.ProbabilityTheory.integral_pi_compProd_le_of_ae_stochasticallyDominated`: `n`-fold
  i.i.d. sample coordinatewise monotone coupling and monotone-observable expectation inequality.

## References

* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol.
  I, Ch. 3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Probability Theory
  and Stochastic Modelling 99, Lemma 4.22, Theorem 8.5, and Ch. 1–4, doi:10.1007/978-3-030-61871-1,
  ISBN 978-3-030-61870-4.

## Tags

conditional quantile, Rosenblatt transform, monotone coupling, stochastic dominance, Markov kernel
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Joint measurability of kernel quantiles and fiberwise coupling kernels -/

section KernelQuantile

/-- For any Markov kernel `κ : Kernel 𝒳 ℝ` on `𝒳`,
`(q : 𝒳 × Ioo (0 : ℝ) 1) ↦ (κ q.1).quantile q.2` is jointly measurable, requiring zero
topological or standard-Borel assumptions on `𝒳`. -/
@[fun_prop]
theorem measurable_quantile_kernel_Ioo {𝒳 : Type*} [MeasurableSpace 𝒳] (κ : Kernel 𝒳 ℝ)
    [IsMarkovKernel κ] :
    Measurable (fun q : 𝒳 × Ioo (0 : ℝ) 1 ↦ (κ q.1).quantile q.2) :=
  Measure.measurable_quantile_cdf_family (fun x ↦ κ x) κ.measurable fun _ ↦ inferInstance

/-- Joint measurability on `𝒳 × ℝ` of the truncated conditional quantile
`(x, u) ↦ if h : u ∈ Ioo (0 : ℝ) 1 then (κ x).quantile u else 0` for any Markov kernel
`κ : Kernel 𝒳 ℝ`. -/
@[fun_prop]
theorem measurable_dite_quantile_kernel {𝒳 : Type*} [MeasurableSpace 𝒳] (κ : Kernel 𝒳 ℝ)
    [IsMarkovKernel κ] :
    Measurable (fun p : 𝒳 × ℝ ↦
      if _ : p.2 ∈ Ioo (0 : ℝ) 1 then (κ p.1).quantile p.2 else 0) := by
  classical
  have hS : MeasurableSet {p : 𝒳 × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} :=
    measurableSet_Ioo.preimage measurable_snd
  refine Measurable.dite (s := {p : 𝒳 × ℝ | p.2 ∈ Ioo (0 : ℝ) 1})
    (f := fun q ↦ (κ q.1.1).quantile q.1.2)
    (g := fun _ ↦ (0 : ℝ)) ?_ measurable_const hS
  have heq : (fun q : {p : 𝒳 × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} ↦ (κ q.1.1).quantile q.1.2) =
      (fun r : 𝒳 × Ioo (0 : ℝ) 1 ↦ (κ r.1).quantile r.2) ∘
        fun q ↦ (q.1.1, ⟨q.1.2, q.2⟩) := rfl
  rw [heq]
  exact (measurable_quantile_kernel_Ioo κ).comp
    ((measurable_fst.comp measurable_subtype_coe).prodMk
      ((measurable_snd.comp measurable_subtype_coe).subtype_mk))

private lemma map_prod_id_const_apply {𝒳 𝒴 𝒵 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] (ν : Measure 𝒴) [SigmaFinite ν]
    {f : 𝒳 × 𝒴 → 𝒵} (hf : Measurable f) (x : 𝒳) :
    (((Kernel.id : Kernel 𝒳 𝒳) ×ₖ Kernel.const 𝒳 ν).map f) x =
      ν.map (fun y ↦ f (x, y)) := by
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod x, Measure.map_map hf measurable_prodMk_left]
  rfl

/-- The **conditional quantile representation** of a real-valued Markov kernel `κ : Kernel 𝒳 ℝ`,
pushing the open-unit-interval uniform law `volume.restrict (Ioo (0 : ℝ) 1)` forward along the
conditional quantile `(x, u) ↦ if u ∈ Ioo 0 1 then (κ x).quantile u else 0`. -/
def condQuantileKernel {𝒳 : Type*} [MeasurableSpace 𝒳] (κ : Kernel 𝒳 ℝ) : Kernel 𝒳 ℝ :=
  ((Kernel.id : Kernel 𝒳 𝒳) ×ₖ Kernel.const 𝒳 (volume.restrict (Ioo (0 : ℝ) 1))).map
    (fun p : 𝒳 × ℝ ↦ if _ : p.2 ∈ Ioo (0 : ℝ) 1 then (κ p.1).quantile p.2 else 0)

/-- The conditional quantile representation `condQuantileKernel κ` of a Markov kernel `κ` is a
Markov kernel. -/
instance instIsMarkovKernelCondQuantileKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ : Kernel 𝒳 ℝ) [IsMarkovKernel κ] :
    IsMarkovKernel (condQuantileKernel κ) := by
  have hunif : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact Kernel.IsMarkovKernel.map _ (measurable_dite_quantile_kernel κ)

/-- **Pointwise inverse transform sampling for Markov kernels**: for every `x : 𝒳`,
`condQuantileKernel κ x = κ x`. -/
@[simp, grind =]
theorem condQuantileKernel_apply {𝒳 : Type*} [MeasurableSpace 𝒳] (κ : Kernel 𝒳 ℝ)
    [IsMarkovKernel κ] (x : 𝒳) :
    condQuantileKernel κ x = κ x := by
  classical
  have hf_m := measurable_dite_quantile_kernel κ
  rw [condQuantileKernel, map_prod_id_const_apply (volume.restrict (Ioo (0 : ℝ) 1)) hf_m x]
  have hae : (fun u : ℝ ↦ if _ : u ∈ Ioo (0 : ℝ) 1 then (κ x).quantile u else 0) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] (κ x).quantile := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact dite_eq_left hu
  rw [Measure.map_congr hae]
  exact (κ x).map_quantile_volume_Ioo

/-- **Global inverse transform sampling identity for Markov kernels**:
`condQuantileKernel κ = κ`. -/
theorem condQuantileKernel_eq {𝒳 : Type*} [MeasurableSpace 𝒳] (κ : Kernel 𝒳 ℝ)
    [IsMarkovKernel κ] :
    condQuantileKernel κ = κ := by
  ext1 x
  exact condQuantileKernel_apply κ x

/-- The **conditional quantile coupling kernel** of two real-valued Markov kernels
`κ₀, κ₁ : Kernel 𝒳 ℝ`: at each covariate `x : 𝒳`, both conditional quantiles are evaluated at a
single uniform variable `u ∈ Ioo (0 : ℝ) 1`. -/
def condQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) :
    Kernel 𝒳 (ℝ × ℝ) :=
  ((Kernel.id : Kernel 𝒳 𝒳) ×ₖ Kernel.const 𝒳 (volume.restrict (Ioo (0 : ℝ) 1))).map
    (fun p : 𝒳 × ℝ ↦
      (if _ : p.2 ∈ Ioo (0 : ℝ) 1 then (κ₀ p.1).quantile p.2 else 0,
       if _ : p.2 ∈ Ioo (0 : ℝ) 1 then (κ₁ p.1).quantile p.2 else 0))

/-- The conditional quantile coupling kernel `condQuantileCouplingKernel κ₀ κ₁` of two Markov
kernels `κ₀` and `κ₁` is a Markov kernel. -/
instance instIsMarkovKernelCondQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    IsMarkovKernel (condQuantileCouplingKernel κ₀ κ₁) := by
  have hunif : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact Kernel.IsMarkovKernel.map _
    ((measurable_dite_quantile_kernel κ₀).prodMk (measurable_dite_quantile_kernel κ₁))

/-- **Exact fiberwise quantile coupling identity**: at every `x : 𝒳`,
`condQuantileCouplingKernel κ₀ κ₁ x = (κ₀ x).quantileCoupling (κ₁ x)`. -/
@[simp, grind =]
theorem condQuantileCouplingKernel_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] (x : 𝒳) :
    condQuantileCouplingKernel κ₀ κ₁ x = (κ₀ x).quantileCoupling (κ₁ x) := by
  classical
  have hf_m := (measurable_dite_quantile_kernel κ₀).prodMk (measurable_dite_quantile_kernel κ₁)
  rw [condQuantileCouplingKernel,
    map_prod_id_const_apply (volume.restrict (Ioo (0 : ℝ) 1)) hf_m x, Measure.quantileCoupling_def]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact Prod.ext (dite_eq_left hu) (dite_eq_left hu)

/-- At every `x : 𝒳`, `condQuantileCouplingKernel κ₀ κ₁ x` is a transport coupling of
`κ₀ x` and `κ₁ x`. -/
theorem isCoupling_condQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] (x : 𝒳) :
    TauCeti.IsCoupling (condQuantileCouplingKernel κ₀ κ₁ x) (κ₀ x) (κ₁ x) := by
  rw [condQuantileCouplingKernel_apply]
  exact (κ₀ x).isCoupling_quantileCoupling (κ₁ x)

/-- First-coordinate marginal of `condQuantileCouplingKernel κ₀ κ₁` equals `κ₀`. -/
@[simp, grind =]
theorem map_fst_condQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    (condQuantileCouplingKernel κ₀ κ₁).map Prod.fst = κ₀ := by
  ext x s hs
  rw [Kernel.map_apply' _ measurable_fst x hs, ← Measure.map_apply measurable_fst hs]
  exact congrArg (fun ν : Measure ℝ ↦ ν s) (isCoupling_condQuantileCouplingKernel κ₀ κ₁ x).fst_eq

/-- Second-coordinate marginal of `condQuantileCouplingKernel κ₀ κ₁` equals `κ₁`. -/
@[simp, grind =]
theorem map_snd_condQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    (condQuantileCouplingKernel κ₀ κ₁).map Prod.snd = κ₁ := by
  ext x s hs
  rw [Kernel.map_apply' _ measurable_snd x hs, ← Measure.map_apply measurable_snd hs]
  exact congrArg (fun ν : Measure ℝ ↦ ν s) (isCoupling_condQuantileCouplingKernel κ₀ κ₁ x).snd_eq

/-- Swapping coordinates in `condQuantileCouplingKernel κ₀ κ₁` interchanges the two kernels. -/
@[simp]
theorem map_swap_condQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    (condQuantileCouplingKernel κ₀ κ₁).map Prod.swap = condQuantileCouplingKernel κ₁ κ₀ := by
  ext1 x
  rw [Kernel.map_apply _ measurable_swap, condQuantileCouplingKernel_apply,
    condQuantileCouplingKernel_apply, Measure.map_swap_quantileCoupling]

/-- Whenever `IsStochasticallyDominated (κ₀ x) (κ₁ x)` holds at `x : 𝒳`,
`condQuantileCouplingKernel κ₀ κ₁ x` is a monotone coupling of `κ₀ x` and `κ₁ x`. -/
theorem isMonotoneCoupling_condQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] {x : 𝒳}
    (hdom : IsStochasticallyDominated (κ₀ x) (κ₁ x)) :
    IsMonotoneCoupling (condQuantileCouplingKernel κ₀ κ₁ x) (κ₀ x) (κ₁ x) := by
  rw [condQuantileCouplingKernel_apply, isMonotoneCoupling_iff]
  exact ⟨(κ₀ x).isCoupling_quantileCoupling (κ₁ x),
    (κ₀ x).ae_fst_le_snd_quantileCoupling (κ₁ x)
      ((isStochasticallyDominated_iff_cdf_le (κ₀ x) (κ₁ x)).mp hdom)⟩

/-- Almost-everywhere ordering `z.1 ≤ z.2` on the fiber `condQuantileCouplingKernel κ₀ κ₁ x`
whenever `IsStochasticallyDominated (κ₀ x) (κ₁ x)`. -/
theorem ae_le_condQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] {x : 𝒳}
    (hdom : IsStochasticallyDominated (κ₀ x) (κ₁ x)) :
    ∀ᵐ z ∂condQuantileCouplingKernel κ₀ κ₁ x, z.1 ≤ z.2 :=
  (isMonotoneCoupling_condQuantileCouplingKernel κ₀ κ₁ hdom).ae_le

end KernelQuantile

/-! ### Part 2: Covariate-response disintegration coupling and uniform domination -/

section CompProdCoupling

/-- Pushing `μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁` forward along `(x, y₀, y₁) ↦ (x, y₀)`
recovers `μ ⊗ₘ κ₀`. -/
@[simp, grind =]
theorem map_fst_snd_compProd_condQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    (μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁).map (fun q : 𝒳 × (ℝ × ℝ) ↦ (q.1, q.2.1)) =
      μ ⊗ₘ κ₀ := by
  change (μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁).map (Prod.map id Prod.fst) = μ ⊗ₘ κ₀
  rw [← Measure.compProd_map measurable_fst, map_fst_condQuantileCouplingKernel]

/-- Pushing `μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁` forward along `(x, y₀, y₁) ↦ (x, y₁)`
recovers `μ ⊗ₘ κ₁`. -/
@[simp, grind =]
theorem map_snd_snd_compProd_condQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    (μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁).map (fun q : 𝒳 × (ℝ × ℝ) ↦ (q.1, q.2.2)) =
      μ ⊗ₘ κ₁ := by
  change (μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁).map (Prod.map id Prod.snd) = μ ⊗ₘ κ₁
  rw [← Measure.compProd_map measurable_snd, map_snd_condQuantileCouplingKernel]

/-- Pushing `μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁` forward along
`(x, y₀, y₁) ↦ ((x, y₀), (x, y₁))` produces a genuine coupling of `μ ⊗ₘ κ₀` and `μ ⊗ₘ κ₁`
concentrated on shared covariates. -/
theorem isCoupling_map_compProd_condQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    TauCeti.IsCoupling
      ((μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁).map
        (fun q : 𝒳 × (ℝ × ℝ) ↦ ((q.1, q.2.1), (q.1, q.2.2))))
      (μ ⊗ₘ κ₀) (μ ⊗ₘ κ₁) where
  fst_eq := by
    have hm : Measurable (fun q : 𝒳 × (ℝ × ℝ) ↦ ((q.1, q.2.1), (q.1, q.2.2))) :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    rw [Measure.fst, Measure.map_map measurable_fst hm]
    exact map_fst_snd_compProd_condQuantileCouplingKernel μ κ₀ κ₁
  snd_eq := by
    have hm : Measurable (fun q : 𝒳 × (ℝ × ℝ) ↦ ((q.1, q.2.1), (q.1, q.2.2))) :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    rw [Measure.snd, Measure.map_map measurable_snd hm]
    exact map_snd_snd_compProd_condQuantileCouplingKernel μ κ₀ κ₁

/-- Under `μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁`, if `IsStochasticallyDominated (κ₀ x) (κ₁ x)`
holds for `μ`-almost every `x`, then `q.2.1 ≤ q.2.2` holds almost everywhere on `𝒳 × (ℝ × ℝ)`. -/
theorem ae_le_compProd_condQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (hdom : ∀ᵐ x ∂μ, IsStochasticallyDominated (κ₀ x) (κ₁ x)) :
    ∀ᵐ q ∂(μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁), q.2.1 ≤ q.2.2 := by
  have hmeas : MeasurableSet {q : 𝒳 × (ℝ × ℝ) | q.2.1 ≤ q.2.2} :=
    measurableSet_le (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  exact (Measure.ae_compProd_iff hmeas).mpr
    (hdom.mono fun x hx ↦ ae_le_condQuantileCouplingKernel κ₀ κ₁ hx)

/-- **Uniform conditional stochastic domination yields an independent dominating response**:
given a covariate probability measure `μ` on `𝒳`, a response Markov kernel `κ₀ : Kernel 𝒳 ℝ`, and
a reference probability measure `ν : Measure ℝ` such that `IsStochasticallyDominated (κ₀ x) ν` for
`μ`-almost every `x`, the coupled measure
`Q := μ ⊗ₘ condQuantileCouplingKernel κ₀ (Kernel.const 𝒳 ν)` on `𝒳 × (ℝ × ℝ)` is a probability
measure satisfying:
1. `(X, Y₀)` has law `μ ⊗ₘ κ₀`;
2. `(X, Z)` has exact product law `μ.prod ν` (`Z` is independent of `X` with marginal `ν`);
3. `Y₀ ≤ Z` holds `Q`-almost everywhere. -/
theorem exists_independent_dominating_response {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (κ₀ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hdom : ∀ᵐ x ∂μ, IsStochasticallyDominated (κ₀ x) ν) :
    ∃ Q : Measure (𝒳 × (ℝ × ℝ)), IsProbabilityMeasure Q ∧
      Q.map (fun q ↦ (q.1, q.2.1)) = μ ⊗ₘ κ₀ ∧
      Q.map (fun q ↦ (q.1, q.2.2)) = μ.prod ν ∧
      (∀ᵐ q ∂Q, q.2.1 ≤ q.2.2) := by
  let Q := μ ⊗ₘ condQuantileCouplingKernel κ₀ (Kernel.const 𝒳 ν)
  refine ⟨Q, inferInstance,
    map_fst_snd_compProd_condQuantileCouplingKernel μ κ₀ (Kernel.const 𝒳 ν), ?_, ?_⟩
  · rw [map_snd_snd_compProd_condQuantileCouplingKernel μ κ₀ (Kernel.const 𝒳 ν),
      Measure.compProd_const]
  · refine ae_le_compProd_condQuantileCouplingKernel μ κ₀ (Kernel.const 𝒳 ν) ?_
    filter_upwards [hdom] with x hx
    simpa [Kernel.const_apply] using hx

end CompProdCoupling

/-! ### Part 3: `n`-fold i.i.d. product sample coupling and monotone test inequality -/

section ProductSampleCoupling

/-- First sample projection `ω ↦ fun i ↦ ((ω i).1, (ω i).2.1)` from `n` coupled triples. -/
def piCoupledSampleFst {𝒳 : Type*} (n : ℕ) (ω : Fin n → 𝒳 × (ℝ × ℝ)) : Fin n → 𝒳 × ℝ :=
  fun i ↦ ((ω i).1, (ω i).2.1)

/-- Second sample projection `ω ↦ fun i ↦ ((ω i).1, (ω i).2.2)` from `n` coupled triples. -/
def piCoupledSampleSnd {𝒳 : Type*} (n : ℕ) (ω : Fin n → 𝒳 × (ℝ × ℝ)) : Fin n → 𝒳 × ℝ :=
  fun i ↦ ((ω i).1, (ω i).2.2)

/-- Pointwise coordinate evaluation of `piCoupledSampleFst`. -/
@[grind =]
theorem piCoupledSampleFst_apply {𝒳 : Type*} (n : ℕ) (ω : Fin n → 𝒳 × (ℝ × ℝ)) (i : Fin n) :
    piCoupledSampleFst n ω i = ((ω i).1, (ω i).2.1) := by rfl

/-- Pointwise coordinate evaluation of `piCoupledSampleSnd`. -/
@[grind =]
theorem piCoupledSampleSnd_apply {𝒳 : Type*} (n : ℕ) (ω : Fin n → 𝒳 × (ℝ × ℝ)) (i : Fin n) :
    piCoupledSampleSnd n ω i = ((ω i).1, (ω i).2.2) := by rfl

/-- Measurability of the first `n`-fold coupled sample projection `piCoupledSampleFst`. -/
@[fun_prop]
theorem measurable_piCoupledSampleFst {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ) :
    Measurable (piCoupledSampleFst (𝒳 := 𝒳) n) :=
  Measurable.of_eval fun i ↦
    ((measurable_fst).comp (measurable_pi_apply i)).prodMk
      ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply i))

/-- Measurability of the second `n`-fold coupled sample projection `piCoupledSampleSnd`. -/
@[fun_prop]
theorem measurable_piCoupledSampleSnd {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ) :
    Measurable (piCoupledSampleSnd (𝒳 := 𝒳) n) :=
  Measurable.of_eval fun i ↦
    ((measurable_fst).comp (measurable_pi_apply i)).prodMk
      ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply i))

/-- Pushing `(Measure.pi fun _ : Fin n ↦ μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁)` forward along
`piCoupledSampleFst n` recovers the `n`-fold i.i.d. product law
`Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₀`. -/
theorem map_piCoupledSampleFst {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁).map
        (piCoupledSampleFst n) =
      Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₀ := by
  have hm : Measurable (fun q : 𝒳 × (ℝ × ℝ) ↦ (q.1, q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [show piCoupledSampleFst n = fun ω i ↦ (fun q : 𝒳 × (ℝ × ℝ) ↦ (q.1, q.2.1)) (ω i) from rfl,
    Measure.pi_map_pi fun _ ↦ hm.aemeasurable]
  simp only [map_fst_snd_compProd_condQuantileCouplingKernel]

/-- Pushing `(Measure.pi fun _ : Fin n ↦ μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁)` forward along
`piCoupledSampleSnd n` recovers the `n`-fold i.i.d. product law
`Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₁`. -/
theorem map_piCoupledSampleSnd {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁).map
        (piCoupledSampleSnd n) =
      Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₁ := by
  have hm : Measurable (fun q : 𝒳 × (ℝ × ℝ) ↦ (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [show piCoupledSampleSnd n = fun ω i ↦ (fun q : 𝒳 × (ℝ × ℝ) ↦ (q.1, q.2.2)) (ω i) from rfl,
    Measure.pi_map_pi fun _ ↦ hm.aemeasurable]
  simp only [map_snd_snd_compProd_condQuantileCouplingKernel]

/-- Pushing `(Measure.pi fun _ : Fin n ↦ μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁)` forward along
`(piCoupledSampleFst n, piCoupledSampleSnd n)` produces a transport coupling of
`Measure.pi (fun _ : Fin n ↦ μ ⊗ₘ κ₀)` and `Measure.pi (fun _ : Fin n ↦ μ ⊗ₘ κ₁)`. -/
theorem isCoupling_map_pi_compProd_condQuantileCouplingKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] (n : ℕ) :
    TauCeti.IsCoupling
      ((Measure.pi fun _ : Fin n ↦ μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁).map
        (fun ω ↦ (piCoupledSampleFst n ω, piCoupledSampleSnd n ω)))
      (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₀)
      (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₁) where
  fst_eq := by
    have hm := (measurable_piCoupledSampleFst (𝒳 := 𝒳) n).prodMk (measurable_piCoupledSampleSnd n)
    rw [Measure.fst, Measure.map_map measurable_fst hm]
    exact map_piCoupledSampleFst μ κ₀ κ₁ n
  snd_eq := by
    have hm := (measurable_piCoupledSampleFst (𝒳 := 𝒳) n).prodMk (measurable_piCoupledSampleSnd n)
    rw [Measure.snd, Measure.map_map measurable_snd hm]
    exact map_piCoupledSampleSnd μ κ₀ κ₁ n

/-- **Coordinatewise monotone realization of `n` i.i.d. covariate-response samples**:
if `κ₀ x` is stochastically dominated by `κ₁ x` for `μ`-almost every `x : 𝒳`, then on the product
probability space `PQ := Measure.pi (fun _ : Fin n ↦ μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁)` the
two measurable sample projections `piCoupledSampleFst n` and `piCoupledSampleSnd n` have exact laws
`Measure.pi (fun _ : Fin n ↦ μ ⊗ₘ κ₀)` and `Measure.pi (fun _ : Fin n ↦ μ ⊗ₘ κ₁)`, share identical
covariates `(piCoupledSampleFst n ω i).1 = (piCoupledSampleSnd n ω i).1` everywhere, and satisfy
`(piCoupledSampleFst n ω i).2 ≤ (piCoupledSampleSnd n ω i).2` for all `i : Fin n` `PQ`-almost
everywhere (requiring zero diagonal-measurability hypotheses on `𝒳`). -/
theorem exists_pi_compProd_monotone_realization {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (hdom : ∀ᵐ x ∂μ, IsStochasticallyDominated (κ₀ x) (κ₁ x)) (n : ℕ) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin n ↦ μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁),
      ∀ i : Fin n,
        (piCoupledSampleFst n ω i).1 = (piCoupledSampleSnd n ω i).1 ∧
          (piCoupledSampleFst n ω i).2 ≤ (piCoupledSampleSnd n ω i).2 := by
  let Q := μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁
  have hcoord : ∀ i : Fin n, ∀ᵐ ω ∂(Measure.pi fun _ : Fin n ↦ Q), (ω i).2.1 ≤ (ω i).2.2 :=
      fun i ↦ by
    have hmp : MeasurePreserving (Function.eval i) (Measure.pi fun _ : Fin n ↦ Q) Q :=
      measurePreserving_eval (fun _ : Fin n ↦ Q) i
    exact hmp.quasiMeasurePreserving.ae (ae_le_compProd_condQuantileCouplingKernel μ κ₀ κ₁ hdom)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω i
  exact ⟨rfl, hω i⟩

/-- **Monotone observable expectation inequality for `n`-fold i.i.d. covariate-response samples**:
if `IsStochasticallyDominated (κ₀ x) (κ₁ x)` holds for `μ`-almost every `x : 𝒳` and
`ψ : (Fin n → 𝒳 × ℝ) → ℝ` is measurable, integrable under both `n`-fold product laws, and
nondecreasing in the response coordinates whenever the covariate coordinates agree, then
`∫ z, ψ z ∂(Measure.pi fun _ ↦ μ ⊗ₘ κ₀) ≤ ∫ z, ψ z ∂(Measure.pi fun _ ↦ μ ⊗ₘ κ₁)`. -/
theorem integral_pi_compProd_le_of_ae_stochasticallyDominated {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (hdom : ∀ᵐ x ∂μ, IsStochasticallyDominated (κ₀ x) (κ₁ x)) {n : ℕ}
    {ψ : (Fin n → 𝒳 × ℝ) → ℝ} (hψ_m : Measurable ψ)
    (hint₀ : Integrable ψ (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₀))
    (hint₁ : Integrable ψ (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₁))
    (hmono : ∀ z₀ z₁ : Fin n → 𝒳 × ℝ,
      (∀ i, (z₀ i).1 = (z₁ i).1 ∧ (z₀ i).2 ≤ (z₁ i).2) → ψ z₀ ≤ ψ z₁) :
    ∫ z, ψ z ∂(Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₀) ≤
      ∫ z, ψ z ∂(Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₁) := by
  let PQ := Measure.pi fun _ : Fin n ↦ μ ⊗ₘ condQuantileCouplingKernel κ₀ κ₁
  have h0 : ∫ z, ψ z ∂(Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₀) =
      ∫ ω, ψ (piCoupledSampleFst n ω) ∂PQ := by
    rw [← map_piCoupledSampleFst μ κ₀ κ₁ n,
      integral_map (measurable_piCoupledSampleFst n).aemeasurable hψ_m.aestronglyMeasurable]
  have h1 : ∫ z, ψ z ∂(Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₁) =
      ∫ ω, ψ (piCoupledSampleSnd n ω) ∂PQ := by
    rw [← map_piCoupledSampleSnd μ κ₀ κ₁ n,
      integral_map (measurable_piCoupledSampleSnd n).aemeasurable hψ_m.aestronglyMeasurable]
  have hi0 : Integrable (fun ω ↦ ψ (piCoupledSampleFst n ω)) PQ := by
    rw [← map_piCoupledSampleFst μ κ₀ κ₁ n] at hint₀
    exact (integrable_map_measure hint₀.aestronglyMeasurable
      (measurable_piCoupledSampleFst n).aemeasurable).mp hint₀
  have hi1 : Integrable (fun ω ↦ ψ (piCoupledSampleSnd n ω)) PQ := by
    rw [← map_piCoupledSampleSnd μ κ₀ κ₁ n] at hint₁
    exact (integrable_map_measure hint₁.aestronglyMeasurable
      (measurable_piCoupledSampleSnd n).aemeasurable).mp hint₁
  rw [h0, h1]
  refine integral_mono_ae hi0 hi1 ?_
  filter_upwards [exists_pi_compProd_monotone_realization μ κ₀ κ₁ hdom n] with ω hω
  exact hmono _ _ hω

end ProductSampleCoupling

/-! ### Part 4: Non-vacuity sanity check on Gaussian shift kernels -/

section Examples

private lemma isStochasticallyDominated_gaussianReal_of_mean_le {m₀ m₁ : ℝ} (hm : m₀ ≤ m₁)
    (v : ℝ≥0) :
    IsStochasticallyDominated (gaussianReal m₀ v) (gaussianReal m₁ v) := by
  rw [isStochasticallyDominated_iff_cdf_le]
  intro y
  by_cases hv : v = 0
  · subst hv
    rw [TauCeti.Probability.cdf_gaussianReal_zero, TauCeti.Probability.cdf_gaussianReal_zero]
    split_ifs with h1 h0
    · exact le_rfl
    · exact False.elim (h0 (hm.trans h1))
    · norm_num
    · exact le_rfl
  · rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m₀ hv,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m₁ hv]
    exact (cdf (gaussianReal 0 1)).mono
      (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

-- Non-vacuity sanity check: non-constant Gaussian location-shift Markov kernels
-- `x ↦ gaussianReal (sin x) 1` and `x ↦ gaussianReal (sin x + 1) 1` on `ℝ` have distinct
-- fibers at every covariate `x` and satisfy fiberwise almost-everywhere ordering under
-- `condQuantileCouplingKernel`.
example :
    ∃ (κ₀ κ₁ : Kernel ℝ ℝ) (_ : IsMarkovKernel κ₀) (_ : IsMarkovKernel κ₁),
      (∀ x : ℝ, κ₀ x ≠ κ₁ x) ∧
      (∀ x : ℝ, IsStochasticallyDominated (κ₀ x) (κ₁ x)) ∧
      (∀ x : ℝ, ∀ᵐ z ∂condQuantileCouplingKernel κ₀ κ₁ x, z.1 ≤ z.2) := by
  let κ₀ : Kernel ℝ ℝ :=
    ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ Real.sin p.1 + p.2)
  let κ₁ : Kernel ℝ ℝ :=
    ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ Real.sin p.1 + 1 + p.2)
  have hm₀ : Measurable (fun p : ℝ × ℝ ↦ Real.sin p.1 + p.2) :=
    (Real.continuous_sin.measurable.comp measurable_fst).add measurable_snd
  have hm₁ : Measurable (fun p : ℝ × ℝ ↦ Real.sin p.1 + 1 + p.2) :=
    ((Real.continuous_sin.measurable.comp measurable_fst).add measurable_const).add measurable_snd
  have hmk₀ : IsMarkovKernel κ₀ := Kernel.IsMarkovKernel.map _ hm₀
  have hmk₁ : IsMarkovKernel κ₁ := Kernel.IsMarkovKernel.map _ hm₁
  have hκ₀_eq : ∀ x : ℝ, κ₀ x = gaussianReal (Real.sin x) 1 := fun x ↦ by
    dsimp [κ₀]
    rw [map_prod_id_const_apply (gaussianReal 0 1) hm₀ x]
    change (gaussianReal 0 1).map (fun y ↦ Real.sin x + y) = gaussianReal (Real.sin x) 1
    rw [gaussianReal_map_const_add, zero_add]
  have hκ₁_eq : ∀ x : ℝ, κ₁ x = gaussianReal (Real.sin x + 1) 1 := fun x ↦ by
    dsimp [κ₁]
    rw [map_prod_id_const_apply (gaussianReal 0 1) hm₁ x]
    change (gaussianReal 0 1).map (fun y ↦ (Real.sin x + 1) + y) =
      gaussianReal (Real.sin x + 1) 1
    rw [gaussianReal_map_const_add, zero_add]
  refine ⟨κ₀, κ₁, hmk₀, hmk₁, ?_, ?_, ?_⟩
  · intro x h_eq
    have hmean0 : ∫ y, y ∂(κ₀ x) = Real.sin x := by rw [hκ₀_eq x, integral_id_gaussianReal]
    have hmean1 : ∫ y, y ∂(κ₁ x) = Real.sin x + 1 := by rw [hκ₁_eq x, integral_id_gaussianReal]
    rw [h_eq] at hmean0
    linarith
  · intro x
    rw [hκ₀_eq x, hκ₁_eq x]
    exact isStochasticallyDominated_gaussianReal_of_mean_le (by linarith) 1
  · intro x
    refine ae_le_condQuantileCouplingKernel κ₀ κ₁ ?_
    rw [hκ₀_eq x, hκ₁_eq x]
    exact isStochasticallyDominated_gaussianReal_of_mean_le (by linarith) 1

end Examples

end PaperLib.ProbabilityTheory
