/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Compactness
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Weak Neumann Poisson Equations and Minimum-Energy Conservative Flux Reconstruction

This module develops the variational $W^{1,2}(\Omega, \mu)$ theory of homogeneous Neumann Poisson
equations $-\Delta q = A$ ($\partial_n q = 0$ on $\partial\Omega$) and minimum-energy conservative
flux reconstructions $\mathbf{F} = -\nabla q$ in $L^2(\Omega, \mu; E)$ minimizing
$\frac{1}{2}\|\mathbf{F}\|_{L^2}^2$ subject to $\nabla \cdot \mathbf{F} = A$ in $\Omega$ and
$\mathbf{F} \cdot \mathbf{n} = 0$ on $\partial\Omega$, under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.IsWeakNeumannFlux`,
  `PaperLib.Analysis.PDE.isWeakNeumannFlux_iff`,
  `PaperLib.Analysis.PDE.isWeakNeumannFlux_iff_setIntegral`: variational definition of an
  $L^2$-conservative flux for $A$ with homogeneous normal boundary trace.
* `PaperLib.Analysis.PDE.IsWeakNeumannPoisson`,
  `PaperLib.Analysis.PDE.isWeakNeumannPoisson_iff`,
  `PaperLib.Analysis.PDE.isWeakNeumannPoisson_iff_isWeakNeumannFlux_neg_gradient`: variational
  formulation of $-\Delta q = A$ with homogeneous Neumann boundary condition.
* `PaperLib.Analysis.PDE.IsWeakNeumannPoisson.add_const`,
  `PaperLib.Analysis.PDE.IsWeakNeumannFlux.setIntegral_eq_zero`,
  `PaperLib.Analysis.PDE.IsWeakNeumannPoisson.setIntegral_eq_zero`,
  `PaperLib.Analysis.PDE.IsWeakNeumannPoisson.sub_ae_eq_const`: constant-shift invariance,
  necessary zero-mean compatibility condition, and uniqueness up to additive constants on
  preconnected open domains.
* `PaperLib.Analysis.PDE.zeroMeanW1pSubmodule`,
  `PaperLib.Analysis.PDE.isClosed_zeroMeanW1pSubmodule`,
  `PaperLib.Analysis.PDE.instCompleteSpaceZeroMeanW1pSubmodule`,
  `PaperLib.Analysis.PDE.mem_zeroMeanW1pSubmodule_iff`,
  `PaperLib.Analysis.PDE.HasPoincareWirtinger`,
  `PaperLib.Analysis.PDE.hasPoincareWirtinger_iff`,
  `PaperLib.Analysis.PDE.hasPoincareWirtinger_of_isCompactOperator`,
  `PaperLib.Analysis.PDE.hasPoincareWirtinger_of_convex`,
  `PaperLib.Analysis.PDE.hasPoincareWirtinger_of_isLipschitzDomainWith`: closed zero-mean Sobolev
  subspace and Poincaré–Wirtinger inequality on compact-embedding, convex, and bounded Lipschitz
  domains.
* `PaperLib.Analysis.PDE.existsUnique_isWeakNeumannPoisson_zeroMean`: Lax–Milgram existence and
  uniqueness of zero-mean weak homogeneous Neumann Poisson solutions for zero-mean $L^2$ data.
* `PaperLib.Analysis.PDE.isWeakNeumannFlux_norm_sq_eq`,
  `PaperLib.Analysis.PDE.existsUnique_minEnergy_isWeakNeumannFlux`: Pythagorean energy identity and
  existence/uniqueness of the minimum-energy conservative flux $\mathbf{F}^* = -\nabla q_0$.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS Graduate Studies in Mathematics 19,
  2010.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM Classics in Applied Mathematics 69,
  2011.
* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer, 1973.
* W. P. Ziemer, *Weakly Differentiable Functions*, Springer Graduate Texts in Mathematics 120,
  1989.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Bornology MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

section WeakFluxDefs

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)

/-- A vector field `F ∈ L²(Ω, μ; E)` is an admissible weak conservative flux for `A ∈ L²(Ω, μ)`
with homogeneous normal boundary condition `F · n = 0` on `∂Ω` if
`⟪F, ∇φ⟫_{L²(Ω)} = -⟪A, φ⟫_{L²(Ω)}` for all `φ ∈ W^{1,2}(Ω, μ)`. -/
def IsWeakNeumannFlux (A : Lp ℝ 2 (mu.restrict (Omega : Set E)))
    (F : Lp E 2 (mu.restrict (Omega : Set E))) : Prop :=
  ∀ φ : W1p mu Omega 2, ⟪F, W1p.gradient φ⟫_ℝ = -⟪A, W1p.value φ⟫_ℝ

/-- Equivalence characterization of `IsWeakNeumannFlux`. -/
theorem isWeakNeumannFlux_iff (A : Lp ℝ 2 (mu.restrict (Omega : Set E)))
    (F : Lp E 2 (mu.restrict (Omega : Set E))) :
    IsWeakNeumannFlux mu Omega A F ↔
      ∀ φ : W1p mu Omega 2, ⟪F, W1p.gradient φ⟫_ℝ = -⟪A, W1p.value φ⟫_ℝ :=
  Iff.rfl

/-- Integral formulation of `IsWeakNeumannFlux`:
`∫_Ω ⟪F x, ∇φ x⟫ dμ = -∫_Ω A x * φ x dμ` for every `φ ∈ W^{1,2}(Ω, μ)`. -/
theorem isWeakNeumannFlux_iff_setIntegral (A : Lp ℝ 2 (mu.restrict (Omega : Set E)))
    (F : Lp E 2 (mu.restrict (Omega : Set E))) :
    IsWeakNeumannFlux mu Omega A F ↔
      ∀ φ : W1p mu Omega 2,
        ∫ x in (Omega : Set E), ⟪F x, W1p.gradient φ x⟫_ℝ ∂mu =
          -∫ x in (Omega : Set E), A x * W1p.value φ x ∂mu := by
  refine forall_congr' fun φ ↦ ?_
  have hL : ⟪F, W1p.gradient φ⟫_ℝ =
      ∫ x in (Omega : Set E), ⟪F x, W1p.gradient φ x⟫_ℝ ∂mu :=
    L2.inner_def F (W1p.gradient φ)
  have hR : ⟪A, W1p.value φ⟫_ℝ =
      ∫ x in (Omega : Set E), A x * W1p.value φ x ∂mu := by
    rw [L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [RCLike.inner_apply, mul_comm])
  rw [hL, hR]

/-- A Sobolev potential `q ∈ W^{1,2}(Ω, μ)` solves the weak homogeneous Neumann Poisson equation
`-Δ q = A` in `Ω`, `∂_n q = 0` on `∂Ω`, if `⟪∇q, ∇φ⟫_{L²(Ω)} = ⟪A, φ⟫_{L²(Ω)}` for every
`φ ∈ W^{1,2}(Ω, μ)`. -/
def IsWeakNeumannPoisson (A : Lp ℝ 2 (mu.restrict (Omega : Set E))) (q : W1p mu Omega 2) :
    Prop :=
  ∀ φ : W1p mu Omega 2, ⟪W1p.gradient q, W1p.gradient φ⟫_ℝ = ⟪A, W1p.value φ⟫_ℝ

/-- Equivalence characterization of `IsWeakNeumannPoisson`. -/
theorem isWeakNeumannPoisson_iff (A : Lp ℝ 2 (mu.restrict (Omega : Set E)))
    (q : W1p mu Omega 2) :
    IsWeakNeumannPoisson mu Omega A q ↔
      ∀ φ : W1p mu Omega 2, ⟪W1p.gradient q, W1p.gradient φ⟫_ℝ = ⟪A, W1p.value φ⟫_ℝ :=
  Iff.rfl

/-- Equivalence between weak homogeneous Neumann Poisson solutions `q` and admissible weak
conservative gradient fluxes `F = -∇q`. -/
theorem isWeakNeumannPoisson_iff_isWeakNeumannFlux_neg_gradient
    (A : Lp ℝ 2 (mu.restrict (Omega : Set E))) (q : W1p mu Omega 2) :
    IsWeakNeumannPoisson mu Omega A q ↔ IsWeakNeumannFlux mu Omega A (-W1p.gradient q) := by
  simp only [isWeakNeumannPoisson_iff, isWeakNeumannFlux_iff, inner_neg_left, neg_inj]

end WeakFluxDefs

section ConstInnerHelper

private lemma inner_const_one_eq_setIntegral {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] {mu : Measure E} {Omega : Opens E}
    [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    (f : Lp ℝ 2 (mu.restrict (Omega : Set E))) :
    ⟪f, Lp.const 2 (mu.restrict (Omega : Set E)) (1 : ℝ)⟫_ℝ =
      ∫ x in (Omega : Set E), f x ∂mu := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 (mu.restrict (Omega : Set E)) (1 : ℝ)] with x hx
  have hx1 : (Lp.const 2 (mu.restrict (Omega : Set E)) (1 : ℝ)) x = (1 : ℝ) := by
    simpa [Function.const_apply] using hx
  rw [RCLike.inner_apply, conj_trivial, hx1, one_mul]

end ConstInnerHelper

section WeakFluxProps

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- Adding a constant Sobolev function preserves `IsWeakNeumannPoisson` when `μ(Ω) < ∞`. -/
theorem IsWeakNeumannPoisson.add_const [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    {A : Lp ℝ 2 (mu.restrict (Omega : Set E))} {q : W1p mu Omega 2}
    (hq : IsWeakNeumannPoisson mu Omega A q) (c : ℝ) :
    IsWeakNeumannPoisson mu Omega A (q + W1p.const c) := fun φ ↦ by
  rw [← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply,
    W1p.gradient_const, add_zero]
  exact hq φ

/-- **Necessary zero-mean compatibility condition** for weak conservative fluxes: on a
finite-measure domain `Ω`, any `A ∈ L²(Ω, μ)` admitting a weak conservative flux `F` with
`F · n = 0` satisfies `∫_Ω A dμ = 0`. -/
theorem IsWeakNeumannFlux.setIntegral_eq_zero [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    {A : Lp ℝ 2 (mu.restrict (Omega : Set E))} {F : Lp E 2 (mu.restrict (Omega : Set E))}
    (hF : IsWeakNeumannFlux mu Omega A F) :
    ∫ x in (Omega : Set E), A x ∂mu = 0 := by
  have h1 := hF (W1p.const (1 : ℝ))
  rw [W1p.gradient_const, inner_zero_right, W1p.value_const,
    inner_const_one_eq_setIntegral] at h1
  linarith

/-- **Necessary zero-mean compatibility condition** for weak Neumann Poisson solutions. -/
theorem IsWeakNeumannPoisson.setIntegral_eq_zero [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    {A : Lp ℝ 2 (mu.restrict (Omega : Set E))} {q : W1p mu Omega 2}
    (hq : IsWeakNeumannPoisson mu Omega A q) :
    ∫ x in (Omega : Set E), A x ∂mu = 0 :=
  ((isWeakNeumannPoisson_iff_isWeakNeumannFlux_neg_gradient mu Omega A q).mp
    hq).setIntegral_eq_zero

/-- On a preconnected open domain, any two weak homogeneous Neumann Poisson solutions for the
same source `A` differ almost everywhere by an additive constant. -/
theorem IsWeakNeumannPoisson.sub_ae_eq_const (hconn : IsPreconnected (Omega : Set E))
    {A : Lp ℝ 2 (mu.restrict (Omega : Set E))} {q₁ q₂ : W1p mu Omega 2}
    (h₁ : IsWeakNeumannPoisson mu Omega A q₁) (h₂ : IsWeakNeumannPoisson mu Omega A q₂) :
    ∃ c : ℝ, ∀ᵐ x ∂mu.restrict (Omega : Set E), W1p.value q₁ x - W1p.value q₂ x = c := by
  have hgrad0 : W1p.gradient (q₁ - q₂) = 0 := by
    have hsub_grad : W1p.gradient (q₁ - q₂) = W1p.gradient q₁ - W1p.gradient q₂ := by
      rw [← W1p.gradientL_apply, ← W1p.gradientL_apply, ← W1p.gradientL_apply, map_sub]
    have hnorm : ‖W1p.gradient (q₁ - q₂)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, hsub_grad, inner_sub_left,
        ← hsub_grad, h₁ (q₁ - q₂), h₂ (q₁ - q₂), sub_self]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad0
  refine ⟨c, ?_⟩
  filter_upwards [hc, Lp.coeFn_sub (W1p.value q₁) (W1p.value q₂)] with x hx hsub
  have hval : W1p.value (q₁ - q₂) = W1p.value q₁ - W1p.value q₂ := by
    rw [← W1p.valueL_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_sub]
  rw [hval, hsub] at hx
  exact hx

end WeakFluxProps

section ZeroMeanSubspace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E]

private def setIntegralW1pL (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] : W1p mu Omega 2 →L[ℝ] ℝ :=
  (innerSL ℝ (Lp.const 2 (mu.restrict (Omega : Set E)) (1 : ℝ))).comp W1p.valueL

private lemma setIntegralW1pL_apply (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] (u : W1p mu Omega 2) :
    setIntegralW1pL mu Omega u = ∫ x in (Omega : Set E), W1p.value u x ∂mu := by
  rw [setIntegralW1pL, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    W1p.valueL_apply, real_inner_comm]
  exact inner_const_one_eq_setIntegral (W1p.value u)

/-- The closed Hilbert subspace `W^{1,2}_{mean}(Ω, μ) = {u ∈ W^{1,2}(Ω, μ) | ∫_Ω u dμ = 0}`
of zero-mean first-order Sobolev functions. -/
def zeroMeanW1pSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] : Submodule ℝ (W1p mu Omega 2) :=
  (setIntegralW1pL mu Omega).ker

/-- `zeroMeanW1pSubmodule` is closed in `W^{1,2}(Ω, μ)`. -/
theorem isClosed_zeroMeanW1pSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] :
    IsClosed (zeroMeanW1pSubmodule mu Omega : Set (W1p mu Omega 2)) :=
  (setIntegralW1pL mu Omega).isClosed_ker

/-- `zeroMeanW1pSubmodule` is a complete Hilbert space in the induced `W^{1,2}` norm. -/
instance instCompleteSpaceZeroMeanW1pSubmodule [CompleteSpace E] (mu : Measure E)
    [mu.IsAddHaarMeasure] (Omega : Opens E) [IsFiniteMeasure (mu.restrict (Omega : Set E))] :
    CompleteSpace (zeroMeanW1pSubmodule mu Omega) :=
  (isClosed_zeroMeanW1pSubmodule mu Omega).completeSpace_coe

/-- Membership characterization for `zeroMeanW1pSubmodule`. -/
@[simp, grind =]
theorem mem_zeroMeanW1pSubmodule_iff (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] {u : W1p mu Omega 2} :
    u ∈ zeroMeanW1pSubmodule mu Omega ↔ ∫ x in (Omega : Set E), W1p.value u x ∂mu = 0 := by
  rw [zeroMeanW1pSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    setIntegralW1pL_apply]

end ZeroMeanSubspace

section PoincareAndLaxMilgram

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E]

/-- Class predicate asserting that a finite-measure open set `Ω` satisfies a Poincaré–Wirtinger
inequality on zero-mean `W^{1,2}(Ω, μ)` functions:
`∃ C ≥ 0, ∀ u, ∫_Ω u = 0 → ‖u‖_{L²(Ω)} ≤ C ‖∇u‖_{L²(Ω)}`. -/
class HasPoincareWirtinger (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] : Prop where
  /-- Existence of a nonnegative Poincaré–Wirtinger constant on zero-mean `W^{1,2}` functions. -/
  exists_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p mu Omega 2,
    ∫ x in (Omega : Set E), W1p.value u x ∂mu = 0 → ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖

/-- Equivalence characterization of `HasPoincareWirtinger`. -/
theorem hasPoincareWirtinger_iff (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] :
    HasPoincareWirtinger mu Omega ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p mu Omega 2,
        ∫ x in (Omega : Set E), W1p.value u x ∂mu = 0 → ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖ :=
  ⟨fun h ↦ h.exists_bound, fun h ↦ ⟨h⟩⟩

private lemma norm_value_le_of_setAverage_bound {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} [IsFiniteMeasure (mu.restrict (Omega : Set E))] {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ u : W1p mu Omega 2,
      eLpNorm (fun x ↦ W1p.value u x - ⨍ y in (Omega : Set E), W1p.value u y ∂mu) 2
          (mu.restrict (Omega : Set E)) ≤
        ENNReal.ofReal C * ‖W1p.gradient u‖ₑ) :
    HasPoincareWirtinger mu Omega := by
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have havg : ⨍ y in (Omega : Set E), W1p.value u y ∂mu = 0 := by
    rw [setAverage_eq, hu, smul_zero]
  have hbound := hle u
  simp only [havg, sub_zero] at hbound
  have hlhs : eLpNorm (fun x ↦ W1p.value u x) 2 (mu.restrict (Omega : Set E)) = ‖W1p.value u‖ₑ :=
    (MeasureTheory.Lp.eNorm_def (W1p.value u)).symm
  rw [hlhs] at hbound
  have hgrad_ne : ‖W1p.gradient u‖ₑ ≠ ⊤ := by
    rw [MeasureTheory.Lp.eNorm_def]
    exact (Lp.eLpNorm_lt_top (W1p.gradient u)).ne
  have hfin_rhs : ENNReal.ofReal C * ‖W1p.gradient u‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgrad_ne
  have hreal := ENNReal.toReal_mono hfin_rhs hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, toReal_eNorm, toReal_eNorm] at hreal
  exact hreal

private def zeroMeanDirichletForm (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] :
    zeroMeanW1pSubmodule mu Omega →L[ℝ] zeroMeanW1pSubmodule mu Omega →L[ℝ] ℝ :=
  let gL : zeroMeanW1pSubmodule mu Omega →L[ℝ] Lp E 2 (mu.restrict (Omega : Set E)) :=
    W1p.gradientL.comp (zeroMeanW1pSubmodule mu Omega).subtypeL
  (innerSL ℝ (E := Lp E 2 (mu.restrict (Omega : Set E)))).bilinearComp gL gL

private lemma zeroMeanDirichletForm_apply (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    (u v : zeroMeanW1pSubmodule mu Omega) :
    zeroMeanDirichletForm mu Omega u v = ⟪W1p.gradient u.1, W1p.gradient v.1⟫_ℝ := by
  change ⟪W1p.gradientL u.1, W1p.gradientL v.1⟫_ℝ = _
  rw [W1p.gradientL_apply, W1p.gradientL_apply]

private lemma isCoercive_zeroMeanDirichletForm (mu : Measure E) [mu.IsAddHaarMeasure]
    (Omega : Opens E) [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    [hpw : HasPoincareWirtinger mu Omega] :
    IsCoercive (zeroMeanDirichletForm mu Omega) := by
  obtain ⟨C, hC, hpoinc⟩ := hpw.exists_bound
  refine ⟨(1 + C ^ 2)⁻¹, inv_pos.mpr (by positivity), fun u ↦ ?_⟩
  rw [zeroMeanDirichletForm_apply, real_inner_self_eq_norm_sq, mul_assoc, ← sq,
    ← Submodule.norm_coe u, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.1]
  have hv : ‖W1p.value u.1‖ ≤ C * ‖W1p.gradient u.1‖ :=
    hpoinc u.1 ((mem_zeroMeanW1pSubmodule_iff mu Omega).mp u.2)
  have hsq : ‖W1p.value u.1‖ ^ 2 ≤ C ^ 2 * ‖W1p.gradient u.1‖ ^ 2 := by
    nlinarith [norm_nonneg (W1p.value u.1), norm_nonneg (W1p.gradient u.1)]
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- Any nonempty preconnected finite-measure open set whose `W^{1,2}(Ω) → L²(Ω)` embedding is
compact satisfies `HasPoincareWirtinger`. -/
theorem hasPoincareWirtinger_of_isCompactOperator {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    (hK : IsCompactOperator (W1p.valueL (mu := mu) (Omega := Omega) (p := 2)))
    (hconn : IsPreconnected (Omega : Set E)) (hne : (Omega : Set E).Nonempty) :
    HasPoincareWirtinger mu Omega := by
  have hpos : mu (Omega : Set E) ≠ 0 := (Omega.isOpen.measure_pos mu hne).ne'
  have hfin : mu (Omega : Set E) ≠ ∞ := by
    simpa [Measure.restrict_apply_univ] using (measure_lt_top (mu.restrict (Omega : Set E)) univ).ne
  obtain ⟨C, hC, hbound⟩ :=
    W1p.exists_eLpNorm_value_sub_setAverage_le_of_isCompactOperator hK hconn hfin subset_rfl hpos
  exact norm_value_le_of_setAverage_bound hC hbound

/-- Every nonempty bounded convex open set `Ω ⊆ E` satisfies `HasPoincareWirtinger`. -/
theorem hasPoincareWirtinger_of_convex {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (hconv : Convex ℝ (Omega : Set E))
    (hbd : IsBounded (Omega : Set E)) (hne : (Omega : Set E).Nonempty) :
    @HasPoincareWirtinger E _ _ _ _ mu _ Omega
      (isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne) := by
  have _ : IsFiniteMeasure (mu.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  have hpos : mu (Omega : Set E) ≠ 0 := (Omega.isOpen.measure_pos mu hne).ne'
  let C := mu.real (ball 0 1) * diam (Omega : Set E) ^ (Module.finrank ℝ E + 1) /
    mu.real (Omega : Set E)
  have hC : 0 ≤ C := by positivity
  refine norm_value_le_of_setAverage_bound hC fun u ↦ ?_
  exact W1p.eLpNorm_value_sub_setAverage_le_of_convex (by norm_num) hconv hbd
    Omega.isOpen.measurableSet.nullMeasurableSet subset_rfl hpos u

/-- Every nonempty bounded connected Lipschitz domain satisfies `HasPoincareWirtinger` under
Lebesgue measure. -/
theorem hasPoincareWirtinger_of_isLipschitzDomainWith {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Omega : Opens (WithLp 2 (ℝ × F))} {L : ℝ≥0}
    (hLip : (Omega : Set (WithLp 2 (ℝ × F))).IsLipschitzDomainWith L)
    (hbd : IsBounded (Omega : Set (WithLp 2 (ℝ × F))))
    (hconn : IsPreconnected (Omega : Set (WithLp 2 (ℝ × F))))
    (hne : (Omega : Set (WithLp 2 (ℝ × F))).Nonempty) :
    @HasPoincareWirtinger (WithLp 2 (ℝ × F)) _ _ _ _ volume _ Omega
      (isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne) := by
  have _ : IsFiniteMeasure (volume.restrict (Omega : Set (WithLp 2 (ℝ × F)))) :=
    isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  have hpos : volume (Omega : Set (WithLp 2 (ℝ × F))) ≠ 0 :=
    (Omega.isOpen.measure_pos volume hne).ne'
  obtain ⟨C, hC, hbound⟩ :=
    W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith (p := (2 : ENNReal))
      hLip hbd hconn subset_rfl hpos
  exact norm_value_le_of_setAverage_bound hC hbound

/-- **Existence and uniqueness of zero-mean weak Neumann Poisson solutions**: if `μ(Ω) < ∞`, `Ω`
satisfies `HasPoincareWirtinger`, and `A ∈ L²(Ω, μ)` has zero integral `∫_Ω A dμ = 0`, then
there exists a unique `q₀ ∈ W^{1,2}_{mean}(Ω, μ)` solving `IsWeakNeumannPoisson mu Omega A q₀`. -/
theorem existsUnique_isWeakNeumannPoisson_zeroMean (mu : Measure E) [mu.IsAddHaarMeasure]
    (Omega : Opens E) [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    [HasPoincareWirtinger mu Omega] {A : Lp ℝ 2 (mu.restrict (Omega : Set E))}
    (hA : ∫ x in (Omega : Set E), A x ∂mu = 0) :
    ∃! q₀ : zeroMeanW1pSubmodule mu Omega, IsWeakNeumannPoisson mu Omega A q₀.1 := by
  have hcoerc := isCoercive_zeroMeanDirichletForm mu Omega
  let ℓ : StrongDual ℝ (zeroMeanW1pSubmodule mu Omega) :=
    ((innerSL ℝ (E := Lp ℝ 2 (mu.restrict (Omega : Set E))) A).comp W1p.valueL).comp
      (zeroMeanW1pSubmodule mu Omega).subtypeL
  have hℓ : ∀ ψ : zeroMeanW1pSubmodule mu Omega, ℓ ψ = ⟪A, W1p.value ψ.1⟫_ℝ := fun ψ ↦ by
    change ⟪A, W1p.valueL ψ.1⟫_ℝ = _
    rw [W1p.valueL_apply]
  let q₀ := hcoerc.solutionOfFunctional ℓ
  refine ⟨q₀, fun φ ↦ ?_, fun q₁ hq₁ ↦ ?_⟩
  · have hq₀_eq : ∀ ψ : zeroMeanW1pSubmodule mu Omega,
        ⟪W1p.gradient q₀.1, W1p.gradient ψ.1⟫_ℝ = ⟪A, W1p.value ψ.1⟫_ℝ := fun ψ ↦ by
      have hsol := hcoerc.apply_solutionOfFunctional_eq ℓ ψ
      rw [zeroMeanDirichletForm_apply, hℓ ψ] at hsol
      exact hsol
    by_cases hmeas0 : mu (Omega : Set E) = 0
    · have hgrad0 : W1p.gradient q₀.1 = 0 := Lp.ext (ae_iff.mpr <| le_antisymm
        ((measure_mono (subset_univ _)).trans_eq ((Measure.restrict_apply_univ _).trans hmeas0))
        bot_le)
      have hA0 : A = 0 := Lp.ext (ae_iff.mpr <| le_antisymm
        ((measure_mono (subset_univ _)).trans_eq ((Measure.restrict_apply_univ _).trans hmeas0))
        bot_le)
      rw [hgrad0, hA0, inner_zero_left, inner_zero_left]
    · set c : ℝ := ⨍ y in (Omega : Set E), W1p.value φ y ∂mu
      let ψ₀ : W1p mu Omega 2 := φ - W1p.const c
      have hfin_meas : mu (Omega : Set E) ≠ ∞ := by
        simpa [Measure.restrict_apply_univ] using
          (measure_lt_top (mu.restrict (Omega : Set E)) univ).ne
      have hreal_ne : mu.real (Omega : Set E) ≠ 0 :=
        (ENNReal.toReal_pos hmeas0 hfin_meas).ne'
      have hψ₀_mem : ψ₀ ∈ zeroMeanW1pSubmodule mu Omega := by
        rw [mem_zeroMeanW1pSubmodule_iff]
        have hval : W1p.value ψ₀ = W1p.value φ - Lp.const 2 (mu.restrict Omega) c := by
          rw [← W1p.value_const c (mu := mu) (Omega := Omega) (p := 2), ← W1p.valueL_apply,
            ← W1p.valueL_apply, ← W1p.valueL_apply, ← map_sub]
        have hint_φ : Integrable (W1p.value φ) (mu.restrict (Omega : Set E)) :=
          (Lp.memLp (W1p.value φ)).integrable (by norm_num)
        have hsub_ae : ∀ᵐ x ∂mu.restrict (Omega : Set E),
            W1p.value ψ₀ x = W1p.value φ x - c := by
          filter_upwards [Lp.coeFn_sub (W1p.value φ) (Lp.const 2 (mu.restrict Omega) c),
            Lp.coeFn_const 2 (mu.restrict Omega) c] with x hx hc
          rw [hval, hx, Pi.sub_apply, hc, Function.const_apply]
        have hconst_int : ∫ _ in (Omega : Set E), c ∂mu = mu.real (Omega : Set E) * c := by
          rw [setIntegral_const, smul_eq_mul]
        have hc_eq : mu.real (Omega : Set E) * c = ∫ y in (Omega : Set E), W1p.value φ y ∂mu := by
          simp [c, setAverage_eq, mul_inv_cancel_left₀ hreal_ne]
        rw [integral_congr_ae hsub_ae, integral_sub hint_φ
          (integrableOn_const (by simpa [Measure.real_def] using hfin_meas)),
          hconst_int, hc_eq, sub_self]
      have hgrad_eq : W1p.gradient ψ₀ = W1p.gradient φ := by
        rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
          W1p.gradient_const, sub_zero]
      have hinner_const : ⟪A, W1p.value (W1p.const c : W1p mu Omega 2)⟫_ℝ = 0 := by
        rw [W1p.value_const, L2.inner_def]
        have hcongr : ∫ x in (Omega : Set E), ⟪A x, (Lp.const 2 (mu.restrict Omega) c) x⟫_ℝ ∂mu =
            c * ∫ x in (Omega : Set E), A x ∂mu := by
          have hae : ∀ᵐ x ∂mu.restrict (Omega : Set E),
              ⟪A x, (Lp.const 2 (mu.restrict Omega) c) x⟫_ℝ = c * A x := by
            filter_upwards [Lp.coeFn_const 2 (mu.restrict Omega) c] with x hx
            have hxc : (Lp.const 2 (mu.restrict Omega) c) x = c := by
              simpa [Function.const_apply] using hx
            rw [RCLike.inner_apply, conj_trivial, hxc, mul_comm]
          rw [integral_congr_ae hae, integral_const_mul]
        rw [hcongr, hA, mul_zero]
      have hrhs : ⟪A, W1p.value ψ₀⟫_ℝ = ⟪A, W1p.value φ⟫_ℝ := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, inner_sub_right,
          hinner_const, sub_zero]
      rw [← hgrad_eq, ← hrhs]
      exact hq₀_eq ⟨ψ₀, hψ₀_mem⟩
  · exact hcoerc.eq_solutionOfFunctional fun ψ ↦ by
      rw [zeroMeanDirichletForm_apply, hℓ ψ]
      exact hq₁ ψ.1

end FiniteDim

end PoincareAndLaxMilgram

section MinimumEnergyFlux

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E]

/-- **Pythagorean energy decomposition for weak conservative fluxes**: whenever `q ∈ W^{1,2}(Ω, μ)`
solves `IsWeakNeumannPoisson mu Omega A q` and `F ∈ L²(Ω, μ; E)` satisfies
`IsWeakNeumannFlux mu Omega A F`, the difference `F - (-∇q)` is `L²`-orthogonal to `-∇q`, giving
`(1/2) ‖F‖² = (1/2) ‖-∇q‖² + (1/2) ‖F - (-∇q)‖²`. -/
theorem isWeakNeumannFlux_norm_sq_eq {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {A : Lp ℝ 2 (mu.restrict (Omega : Set E))} {q : W1p mu Omega 2}
    (hq : IsWeakNeumannPoisson mu Omega A q) {F : Lp E 2 (mu.restrict (Omega : Set E))}
    (hF : IsWeakNeumannFlux mu Omega A F) :
    (1 / 2 : ℝ) * ‖F‖ ^ 2 =
      (1 / 2 : ℝ) * ‖-W1p.gradient q‖ ^ 2 +
        (1 / 2 : ℝ) * ‖F - (-W1p.gradient q)‖ ^ 2 := by
  let F₀ := -W1p.gradient q
  have horth : ⟪F - F₀, F₀⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg,
      hF q, real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hq q]
    ring
  have horth' : ⟪F₀, F - F₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
  have hsplit : F = F₀ + (F - F₀) := by abel
  have hnorm : ‖F‖ ^ 2 = ‖F₀‖ ^ 2 + ‖F - F₀‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [hnorm]; ring

/-- **Minimum-energy conservative flux reconstruction theorem**: on any finite-measure open domain
`Ω ⊆ E` admitting a Poincaré–Wirtinger inequality on `W^{1,2}(Ω, μ)`, every `A ∈ L²(Ω, μ)` with
`∫_Ω A dμ = 0` admits a unique energy-minimizing admissible weak conservative flux
`F* ∈ L²(Ω, μ; E)` minimizing `(1/2) ‖F‖_{L²}²` subject to `∇ · F = A` and `F · n = 0`.
Moreover, `F* = -∇q₀` where `q₀` is the unique zero-mean weak homogeneous Neumann Poisson
solution for `A`. -/
theorem existsUnique_minEnergy_isWeakNeumannFlux [FiniteDimensional ℝ E] (mu : Measure E)
    [mu.IsAddHaarMeasure] (Omega : Opens E) [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    [HasPoincareWirtinger mu Omega] {A : Lp ℝ 2 (mu.restrict (Omega : Set E))}
    (hA : ∫ x in (Omega : Set E), A x ∂mu = 0) :
    ∃ F_star : Lp E 2 (mu.restrict (Omega : Set E)),
      IsWeakNeumannFlux mu Omega A F_star ∧
      (∀ F : Lp E 2 (mu.restrict (Omega : Set E)), IsWeakNeumannFlux mu Omega A F →
        (1 / 2 : ℝ) * ‖F_star‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖F‖ ^ 2) ∧
      (∀ F : Lp E 2 (mu.restrict (Omega : Set E)),
        IsWeakNeumannFlux mu Omega A F →
        (∀ G : Lp E 2 (mu.restrict (Omega : Set E)), IsWeakNeumannFlux mu Omega A G →
          (1 / 2 : ℝ) * ‖F‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖G‖ ^ 2) →
        F = F_star) ∧
      (∃ q₀ : zeroMeanW1pSubmodule mu Omega,
        IsWeakNeumannPoisson mu Omega A q₀.1 ∧ F_star = -W1p.gradient q₀.1) := by
  obtain ⟨q₀, hq₀, _⟩ := existsUnique_isWeakNeumannPoisson_zeroMean mu Omega hA
  let F_star := -W1p.gradient q₀.1
  have hF_star : IsWeakNeumannFlux mu Omega A F_star :=
    (isWeakNeumannPoisson_iff_isWeakNeumannFlux_neg_gradient mu Omega A q₀.1).mp hq₀
  have hmin : ∀ F, IsWeakNeumannFlux mu Omega A F →
      (1 / 2 : ℝ) * ‖F_star‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖F‖ ^ 2 := fun F hF ↦ by
    rw [isWeakNeumannFlux_norm_sq_eq hq₀ hF]
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖F - F_star‖ ^ 2 := by positivity
    linarith
  refine ⟨F_star, hF_star, hmin, fun F hF hFmin ↦ ?_, ⟨q₀, hq₀, rfl⟩⟩
  have heq_norm : (1 / 2 : ℝ) * ‖F‖ ^ 2 = (1 / 2 : ℝ) * ‖F_star‖ ^ 2 :=
    le_antisymm (hFmin F_star hF_star) (hmin F hF)
  rw [isWeakNeumannFlux_norm_sq_eq hq₀ hF] at heq_norm
  have hzero : ‖F - F_star‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

end MinimumEnergyFlux

end PaperLib.Analysis.PDE

end

end

noncomputable section

namespace PaperLib.Analysis.PDE

open Bornology MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

section Witnesses

private def unitBallOpens (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨ball (0 : EuclideanSpace ℝ (Fin d)) 1, isOpen_ball⟩

private lemma coe_unitBallOpens (d : ℕ) :
    (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))) = ball 0 1 :=
  rfl

local instance instIsFiniteMeasureUnitBall (d : ℕ) :
    IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d)))) :=
  isFiniteMeasure_restrict.mpr (isBounded_ball.measure_lt_top).ne

local instance instHasPoincareWirtingerUnitBall (d : ℕ) :
    HasPoincareWirtinger (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitBallOpens d) :=
  hasPoincareWirtinger_of_convex (convex_ball 0 1) isBounded_ball ⟨0, mem_ball_self one_pos⟩

private lemma memLp_proj_unitBall {d : ℕ} (hd : 0 < d) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) 2
      (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d)))) :=
  MemLp.of_bound
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨0, hd⟩).aestronglyMeasurable 1 <|
    ae_restrict_of_forall_mem (unitBallOpens d).isOpen.measurableSet fun x hx ↦ by
      rw [coe_unitBallOpens, mem_ball, dist_zero_right] at hx
      exact (PiLp.norm_apply_le x ⟨0, hd⟩).trans hx.le

private def unitBallCoordL2 {d : ℕ} (hd : 0 < d) :
    Lp ℝ 2 (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d)))) :=
  (memLp_proj_unitBall hd).toLp (fun x ↦ x ⟨0, hd⟩)

private lemma unitBallCoordL2_def {d : ℕ} (hd : 0 < d) :
    unitBallCoordL2 hd = (memLp_proj_unitBall hd).toLp (fun x ↦ x ⟨0, hd⟩) :=
  rfl

/-- Positive witness: on the open unit ball `B_1(0) ⊆ ℝ^d` (`d ≥ 1`), the coordinate function
`x ↦ x 0` has zero mean by antipodal symmetry and admits a unique minimum-energy conservative flux
`F* = -∇q₀` in `L²(B_1(0); ℝ^d)`. -/
example {d : ℕ} (hd : 0 < d) :
    (∫ x in (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))), unitBallCoordL2 hd x = 0) ∧
    ∃ F_star : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d)))),
      IsWeakNeumannFlux volume (unitBallOpens d) (unitBallCoordL2 hd) F_star ∧
      (∀ F : Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d)))),
        IsWeakNeumannFlux volume (unitBallOpens d) (unitBallCoordL2 hd) F →
        (1 / 2 : ℝ) * ‖F_star‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖F‖ ^ 2) ∧
      (∀ F : Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d)))),
        IsWeakNeumannFlux volume (unitBallOpens d) (unitBallCoordL2 hd) F →
        (∀ G : Lp (EuclideanSpace ℝ (Fin d)) 2
            (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d)))),
          IsWeakNeumannFlux volume (unitBallOpens d) (unitBallCoordL2 hd) G →
          (1 / 2 : ℝ) * ‖F‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖G‖ ^ 2) →
        F = F_star) ∧
      (∃ q₀ : W1p volume (unitBallOpens d) 2,
        (∫ x in (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))), W1p.value q₀ x = 0) ∧
        IsWeakNeumannPoisson volume (unitBallOpens d) (unitBallCoordL2 hd) q₀ ∧
        F_star = -W1p.gradient q₀) := by
  have hmean :
      ∫ x in (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))), unitBallCoordL2 hd x = 0 := by
    have hcongr :
        ∫ x in (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))), unitBallCoordL2 hd x =
          ∫ x in (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))), x ⟨0, hd⟩ := by
      rw [unitBallCoordL2_def]
      exact integral_congr_ae (memLp_proj_unitBall hd).coeFn_toLp
    rw [hcongr]
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) volume volume :=
      Measure.measurePreserving_neg volume
    have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) :=
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
    have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) ⁻¹'
        (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))) =
        (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x; simp [coe_unitBallOpens]
    have heq := hmp.setIntegral_preimage_emb hemb (fun x ↦ x ⟨0, hd⟩)
      (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d)))
    rw [hpre] at heq
    have hneg :
        ∫ x in (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))), (-x) ⟨0, hd⟩ =
          -∫ x in (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))), x ⟨0, hd⟩ := by
      simp_rw [PiLp.neg_apply, integral_neg]
    linarith
  obtain ⟨F_star, hF, hmin, huniq, q₀, hq₀, hFq⟩ :=
    existsUnique_minEnergy_isWeakNeumannFlux volume (unitBallOpens d) hmean
  exact ⟨hmean, F_star, hF, hmin, huniq, q₀.1,
    (mem_zeroMeanW1pSubmodule_iff _ _).mp q₀.2, hq₀, hFq⟩

/-- Negative witness: on the open unit ball `B_1(0) ⊆ ℝ^d`, the nonzero constant source
`A ≡ 1` has strictly positive integral and admits neither a weak conservative flux `F` with
`F · n = 0` nor a weak homogeneous Neumann Poisson solution `q`. -/
example (d : ℕ) :
    let A : Lp ℝ 2 (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d)))) :=
      Lp.const (2 : ℝ≥0∞)
        (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)
    (¬ ∃ F : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d)))),
      IsWeakNeumannFlux volume (unitBallOpens d) A F) ∧
    (¬ ∃ q : W1p volume (unitBallOpens d) 2,
      IsWeakNeumannPoisson volume (unitBallOpens d) A q) := by
  intro A
  have hpos :
      0 < ∫ x in (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))), A x := by
    have hcongr :
        ∫ x in (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))), A x =
          ∫ _ in (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))), (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞)
        (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)] with x hx
      simpa [A, Function.const_apply] using hx
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    exact ENNReal.toReal_pos
      (isOpen_ball.measure_pos (volume : Measure (EuclideanSpace ℝ (Fin d)))
        ⟨0, mem_ball_self one_pos⟩).ne'
      (isBounded_ball.measure_lt_top).ne
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · linarith [hF.setIntegral_eq_zero]
  · linarith [hq.setIntegral_eq_zero]

end Witnesses

end PaperLib.Analysis.PDE

end
