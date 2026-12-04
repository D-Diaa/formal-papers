/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.EinsteinBlackHoles

import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Metric Divergence Linearity and Einstein-Equation Conservation Laws

Linearity of metric divergence `div_g` on smooth pseudo-Riemannian manifolds
(`TauCeti.Manifold.ContMDiffNondegenerateMetric`), Einstein-equation energy-momentum conservation
`G = κ T → κ div_g T = 0` for the Levi-Civita Einstein tensor
`PaperLib.PseudoRiemannian.einsteinTensor`, divergence compatibility
`div_g(G - κ T) = -κ div_g T`, and explicit `4`-dimensional Lorentzian Minkowski
witnesses under standard Lean axioms.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.divBilin_add`, `divBilin_sub`, `divBilin_smul`:
  linearity and scalar homogeneity of `divBilin` for differentiable `(0, 2)` tensor fields.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.divBilin_eq_zero_of_einsteinEquation`,
  `divBilin_eq_zero_of_einsteinEquation_of_ne_zero`, `divBilin_einsteinTensor_sub_smul`,
  `divBilin_einsteinTensor_sub_smul_eq_zero_iff`,
  `divBilin_einsteinTensor_sub_smul_eq_zero_of_divBilin_eq_zero`: Einstein-equation conservation
  `G = κ T → κ div_g T = 0` and residual divergence identity `div_g(G - κ T) = -κ div_g T`.
- `PseudoRiemannian.EinsteinTensor.minkowskiMetric4_einsteinEquation_zero`,
  `PseudoRiemannian.EinsteinTensor.divBilin_sub_einsteinTensor_minkowskiMetric4`: `4`-dimensional
  Minkowski spacetime Einstein-equation conservation witnesses.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section DivergenceLinearity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private theorem derivBilinearTensor_add
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {B₁ B₂ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x)
    (u w v : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ B₁ y + B₂ y) x u w v =
      cov.derivBilinearTensor B₁ x u w v + cov.derivBilinearTensor B₂ x u w v := by
  have hadd : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (B₁ y + B₂ y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    have hm : MDiffAt (fun y ↦ B₁ y (σ y) (τ y) + B₂ y (σ y) (τ y)) x :=
      (hB₁ hσ hτ).add (hB₂ hσ hτ)
    simpa only [add_apply] using hm
  have hfun : (fun y ↦ (B₁ y + B₂ y) (extend E u y) (extend E w y)) =
      fun y ↦ B₁ y (extend E u y) (extend E w y) + B₂ y (extend E u y) (extend E w y) :=
    funext fun y ↦ add_apply ..
  rw [cov.derivBilinearTensor_apply_eq_extend hadd, cov.derivBilinearTensor_apply_eq_extend hB₁,
    cov.derivBilinearTensor_apply_eq_extend hB₂, hfun,
    mvfderiv_fun_add (hB₁ (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E w))
      (hB₂ (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E w))]
  simp only [add_apply]
  ring

private theorem derivBilinearTensor_sub
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {B₁ B₂ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x)
    (u w v : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ B₁ y - B₂ y) x u w v =
      cov.derivBilinearTensor B₁ x u w v - cov.derivBilinearTensor B₂ x u w v := by
  have hsub : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (B₁ y - B₂ y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    have hm : MDiffAt (fun y ↦ B₁ y (σ y) (τ y) - B₂ y (σ y) (τ y)) x :=
      (hB₁ hσ hτ).sub (hB₂ hσ hτ)
    simpa only [sub_apply] using hm
  have hfun : (fun y ↦ (B₁ y - B₂ y) (extend E u y) (extend E w y)) =
      fun y ↦ B₁ y (extend E u y) (extend E w y) - B₂ y (extend E u y) (extend E w y) :=
    funext fun y ↦ sub_apply ..
  rw [cov.derivBilinearTensor_apply_eq_extend hsub, cov.derivBilinearTensor_apply_eq_extend hB₁,
    cov.derivBilinearTensor_apply_eq_extend hB₂, hfun,
    mvfderiv_fun_sub (hB₁ (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E w))
      (hB₂ (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E w))]
  simp only [sub_apply]
  ring

private theorem derivBilinearTensor_smul
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (c : ℝ)
    {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x)
    (u w v : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ c • B y) x u w v =
      c * cov.derivBilinearTensor B x u w v := by
  have hsmul : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (c • B y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    have hm : MDiffAt (fun y ↦ c • B y (σ y) (τ y)) x := (hB hσ hτ).const_smul c
    simpa only [smul_apply] using hm
  have hfun : (fun y ↦ (c • B y) (extend E u y) (extend E w y)) =
      fun y ↦ c • B y (extend E u y) (extend E w y) :=
    funext fun y ↦ by simp only [smul_apply]
  rw [cov.derivBilinearTensor_apply_eq_extend hsmul, cov.derivBilinearTensor_apply_eq_extend hB,
    hfun, TauCeti.mvfderiv_const_smul
      (hB (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E w)) c]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Additivity of `divBilin` for bilinear tensor fields differentiable at `x`. -/
theorem divBilin_add
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {B₁ B₂ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x)
    (v : TangentSpace I x) :
    g.divBilin cov (fun y ↦ B₁ y + B₂ y) x v =
      g.divBilin cov B₁ x v + g.divBilin cov B₂ x v := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  simp only [g.divBilin_eq_sum_dualBasis cov _ x b v,
    derivBilinearTensor_add cov hB₁ hB₂, Finset.sum_add_distrib]

/-- Subtractivity of `divBilin` for bilinear tensor fields differentiable at `x`. -/
theorem divBilin_sub
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {B₁ B₂ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x)
    (v : TangentSpace I x) :
    g.divBilin cov (fun y ↦ B₁ y - B₂ y) x v =
      g.divBilin cov B₁ x v - g.divBilin cov B₂ x v := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  simp only [g.divBilin_eq_sum_dualBasis cov _ x b v,
    derivBilinearTensor_sub cov hB₁ hB₂, Finset.sum_sub_distrib]

/-- Constant scalar homogeneity of `divBilin` for a bilinear tensor field differentiable at `x`. -/
theorem divBilin_smul
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (c : ℝ)
    {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x)
    (v : TangentSpace I x) :
    g.divBilin cov (fun y ↦ c • B y) x v = c * g.divBilin cov B x v := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  simp only [g.divBilin_eq_sum_dualBasis cov _ x b v,
    derivBilinearTensor_smul cov c hB, Finset.mul_sum]

end DivergenceLinearity

section EinsteinEquationConservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private theorem contMDiff_scalarCurvature_priv :
    ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature g.leviCivitaConnection) := by
  intro x
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ i, e.localFrameCoeff I b i y (g.ricciOpCLM y (e.localFrame b i y))) x :=
    contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_localFrameCoeff b hx
      ((g.contMDiff_ricciOpCLM x).clm_bundle_apply
        (contMDiffAt_localFrame_of_mem (n := ∞) e b i hx)) i
  refine hsum.congr_of_eventuallyEq (Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) ?_)
  intro y hy
  rw [← g.trace_ricciOpCLM y, trace_eq_sum_localFrameCoeff I b hy]
  rfl

private theorem mdifferentiableAt_einsteinTensor_apply (x : M) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦
        (PaperLib.PseudoRiemannian.einsteinTensor g
          g.leviCivitaConnection y).toContinuousBilinearMap (σ y) (τ y)) x := by
  intro σ τ hσ hτ
  have hsc : MDiffAt (fun y ↦ (1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection y) x :=
    ((contMDiff_scalarCurvature_priv g x).mdifferentiableAt (by simp)).const_smul (1 / 2 : ℝ)
  have hfun : (fun y ↦
      (PaperLib.PseudoRiemannian.einsteinTensor g
        g.leviCivitaConnection y).toContinuousBilinearMap (σ y) (τ y)) =
      fun y ↦ g.leviCivitaConnection.ricciTensor y (σ y) (τ y) -
        ((1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection y) * g y (σ y) (τ y) := by
    funext y
    rw [LinearMap.toContinuousBilinearMap_apply,
      PaperLib.PseudoRiemannian.einsteinTensor_apply g g.leviCivitaConnection y (σ y) (τ y)]
    ring
  rw [hfun]
  exact (g.leviCivitaConnection.mdifferentiableAt_ricciTensor_apply hσ hτ).sub
    (hsc.mul (g.mdifferentiableAt_apply hσ hτ))

/-- **Einstein-equation conservation law**: whenever a differentiable symmetric `(0, 2)` tensor `T`
satisfies Einstein's field equation `G = κ T`, we have `κ div_g T = 0`. -/
theorem divBilin_eq_zero_of_einsteinEquation
    {T : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {κ : ℝ}
    (hT : ∀ x ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (heq : ∀ y,
      (PaperLib.PseudoRiemannian.einsteinTensor g
        g.leviCivitaConnection y).toContinuousBilinearMap = κ • T y)
    (x : M) (v : TangentSpace I x) :
    κ * g.divBilin g.leviCivitaConnection T x v = 0 := by
  have h0 := PaperLib.PseudoRiemannian.divBilin_einsteinTensor_eq_zero g x v
  rw [show (fun y ↦ (PaperLib.PseudoRiemannian.einsteinTensor g
        g.leviCivitaConnection y).toContinuousBilinearMap) =
      fun y ↦ κ • T y from funext heq,
    g.divBilin_smul g.leviCivitaConnection κ (hT x) v] at h0
  exact h0

/-- For nonzero coupling `κ ≠ 0`, Einstein's equation `G = κ T` forces local conservation
`div_g T = 0`. -/
theorem divBilin_eq_zero_of_einsteinEquation_of_ne_zero
    {T : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {κ : ℝ} (hκ : κ ≠ 0)
    (hT : ∀ x ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (heq : ∀ y,
      (PaperLib.PseudoRiemannian.einsteinTensor g
        g.leviCivitaConnection y).toContinuousBilinearMap = κ • T y)
    (x : M) (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection T x v = 0 :=
  (mul_eq_zero.mp (g.divBilin_eq_zero_of_einsteinEquation hT heq x v)).resolve_left hκ

/-- The divergence of the Einstein-equation residual `G - κ T` equals `-κ div_g T`. -/
theorem divBilin_einsteinTensor_sub_smul
    {T : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} (κ : ℝ) {x : M}
    (hT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection
        (fun y ↦ (PaperLib.PseudoRiemannian.einsteinTensor g
          g.leviCivitaConnection y).toContinuousBilinearMap - κ • T y)
        x v =
      -(κ * g.divBilin g.leviCivitaConnection T x v) := by
  have hκT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (κ • T y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    have hm : MDiffAt (fun y ↦ κ • T y (σ y) (τ y)) x := (hT hσ hτ).const_smul κ
    simpa only [smul_apply] using hm
  rw [g.divBilin_sub g.leviCivitaConnection (mdifferentiableAt_einsteinTensor_apply g x) hκT v,
    PaperLib.PseudoRiemannian.divBilin_einsteinTensor_eq_zero g x v,
    g.divBilin_smul g.leviCivitaConnection κ hT v]
  ring

/-- For `κ ≠ 0`, divergence-freeness of `T` is equivalent to divergence-freeness of `G - κ T`. -/
theorem divBilin_einsteinTensor_sub_smul_eq_zero_iff
    {T : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {κ : ℝ} (hκ : κ ≠ 0)
    {x : M} (hT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection
        (fun y ↦ (PaperLib.PseudoRiemannian.einsteinTensor g
          g.leviCivitaConnection y).toContinuousBilinearMap - κ • T y)
        x v = 0 ↔
      g.divBilin g.leviCivitaConnection T x v = 0 := by
  rw [g.divBilin_einsteinTensor_sub_smul κ hT v, neg_eq_zero, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hκ, fun h ↦ Or.inr h⟩

/-- Any divergence-free tensor `T` is divergence-consistent with Einstein's equation `G = κ T`,
making `div_g(G - κ T) = 0`. -/
theorem divBilin_einsteinTensor_sub_smul_eq_zero_of_divBilin_eq_zero
    {T : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} (κ : ℝ) {x : M}
    (hT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (v : TangentSpace I x) (hdiv : g.divBilin g.leviCivitaConnection T x v = 0) :
    g.divBilin g.leviCivitaConnection
        (fun y ↦ (PaperLib.PseudoRiemannian.einsteinTensor g
          g.leviCivitaConnection y).toContinuousBilinearMap - κ • T y)
        x v = 0 := by
  rw [g.divBilin_einsteinTensor_sub_smul κ hT v, hdiv, mul_zero, neg_zero]

end EinsteinEquationConservation

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace PseudoRiemannian.EinsteinTensor

open TauCeti.Manifold

section MinkowskiWitnesses

/-- Vacuum witness on `4`-dimensional Minkowski space: `T = 0` jointly satisfies Einstein's
equation `G = κ T` and `div_g T = 0` for every coupling constant `κ : ℝ`. -/
theorem minkowskiMetric4_einsteinEquation_zero (κ : ℝ) :
    (∀ y : EuclideanSpace ℝ (Fin 4),
      (PaperLib.PseudoRiemannian.einsteinTensor minkowskiMetric4
          minkowskiMetric4.leviCivitaConnection y).toContinuousBilinearMap =
        κ • (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ)) ∧
    ∀ (x : EuclideanSpace ℝ (Fin 4))
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x),
      minkowskiMetric4.divBilin minkowskiMetric4.leviCivitaConnection 0 x v = 0 := by
  refine ⟨fun y ↦ ?_, fun x v ↦ ?_⟩
  · rw [PaperLib.LorentzianSpacetime.einsteinTensor_minkowskiMetric4 y]
    ext u w
    simp
  · have h0 : (0 : (y : EuclideanSpace ℝ (Fin 4)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ) =
        fun y ↦ (0 : ℝ) • minkowskiMetric4 y := by
      funext y
      ext u w
      simp
    have hsm : (fun y : EuclideanSpace ℝ (Fin 4) ↦ (0 : ℝ) • minkowskiMetric4 y) =
        fun y ↦ ((0 : ℝ) • (minkowskiMetric4 y).toBilinForm).toContinuousBilinearMap := by
      funext y
      ext u w
      simp
    have hmetric :=
      minkowskiMetric4.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    rw [h0, hsm,
      PaperLib.PseudoRiemannian.IsMetricCompatible.divBilin_smul_metric hmetric
        (mdifferentiableAt_const (c := (0 : ℝ))) v,
      mvfderiv_const, _root_.zero_apply]

/-- On `4`-dimensional Minkowski space, `div_g(G - κ T) = -κ div_g T` for any differentiable
continuous `(0, 2)` tensor field `T`. -/
theorem divBilin_sub_einsteinTensor_minkowskiMetric4
    {T : (y : EuclideanSpace ℝ (Fin 4)) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ}
    (κ : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hT : ∀ ⦃σ τ : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    minkowskiMetric4.divBilin minkowskiMetric4.leviCivitaConnection
        (fun y ↦ (PaperLib.PseudoRiemannian.einsteinTensor minkowskiMetric4
          minkowskiMetric4.leviCivitaConnection y).toContinuousBilinearMap - κ • T y) x v =
      -(κ * minkowskiMetric4.divBilin minkowskiMetric4.leviCivitaConnection T x v) :=
  minkowskiMetric4.divBilin_einsteinTensor_sub_smul κ hT v

end MinkowskiWitnesses

end PseudoRiemannian.EinsteinTensor

end
