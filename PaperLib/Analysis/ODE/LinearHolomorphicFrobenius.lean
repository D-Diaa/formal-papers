/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.Analysis.ODE.Frobenius

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Holomorphic Total Differential Equations and Linear Frobenius Systems

This module establishes the complex-analytic local Frobenius theorem for total differential
equations `D u(x) = f(x, u(x))` on finite-dimensional complex normed spaces, together with global
uniqueness on open balls and fundamental solution bases for integrable linear holomorphic total
differential systems.

Starting from the real local Frobenius theorem
`TauCeti.exists_eventually_hasFDerivAt_of_isFrobeniusIntegrableAt`
(`TauCeti.Analysis.ODE.Frobenius`),
we restrict scalars from `ℂ` to `ℝ`, upgrade the resulting `ℝ`-Fréchet derivative back to a
`ℂ`-Fréchet derivative via complex linearity of `f(x, u(x))`, and deduce joint complex analyticity
from multivariable Cauchy–Osgood theory
(`DifferentiableOn.analyticOnNhd_of_finiteDimensional` in
`TauCeti.Analysis.Complex.CauchyIntegralPolydisc`).

## Main definitions

* `PaperLib.Analysis.ODE.linearFrobeniusField`: the linear total differential field
  `(x, y) ↦ (v ↦ M x v y)` associated to an operator-valued connection map
  `M : E → E →L[ℂ] F →L[ℂ] F`.

## Main results

* `PaperLib.Analysis.ODE.hasFDerivAt_of_restrictScalars`: a map between complex normed
  spaces having `ℝ`-Fréchet derivative `L.restrictScalars ℝ` for `L : E →L[ℂ] F` has `ℂ`-Fréchet
  derivative `L`.
* `PaperLib.Analysis.ODE.isFrobeniusIntegrableAt_restrictScalars_real`: complex Frobenius
  integrability implies real Frobenius integrability of the scalar-restricted field at any
  complex-differentiable point.
* `PaperLib.Analysis.ODE.exists_analyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt`: the
  holomorphic local Frobenius theorem on finite-dimensional complex normed spaces.
* `PaperLib.Analysis.ODE.eventuallyEq_of_eventually_hasFDerivAt_complex`: local germ
  uniqueness for solutions of a complex-analytic total differential equation.
* `PaperLib.Analysis.ODE.eqOn_ball_of_hasFDerivAt_linear`: global uniqueness on an open
  ball `Metric.ball x₀ r` for holomorphic solutions of a linear total differential system.
* `PaperLib.Analysis.ODE.exists_ball_fundamental_solutions_linear`: existence of an open
  ball `Metric.ball x₀ r` (`r > 0`) carrying a fundamental matrix of complex-analytic solutions
  `Y : Fin m → E → (Fin m → ℂ)` with `Y A x₀ = Pi.single A 1` for an integrable linear holomorphic
  Frobenius system.
* `PaperLib.Analysis.ODE.eq_sum_apply_of_hasFDerivAt_linear_ball`: expansion of any
  holomorphic solution of a linear system on `Metric.ball x₀ r` in terms of the fundamental basis
  evaluated at `x₀`.

## References

* J. Dieudonné, *Foundations of Modern Analysis*, Academic Press (1969), Section 10.9.
* R. C. Gunning and H. Rossi, *Analytic Functions of Several Complex Variables*, Prentice-Hall
  (1965), Chapter I.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience (1963).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

namespace PaperLib.Analysis.ODE

section GeneralComplex

private noncomputable def restrictScalarsCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] : (E →L[ℂ] F) →L[ℝ] (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ L.restrictScalars ℝ
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
    1 fun L ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v ↦ L.le_opNorm v


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- If `u : E → F` has real Fréchet derivative `L.restrictScalars ℝ` at `x` for a continuous
`ℂ`-linear map `L : E →L[ℂ] F`, then `u` has complex Fréchet derivative `L` at `x`. -/
theorem hasFDerivAt_of_restrictScalars {u : E → F} {L : E →L[ℂ] F} {x : E}
    (hu : HasFDerivAt u (L.restrictScalars ℝ) x) :
    HasFDerivAt u L x := by
  rw [hasFDerivAt_iff_isLittleO] at hu ⊢
  exact hu

/-- At any point `p` where `f : E × F → E →L[ℂ] F` is complex-differentiable, complex Frobenius
integrability `TauCeti.IsFrobeniusIntegrableAt f p` implies real Frobenius integrability of the
scalar-restricted field `q ↦ (f q).restrictScalars ℝ`. -/
theorem isFrobeniusIntegrableAt_restrictScalars_real {f : E × F → E →L[ℂ] F} {p : E × F}
    (hf : DifferentiableAt ℂ f p) (hint : TauCeti.IsFrobeniusIntegrableAt f p) :
    TauCeti.IsFrobeniusIntegrableAt (fun q ↦ (f q).restrictScalars ℝ) p := by
  let R := restrictScalarsCLM E F
  have hd : HasFDerivAt (fun q ↦ (f q).restrictScalars ℝ)
      (R.comp ((fderiv ℂ f p).restrictScalars ℝ)) p :=
    R.hasFDerivAt.comp p (hf.hasFDerivAt.restrictScalars ℝ)
  rw [TauCeti.isFrobeniusIntegrableAt_iff, hd.fderiv]
  intro v w
  simpa [R, restrictScalarsCLM] using TauCeti.isFrobeniusIntegrableAt_iff.mp hint v w

end GeneralComplex

section HolomorphicFrobenius

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Holomorphic local Frobenius theorem.** Let `E` and `F` be finite-dimensional complex normed
spaces and let `f : E × F → E →L[ℂ] F` be complex-analytic on a neighborhood `s` of `(x₀, y₀)`.
If `f` satisfies the complex Frobenius integrability condition near `(x₀, y₀)`, then there exists a
map `u : E → F` complex-analytic at `x₀` such that `u x₀ = y₀` and `HasFDerivAt u (f (x, u x)) x`
for all `x` near `x₀`. -/
theorem exists_analyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt
    {f : E × F → E →L[ℂ] F} {s : Set (E × F)} {x₀ : E} {y₀ : F}
    (hf : AnalyticOnNhd ℂ f s) (hs : s ∈ 𝓝 (x₀, y₀))
    (hint : ∀ᶠ p in 𝓝 (x₀, y₀), TauCeti.IsFrobeniusIntegrableAt f p) :
    ∃ u : E → F, u x₀ = y₀ ∧ AnalyticAt ℂ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, HasFDerivAt u (f (x, u x)) x := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨W, hWs, hWopen, hp₀W⟩ := _root_.mem_nhds_iff.mp hs
  let R := restrictScalarsCLM E F
  let fR : E × F → E →L[ℝ] F := fun q ↦ R (f q)
  have hf_an_W : AnalyticOnNhd ℂ f W := hf.mono hWs
  have hfR_smooth : ContDiffOn ℝ ((0 : ℕ∞) + 1) fR W := by
    have h1 : ContDiffOn ℂ ((0 : ℕ∞) + 1) f W := hf_an_W.contDiffOn hWopen.uniqueDiffOn
    exact R.contDiff.comp_contDiffOn (h1.restrict_scalars ℝ)
  have hintR : ∀ᶠ p in 𝓝 (x₀, y₀), TauCeti.IsFrobeniusIntegrableAt fR p := by
    filter_upwards [hWopen.mem_nhds hp₀W, hint] with p hpW hpint
    exact isFrobeniusIntegrableAt_restrictScalars_real (hf_an_W p hpW).differentiableAt hpint
  obtain ⟨u, hu₀, _, huR⟩ := TauCeti.exists_eventually_hasFDerivAt_of_isFrobeniusIntegrableAt
    hfR_smooth (hWopen.mem_nhds hp₀W) hintR
  have huC : ∀ᶠ x in 𝓝 x₀, HasFDerivAt u (f (x, u x)) x :=
    huR.mono fun x hx ↦ hasFDerivAt_of_restrictScalars hx
  obtain ⟨U, hU_sub, hUopen, hx₀U⟩ := _root_.mem_nhds_iff.mp huC
  have hdiff : DifferentiableOn ℂ u U := fun x hx ↦
    (hU_sub hx).differentiableAt.differentiableWithinAt
  have han : AnalyticAt ℂ u x₀ :=
    (hdiff.analyticOnNhd_of_finiteDimensional hUopen) x₀ hx₀U
  exact ⟨u, hu₀, han, huC⟩

/-- **Local uniqueness for holomorphic total differential equations.** Two solutions of
`D u(x) = f(x, u(x))` near `x₀` with `u₁ x₀ = u₂ x₀` coincide on a neighborhood of `x₀` whenever
`f` is complex-analytic at `(x₀, u₁ x₀)`. -/
theorem eventuallyEq_of_eventually_hasFDerivAt_complex
    {f : E × F → E →L[ℂ] F} {u₁ u₂ : E → F} {x₀ : E}
    (hf : AnalyticAt ℂ f (x₀, u₁ x₀))
    (hu₁ : ∀ᶠ x in 𝓝 x₀, HasFDerivAt u₁ (f (x, u₁ x)) x)
    (hu₂ : ∀ᶠ x in 𝓝 x₀, HasFDerivAt u₂ (f (x, u₂ x)) x)
    (h₀ : u₁ x₀ = u₂ x₀) :
    u₁ =ᶠ[𝓝 x₀] u₂ := by
  let _ : CompleteSpace (E →L[ℂ] F) := FiniteDimensional.completeSpace ℂ (E →L[ℂ] F)
  let R := restrictScalarsCLM E F
  have hf_c1 : ContDiffAt ℝ 1 (fun q ↦ R (f q)) (x₀, u₁ x₀) :=
    R.contDiff.contDiffAt.comp _ ((hf.contDiffAt (n := 1)).restrict_scalars ℝ)
  obtain ⟨K, s, hs, hlip⟩ := hf_c1.exists_lipschitzOnWith
  exact TauCeti.eventuallyEq_of_eventually_hasFDerivAt hs hlip
    (hu₁.mono fun _ hx ↦ hx.restrictScalars ℝ)
    (hu₂.mono fun _ hx ↦ hx.restrictScalars ℝ) h₀

end HolomorphicFrobenius

section LinearFrobeniusSystem

private noncomputable def flipCLMObj (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] : (E →L[ℂ] F →L[ℂ] F) →L[ℂ] (F →L[ℂ] E →L[ℂ] F) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.flip
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
    1 fun L ↦ by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_flip L).le

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Linear total differential field `(x, y) ↦ (v ↦ M x v y)` associated to a linear connection
operator `M : E → E →L[ℂ] F →L[ℂ] F`. -/
noncomputable def linearFrobeniusField (M : E → E →L[ℂ] F →L[ℂ] F) (p : E × F) : E →L[ℂ] F :=
  (M p.1).flip p.2

/-- Pointwise evaluation of `linearFrobeniusField`. -/
@[simp]
theorem linearFrobeniusField_apply (M : E → E →L[ℂ] F →L[ℂ] F) (p : E × F) (v : E) :
    linearFrobeniusField M p v = M p.1 v p.2 := by
  simp [linearFrobeniusField]

/-- `linearFrobeniusField M` is complex-analytic wherever `M` is complex-analytic in its first
argument. -/
theorem analyticAt_linearFrobeniusField {M : E → E →L[ℂ] F →L[ℂ] F} {p : E × F}
    (hM : AnalyticAt ℂ M p.1) :
    AnalyticAt ℂ (linearFrobeniusField M) p := by
  let flipCLM := flipCLMObj E F
  have h1 : AnalyticAt ℂ (fun q : E × F ↦ flipCLM (M q.1)) p :=
    (flipCLM.analyticAt _).comp (hM.comp analyticAt_fst)
  exact ((ContinuousLinearMap.id ℂ (F →L[ℂ] E →L[ℂ] F)).analyticAt_bilinear
    (flipCLM (M p.1), p.2)).comp_of_eq (h1.prod analyticAt_snd) rfl

/-- Curvature criterion for `TauCeti.IsFrobeniusIntegrableAt (linearFrobeniusField M) p`:
if `M` is complex-differentiable at `p.1` and
`fderiv ℂ M p.1 v w y + M p.1 w (M p.1 v y) = fderiv ℂ M p.1 w v y + M p.1 v (M p.1 w p.2)` at
`y = p.2` for all `v, w : E`, then `linearFrobeniusField M` is Frobenius integrable at `p`. -/
theorem isFrobeniusIntegrableAt_linearFrobeniusField
    {M : E → E →L[ℂ] F →L[ℂ] F} {p : E × F}
    (hM : DifferentiableAt ℂ M p.1)
    (hcurv : ∀ v w : E,
      fderiv ℂ M p.1 v w p.2 + M p.1 w (M p.1 v p.2) =
        fderiv ℂ M p.1 w v p.2 + M p.1 v (M p.1 w p.2)) :
    TauCeti.IsFrobeniusIntegrableAt (linearFrobeniusField M) p := by
  let flipCLM := flipCLMObj E F
  have hd_flip : HasFDerivAt (fun q : E × F ↦ flipCLM (M q.1))
      (flipCLM.comp ((fderiv ℂ M p.1).comp (ContinuousLinearMap.fst ℂ E F))) p :=
    flipCLM.hasFDerivAt.comp p (hM.hasFDerivAt.comp p hasFDerivAt_fst)
  have hd : HasFDerivAt (linearFrobeniusField M) _ p := hd_flip.clm_apply hasFDerivAt_snd
  rw [TauCeti.isFrobeniusIntegrableAt_iff, hd.fderiv]
  intro v w
  simpa [flipCLM, flipCLMObj, add_comm] using hcurv v w

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **Global uniqueness on open balls for holomorphic linear Frobenius systems.** If `M` is
complex-analytic on `Metric.ball x₀ r` (`r > 0`) and `u₁, u₂ : E → F` solve
`HasFDerivAt u (linearFrobeniusField M (x, u x)) x` at every `x ∈ Metric.ball x₀ r` with
`u₁ x₀ = u₂ x₀`, then `EqOn u₁ u₂ (Metric.ball x₀ r)`. -/
theorem eqOn_ball_of_hasFDerivAt_linear {M : E → E →L[ℂ] F →L[ℂ] F}
    {x₀ : E} {r : ℝ} (hr : 0 < r) (hM : AnalyticOnNhd ℂ M (ball x₀ r))
    {u₁ u₂ : E → F}
    (hu₁ : ∀ x ∈ ball x₀ r, HasFDerivAt u₁ (linearFrobeniusField M (x, u₁ x)) x)
    (hu₂ : ∀ x ∈ ball x₀ r, HasFDerivAt u₂ (linearFrobeniusField M (x, u₂ x)) x)
    (h₀ : u₁ x₀ = u₂ x₀) :
    EqOn u₁ u₂ (ball x₀ r) := by
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hx₀ : x₀ ∈ ball x₀ r := mem_ball_self hr
  have han₁ : AnalyticOnNhd ℂ u₁ (ball x₀ r) :=
    (DifferentiableOn.analyticOnNhd_of_finiteDimensional
      (fun x hx ↦ (hu₁ x hx).differentiableAt.differentiableWithinAt) isOpen_ball)
  have han₂ : AnalyticOnNhd ℂ u₂ (ball x₀ r) :=
    (DifferentiableOn.analyticOnNhd_of_finiteDimensional
      (fun x hx ↦ (hu₂ x hx).differentiableAt.differentiableWithinAt) isOpen_ball)
  have hev : u₁ =ᶠ[𝓝 x₀] u₂ :=
    eventuallyEq_of_eventually_hasFDerivAt_complex
      (analyticAt_linearFrobeniusField (hM x₀ hx₀))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₀) hu₁)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₀) hu₂) h₀
  have hsub : EqOn (u₁ - u₂) 0 (ball x₀ r) := by
    let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
    exact (han₁.sub han₂).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball x₀ r).isPreconnected hx₀ (hev.mono fun _ hx ↦ sub_eq_zero.mpr hx)
  intro x hx
  exact sub_eq_zero.mp (hsub hx)

/-- **Fundamental solution basis on a common ball for a linear holomorphic Frobenius system.**
Let `M : E → E →L[ℂ] (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)` be complex-analytic on a neighborhood `s` of
`x₀`, and suppose `linearFrobeniusField M` is Frobenius integrable at `(x, y)` for all `x` near `x₀`
and all `y : Fin m → ℂ`. Then there exist a radius `r > 0` with `ball x₀ r ⊆ s` and a family
`Y : Fin m → E → (Fin m → ℂ)` such that for every `A : Fin m`:
1. `AnalyticOnNhd ℂ (Y A) (ball x₀ r)`,
2. `Y A x₀ = Pi.single A 1`,
3. `∀ x ∈ ball x₀ r, HasFDerivAt (Y A) (linearFrobeniusField M (x, Y A x)) x`. -/
theorem exists_ball_fundamental_solutions_linear {m : ℕ}
    {M : E → E →L[ℂ] (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)} {s : Set E} {x₀ : E}
    (hM : AnalyticOnNhd ℂ M s) (hs : s ∈ 𝓝 x₀)
    (hint : ∀ᶠ x in 𝓝 x₀, ∀ y : Fin m → ℂ,
      TauCeti.IsFrobeniusIntegrableAt (linearFrobeniusField M) (x, y)) :
    ∃ (r : ℝ) (_ : 0 < r) (Y : Fin m → E → (Fin m → ℂ)),
      ball x₀ r ⊆ s ∧
      (∀ A : Fin m, AnalyticOnNhd ℂ (Y A) (ball x₀ r)) ∧
      (∀ A : Fin m, Y A x₀ = Pi.single A 1) ∧
      ∀ (A : Fin m), ∀ x ∈ ball x₀ r,
        HasFDerivAt (Y A) (linearFrobeniusField M (x, Y A x)) x := by
  obtain ⟨W, hWs, hWopen, hx₀W⟩ := _root_.mem_nhds_iff.mp (inter_mem hs hint)
  have hex : ∀ A : Fin m, ∃ (rA : ℝ) (_ : 0 < rA) (u : E → (Fin m → ℂ)),
      u x₀ = Pi.single A 1 ∧ AnalyticOnNhd ℂ u (ball x₀ rA) ∧
      ∀ x ∈ ball x₀ rA, HasFDerivAt u (linearFrobeniusField M (x, u x)) x := by
    intro A
    have hprod_open : IsOpen (W ×ˢ (univ : Set (Fin m → ℂ))) := hWopen.prod isOpen_univ
    have hp₀_mem : (x₀, (Pi.single A 1 : Fin m → ℂ)) ∈ W ×ˢ univ := ⟨hx₀W, trivial⟩
    have hf_an : AnalyticOnNhd ℂ (linearFrobeniusField M) (W ×ˢ univ) := fun p hp ↦
      analyticAt_linearFrobeniusField (hM p.1 (hWs hp.1).1)
    have hf_int : ∀ᶠ p in 𝓝 (x₀, (Pi.single A 1 : Fin m → ℂ)),
        TauCeti.IsFrobeniusIntegrableAt (linearFrobeniusField M) p := by
      filter_upwards [hprod_open.mem_nhds hp₀_mem] with p hp
      exact (hWs hp.1).2 p.2
    obtain ⟨u, hu₀, _, hu_ev⟩ := exists_analyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt
      hf_an (hprod_open.mem_nhds hp₀_mem) hf_int
    obtain ⟨rA, hrA, hball⟩ := Metric.eventually_nhds_iff_ball.mp hu_ev
    have han_ball : AnalyticOnNhd ℂ u (ball x₀ rA) :=
      DifferentiableOn.analyticOnNhd_of_finiteDimensional
        (fun x hx ↦ (hball x hx).differentiableAt.differentiableWithinAt) isOpen_ball
    exact ⟨rA, hrA, u, hu₀, han_ball, hball⟩
  choose rA hrA Y hY₀ hYan hYsol using hex
  obtain ⟨rW, hrW, hballW⟩ := Metric.mem_nhds_iff.mp (hWopen.mem_nhds hx₀W)
  obtain ⟨r, hr, hrr⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hrW)
    (Filter.eventually_all.mpr fun A ↦ Ioo_mem_nhdsGT (hrA A))).exists
  refine ⟨r, hr.1, Y, (ball_subset_ball hr.2.le).trans (hballW.trans fun _ hx ↦ (hWs hx).1),
    fun A ↦ (hYan A).mono (ball_subset_ball (hrr A).2.le), hY₀,
    fun A x hx ↦ hYsol A x (ball_subset_ball (hrr A).2.le hx)⟩

/-- **Linear superposition and basis expansion on `ball x₀ r`.** Any solution `u` of the linear
Frobenius system `HasFDerivAt u (linearFrobeniusField M (x, u x)) x` on `ball x₀ r` equals
`∑ A : Fin m, u x₀ A • Y A x` at every `x ∈ ball x₀ r`. -/
theorem eq_sum_apply_of_hasFDerivAt_linear_ball {m : ℕ}
    {M : E → E →L[ℂ] (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)} {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hM : AnalyticOnNhd ℂ M (ball x₀ r))
    {Y : Fin m → E → (Fin m → ℂ)}
    (hY₀ : ∀ A : Fin m, Y A x₀ = Pi.single A 1)
    (hYsol : ∀ (A : Fin m), ∀ x ∈ ball x₀ r,
      HasFDerivAt (Y A) (linearFrobeniusField M (x, Y A x)) x)
    {u : E → (Fin m → ℂ)}
    (husol : ∀ x ∈ ball x₀ r, HasFDerivAt u (linearFrobeniusField M (x, u x)) x) :
    ∀ x ∈ ball x₀ r, u x = ∑ A : Fin m, u x₀ A • Y A x := by
  let v : E → (Fin m → ℂ) := fun x ↦ ∑ A : Fin m, u x₀ A • Y A x
  have hv₀ : u x₀ = v x₀ := by
    ext B
    simp [v, Finset.sum_apply, hY₀, Pi.single_apply]
  have hvsol : ∀ x ∈ ball x₀ r, HasFDerivAt v (linearFrobeniusField M (x, v x)) x := by
    intro x hx
    have hsum := HasFDerivAt.sum fun A (_ : A ∈ Finset.univ) ↦ (hYsol A x hx).const_smul (u x₀ A)
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [v])).congr_fderiv ?_
    ext w B
    simp [v, linearFrobeniusField, map_sum, map_smul, Finset.sum_apply]
  exact eqOn_ball_of_hasFDerivAt_linear hr hM husol hvsol hv₀

end LinearFrobeniusSystem

end PaperLib.Analysis.ODE
