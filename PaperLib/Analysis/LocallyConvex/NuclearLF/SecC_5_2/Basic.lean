/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.Bornological
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Circle.Basic
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Definitions, Complex Banach Disks, and Pettis Contour Integrals

This module sets up the foundational definitions for holomorphic vector-valued functions taking
values in a Hausdorff locally convex complex topological vector space `E`, together with complex
Banach disks and Pettis contour integrals into the algebraic dual `(StrongDual ℂ E) →ₗ[ℂ] ℂ`.

## Main declarations

- `LocallyConvex.evalDual`: canonical linear embedding `E →ₗ[ℂ] (StrongDual ℂ E →ₗ[ℂ] ℂ)` sending
  `x` to `φ ↦ φ x`, injective whenever `SeparatingDual ℂ E` holds.
- `LocallyConvex.IsWeaklyContinuousOn`, `LocallyConvex.IsWeaklyContDiffOn`,
  `LocallyConvex.IsWeaklyHolomorphicOn`, `LocallyConvex.HasComplexDerivAt`,
  `LocallyConvex.IsComplexDifferentiableOn`: weak continuity, weak `C^k` differentiability,
  weak holomorphy, and strong complex differentiability for functions `f : ℂ → E`.
- `LocallyConvex.pettisContourIntegral`, `LocallyConvex.pettisCauchyIntegral`: Pettis contour
  integral `φ ↦ ∫ t in a..b, deriv γ t • φ (f (γ t))` and Pettis Cauchy kernel integral
  `φ ↦ (k! / (2πi)) * ∫ t in a..b, deriv γ t • (φ (f (γ t)) / (γ t - z) ^ (k + 1))` as elements
  of `StrongDual ℂ E →ₗ[ℂ] ℂ`.
- `LocallyConvex.IsPositivelyOrientedJordanContour`: positively oriented simple closed
  piecewise-`C¹` contour in a set `Ω ⊆ ℂ` whose filled interior lies in `Ω`.
- `LocallyConvex.IsComplexClosedBoundedDisk`, `LocallyConvex.DiskSpan.instModuleComplex`,
  `LocallyConvex.DiskSpan.instNormedSpaceComplex`, `LocallyConvex.diskSpanInclusionComplex`:
  complex Minkowski-gauge normed space associated to a `ℂ`-balanced closed bounded convex disk
  `B ⊆ E`, complete whenever `E` is quasi-complete.
- `LocallyConvex.convenientSpace_of_quasiCompleteSpace`: every Hausdorff locally convex
  quasi-complete space is convenient (every closed bounded disk is a Banach disk).
-/

@[expose] public section

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexOrder Interval Pointwise Real

namespace LocallyConvex

/-! ### Canonical evaluation embedding `E → (E')*` -/

section EvalDual

variable (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Canonical `ℂ`-linear evaluation map `ι_E : E → (E')*` sending `x : E` to the linear form
`φ ↦ φ x` on the continuous dual `StrongDual ℂ E`. -/
def evalDual : E →ₗ[ℂ] (StrongDual ℂ E →ₗ[ℂ] ℂ) where
  toFun x :=
    { toFun := fun φ ↦ φ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' x y := by ext φ; exact map_add φ x y
  map_smul' c x := by ext φ; exact map_smul φ c x

/-- Pointwise evaluation of `evalDual E`. -/
@[simp, grind =] theorem evalDual_apply (x : E) (φ : StrongDual ℂ E) :
    evalDual E x φ = φ x := rfl

/-- `evalDual E` is injective whenever `E` has a separating continuous dual. -/
theorem evalDual_injective [SeparatingDual ℂ E] : Function.Injective (evalDual E) := by
  intro x y hxy
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun φ ↦
    congrArg (fun L : StrongDual ℂ E →ₗ[ℂ] ℂ ↦ L φ) hxy

/-- In a Hausdorff locally convex complex TVS, `SeparatingDual ℂ E` holds via Hahn–Banach. -/
theorem separatingDual_complex [Module ℝ E] [IsScalarTower ℝ ℂ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E] : SeparatingDual ℂ E :=
  ⟨fun x hx ↦ by
    obtain ⟨φ, hφ⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) hx.symm
    exact ⟨φ, fun h0 ↦ by simp [h0] at hφ⟩⟩

end EvalDual

/-! ### Weak regularity and complex differentiability on subsets of `ℂ` -/

section RegularityDefs

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- A function `f : ℂ → E` is **weakly continuous** on `Ω ⊆ ℂ` if `φ ∘ f` is continuous on `Ω`
for every continuous `ℂ`-linear functional `φ : StrongDual ℂ E`. -/
def IsWeaklyContinuousOn (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  ∀ φ : StrongDual ℂ E, ContinuousOn (fun z ↦ φ (f z)) Ω

/-- Definitional unfolding of `IsWeaklyContinuousOn`. -/
theorem isWeaklyContinuousOn_def (f : ℂ → E) (Ω : Set ℂ) :
    IsWeaklyContinuousOn f Ω = ∀ φ : StrongDual ℂ E, ContinuousOn (fun z ↦ φ (f z)) Ω := rfl

/-- Characterization of `IsWeaklyContinuousOn`. -/
@[simp, grind =] theorem isWeaklyContinuousOn_iff {f : ℂ → E} {Ω : Set ℂ} :
    IsWeaklyContinuousOn f Ω ↔ ∀ φ : StrongDual ℂ E, ContinuousOn (fun z ↦ φ (f z)) Ω := Iff.rfl

/-- Weak continuity on `Ω` is equivalent to continuity on `Ω` into `WeakSpace ℂ E`. -/
theorem isWeaklyContinuousOn_iff_continuousOn_toWeakSpace {f : ℂ → E} {Ω : Set ℂ} :
    IsWeaklyContinuousOn f Ω ↔ ContinuousOn (fun z ↦ toWeakSpace ℂ E (f z)) Ω := by
  constructor
  · intro hf z hz
    rw [ContinuousWithinAt, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    exact fun φ ↦ hf φ z hz
  · intro hf φ z hz
    have h := hf z hz
    rw [ContinuousWithinAt, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at h
    exact h φ

/-- Continuity on `Ω` implies weak continuity on `Ω`. -/
theorem ContinuousOn.isWeaklyContinuousOn {f : ℂ → E} {Ω : Set ℂ} (hf : ContinuousOn f Ω) :
    IsWeaklyContinuousOn f Ω := fun φ ↦ φ.continuous.comp_continuousOn hf

/-- A function `f : ℂ → E` is **weakly `C^k`** on `Ω ⊆ ℂ` (in the real sense on `ℂ ≃ ℝ²`) if
`φ ∘ f` belongs to `ContDiffOn ℝ k · Ω` for every continuous linear functional
`φ : StrongDual ℂ E`. -/
def IsWeaklyContDiffOn (k : ℕ) (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  ∀ φ : StrongDual ℂ E, ContDiffOn ℝ k (fun z ↦ φ (f z)) Ω

/-- Definitional unfolding of `IsWeaklyContDiffOn`. -/
theorem isWeaklyContDiffOn_def (k : ℕ) (f : ℂ → E) (Ω : Set ℂ) :
    IsWeaklyContDiffOn k f Ω = ∀ φ : StrongDual ℂ E, ContDiffOn ℝ k (fun z ↦ φ (f z)) Ω := rfl

/-- Characterization of `IsWeaklyContDiffOn`. -/
@[simp, grind =] theorem isWeaklyContDiffOn_iff {k : ℕ} {f : ℂ → E} {Ω : Set ℂ} :
    IsWeaklyContDiffOn k f Ω ↔ ∀ φ : StrongDual ℂ E, ContDiffOn ℝ k (fun z ↦ φ (f z)) Ω := Iff.rfl

/-- Weak `C^k` regularity implies weak continuity. -/
theorem IsWeaklyContDiffOn.isWeaklyContinuousOn {k : ℕ} {f : ℂ → E} {Ω : Set ℂ}
    (hf : IsWeaklyContDiffOn k f Ω) : IsWeaklyContinuousOn f Ω :=
  fun φ ↦ (hf φ).continuousOn

/-- A function `f : ℂ → E` is **weakly holomorphic** on `Ω ⊆ ℂ` if `z ↦ φ (f z)` is complex
differentiable on `Ω` for every continuous linear functional `φ : StrongDual ℂ E`. -/
def IsWeaklyHolomorphicOn (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  ∀ φ : StrongDual ℂ E, DifferentiableOn ℂ (fun z ↦ φ (f z)) Ω

/-- Definitional unfolding of `IsWeaklyHolomorphicOn`. -/
theorem isWeaklyHolomorphicOn_def (f : ℂ → E) (Ω : Set ℂ) :
    IsWeaklyHolomorphicOn f Ω = ∀ φ : StrongDual ℂ E, DifferentiableOn ℂ (fun z ↦ φ (f z)) Ω :=
  rfl

/-- Characterization of `IsWeaklyHolomorphicOn`. -/
@[simp, grind =] theorem isWeaklyHolomorphicOn_iff {f : ℂ → E} {Ω : Set ℂ} :
    IsWeaklyHolomorphicOn f Ω ↔ ∀ φ : StrongDual ℂ E, DifferentiableOn ℂ (fun z ↦ φ (f z)) Ω :=
  Iff.rfl

/-- Weak holomorphy implies weak continuity. -/
theorem IsWeaklyHolomorphicOn.isWeaklyContinuousOn {f : ℂ → E} {Ω : Set ℂ}
    (hf : IsWeaklyHolomorphicOn f Ω) : IsWeaklyContinuousOn f Ω :=
  fun φ ↦ (hf φ).continuousOn

/-- Weak holomorphy restricts to subsets. -/
theorem IsWeaklyHolomorphicOn.mono {f : ℂ → E} {Ω Ω' : Set ℂ} (hf : IsWeaklyHolomorphicOn f Ω)
    (hsub : Ω' ⊆ Ω) : IsWeaklyHolomorphicOn f Ω' :=
  fun φ ↦ (hf φ).mono hsub

/-- On an open set `Ω ⊆ ℂ`, weak holomorphy implies weak `C^k` regularity for every `k : ℕ`. -/
theorem IsWeaklyHolomorphicOn.isWeaklyContDiffOn {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : IsWeaklyHolomorphicOn f Ω) (k : ℕ) : IsWeaklyContDiffOn k f Ω := fun φ ↦
  ((hf φ).contDiffOn hΩ (n := (k : ℕ))).restrict_scalars ℝ

/-- A function `f : ℂ → E` has **complex derivative** `v ∈ E` at `z₀ ∈ ℂ` if the difference
quotients `(z - z₀)⁻¹ • (f z - f z₀)` converge to `v` in `E` as `z → z₀`, `z ≠ z₀`. -/
def HasComplexDerivAt (f : ℂ → E) (v : E) (z₀ : ℂ) : Prop :=
  Tendsto (fun z : ℂ ↦ (z - z₀)⁻¹ • (f z - f z₀)) (𝓝[≠] z₀) (𝓝 v)

/-- Definitional unfolding of `HasComplexDerivAt`. -/
theorem hasComplexDerivAt_def (f : ℂ → E) (v : E) (z₀ : ℂ) :
    HasComplexDerivAt f v z₀ =
      Tendsto (fun z : ℂ ↦ (z - z₀)⁻¹ • (f z - f z₀)) (𝓝[≠] z₀) (𝓝 v) := rfl

/-- Characterization of `HasComplexDerivAt`. -/
@[simp, grind =] theorem hasComplexDerivAt_iff {f : ℂ → E} {v : E} {z₀ : ℂ} :
    HasComplexDerivAt f v z₀ ↔
      Tendsto (fun z : ℂ ↦ (z - z₀)⁻¹ • (f z - f z₀)) (𝓝[≠] z₀) (𝓝 v) := Iff.rfl

/-- A function `f : ℂ → E` is **complex-differentiable** (or **holomorphic**) on `Ω ⊆ ℂ` if
`HasComplexDerivAt f v z₀` holds for some `v ∈ E` at every `z₀ ∈ Ω`. -/
def IsComplexDifferentiableOn (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  ∀ z₀ ∈ Ω, ∃ v : E, HasComplexDerivAt f v z₀

/-- Definitional unfolding of `IsComplexDifferentiableOn`. -/
theorem isComplexDifferentiableOn_def (f : ℂ → E) (Ω : Set ℂ) :
    IsComplexDifferentiableOn f Ω = ∀ z₀ ∈ Ω, ∃ v : E, HasComplexDerivAt f v z₀ := rfl

/-- Characterization of `IsComplexDifferentiableOn`. -/
@[simp, grind =] theorem isComplexDifferentiableOn_iff {f : ℂ → E} {Ω : Set ℂ} :
    IsComplexDifferentiableOn f Ω ↔ ∀ z₀ ∈ Ω, ∃ v : E, HasComplexDerivAt f v z₀ := Iff.rfl

/-- Complex derivatives are unique in a Hausdorff space `E`. -/
theorem HasComplexDerivAt.unique [T2Space E] {f : ℂ → E} {v₁ v₂ : E} {z₀ : ℂ}
    (h₁ : HasComplexDerivAt f v₁ z₀) (h₂ : HasComplexDerivAt f v₂ z₀) : v₁ = v₂ :=
  tendsto_nhds_unique h₁ h₂

/-- If `f` has complex derivative `v` at `z₀` in a topological `ℂ`-vector space, then `f` is
continuous at `z₀`. -/
theorem HasComplexDerivAt.continuousAt [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {f : ℂ → E} {v : E} {z₀ : ℂ} (h : HasComplexDerivAt f v z₀) : ContinuousAt f z₀ := by
  have h1 : Tendsto (fun z : ℂ ↦ (z - z₀) • ((z - z₀)⁻¹ • (f z - f z₀))) (𝓝[≠] z₀) (𝓝 0) := by
    have hz : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝[≠] z₀) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ ↦ z - z₀) := continuous_id.sub continuous_const
      simpa using (hc.tendsto z₀).mono_left nhdsWithin_le_nhds
    simpa using hz.smul h
  have h2 : Tendsto (fun z : ℂ ↦ f z - f z₀) (𝓝[≠] z₀) (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  have h3 : Tendsto f (𝓝[≠] z₀) (𝓝 (f z₀)) := by
    simpa using h2.add (tendsto_const_nhds (x := f z₀))
  exact continuousAt_iff_punctured_nhds.mpr h3

/-- Strong complex differentiability on `Ω` implies continuity on `Ω`. -/
theorem IsComplexDifferentiableOn.continuousOn [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {f : ℂ → E} {Ω : Set ℂ} (hf : IsComplexDifferentiableOn f Ω) : ContinuousOn f Ω :=
  fun z₀ hz₀ ↦ let ⟨_, hv⟩ := hf z₀ hz₀; hv.continuousAt.continuousWithinAt

/-- Applying a continuous linear map preserves `HasComplexDerivAt`. -/
theorem HasComplexDerivAt.comp_clm {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    {f : ℂ → E} {v : E} {z₀ : ℂ} (h : HasComplexDerivAt f v z₀) (T : E →L[ℂ] F) :
    HasComplexDerivAt (fun z ↦ T (f z)) (T v) z₀ := by
  have hT := (T.continuous.tendsto v).comp h
  exact hT.congr fun z ↦ by simp [map_smul, map_sub]

/-- Applying a continuous linear functional turns `HasComplexDerivAt f v z₀` into Mathlib's
`HasDerivAt (fun z ↦ φ (f z)) (φ v) z₀`. -/
theorem HasComplexDerivAt.hasDerivAt_dual {f : ℂ → E} {v : E} {z₀ : ℂ}
    (h : HasComplexDerivAt f v z₀) (φ : StrongDual ℂ E) :
    HasDerivAt (fun z ↦ φ (f z)) (φ v) z₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hφ : Tendsto (fun z : ℂ ↦ (z - z₀)⁻¹ • (φ (f z) - φ (f z₀))) (𝓝[≠] z₀) (𝓝 (φ v)) :=
    h.comp_clm φ
  refine hφ.congr fun z ↦ ?_
  rw [slope_def_module]

/-- Strong complex differentiability on `Ω` implies weak holomorphy on `Ω`. -/
theorem IsComplexDifferentiableOn.isWeaklyHolomorphicOn {f : ℂ → E} {Ω : Set ℂ}
    (hf : IsComplexDifferentiableOn f Ω) : IsWeaklyHolomorphicOn f Ω := fun φ z₀ hz₀ ↦
  let ⟨_, hv⟩ := hf z₀ hz₀; (hv.hasDerivAt_dual φ).differentiableAt.differentiableWithinAt

/-- On a complex normed space, `HasComplexDerivAt f v z₀` coincides with Mathlib's
`HasDerivAt f v z₀`. -/
theorem hasComplexDerivAt_iff_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {v : F} {z₀ : ℂ} :
    HasComplexDerivAt f v z₀ ↔ HasDerivAt f v z₀ := by
  rw [hasComplexDerivAt_iff, hasDerivAt_iff_tendsto_slope]
  have hfun : slope f z₀ = fun z : ℂ ↦ (z - z₀)⁻¹ • (f z - f z₀) := by
    ext z; rw [slope_def_module]
  rw [hfun]

/-- On an open subset `Ω ⊆ ℂ`, complex differentiability into a complex normed space coincides
with Mathlib's `DifferentiableOn ℂ f Ω`. -/
theorem isComplexDifferentiableOn_iff_differentiableOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {f : ℂ → F} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsComplexDifferentiableOn f Ω ↔ DifferentiableOn ℂ f Ω := by
  constructor
  · intro hf z₀ hz₀
    obtain ⟨v, hv⟩ := hf z₀ hz₀
    exact (hasComplexDerivAt_iff_hasDerivAt.mp hv).differentiableAt.differentiableWithinAt
  · intro hf z₀ hz₀
    have hd : DifferentiableAt ℂ f z₀ := hf.differentiableAt (hΩ.mem_nhds hz₀)
    exact ⟨deriv f z₀, hasComplexDerivAt_iff_hasDerivAt.mpr hd.hasDerivAt⟩

/-- Weak `k`-th derivative functional `f^{(k)}(z₀) ∈ (E')*` defined by
`φ ↦ iteratedDeriv k (fun z ↦ φ (f z)) z₀`. -/
noncomputable def weakIteratedDeriv {Ω : Set ℂ} (k : ℕ) (f : ℂ → E) (z₀ : ℂ) (hΩ : IsOpen Ω)
    (hf : IsWeaklyHolomorphicOn f Ω) (hz₀ : z₀ ∈ Ω) : StrongDual ℂ E →ₗ[ℂ] ℂ where
  toFun φ := iteratedDeriv k (fun z ↦ φ (f z)) z₀
  map_add' φ ψ := by
    have hφ : ContDiffAt ℂ k (fun z ↦ φ (f z)) z₀ :=
      ((hf φ).contDiffOn hΩ (n := (k : ℕ))).contDiffAt (hΩ.mem_nhds hz₀)
    have hψ : ContDiffAt ℂ k (fun z ↦ ψ (f z)) z₀ :=
      ((hf ψ).contDiffOn hΩ (n := (k : ℕ))).contDiffAt (hΩ.mem_nhds hz₀)
    simpa [add_apply] using
      iteratedDeriv_fun_add (x := z₀) (n := k) hφ hψ
  map_smul' c φ := by
    simp

/-- Pointwise evaluation of `weakIteratedDeriv`. -/
@[simp, grind =] theorem weakIteratedDeriv_apply {Ω : Set ℂ} (k : ℕ) (f : ℂ → E) (z₀ : ℂ)
    (hΩ : IsOpen Ω) (hf : IsWeaklyHolomorphicOn f Ω) (hz₀ : z₀ ∈ Ω) (φ : StrongDual ℂ E) :
    weakIteratedDeriv k f z₀ hΩ hf hz₀ φ = iteratedDeriv k (fun z ↦ φ (f z)) z₀ := rfl

end RegularityDefs

/-! ### Pettis contour integrals and positively oriented Jordan contours -/

section PettisContour

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- A piecewise-`C¹` curve `γ : ℝ → ℂ` on `[a, b]` (`a < b`) is a **positively oriented simple
closed contour in `Ω`** (`IsPositivelyOrientedJordanContour γ a b Ω`) if it is closed
(`γ a = γ b`), simple (`InjOn γ (Ico a b)`), piecewise `C¹` on `[a, b]`, positively oriented
(`TauCeti.Contour.jordanSign γ a b = 1`), and its filled hull (trace plus bounded interior) is
contained in `Ω`. -/
structure IsPositivelyOrientedJordanContour (γ : ℝ → ℂ) (a b : ℝ) (Ω : Set ℂ) : Prop where
  /-- Left endpoint strictly precedes right endpoint. -/
  lt : a < b
  /-- The curve is piecewise `C¹` on `[a, b]`. -/
  piecewiseC1 : TauCeti.IsPiecewiseC1On γ a b
  /-- The curve is closed. -/
  closed : γ a = γ b
  /-- The curve has no self-intersections on `[a, b)`. -/
  simple : InjOn γ (Ico a b)
  /-- The curve is positively oriented (`jordanSign = 1`). -/
  positiveOrientation : TauCeti.Contour.jordanSign γ a b = 1
  /-- Both the trace and the bounded interior lie inside `Ω`. -/
  filledHull_subset : TauCeti.filledHull (γ '' uIcc a b) ⊆ Ω

namespace IsPositivelyOrientedJordanContour

variable {γ : ℝ → ℂ} {a b : ℝ} {Ω : Set ℂ}

/-- The trace of a positively oriented Jordan contour in `Ω` lies in `Ω`. -/
theorem trace_subset (hγ : IsPositivelyOrientedJordanContour γ a b Ω) :
    γ '' uIcc a b ⊆ Ω :=
  Subset.trans TauCeti.subset_filledHull hγ.filledHull_subset

/-- Every point on the contour lies in `Ω`. -/
theorem mem_domain (hγ : IsPositivelyOrientedJordanContour γ a b Ω) {t : ℝ} (ht : t ∈ uIcc a b) :
    γ t ∈ Ω :=
  hγ.trace_subset ⟨t, ht, rfl⟩

/-- The bounded interior of the contour `γ` is
`TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)`. -/
noncomputable def interiorSet (γ : ℝ → ℂ) (a b : ℝ) : Set ℂ :=
  TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)

/-- Every positively oriented Jordan contour in `Ω` is null-homologous in `Ω`. -/
theorem isNullHomologous (hγ : IsPositivelyOrientedJordanContour γ a b Ω) :
    TauCeti.Contour.IsNullHomologous γ a b Ω := by
  rw [TauCeti.Contour.isNullHomologous_iff]
  intro w hw
  have hw_not : w ∉ TauCeti.filledHull (γ '' uIcc a b) := fun h ↦ hw (hγ.filledHull_subset h)
  exact hγ.piecewiseC1.absolutelyContinuousOnInterval.windingNumber_eq_zero_of_notMem_filledHull
    hγ.closed hw_not

/-- Every interior point of a positively oriented Jordan contour has winding number `1`. -/
theorem windingNumber_eq_one (hγ : IsPositivelyOrientedJordanContour γ a b Ω) {z : ℂ}
    (hz : z ∈ interiorSet γ a b) : TauCeti.Contour.windingNumber γ a b z = 1 :=
  (TauCeti.Contour.jordanSign_eq_one_iff.mp hγ.positiveOrientation).2 z hz

/-- Every interior point of a positively oriented Jordan contour lies off the contour. -/
theorem ne_of_mem_interiorSet {z : ℂ} (hz : z ∈ interiorSet γ a b) {t : ℝ} (ht : t ∈ uIcc a b) :
    γ t ≠ z := fun h ↦ hz.2 ⟨t, ht, h⟩

/-- A counterclockwise circle `circleMap c R` (`0 < R`) with `closedBall c R ⊆ Ω` is a positively
oriented Jordan contour in `Ω`. -/
theorem circleMap {c : ℂ} {R : ℝ} (hR : 0 < R) (hsub : closedBall c R ⊆ Ω) :
    IsPositivelyOrientedJordanContour (_root_.circleMap c R) 0 (2 * Real.pi) Ω where
  lt := Real.two_pi_pos
  piecewiseC1 := TauCeti.IsPiecewiseC1On.of_contDiffOn
    ((contDiff_const.add
      (contDiff_const.mul (Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff).mul contDiff_const)))).contDiffOn)
  closed := by simpa using ((periodic_circleMap c R) 0).symm
  simple := injOn_circleMap_of_abs_sub_le' (a := 0) (b := 2 * Real.pi) hR.ne' (by linarith)
  positiveOrientation := TauCeti.Contour.jordanSign_circleMap c hR.ne'
  filledHull_subset := by
    have himg : _root_.circleMap c R '' uIcc 0 (2 * Real.pi) = sphere c R := by
      simpa [abs_of_pos hR] using Complex.image_circleMap_uIcc c R
    rw [himg, TauCeti.filledHull_sphere c hR.le]
    exact hsub

/-- The bounded interior of `circleMap c R` (`0 < R`) is the open disc `ball c R`. -/
theorem interiorSet_circleMap {c : ℂ} {R : ℝ} (hR : 0 < R) :
    interiorSet (_root_.circleMap c R) 0 (2 * Real.pi) = ball c R := by
  have himg : _root_.circleMap c R '' uIcc 0 (2 * Real.pi) = sphere c R := by
    simpa [abs_of_pos hR] using Complex.image_circleMap_uIcc c R
  rw [interiorSet, himg, TauCeti.filledHull_sphere c hR.le, Metric.closedBall_sdiff_sphere]

end IsPositivelyOrientedJordanContour

/-- The Pettis contour integral `∫_γ f(ξ) dξ ∈ (E')*` of a weakly continuous function `f : ℂ → E`
along a piecewise-`C¹` curve `γ` in `Ω`, defined by
`φ ↦ ∫ t in a..b, deriv γ t • φ (f (γ t))`. -/
noncomputable def pettisContourIntegral {Ω : Set ℂ} (f : ℂ → E) (γ : ℝ → ℂ) (a b : ℝ)
    (hf : IsWeaklyContinuousOn f Ω) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) : StrongDual ℂ E →ₗ[ℂ] ℂ where
  toFun φ := ∫ t in a..b, deriv γ t • φ (f (γ t))
  map_add' φ ψ := by
    have hφ : IntervalIntegrable (fun t ↦ deriv γ t • φ (f (γ t))) volume a b := by
      simpa [smul_eq_mul, mul_comm] using
        hγ.intervalIntegrable_deriv.continuousOn_mul ((hf φ).comp hγ.continuousOn hγΩ)
    have hψ : IntervalIntegrable (fun t ↦ deriv γ t • ψ (f (γ t))) volume a b := by
      simpa [smul_eq_mul, mul_comm] using
        hγ.intervalIntegrable_deriv.continuousOn_mul ((hf ψ).comp hγ.continuousOn hγΩ)
    have hcongr : (fun t ↦ deriv γ t • (φ + ψ) (f (γ t))) =
        fun t ↦ deriv γ t • φ (f (γ t)) + deriv γ t • ψ (f (γ t)) := by
      ext t; simp [mul_add]
    rw [hcongr]
    exact intervalIntegral.integral_add hφ hψ
  map_smul' c φ := by
    have hcongr : (fun t ↦ deriv γ t • (c • φ) (f (γ t))) =
        fun t ↦ c * (deriv γ t • φ (f (γ t))) := by
      ext t; simp [smul_eq_mul]; ring
    rw [hcongr, RingHom.id_apply, smul_eq_mul, intervalIntegral.integral_const_mul]

/-- Pointwise evaluation of `pettisContourIntegral`. -/
@[simp, grind =] theorem pettisContourIntegral_apply {Ω : Set ℂ} (f : ℂ → E) (γ : ℝ → ℂ)
    (a b : ℝ) (hf : IsWeaklyContinuousOn f Ω) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (φ : StrongDual ℂ E) :
    pettisContourIntegral f γ a b hf hγ hγΩ φ = ∫ t in a..b, deriv γ t • φ (f (γ t)) := rfl

/-- The Pettis Cauchy integral `(k! / (2πi)) ∫_γ f(ξ) / (ξ - z₀)^(k + 1) dξ ∈ (E')*` of a weakly
continuous function `f : ℂ → E` along a piecewise-`C¹` curve `γ` in `Ω` avoiding `z₀`. -/
noncomputable def pettisCauchyIntegral {Ω : Set ℂ} (k : ℕ) (f : ℂ → E) (γ : ℝ → ℂ) (a b : ℝ)
    (z₀ : ℂ) (hf : IsWeaklyContinuousOn f Ω) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hoff : ∀ t ∈ uIcc a b, γ t ≠ z₀) :
    StrongDual ℂ E →ₗ[ℂ] ℂ where
  toFun φ :=
    ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∫ t in a..b, deriv γ t • (φ (f (γ t)) / (γ t - z₀) ^ (k + 1))
  map_add' φ ψ := by
    have hden : ContinuousOn (fun t ↦ (γ t - z₀) ^ (k + 1)) (uIcc a b) :=
      (hγ.continuousOn.sub continuousOn_const).pow (k + 1)
    have hne : ∀ t ∈ uIcc a b, (γ t - z₀) ^ (k + 1) ≠ 0 :=
      fun t ht ↦ pow_ne_zero _ (sub_ne_zero.mpr (hoff t ht))
    have hφ : IntervalIntegrable
        (fun t ↦ deriv γ t • (φ (f (γ t)) / (γ t - z₀) ^ (k + 1))) volume a b := by
      have hc : ContinuousOn (fun t ↦ φ (f (γ t)) / (γ t - z₀) ^ (k + 1)) (uIcc a b) :=
        ((hf φ).comp hγ.continuousOn hγΩ).div hden hne
      simpa [smul_eq_mul, mul_comm] using hγ.intervalIntegrable_deriv.continuousOn_mul hc
    have hψ : IntervalIntegrable
        (fun t ↦ deriv γ t • (ψ (f (γ t)) / (γ t - z₀) ^ (k + 1))) volume a b := by
      have hc : ContinuousOn (fun t ↦ ψ (f (γ t)) / (γ t - z₀) ^ (k + 1)) (uIcc a b) :=
        ((hf ψ).comp hγ.continuousOn hγΩ).div hden hne
      simpa [smul_eq_mul, mul_comm] using hγ.intervalIntegrable_deriv.continuousOn_mul hc
    have hcongr : (fun t ↦ deriv γ t • ((φ + ψ) (f (γ t)) / (γ t - z₀) ^ (k + 1))) =
        fun t ↦ deriv γ t • (φ (f (γ t)) / (γ t - z₀) ^ (k + 1)) +
          deriv γ t • (ψ (f (γ t)) / (γ t - z₀) ^ (k + 1)) := by
      ext t; simp [add_div, mul_add]
    rw [hcongr, intervalIntegral.integral_add hφ hψ, mul_add]
  map_smul' c φ := by
    have hcongr : (fun t ↦ deriv γ t • ((c • φ) (f (γ t)) / (γ t - z₀) ^ (k + 1))) =
        fun t ↦ c * (deriv γ t • (φ (f (γ t)) / (γ t - z₀) ^ (k + 1))) := by
      ext t; simp [smul_eq_mul]; ring
    rw [hcongr, RingHom.id_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
    ring

/-- Pointwise evaluation of `pettisCauchyIntegral`. -/
@[simp, grind =] theorem pettisCauchyIntegral_apply {Ω : Set ℂ} (k : ℕ) (f : ℂ → E) (γ : ℝ → ℂ)
    (a b : ℝ) (z₀ : ℂ) (hf : IsWeaklyContinuousOn f Ω) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hoff : ∀ t ∈ uIcc a b, γ t ≠ z₀) (φ : StrongDual ℂ E) :
    pettisCauchyIntegral k f γ a b z₀ hf hγ hγΩ hoff φ =
      ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ t in a..b, deriv γ t • (φ (f (γ t)) / (γ t - z₀) ^ (k + 1)) := rfl

end PettisContour

/-! ### Quasi-complete locally convex spaces and complex Banach disks -/

section QuasiCompleteAndComplexDisks

/-- Every quasi-complete T1 real TVS is a `ConvenientSpace`: every closed bounded disk is a
Banach disk. -/
theorem convenientSpace_of_quasiCompleteSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [T1Space E] [QuasiCompleteSpace ℝ E] : ConvenientSpace E := by
  refine ⟨fun B hB ↦ ?_⟩
  have : IsClosedBoundedDisk B := hB
  refine { toIsBoundedDisk := hB.isBoundedDisk, completeSpace := ?_ }
  refine Metric.complete_of_cauchySeq_tendsto fun v hv ↦ ?_
  obtain ⟨R, hR, hR_bound⟩ := hv.isBounded_range.exists_pos_norm_le
  have hRB_comp : IsComplete (R • B) :=
    QuasiCompleteSpace.quasiComplete (hB.smul R).isVonNBounded (hB.smul_ne_zero hR.ne').isClosed
  have hv_mem : ∀ n, (v n : E) ∈ R • B := fun n ↦ by
    have hnorm : ‖v n‖ ≤ R := hR_bound (v n) ⟨n, rfl⟩
    have hdiv : ‖R⁻¹ • v n‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
      exact hnorm
    have hmemB : ((R⁻¹ • v n : DiskSpan B) : E) ∈ B :=
      (DiskSpan.norm_le_one_iff_mem hB.isClosed _).mp hdiv
    refine ⟨((R⁻¹ • v n : DiskSpan B) : E), hmemB, ?_⟩
    simp [smul_smul, mul_inv_cancel₀ hR.ne']
  have hv_cauchyE : CauchySeq (fun n ↦ (v n : E)) :=
    (diskSpanInclusion B).uniformContinuous.comp_cauchySeq hv
  obtain ⟨x, -, hx⟩ := cauchySeq_tendsto_of_isComplete hRB_comp hv_mem hv_cauchyE
  have h2R_pos : 0 < 2 * R := by positivity
  have hdiff0 : (v 0 : E) - x ∈ (2 * R) • B := by
    refine (hB.smul_ne_zero h2R_pos.ne').isClosed.mem_of_tendsto (tendsto_const_nhds.sub hx)
      (Eventually.of_forall fun k ↦ ?_)
    have hsub : ‖v 0 - v k‖ ≤ 2 * R := by
      calc ‖v 0 - v k‖ ≤ ‖v 0‖ + ‖v k‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hR_bound _ ⟨0, rfl⟩) (hR_bound _ ⟨k, rfl⟩)
        _ = 2 * R := by ring
    have hdiv : ‖(2 * R)⁻¹ • (v 0 - v k)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2R_pos, inv_mul_le_iff₀ h2R_pos,
        mul_one]
      exact hsub
    have hmemB : (((2 * R)⁻¹ • (v 0 - v k) : DiskSpan B) : E) ∈ B :=
      (DiskSpan.norm_le_one_iff_mem hB.isClosed _).mp hdiv
    refine ⟨(((2 * R)⁻¹ • (v 0 - v k) : DiskSpan B) : E), hmemB, ?_⟩
    dsimp only
    rw [DiskSpan.coe_smul, DiskSpan.coe_sub, smul_smul, mul_inv_cancel₀ h2R_pos.ne', one_smul]
  obtain ⟨b₀, hb₀, h0⟩ := hdiff0
  have hx_mem : x ∈ Submodule.span ℝ B := by
    have hx_eq : x = (v 0 : E) - (2 * R) • b₀ := by
      have : (v 0 : E) - x = (2 * R) • b₀ := h0.symm
      rw [← this]; abel
    rw [hx_eq]
    exact (Submodule.span ℝ B).sub_mem (v 0).coe_mem
      ((Submodule.span ℝ B).smul_mem (2 * R) (Submodule.subset_span hb₀))
  refine ⟨DiskSpan.ofMem B hx_mem, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv (δ / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hcl : (v n : E) - x ∈ (δ / 2) • B := by
    refine (hB.smul_ne_zero (by positivity : δ / 2 ≠ 0)).isClosed.mem_of_tendsto
      (tendsto_const_nhds.sub hx) ((eventually_ge_atTop N).mono fun m hm ↦ ?_)
    have hlt : ‖v n - v m‖ < δ / 2 := by simpa [dist_eq_norm] using hN n hn m hm
    exact DiskSpan.norm_lt_imp_mem_smul hlt
  have hnorm_le : ‖v n - DiskSpan.ofMem B hx_mem‖ ≤ δ / 2 :=
    DiskSpan.norm_le_of_mem_smul (by positivity) (by simpa [DiskSpan.coe_sub] using hcl)
  rw [dist_eq_norm]
  linarith

/-- A **complex closed bounded disk** (`IsComplexClosedBoundedDisk B`) is a closed bounded disk
that is balanced over `ℂ` (equivalently, closed, `ℂ`-balanced, convex, and von Neumann bounded). -/
class IsComplexClosedBoundedDisk {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [TopologicalSpace E] (B : Set E) : Prop extends IsClosedBoundedDisk B where
  /-- A complex disk is balanced over `ℂ`. -/
  balanced_complex : Balanced ℂ B

/-- In a `T1Space` complex locally convex space, `closedAbsConvexHull ℂ (insert 0 S)` is a
complex closed bounded disk for every `ℂ`-von Neumann bounded set `S`. -/
theorem isComplexClosedBoundedDisk_closedAbsConvexHull {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E] {S : Set E}
    (hS : IsVonNBounded ℂ S) :
    IsComplexClosedBoundedDisk (closedAbsConvexHull ℂ (insert (0 : E) S)) where
  zero_mem := subset_closedAbsConvexHull (mem_insert 0 S)
  balanced := fun r hr ↦ by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (absConvex_convexClosedHull (𝕜 := ℂ)).1.smul_mem
      (by simpa [Complex.norm_real] using hr) hx
  convex := (absConvex_convexClosedHull (𝕜 := ℂ)).2.lift ℝ
  isVonNBounded := ((hS.insert 0).closedAbsConvexHull).restrict_scalars ℝ
  isClosed := isClosed_closedAbsConvexHull
  balanced_complex := (absConvex_convexClosedHull (𝕜 := ℂ)).1

/-- For a complex closed bounded disk `B`, `DiskSpan B` carries a `Module ℂ` structure agreeing
with the ambient `ℂ`-scalar multiplication. -/
instance DiskSpan.instModuleComplex {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] (B : Set E) [hB : IsComplexClosedBoundedDisk B] :
    Module ℂ (DiskSpan B) := by
  have hmem_span : ∀ (c : ℂ) {v : E}, v ∈ Submodule.span ℝ B → c • v ∈ Submodule.span ℝ B := by
    intro c v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      by_cases hc : c = 0
      · simp [hc]
      · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        have hunit : ‖(‖c‖ : ℂ)⁻¹ * c‖ ≤ 1 := by
          rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hpos.ne']
        have hbal : ((‖c‖ : ℂ)⁻¹ * c) • y ∈ B := hB.balanced_complex.smul_mem hunit hy
        have heq : c • y = ‖c‖ • (((‖c‖ : ℂ)⁻¹ * c) • y) := by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← mul_assoc]
          have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
          simp [Complex.coe_algebraMap, mul_inv_cancel₀ hne]
        rw [heq]
        exact (Submodule.span ℝ B).smul_mem ‖c‖ (Submodule.subset_span hbal)
    | zero => simp
    | add y z _ _ ihy ihz => rw [smul_add]; exact (Submodule.span ℝ B).add_mem ihy ihz
    | smul r y _ ihy =>
      rw [smul_comm]
      exact (Submodule.span ℝ B).smul_mem r ihy
  let _ : SMul ℂ (DiskSpan B) := ⟨fun c x ↦ DiskSpan.ofMem B (hmem_span c x.coe_mem)⟩
  exact
    { smul_add := fun c x y ↦ DiskSpan.ext (by
        change c • ((x : E) + (y : E)) = c • (x : E) + c • (y : E); exact smul_add c _ _)
      add_smul := fun c d x ↦ DiskSpan.ext (by
        change (c + d) • (x : E) = c • (x : E) + d • (x : E); exact add_smul c d _)
      mul_smul := fun c d x ↦ DiskSpan.ext (by
        change (c * d) • (x : E) = c • (d • (x : E)); exact mul_smul c d _)
      one_smul := fun x ↦ DiskSpan.ext (by change (1 : ℂ) • (x : E) = (x : E); exact one_smul ℂ _)
      zero_smul := fun x ↦ DiskSpan.ext (by change (0 : ℂ) • (x : E) = 0; exact zero_smul ℂ _)
      smul_zero := fun c ↦ DiskSpan.ext (by change c • (0 : E) = 0; exact smul_zero c) }

/-- Coercion of `ℂ`-scalar multiplication on `DiskSpan B`. -/
@[simp] theorem DiskSpan.coe_smul_complex {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] (B : Set E) [IsComplexClosedBoundedDisk B]
    (c : ℂ) (x : DiskSpan B) : ((c • x : DiskSpan B) : E) = c • (x : E) := rfl

/-- `DiskSpan B` for a complex closed bounded disk `B` is a `NormedSpace ℂ`. -/
noncomputable instance DiskSpan.instNormedSpaceComplex {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E]
    (B : Set E) [hB : IsComplexClosedBoundedDisk B] :
    NormedSpace ℂ (DiskSpan B) where
  norm_smul_le c x := by
    by_cases hc : c = 0
    · simp [hc]
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt : ‖x‖ < ‖x‖ + ε / ‖c‖ := lt_add_of_pos_right _ (div_pos hε hpos)
      obtain ⟨b, hb, hxb⟩ := DiskSpan.norm_lt_imp_mem_smul hlt
      have hunit : ‖(‖c‖ : ℂ)⁻¹ * c‖ ≤ 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hbal : ((‖c‖ : ℂ)⁻¹ * c) • b ∈ B := hB.balanced_complex.smul_mem hunit hb
      have hmem : ((c • x : DiskSpan B) : E) ∈ (‖c‖ * (‖x‖ + ε / ‖c‖)) • B := by
        refine ⟨((‖c‖ : ℂ)⁻¹ * c) • b, hbal, ?_⟩
        rw [DiskSpan.coe_smul_complex, ← hxb]
        change (‖c‖ * (‖x‖ + ε / ‖c‖)) • (((‖c‖ : ℂ)⁻¹ * c) • b) =
          c • ((‖x‖ + ε / ‖c‖) • b)
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (‖c‖ * (‖x‖ + ε / ‖c‖)),
          RCLike.real_smul_eq_coe_smul (K := ℂ) (‖x‖ + ε / ‖c‖), smul_smul, smul_smul]
        congr 1
        simp only [Complex.coe_algebraMap, Complex.ofReal_mul]
        have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        field_simp [hne]
      calc ‖c • x‖ ≤ ‖c‖ * (‖x‖ + ε / ‖c‖) := DiskSpan.norm_le_of_mem_smul (by positivity) hmem
        _ = ‖c‖ * ‖x‖ + ε := by rw [mul_add, mul_div_cancel₀ _ hpos.ne']

/-- The canonical continuous `ℂ`-linear inclusion `DiskSpan B →L[ℂ] E` for a complex closed
bounded disk `B`. -/
noncomputable def diskSpanInclusionComplex {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (B : Set E) [IsComplexClosedBoundedDisk B] : DiskSpan B →L[ℂ] E where
  toLinearMap :=
    { toFun := fun x ↦ (x : E)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := (diskSpanInclusion B).continuous

/-- Evaluation of `diskSpanInclusionComplex`. -/
@[simp, grind =] theorem diskSpanInclusionComplex_apply {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (B : Set E) [IsComplexClosedBoundedDisk B] (x : DiskSpan B) :
    diskSpanInclusionComplex B x = (x : E) := rfl

/-- `diskSpanInclusionComplex B` is injective. -/
theorem diskSpanInclusionComplex_injective {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (B : Set E) [IsComplexClosedBoundedDisk B] :
    Function.Injective (diskSpanInclusionComplex B) := fun _ _ ↦ DiskSpan.ext

/-- A complex closed bounded disk in a quasi-complete T1 complex TVS yields a complete complex
Banach space `DiskSpan B`. -/
theorem completeSpace_diskSpan_of_quasiCompleteSpace {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [T1Space E] [QuasiCompleteSpace ℂ E]
    (B : Set E) [hB : IsComplexClosedBoundedDisk B] : CompleteSpace (DiskSpan B) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have : QuasiCompleteSpace ℝ E :=
    ⟨fun s hs hcl ↦ QuasiCompleteSpace.quasiComplete (hs.extend_scalars ℂ) hcl⟩
  have hconv : ConvenientSpace E := convenientSpace_of_quasiCompleteSpace
  exact (hconv.isBanachDisk_of_isClosedBoundedDisk hB.toIsClosedBoundedDisk).completeSpace

end QuasiCompleteAndComplexDisks

end LocallyConvex
