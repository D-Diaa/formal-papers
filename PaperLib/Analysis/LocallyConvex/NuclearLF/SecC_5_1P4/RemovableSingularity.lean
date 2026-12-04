/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.Bornological
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Vector-Valued Differentiability and Removable Singularities in Locally Convex Spaces

This module develops one-dimensional vector-valued differentiability and weak differentiability
for maps `f : 𝕜 → E` valued in a Hausdorff locally convex topological `ℂ`-vector space `E`,
where `𝕜` is `ℝ` or `ℂ` (`[RCLike 𝕜]`, `[NormedAlgebra 𝕜 ℂ]`), and proves the removable
singularity theorem for quasi-complete `E` (Grothendieck–Schwartz–Gamelin argument via Mackey's
dual boundedness theorem and the closed absolutely convex hull of the difference quotient image).

## Main declarations

* `LocallyConvex.HasLCSDerivAt`, `LocallyConvex.HasLCSDerivAt.unique`,
  `LocallyConvex.HasLCSDerivAt.continuousAt`, `LocallyConvex.HasLCSDerivAt.comp_strongDual`,
  `LocallyConvex.hasLCSDerivAt_iff_hasDerivAt`: one-dimensional differentiability for maps into a
  topological vector space.
* `LocallyConvex.IsWeaklyDiffOn`, `LocallyConvex.IsWeaklyContDiffOn`:
  weak differentiability and weak continuous differentiability of `f : 𝕜 → E` on a set `Ω`.
* `LocallyConvex.diffQuot`, `LocallyConvex.sub_eq_smul_diffQuot`,
  `LocallyConvex.isVonNBounded_diffQuot_on_puncturedBall`,
  `LocallyConvex.IsWeaklyContDiffOn.continuousOn`: difference quotients and strong continuity of
  weakly `C¹` functions.
* `LocallyConvex.removable_singularity_dim_one`: if `E` is a Hausdorff quasi-complete locally
  convex `ℂ`-vector space, `Ω ⊆ 𝕜` is open, `ξ₀ ∈ Ω`, and `f : 𝕜 → E` is such that every
  continuous linear functional `φ : StrongDual ℂ E` yields a function `φ ∘ f` agreeing on
  `Ω \ {ξ₀}` with a `C¹` function on `Ω`, then there exists a unique continuous extension
  `F : 𝕜 → E` of `f` across `ξ₀`, and `F` is weakly continuously differentiable on `Ω`.
* `LocallyConvex.removable_singularity_dim_one_real`,
  `LocallyConvex.removable_singularity_dim_one_complex`,
  `LocallyConvex.removable_singularity_witness_prod_complex`.

## Source correspondence

Corresponds to Lemma C.5.1.22 (removable singularities in dimension `d = 1`) and weak
differentiability into locally convex spaces in Section C.5.1.
-/

@[expose] public section

open Filter Set Topology Bornology
open scoped ComplexOrder Pointwise Topology

namespace LocallyConvex

/-! ### One-dimensional differentiability into a locally convex space -/

/-- `HasLCSDerivAt 𝕜 f f' ξ₀` means that the difference quotient
`(ξ - ξ₀)⁻¹ • (f ξ - f ξ₀)` tends to `f'` as `ξ → ξ₀` along `𝓝[≠] ξ₀`. -/
def HasLCSDerivAt (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (f : 𝕜 → E) (f' : E) (ξ₀ : 𝕜) : Prop :=
  Tendsto (fun ξ ↦ (ξ - ξ₀)⁻¹ • (f ξ - f ξ₀)) (𝓝[≠] ξ₀) (𝓝 f')

section OneDimDeriv

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Definitional unfolding of `HasLCSDerivAt`. -/
theorem hasLCSDerivAt_def (f : 𝕜 → E) (f' : E) (ξ₀ : 𝕜) :
    HasLCSDerivAt 𝕜 f f' ξ₀ =
      Tendsto (fun ξ ↦ (ξ - ξ₀)⁻¹ • (f ξ - f ξ₀)) (𝓝[≠] ξ₀) (𝓝 f') := rfl

/-- Characterization of `HasLCSDerivAt`. -/
@[simp, grind =] theorem hasLCSDerivAt_iff {f : 𝕜 → E} {f' : E} {ξ₀ : 𝕜} :
    HasLCSDerivAt 𝕜 f f' ξ₀ ↔
      Tendsto (fun ξ ↦ (ξ - ξ₀)⁻¹ • (f ξ - f ξ₀)) (𝓝[≠] ξ₀) (𝓝 f') := Iff.rfl

/-- Uniqueness of the one-dimensional TVS derivative in a Hausdorff space. -/
theorem HasLCSDerivAt.unique [T2Space E] {f : 𝕜 → E} {f'₁ f'₂ : E} {ξ₀ : 𝕜}
    (h₁ : HasLCSDerivAt 𝕜 f f'₁ ξ₀) (h₂ : HasLCSDerivAt 𝕜 f f'₂ ξ₀) : f'₁ = f'₂ :=
  tendsto_nhds_unique h₁ h₂

/-- A function admitting a one-dimensional TVS derivative at `ξ₀` is continuous at `ξ₀`. -/
theorem HasLCSDerivAt.continuousAt [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    {f : 𝕜 → E} {f' : E} {ξ₀ : 𝕜} (h : HasLCSDerivAt 𝕜 f f' ξ₀) : ContinuousAt f ξ₀ := by
  have hsub : Tendsto (fun ξ ↦ ξ - ξ₀) (𝓝[≠] ξ₀) (𝓝 0) := by
    have h0 : Tendsto (fun ξ ↦ ξ - ξ₀) (𝓝 ξ₀) (𝓝 (ξ₀ - ξ₀)) :=
      (continuous_id.sub continuous_const).tendsto ξ₀
    rw [sub_self] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hsmul : Tendsto (fun ξ ↦ (ξ - ξ₀) • ((ξ - ξ₀)⁻¹ • (f ξ - f ξ₀))) (𝓝[≠] ξ₀) (𝓝 (0 : E)) := by
    simpa [zero_smul] using hsub.smul h
  have hdiff : Tendsto (fun ξ ↦ f ξ - f ξ₀) (𝓝[≠] ξ₀) (𝓝 (0 : E)) := by
    refine hsmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have hne : ξ - ξ₀ ≠ 0 := sub_ne_zero.mpr hξ
    rw [smul_inv_smul₀ hne]
  have hf : Tendsto f (𝓝[≠] ξ₀) (𝓝 (f ξ₀)) := by
    simpa [sub_add_cancel] using hdiff.add (tendsto_const_nhds (x := f ξ₀))
  exact continuousAt_iff_punctured_nhds.mpr hf

/-- Composition of `HasLCSDerivAt` with a continuous linear functional yields Mathlib's
`HasDerivAt` for the scalar-valued composition. -/
theorem HasLCSDerivAt.comp_strongDual [NormedAlgebra 𝕜 ℂ] [Module ℂ E] [IsScalarTower 𝕜 ℂ E]
    {f : 𝕜 → E} {f' : E} {ξ₀ : 𝕜} (h : HasLCSDerivAt 𝕜 f f' ξ₀) (φ : StrongDual ℂ E) :
    HasDerivAt (fun ξ ↦ φ (f ξ)) (φ f') ξ₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : Tendsto (fun ξ ↦ φ ((ξ - ξ₀)⁻¹ • (f ξ - f ξ₀))) (𝓝[≠] ξ₀) (𝓝 (φ f')) :=
    (φ.continuous.tendsto f').comp h
  refine hcont.congr fun ξ ↦ ?_
  rw [slope_def_module, ← algebraMap_smul ℂ (ξ - ξ₀)⁻¹, map_smul, map_sub, algebraMap_smul]

/-- `HasLCSDerivAt` on a normed space is equivalent to Mathlib's `HasDerivAt`. -/
theorem hasLCSDerivAt_iff_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : 𝕜 → F} {f' : F} {ξ₀ : 𝕜} :
    HasLCSDerivAt 𝕜 f f' ξ₀ ↔ HasDerivAt f f' ξ₀ := by
  rw [hasLCSDerivAt_iff, hasDerivAt_iff_tendsto_slope]
  refine tendsto_congr fun ξ ↦ ?_
  rw [slope_def_module]

/-- Sum of two differentiable maps into a TVS is differentiable. -/
theorem HasLCSDerivAt.add [ContinuousAdd E] {f g : 𝕜 → E} {f' g' : E} {ξ₀ : 𝕜}
    (hf : HasLCSDerivAt 𝕜 f f' ξ₀) (hg : HasLCSDerivAt 𝕜 g g' ξ₀) :
    HasLCSDerivAt 𝕜 (fun ξ ↦ f ξ + g ξ) (f' + g') ξ₀ := by
  rw [hasLCSDerivAt_iff]
  have hadd : Tendsto
      (fun ξ ↦ (ξ - ξ₀)⁻¹ • (f ξ - f ξ₀) + (ξ - ξ₀)⁻¹ • (g ξ - g ξ₀))
      (𝓝[≠] ξ₀) (𝓝 (f' + g')) := Filter.Tendsto.add hf hg
  refine hadd.congr fun ξ ↦ ?_
  rw [← smul_add]; congr 1; abel

/-- Constant multiple of a differentiable map into a TVS is differentiable. -/
theorem HasLCSDerivAt.const_smul [Module ℂ E] [ContinuousConstSMul ℂ E] [SMulCommClass ℂ 𝕜 E]
    {f : 𝕜 → E} {f' : E} {ξ₀ : 𝕜} (c : ℂ) (hf : HasLCSDerivAt 𝕜 f f' ξ₀) :
    HasLCSDerivAt 𝕜 (fun ξ ↦ c • f ξ) (c • f') ξ₀ := by
  rw [hasLCSDerivAt_iff]
  have hsmul : Tendsto (fun ξ ↦ c • ((ξ - ξ₀)⁻¹ • (f ξ - f ξ₀))) (𝓝[≠] ξ₀) (𝓝 (c • f')) :=
    ((continuous_const_smul c).tendsto f').comp hf
  refine hsmul.congr fun ξ ↦ ?_
  rw [smul_comm, ← smul_sub]

/-- A constant map into a TVS has zero derivative everywhere. -/
theorem hasLCSDerivAt_const (c : E) (ξ₀ : 𝕜) :
    HasLCSDerivAt 𝕜 (fun _ : 𝕜 ↦ c) (0 : E) ξ₀ := by
  simp only [hasLCSDerivAt_iff, sub_self, smul_zero]
  exact tendsto_const_nhds

end OneDimDeriv

/-! ### Weak differentiability and weak `C¹` regularity -/

/-- `IsWeaklyDiffOn 𝕜 f Ω` asserts that for every continuous `ℂ`-linear functional
`φ : StrongDual ℂ E`, the scalar-valued map `ξ ↦ φ (f ξ)` is `𝕜`-differentiable on `Ω`. -/
def IsWeaklyDiffOn (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] (f : 𝕜 → E) (Ω : Set 𝕜) : Prop :=
  ∀ φ : StrongDual ℂ E, DifferentiableOn 𝕜 (fun ξ ↦ φ (f ξ)) Ω

/-- `IsWeaklyContDiffOn 𝕜 n f Ω` asserts that for every continuous `ℂ`-linear functional
`φ : StrongDual ℂ E`, the scalar-valued map `ξ ↦ φ (f ξ)` is `C^n` over `𝕜` on `Ω`. -/
def IsWeaklyContDiffOn (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (n : WithTop ℕ∞) (f : 𝕜 → E) (Ω : Set 𝕜) : Prop :=
  ∀ φ : StrongDual ℂ E, ContDiffOn 𝕜 n (fun ξ ↦ φ (f ξ)) Ω

section WeakDiff

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E]

/-- Definitional unfolding of `IsWeaklyDiffOn`. -/
theorem isWeaklyDiffOn_def (f : 𝕜 → E) (Ω : Set 𝕜) :
    IsWeaklyDiffOn 𝕜 f Ω = (∀ φ : StrongDual ℂ E, DifferentiableOn 𝕜 (fun ξ ↦ φ (f ξ)) Ω) := rfl

/-- Characterization of `IsWeaklyDiffOn`. -/
@[simp, grind =] theorem isWeaklyDiffOn_iff {f : 𝕜 → E} {Ω : Set 𝕜} :
    IsWeaklyDiffOn 𝕜 f Ω ↔ ∀ φ : StrongDual ℂ E, DifferentiableOn 𝕜 (fun ξ ↦ φ (f ξ)) Ω := Iff.rfl

/-- Definitional unfolding of `IsWeaklyContDiffOn`. -/
theorem isWeaklyContDiffOn_def (n : WithTop ℕ∞) (f : 𝕜 → E) (Ω : Set 𝕜) :
    IsWeaklyContDiffOn 𝕜 n f Ω =
      (∀ φ : StrongDual ℂ E, ContDiffOn 𝕜 n (fun ξ ↦ φ (f ξ)) Ω) := rfl

/-- Characterization of `IsWeaklyContDiffOn`. -/
@[simp, grind =] theorem isWeaklyContDiffOn_iff {n : WithTop ℕ∞} {f : 𝕜 → E} {Ω : Set 𝕜} :
    IsWeaklyContDiffOn 𝕜 n f Ω ↔
      ∀ φ : StrongDual ℂ E, ContDiffOn 𝕜 n (fun ξ ↦ φ (f ξ)) Ω := Iff.rfl

/-- Weak `C¹` regularity implies weak differentiability on any set `Ω`. -/
theorem IsWeaklyContDiffOn.isWeaklyDiffOn {f : 𝕜 → E} {Ω : Set 𝕜}
    (hf : IsWeaklyContDiffOn 𝕜 1 f Ω) : IsWeaklyDiffOn 𝕜 f Ω :=
  fun φ ↦ (hf φ).differentiableOn one_ne_zero

/-- Restriction of weak `C^n` regularity to a subset. -/
theorem IsWeaklyContDiffOn.mono {n : WithTop ℕ∞} {f : 𝕜 → E} {Ω₁ Ω₂ : Set 𝕜}
    (hf : IsWeaklyContDiffOn 𝕜 n f Ω₂) (h : Ω₁ ⊆ Ω₂) : IsWeaklyContDiffOn 𝕜 n f Ω₁ :=
  fun φ ↦ (hf φ).mono h

/-- Lowering the order of weak `C^n` regularity. -/
theorem IsWeaklyContDiffOn.of_le {m n : WithTop ℕ∞} {f : 𝕜 → E} {Ω : Set 𝕜}
    (hf : IsWeaklyContDiffOn 𝕜 n f Ω) (hmn : m ≤ n) : IsWeaklyContDiffOn 𝕜 m f Ω :=
  fun φ ↦ (hf φ).of_le hmn

/-- Congruence of `IsWeaklyContDiffOn` under pointwise equality on `Ω`. -/
theorem IsWeaklyContDiffOn.congr {n : WithTop ℕ∞} {f g : 𝕜 → E} {Ω : Set 𝕜}
    (hf : IsWeaklyContDiffOn 𝕜 n f Ω) (hfg : EqOn g f Ω) : IsWeaklyContDiffOn 𝕜 n g Ω :=
  fun φ ↦ (hf φ).congr fun _ hξ ↦ congrArg φ (hfg hξ)

end WeakDiff

/-! ### Difference quotients and the integral representation of scalar increments -/

/-- The difference quotient `diffQuot 𝕜 f ξ₁ ξ₂ = (ξ₁ - ξ₂)⁻¹ • (f ξ₁ - f ξ₂)`. -/
def diffQuot (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (f : 𝕜 → E) (ξ₁ ξ₂ : 𝕜) : E :=
  (ξ₁ - ξ₂)⁻¹ • (f ξ₁ - f ξ₂)

section DifferenceQuotientBasic

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Definitional unfolding of `diffQuot`. -/
theorem diffQuot_def (f : 𝕜 → E) (ξ₁ ξ₂ : 𝕜) :
    diffQuot 𝕜 f ξ₁ ξ₂ = (ξ₁ - ξ₂)⁻¹ • (f ξ₁ - f ξ₂) := rfl

/-- Evaluation of `diffQuot`. -/
@[simp, grind =] theorem diffQuot_apply (f : 𝕜 → E) (ξ₁ ξ₂ : 𝕜) :
    diffQuot 𝕜 f ξ₁ ξ₂ = (ξ₁ - ξ₂)⁻¹ • (f ξ₁ - f ξ₂) := rfl

/-- Fundamental increment factorization: `f ξ₁ - f ξ₂ = (ξ₁ - ξ₂) • diffQuot 𝕜 f ξ₁ ξ₂`
whenever `ξ₁ ≠ ξ₂`. -/
theorem sub_eq_smul_diffQuot (f : 𝕜 → E) {ξ₁ ξ₂ : 𝕜} (hne : ξ₁ ≠ ξ₂) :
    f ξ₁ - f ξ₂ = (ξ₁ - ξ₂) • diffQuot 𝕜 f ξ₁ ξ₂ := by
  rw [diffQuot_apply, smul_inv_smul₀ (sub_ne_zero.mpr hne)]

/-- Helper: `HasDerivAt` for the real-to-`𝕜` coercion `t ↦ (t : 𝕜)`. -/
private theorem hasDerivAt_rclike_ofReal (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : 𝕜)) (1 : 𝕜) t := by
  have h := (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := t)
  simpa using h

end DifferenceQuotientBasic

section DifferenceQuotient

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- For any `C¹` function `g : 𝕜 → ℂ` on a convex open set `B` and `ξ₁, ξ₂ ∈ B` with `ξ₁ ≠ ξ₂`,
the scalar difference quotient `(algebraMap 𝕜 ℂ (ξ₁ - ξ₂))⁻¹ * (g ξ₁ - g ξ₂)` equals the segment
integral `∫ t in (0 : ℝ)..1, deriv g (ξ₂ + (t : 𝕜) * (ξ₁ - ξ₂))`. -/
private theorem div_sub_eq_integral_deriv_segment {g : 𝕜 → ℂ} {B : Set 𝕜}
    (hB_open : IsOpen B) (hB_conv : Convex ℝ B) (hg : ContDiffOn 𝕜 1 g B)
    {ξ₁ ξ₂ : 𝕜} (h₁ : ξ₁ ∈ B) (h₂ : ξ₂ ∈ B) (hne : ξ₁ ≠ ξ₂) :
    (algebraMap 𝕜 ℂ (ξ₁ - ξ₂))⁻¹ * (g ξ₁ - g ξ₂) =
      ∫ t in (0 : ℝ)..1, deriv g (ξ₂ + (t : 𝕜) * (ξ₁ - ξ₂)) := by
  let γ : ℝ → 𝕜 := fun t ↦ ξ₂ + (t : 𝕜) * (ξ₁ - ξ₂)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B := fun t ht ↦ by
    have hcomb : γ t = (1 - t) • ξ₂ + t • ξ₁ := by
      simp only [γ, RCLike.real_smul_eq_coe_mul]
      push_cast
      ring
    rw [hcomb]
    exact hB_conv h₂ h₁ (by linarith [ht.2]) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (ξ₁ - ξ₂) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : 𝕜)) (1 : 𝕜) t := hasDerivAt_rclike_ofReal t
    have h2 : HasDerivAt (fun s : ℝ ↦ (s : 𝕜) * (ξ₁ - ξ₂)) (1 * (ξ₁ - ξ₂)) t :=
      h1.mul_const (ξ₁ - ξ₂)
    simpa [γ] using h2.const_add ξ₂
  have hcomp_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (g ∘ γ) (algebraMap 𝕜 ℂ (ξ₁ - ξ₂) * deriv g (γ t)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hdiff_g : DifferentiableAt 𝕜 g (γ t) :=
      ((hg (γ t) (hγ_mem t ht)).differentiableWithinAt one_ne_zero).differentiableAt
        (hB_open.mem_nhds (hγ_mem t ht))
    have hd := hdiff_g.hasDerivAt
    have hhd : HasDerivAt (g ∘ γ) ((ξ₁ - ξ₂) • deriv g (γ t)) t :=
      HasDerivAt.scomp t hd (hγ_deriv t)
    simpa [Algebra.smul_def] using hhd
  have hcont_deriv : ContinuousOn (deriv g) B := by
    have hcd := hg.continuousOn_fderivWithin hB_open.uniqueDiffOn le_rfl
    have heq : EqOn (deriv g) (fun x ↦ fderivWithin 𝕜 g B x 1) B := fun x hx ↦ by
      dsimp only
      rw [fderivWithin_of_isOpen hB_open hx]
      rfl
    exact ((ContinuousLinearMap.apply 𝕜 ℂ (1 : 𝕜)).continuous.comp_continuousOn hcd).congr heq
  have hcont_int : ContinuousOn (fun t : ℝ ↦ algebraMap 𝕜 ℂ (ξ₁ - ξ₂) * deriv g (γ t))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_const.mul (hcont_deriv.comp ?_ fun t ht ↦ hγ_mem t ht)
    exact (continuous_const.add (RCLike.continuous_ofReal.mul continuous_const)).continuousOn
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hcont_int.intervalIntegrable
  have hγ0 : γ 0 = ξ₂ := by simp [γ]
  have hγ1 : γ 1 = ξ₁ := by simp [γ]
  simp only [Function.comp_apply, hγ0, hγ1] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  have hneC : algebraMap 𝕜 ℂ (ξ₁ - ξ₂) ≠ 0 := by
    intro h0
    exact sub_ne_zero.mpr hne ((algebraMap 𝕜 ℂ).injective (by simpa using h0))
  rw [← hftc, inv_mul_cancel_left₀ hneC]

/-- Boundedness of the scalar difference quotient of a `C¹` function on a compact convex closed ball
contained in an open set `Ω`. -/
private theorem isBounded_diffQuot_scalar {g : 𝕜 → ℂ} {Ω : Set 𝕜}
    (hΩ : IsOpen Ω) (hg : ContDiffOn 𝕜 1 g Ω) {ξ₀ : 𝕜} {r : ℝ}
    (hball : Metric.closedBall ξ₀ r ⊆ Ω) :
    IsBounded ((fun p : 𝕜 × 𝕜 ↦ (algebraMap 𝕜 ℂ (p.1 - p.2))⁻¹ * (g p.1 - g p.2)) ''
      {p : 𝕜 × 𝕜 | p.1 ∈ Metric.ball ξ₀ r ∧ p.2 ∈ Metric.ball ξ₀ r ∧ p.1 ≠ p.2}) := by
  have hcont_deriv : ContinuousOn (deriv g) Ω := by
    have hcd := hg.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl
    have heq : EqOn (deriv g) (fun x ↦ fderivWithin 𝕜 g Ω x 1) Ω := fun x hx ↦ by
      dsimp only
      rw [fderivWithin_of_isOpen hΩ hx]
      rfl
    exact ((ContinuousLinearMap.apply 𝕜 ℂ (1 : 𝕜)).continuous.comp_continuousOn hcd).congr heq
  have hcomp : IsCompact (Metric.closedBall ξ₀ r) := isCompact_closedBall ξ₀ r
  obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn (hcont_deriv.mono hball)).isBounded.exists_norm_le
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨max M 0, ?_⟩
  rintro _ ⟨⟨ξ₁, ξ₂⟩, ⟨h₁, h₂, hne⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  dsimp only
  have hball_sub : Metric.ball ξ₀ r ⊆ Ω := Metric.ball_subset_closedBall.trans hball
  rw [div_sub_eq_integral_deriv_segment Metric.isOpen_ball (convex_ball ξ₀ r)
    (hg.mono hball_sub) h₁ h₂ hne]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖deriv g (ξ₂ + (t : 𝕜) * (ξ₁ - ξ₂))‖ ≤ max M 0 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem : ξ₂ + (t : 𝕜) * (ξ₁ - ξ₂) ∈ Metric.closedBall ξ₀ r := by
      have hcomb : ξ₂ + (t : 𝕜) * (ξ₁ - ξ₂) = (1 - t) • ξ₂ + t • ξ₁ := by
        simp only [RCLike.real_smul_eq_coe_mul]; push_cast; ring
      rw [hcomb]
      exact (convex_closedBall ξ₀ r) (Metric.ball_subset_closedBall h₂)
        (Metric.ball_subset_closedBall h₁) (by linarith [ht.2]) ht.1.le (by ring)
    exact (hM _ ⟨_, hmem, rfl⟩).trans (le_max_left M 0)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa [sub_zero, abs_one, mul_one] using hint

end DifferenceQuotient

/-! ### Weakly `C¹` maps into a Hausdorff locally convex space: continuity and boundedness -/

section WeaklyC1Continuity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E] [Module 𝕜 E] [IsScalarTower 𝕜 ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]

/-- On an open ball `Metric.ball ξ₀ r` whose closure lies in `Ω`, if `f : 𝕜 → E` has the
property that `φ ∘ f` agrees on `Ω \ {ξ₀}` with a `C¹` function `g : 𝕜 → ℂ` on `Ω` for every
`φ ∈ E'`, then the difference quotient image
`{diffQuot 𝕜 f ξ₁ ξ₂ | ξ₁, ξ₂ ∈ ball ξ₀ r \ {ξ₀}, ξ₁ ≠ ξ₂}` is von Neumann bounded over `ℂ`. -/
theorem isVonNBounded_diffQuot_on_puncturedBall {f : 𝕜 → E} {Ω : Set 𝕜} {ξ₀ : 𝕜} {r : ℝ}
    (hΩ : IsOpen Ω) (hball : Metric.closedBall ξ₀ r ⊆ Ω)
    (hweak : ∀ φ : StrongDual ℂ E, ∃ g : 𝕜 → ℂ,
      ContDiffOn 𝕜 1 g Ω ∧ EqOn (fun ξ ↦ φ (f ξ)) g (Ω \ {ξ₀})) :
    IsVonNBounded ℂ ((fun p : 𝕜 × 𝕜 ↦ diffQuot 𝕜 f p.1 p.2) ''
      {p : 𝕜 × 𝕜 | p.1 ∈ Metric.ball ξ₀ r \ {ξ₀} ∧ p.2 ∈ Metric.ball ξ₀ r \ {ξ₀} ∧ p.1 ≠ p.2}) := by
  rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
  intro φ
  obtain ⟨g, hg, heq⟩ := hweak φ
  have hbd := isBounded_diffQuot_scalar hΩ hg hball
  refine hbd.subset ?_
  rintro z ⟨_, ⟨⟨ξ₁, ξ₂⟩, ⟨⟨h₁, h₁ne⟩, ⟨h₂, h₂ne⟩, hne⟩, rfl⟩, rfl⟩
  have h₁Ω : ξ₁ ∈ Ω \ {ξ₀} := ⟨hball (Metric.ball_subset_closedBall h₁), h₁ne⟩
  have h₂Ω : ξ₂ ∈ Ω \ {ξ₀} := ⟨hball (Metric.ball_subset_closedBall h₂), h₂ne⟩
  refine ⟨(ξ₁, ξ₂), ⟨h₁, h₂, hne⟩, ?_⟩
  dsimp only [diffQuot_apply]
  rw [← algebraMap_smul ℂ (ξ₁ - ξ₂)⁻¹, map_smul, map_sub φ, smul_eq_mul, map_inv₀]
  have h1 : φ (f ξ₁) = g ξ₁ := heq h₁Ω
  have h2 : φ (f ξ₂) = g ξ₂ := heq h₂Ω
  rw [h1, h2]

/-- Every weakly `C¹` function `f : 𝕜 → E` on an open set `Ω ⊆ 𝕜` is continuous on `Ω`. -/
theorem IsWeaklyContDiffOn.continuousOn {f : 𝕜 → E} {Ω : Set 𝕜}
    (hΩ : IsOpen Ω) (hf : IsWeaklyContDiffOn 𝕜 1 f Ω) : ContinuousOn f Ω := by
  intro ξ₀ hξ₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ ξ₀ hξ₀
  have hcb : Metric.closedBall ξ₀ (r / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  let S : Set E := (fun p : 𝕜 × 𝕜 ↦ diffQuot 𝕜 f p.1 p.2) ''
    {p : 𝕜 × 𝕜 | p.1 ∈ Metric.ball ξ₀ (r / 2) ∧ p.2 ∈ Metric.ball ξ₀ (r / 2) ∧ p.1 ≠ p.2}
  have hS_bdd : IsVonNBounded ℂ S := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
    intro φ
    have hbd := isBounded_diffQuot_scalar hΩ (hf φ) hcb
    refine hbd.subset ?_
    rintro z ⟨_, ⟨⟨ξ₁, ξ₂⟩, ⟨h₁, h₂, hne⟩, rfl⟩, rfl⟩
    refine ⟨(ξ₁, ξ₂), ⟨h₁, h₂, hne⟩, ?_⟩
    dsimp only [diffQuot_apply]
    rw [← algebraMap_smul ℂ (ξ₁ - ξ₂)⁻¹, map_smul, map_sub φ, smul_eq_mul, map_inv₀]
  have hA_bdd : IsVonNBounded 𝕜 (insert (0 : E) S) :=
    (hS_bdd.insert 0).restrict_scalars 𝕜
  have hcontAt : ContinuousAt f ξ₀ := by
    rw [ContinuousAt]
    have hsub : Tendsto (fun ξ ↦ f ξ - f ξ₀) (𝓝 ξ₀) (𝓝 (0 : E)) := by
      have h0 : Tendsto (fun ξ ↦ ξ - ξ₀) (𝓝 ξ₀) (𝓝 (0 : 𝕜)) := by
        simpa [sub_self] using (continuous_sub_right ξ₀).tendsto ξ₀
      classical
      let b : 𝕜 → E := fun ξ ↦
        if h : ξ ∈ Metric.ball ξ₀ (r / 2) ∧ ξ ≠ ξ₀ then diffQuot 𝕜 f ξ ξ₀ else 0
      have hb_mem : ∀ ξ, b ξ ∈ insert (0 : E) S := fun ξ ↦ by
        by_cases h : ξ ∈ Metric.ball ξ₀ (r / 2) ∧ ξ ≠ ξ₀
        · simp only [b, dite_eq_left h]
          exact mem_insert_of_mem 0 ⟨(ξ, ξ₀), ⟨h.1, Metric.mem_ball_self (half_pos hr), h.2⟩, rfl⟩
        · simp only [b, dite_eq_right h]; exact mem_insert 0 S
      have hsmul := hA_bdd.smul_tendsto_zero (Eventually.of_forall hb_mem) h0
      refine hsmul.congr' ?_
      filter_upwards [Metric.ball_mem_nhds ξ₀ (half_pos hr)] with ξ hξ
      change (ξ - ξ₀) • b ξ = f ξ - f ξ₀
      by_cases hne : ξ = ξ₀
      · subst hne; simp [b]
      · have hcond : ξ ∈ Metric.ball ξ₀ (r / 2) ∧ ξ ≠ ξ₀ := ⟨hξ, hne⟩
        simp only [b, dite_eq_left hcond]
        exact (sub_eq_smul_diffQuot f hne).symm
    simpa [sub_add_cancel] using hsub.add (tendsto_const_nhds (x := f ξ₀))
  exact hcontAt.continuousWithinAt

end WeaklyC1Continuity

/-! ### Removable singularities in dimension `d = 1` (Lemma C.5.1.22) -/

section RemovableSingularity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E] [Module 𝕜 E] [IsScalarTower 𝕜 ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- **Removable singularities in dimension `d = 1` for quasi-complete locally convex spaces**
(Grothendieck–Schwartz–Gamelin; Lemma C.5.1.22).

Let `E` be a Hausdorff quasi-complete locally convex `ℂ`-vector space, `𝕜 ∈ {ℝ, ℂ}`, `Ω ⊆ 𝕜`
open, `ξ₀ ∈ Ω`, and `f : 𝕜 → E` such that for every continuous linear functional
`φ : StrongDual ℂ E`, `ξ ↦ φ (f ξ)` agrees on `Ω \ {ξ₀}` with a `C¹` function on `Ω`.
Then there exists a unique extension `F : 𝕜 → E` of `f` across `ξ₀` (agreeing with `f` outside
`{ξ₀}`) that is continuous on `Ω`, and `F` is weakly continuously differentiable on `Ω`. -/
theorem removable_singularity_dim_one [QuasiCompleteSpace ℂ E]
    {Ω : Set 𝕜} {ξ₀ : 𝕜} (hΩ : IsOpen Ω) (hξ₀ : ξ₀ ∈ Ω) (f : 𝕜 → E)
    (hweak : ∀ φ : StrongDual ℂ E, ∃ g : 𝕜 → ℂ,
      ContDiffOn 𝕜 1 g Ω ∧ EqOn (fun ξ ↦ φ (f ξ)) g (Ω \ {ξ₀})) :
    ∃ F : 𝕜 → E,
      EqOn F f (Ω \ {ξ₀}) ∧
      ContinuousOn F Ω ∧
      IsWeaklyContDiffOn 𝕜 1 F Ω ∧
      ∀ G : 𝕜 → E, EqOn G f (Ω \ {ξ₀}) → ContinuousOn G Ω → EqOn G F Ω := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ ξ₀ hξ₀
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hcb : Metric.closedBall ξ₀ ρ ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  let S : Set E := (fun p : 𝕜 × 𝕜 ↦ diffQuot 𝕜 f p.1 p.2) ''
    {p : 𝕜 × 𝕜 | p.1 ∈ Metric.ball ξ₀ ρ \ {ξ₀} ∧ p.2 ∈ Metric.ball ξ₀ ρ \ {ξ₀} ∧ p.1 ≠ p.2}
  have hS_bdd : IsVonNBounded ℂ S :=
    isVonNBounded_diffQuot_on_puncturedBall hΩ hcb hweak
  let A : Set E := closedAbsConvexHull ℂ (insert (0 : E) S)
  have hA_closed : IsClosed A := isClosed_closedAbsConvexHull
  have hA_abs : AbsConvex ℂ A := absConvex_convexClosedHull
  have hA_zero : (0 : E) ∈ A := subset_closedAbsConvexHull (mem_insert 0 S)
  have hA_bddC : IsVonNBounded ℂ A := (hS_bdd.insert 0).closedAbsConvexHull
  have hA_bddK : IsVonNBounded 𝕜 A := hA_bddC.restrict_scalars 𝕜
  have hinc : ∀ ξ₁ ∈ Metric.ball ξ₀ ρ \ {ξ₀}, ∀ ξ₂ ∈ Metric.ball ξ₀ ρ \ {ξ₀},
      f ξ₁ - f ξ₂ ∈ (ξ₁ - ξ₂) • A := by
    intro ξ₁ h₁ ξ₂ h₂
    by_cases hne : ξ₁ = ξ₂
    · subst hne; simp only [sub_self]; exact ⟨0, hA_zero, smul_zero 0⟩
    · refine ⟨diffQuot 𝕜 f ξ₁ ξ₂,
        subset_closedAbsConvexHull (mem_insert_of_mem 0 ⟨(ξ₁, ξ₂), ⟨h₁, h₂, hne⟩, rfl⟩), ?_⟩
      exact (sub_eq_smul_diffQuot f hne).symm
  let ξSeq : ℕ → 𝕜 := fun n ↦ ξ₀ + ((ρ / (n + 2 : ℝ) : ℝ) : 𝕜)
  have hξSeq_mem : ∀ n, ξSeq n ∈ Metric.ball ξ₀ ρ \ {ξ₀} := fun n ↦ by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, RCLike.norm_ofReal,
        abs_of_pos (by positivity)]
      exact div_lt_self hρ (by linarith : (1 : ℝ) < (n : ℝ) + 2)
    · simp only [mem_singleton_iff, ξSeq, add_eq_left, RCLike.ofReal_eq_zero]
      exact ne_of_gt (by positivity)
  have hξSeq_tendsto : Tendsto ξSeq atTop (𝓝 ξ₀) := by
    have h0 : Tendsto (fun n : ℕ ↦ ρ / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop h1
    simpa [ξSeq] using (tendsto_const_nhds (x := ξ₀)).add
      ((RCLike.continuous_ofReal.tendsto 0).comp h0)
  have hCauchy : CauchySeq (fun n ↦ f (ξSeq n)) := by
    rw [cauchySeq_iff]
    intro U hU
    rw [uniformity_eq_comap_nhds_zero E, Filter.mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    have hdiff_zero :
        Tendsto (fun p : ℕ × ℕ ↦ ξSeq p.2 - ξSeq p.1) (atTop ×ˢ atTop) (𝓝 (0 : 𝕜)) := by
      have h1 : Tendsto (fun p : ℕ × ℕ ↦ ξSeq p.2) (atTop ×ˢ atTop) (𝓝 ξ₀) :=
        hξSeq_tendsto.comp tendsto_snd
      have h2 : Tendsto (fun p : ℕ × ℕ ↦ ξSeq p.1) (atTop ×ˢ atTop) (𝓝 ξ₀) :=
        hξSeq_tendsto.comp tendsto_fst
      simpa [sub_self] using h1.sub h2
    classical
    let aFun : ℕ × ℕ → E := fun p ↦
      Classical.choose (hinc (ξSeq p.2) (hξSeq_mem p.2) (ξSeq p.1) (hξSeq_mem p.1))
    have ha_mem : ∀ p, aFun p ∈ A := fun p ↦
      (Classical.choose_spec (hinc (ξSeq p.2) (hξSeq_mem p.2) (ξSeq p.1) (hξSeq_mem p.1))).1
    have ha_eq : ∀ p, (ξSeq p.2 - ξSeq p.1) • aFun p = f (ξSeq p.2) - f (ξSeq p.1) := fun p ↦
      (Classical.choose_spec (hinc (ξSeq p.2) (hξSeq_mem p.2) (ξSeq p.1) (hξSeq_mem p.1))).2
    have hsmul :=
      (hA_bddK.smul_tendsto_zero (Eventually.of_forall ha_mem) hdiff_zero).congr ha_eq
    have hev : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, f (ξSeq p.2) - f (ξSeq p.1) ∈ V :=
      hsmul.eventually hV
    rw [Filter.eventually_prod_iff] at hev
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hP
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hQ
    refine ⟨max N₁ N₂, fun m hm n hn ↦ hVU (hPQ (hN₁ m ((le_max_left _ _).trans hm))
      (hN₂ n ((le_max_right _ _).trans hn)))⟩
  let c₀ : ℂ := (2 * ρ : ℝ)
  have hc₀_ne : c₀ ≠ 0 := by
    simp only [c₀, ne_eq, Complex.ofReal_eq_zero]; linarith
  let K : Set E := f (ξSeq 0) +ᵥ (c₀ • A)
  have hK_closed : IsClosed K :=
    (isClosedMap_smul_of_ne_zero hc₀_ne A hA_closed).vadd (f (ξSeq 0))
  have hK_bdd : IsVonNBounded ℂ K := by
    have hsm : c₀ • A = (c₀ • ContinuousLinearMap.id ℂ E) '' A := by ext x; simp
    exact (hsm ▸ hA_bddC.image (c₀ • ContinuousLinearMap.id ℂ E)).vadd (f (ξSeq 0))
  have hK_complete : IsComplete K := QuasiCompleteSpace.quasiComplete hK_bdd hK_closed
  have hseq_in_K : ∀ n, f (ξSeq n) ∈ K := fun n ↦ by
    obtain ⟨a, haA, hfa⟩ := hinc (ξSeq n) (hξSeq_mem n) (ξSeq 0) (hξSeq_mem 0)
    dsimp only at hfa
    have hnorm : ‖ξSeq n - ξSeq 0‖ ≤ 2 * ρ := by
      have h1 := (hξSeq_mem n).1
      have h2 := (hξSeq_mem 0).1
      rw [Metric.mem_ball, dist_eq_norm] at h1 h2
      calc ‖ξSeq n - ξSeq 0‖ = ‖(ξSeq n - ξ₀) - (ξSeq 0 - ξ₀)‖ := by ring_nf
        _ ≤ ‖ξSeq n - ξ₀‖ + ‖ξSeq 0 - ξ₀‖ := norm_sub_le _ _
        _ ≤ ρ + ρ := add_le_add h1.le h2.le
        _ = 2 * ρ := by ring
    let q : ℂ := algebraMap 𝕜 ℂ (ξSeq n - ξSeq 0) / c₀
    have hq_norm : ‖q‖ ≤ 1 := by
      rw [norm_div, norm_algebraMap']
      have hc₀_norm : ‖c₀‖ = 2 * ρ := by
        simp [c₀, abs_of_nonneg hρ.le]
      rw [hc₀_norm, div_le_one (by linarith)]
      exact hnorm
    refine ⟨c₀ • (q • a), ⟨q • a, hA_abs.1 q hq_norm ⟨a, haA, rfl⟩, rfl⟩, ?_⟩
    change f (ξSeq 0) + c₀ • (q • a) = f (ξSeq n)
    rw [smul_smul, mul_div_cancel₀ _ hc₀_ne, algebraMap_smul, hfa, add_sub_cancel]
  obtain ⟨y₀, _, hy₀⟩ := cauchySeq_tendsto_of_isComplete hK_complete hseq_in_K hCauchy
  classical
  let F : 𝕜 → E := Function.update f ξ₀ y₀
  have hF_eq : EqOn F f (Ω \ {ξ₀}) := fun ξ hξ ↦ Function.update_of_ne hξ.2 y₀ f
  have hF_zero : F ξ₀ = y₀ := Function.update_self ξ₀ y₀ f
  have hF_inc : ∀ ξ ∈ Metric.ball ξ₀ ρ \ {ξ₀}, F ξ - y₀ ∈ (ξ - ξ₀) • A := by
    intro ξ hξ
    have hξne : ξ ≠ ξ₀ := hξ.2
    have hsub_ne : ξ - ξ₀ ≠ 0 := sub_ne_zero.mpr hξne
    have hlim_scalar : Tendsto (fun n ↦ (ξ - ξSeq n)⁻¹) atTop (𝓝 (ξ - ξ₀)⁻¹) :=
      (tendsto_const_nhds.sub hξSeq_tendsto).inv₀ hsub_ne
    have hlim_vec : Tendsto (fun n ↦ f ξ - f (ξSeq n)) atTop (𝓝 (f ξ - y₀)) :=
      tendsto_const_nhds.sub hy₀
    have hlim_quot : Tendsto (fun n ↦ (ξ - ξSeq n)⁻¹ • (f ξ - f (ξSeq n))) atTop
        (𝓝 ((ξ - ξ₀)⁻¹ • (f ξ - y₀))) := hlim_scalar.smul hlim_vec
    have hev_mem : ∀ᶠ n in atTop, (ξ - ξSeq n)⁻¹ • (f ξ - f (ξSeq n)) ∈ A := by
      have hne_ev : ∀ᶠ n in atTop, ξSeq n ≠ ξ := by
        have hopen : IsOpen ({ξ}ᶜ : Set 𝕜) := isClosed_singleton.isOpen_compl
        exact hξSeq_tendsto.eventually (hopen.mem_nhds (Ne.symm hξne))
      filter_upwards [hne_ev] with n hn
      have hne' : ξ ≠ ξSeq n := hn.symm
      exact subset_closedAbsConvexHull
        (mem_insert_of_mem 0 ⟨(ξ, ξSeq n), ⟨hξ, hξSeq_mem n, hne'⟩, rfl⟩)
    have hmemA : (ξ - ξ₀)⁻¹ • (f ξ - y₀) ∈ A := hA_closed.mem_of_tendsto hlim_quot hev_mem
    refine ⟨(ξ - ξ₀)⁻¹ • (f ξ - y₀), hmemA, ?_⟩
    dsimp only
    rw [smul_inv_smul₀ hsub_ne, hF_eq ⟨hcb (Metric.ball_subset_closedBall hξ.1), hξ.2⟩]
  have hF_contAt_zero : ContinuousAt F ξ₀ := by
    rw [ContinuousAt, hF_zero]
    have hsub : Tendsto (fun ξ ↦ F ξ - y₀) (𝓝 ξ₀) (𝓝 (0 : E)) := by
      have h0 : Tendsto (fun ξ ↦ ξ - ξ₀) (𝓝 ξ₀) (𝓝 (0 : 𝕜)) := by
        simpa [sub_self] using (continuous_sub_right ξ₀).tendsto ξ₀
      let b : 𝕜 → E := fun ξ ↦
        if h : ξ ∈ Metric.ball ξ₀ ρ \ {ξ₀} then Classical.choose (hF_inc ξ h) else 0
      have hb_mem : ∀ ξ, b ξ ∈ A := fun ξ ↦ by
        by_cases h : ξ ∈ Metric.ball ξ₀ ρ \ {ξ₀}
        · simp only [b, dite_eq_left h]; exact (Classical.choose_spec (hF_inc ξ h)).1
        · simp only [b, dite_eq_right h]; exact hA_zero
      have hsmul := hA_bddK.smul_tendsto_zero (Eventually.of_forall hb_mem) h0
      refine hsmul.congr' ?_
      filter_upwards [Metric.ball_mem_nhds ξ₀ hρ] with ξ hξ
      change (ξ - ξ₀) • b ξ = F ξ - y₀
      by_cases hne : ξ = ξ₀
      · subst hne; simp [b, hF_zero]
      · have hcond : ξ ∈ Metric.ball ξ₀ ρ \ {ξ₀} := ⟨hξ, hne⟩
        simp only [b, dite_eq_left hcond]
        exact (Classical.choose_spec (hF_inc ξ hcond)).2
    simpa [sub_add_cancel] using hsub.add (tendsto_const_nhds (x := y₀))
  have hF_cont : ContinuousOn F Ω := by
    intro ξ hξ
    rcases eq_or_ne ξ ξ₀ with rfl | hne
    · exact hF_contAt_zero.continuousWithinAt
    · have hΩ' : IsOpen (Ω \ {ξ₀}) := hΩ.sdiff isClosed_singleton
      have hf_weak' : IsWeaklyContDiffOn 𝕜 1 f (Ω \ {ξ₀}) := fun φ ↦ by
        obtain ⟨g, hg, heq⟩ := hweak φ
        exact (hg.mono sdiff_subset).congr heq
      have hf_cont' : ContinuousOn f (Ω \ {ξ₀}) := hf_weak'.continuousOn hΩ'
      have hF_cont' : ContinuousOn F (Ω \ {ξ₀}) := hf_cont'.congr hF_eq
      have hAt : ContinuousAt F ξ :=
        (hF_cont' ξ ⟨hξ, hne⟩).continuousAt (hΩ'.mem_nhds ⟨hξ, hne⟩)
      exact hAt.continuousWithinAt
  have hF_weak : IsWeaklyContDiffOn 𝕜 1 F Ω := by
    intro φ
    obtain ⟨g, hg, heq⟩ := hweak φ
    have hEqΩ : EqOn (fun ξ ↦ φ (F ξ)) g Ω := by
      intro ξ hξ
      dsimp only
      rcases eq_or_ne ξ ξ₀ with rfl | hne
      · have hlimF : Tendsto (fun n ↦ φ (F (ξSeq n))) atTop (𝓝 (φ (F ξ))) := by
          have h1 : Tendsto (fun n ↦ F (ξSeq n)) atTop (𝓝 (F ξ)) :=
            hF_contAt_zero.tendsto.comp hξSeq_tendsto
          exact (φ.continuous.tendsto (F ξ)).comp h1
        have hlimG : Tendsto (fun n ↦ g (ξSeq n)) atTop (𝓝 (g ξ)) :=
          ((hg.continuousOn ξ hξ).continuousAt (hΩ.mem_nhds hξ)).tendsto.comp hξSeq_tendsto
        have hcongr : ∀ n, φ (F (ξSeq n)) = g (ξSeq n) := fun n ↦ by
          have hm : ξSeq n ∈ Ω \ {ξ} :=
            ⟨hcb (Metric.ball_subset_closedBall (hξSeq_mem n).1), (hξSeq_mem n).2⟩
          rw [hF_eq hm]
          exact heq hm
        exact tendsto_nhds_unique (hlimF.congr hcongr) hlimG
      · rw [hF_eq ⟨hξ, hne⟩]
        exact heq ⟨hξ, hne⟩
    exact hg.congr hEqΩ
  have huniq : ∀ G : 𝕜 → E, EqOn G f (Ω \ {ξ₀}) → ContinuousOn G Ω → EqOn G F Ω := by
    intro G hGf hGcont ξ hξ
    rcases eq_or_ne ξ ξ₀ with rfl | hne
    · have hGAt : ContinuousAt G ξ := (hGcont ξ hξ).continuousAt (hΩ.mem_nhds hξ)
      have hlimG : Tendsto (fun n ↦ G (ξSeq n)) atTop (𝓝 (G ξ)) :=
        hGAt.tendsto.comp hξSeq_tendsto
      have hlimF : Tendsto (fun n ↦ F (ξSeq n)) atTop (𝓝 (F ξ)) :=
        hF_contAt_zero.tendsto.comp hξSeq_tendsto
      have hcongr : ∀ n, G (ξSeq n) = F (ξSeq n) := fun n ↦ by
        have hm : ξSeq n ∈ Ω \ {ξ} :=
          ⟨hcb (Metric.ball_subset_closedBall (hξSeq_mem n).1), (hξSeq_mem n).2⟩
        rw [hGf hm, hF_eq hm]
      exact tendsto_nhds_unique (hlimG.congr hcongr) hlimF
    · rw [hGf ⟨hξ, hne⟩, hF_eq ⟨hξ, hne⟩]
  exact ⟨F, hF_eq, hF_cont, hF_weak, huniq⟩

end RemovableSingularity

/-! ### Real and complex specializations -/

section Specializations

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

/-- Real specialization (`𝕜 = ℝ`) of `removable_singularity_dim_one`. -/
theorem removable_singularity_dim_one_real [ContinuousSMul ℝ E] [QuasiCompleteSpace ℂ E]
    {Ω : Set ℝ} {ξ₀ : ℝ} (hΩ : IsOpen Ω) (hξ₀ : ξ₀ ∈ Ω) (f : ℝ → E)
    (hweak : ∀ φ : StrongDual ℂ E, ∃ g : ℝ → ℂ,
      ContDiffOn ℝ 1 g Ω ∧ EqOn (fun ξ ↦ φ (f ξ)) g (Ω \ {ξ₀})) :
    ∃ F : ℝ → E,
      EqOn F f (Ω \ {ξ₀}) ∧
      ContinuousOn F Ω ∧
      IsWeaklyContDiffOn ℝ 1 F Ω ∧
      ∀ G : ℝ → E, EqOn G f (Ω \ {ξ₀}) → ContinuousOn G Ω → EqOn G F Ω :=
  removable_singularity_dim_one hΩ hξ₀ f hweak

/-- Complex specialization (`𝕜 = ℂ`) of `removable_singularity_dim_one`. -/
theorem removable_singularity_dim_one_complex [QuasiCompleteSpace ℂ E]
    {Ω : Set ℂ} {ξ₀ : ℂ} (hΩ : IsOpen Ω) (hξ₀ : ξ₀ ∈ Ω) (f : ℂ → E)
    (hweak : ∀ φ : StrongDual ℂ E, ∃ g : ℂ → ℂ,
      ContDiffOn ℂ 1 g Ω ∧ EqOn (fun ξ ↦ φ (f ξ)) g (Ω \ {ξ₀})) :
    ∃ F : ℂ → E,
      EqOn F f (Ω \ {ξ₀}) ∧
      ContinuousOn F Ω ∧
      IsWeaklyContDiffOn ℂ 1 F Ω ∧
      ∀ G : ℂ → E, EqOn G f (Ω \ {ξ₀}) → ContinuousOn G Ω → EqOn G F Ω :=
  removable_singularity_dim_one hΩ hξ₀ f hweak

end Specializations

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete non-vacuity witness: on `E = ℂ × ℂ` (a complete, hence quasi-complete, Hausdorff
locally convex `ℂ`-vector space), the punctured map `ξ ↦ (ξ, ξ ^ 2)` on `univ \ {0}` satisfies
the hypotheses of `removable_singularity_dim_one_complex` and extends uniquely across `0` to
`(0, 0)`. -/
theorem removable_singularity_witness_prod_complex :
    ∃ F : ℂ → ℂ × ℂ,
      EqOn F (fun ξ ↦ (ξ, ξ ^ 2)) (Set.univ \ {0}) ∧
      ContinuousOn F Set.univ ∧
      IsWeaklyContDiffOn ℂ 1 F Set.univ ∧
      F 0 = (0, 0) := by
  have hweak : ∀ φ : StrongDual ℂ (ℂ × ℂ), ∃ g : ℂ → ℂ,
      ContDiffOn ℂ 1 g Set.univ ∧
      EqOn (fun ξ ↦ φ (ξ, ξ ^ 2)) g (Set.univ \ {0}) := fun φ ↦
    ⟨fun ξ ↦ φ (ξ, ξ ^ 2),
      (φ.contDiff.comp (contDiff_id.prodMk (contDiff_id.pow 2))).contDiffOn,
      fun _ _ ↦ rfl⟩
  obtain ⟨F, hFeq, hFcont, hFweak, huniq⟩ :=
    removable_singularity_dim_one_complex isOpen_univ (mem_univ (0 : ℂ))
      (fun ξ : ℂ ↦ (ξ, ξ ^ 2)) hweak
  have hGeq : EqOn (fun ξ : ℂ ↦ (ξ, ξ ^ 2)) F Set.univ :=
    huniq (fun ξ ↦ (ξ, ξ ^ 2)) (fun _ _ ↦ rfl)
      (continuous_id.prodMk (continuous_id.pow 2)).continuousOn
  refine ⟨F, hFeq, hFcont, hFweak, ?_⟩
  simpa using (hGeq (mem_univ (0 : ℂ))).symm

end Witnesses

end LocallyConvex
