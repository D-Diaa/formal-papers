/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Analysis.LocallyConvex.Bornological

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_3_3P1.QuasiComplete

/-!
# Pettis Integration in Locally Convex Spaces and Pettis–Fubini's Theorem

Weak and Pettis integration for functions valued in a locally convex topological vector space `E`
over `𝕜` (`[RCLike 𝕜]`, covering `ℝ` and `ℂ`), compact-domain existence in quasi-complete spaces,
continuous seminorm bounds, bornological sequential continuity, and Pettis–Fubini's theorem on
product and completed measure spaces, all verified on standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.evalDual`: canonical evaluation `E →ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 E)`.
- `PaperLib.MeasureTheory.IsWeaklyIntegrable`, `PaperLib.MeasureTheory.weakIntegral`: weak
  integrability and algebraic-bidual weak integral in `(E')*`.
- `PaperLib.MeasureTheory.HasPettisIntegralAt`, `PaperLib.MeasureTheory.HasPettisIntegral`,
  `PaperLib.MeasureTheory.pettisIntegral`: Pettis integrability and integral vector in `E`.

## Main results

- `PaperLib.MeasureTheory.separatingDual_of_locallyConvexSpace`,
  `PaperLib.MeasureTheory.evalDual_injective`: point separation and injectivity of `evalDual`.
- `PaperLib.MeasureTheory.HasPettisIntegralAt.unique`, `PaperLib.MeasureTheory.pettisIntegral_add`,
  `PaperLib.MeasureTheory.map_pettisIntegral`,
  `PaperLib.MeasureTheory.pettisIntegral_comp_measurePreserving`,
  `PaperLib.MeasureTheory.pettisIntegral_eq_integral`: uniqueness, permanence, and Bochner
  agreement.
- `PaperLib.MeasureTheory.existsUnique_hasPettisIntegralAt_of_continuous`,
  `PaperLib.MeasureTheory.Continuous.hasPettisIntegral_of_compact`,
  `PaperLib.MeasureTheory.pettisIntegral_mem_smul_closedAbsConvexHull_of_compact`,
  `PaperLib.MeasureTheory.seminorm_pettisIntegral_le_integral`: compact-domain existence, hull
  inclusions, and continuous seminorm inequalities.
- `PaperLib.BornologicalSpace.continuous_of_seq_tendsto_zero`,
  `PaperLib.BornologicalSpace.continuous_of_seq_tendsto_zero_locallyConvex`,
  `PaperLib.MeasureTheory.tendsto_pettisIntegral_of_tendstoUniformly`,
  `PaperLib.MeasureTheory.continuous_pettisIntegral_of_equicontinuous`,
  `PaperLib.MeasureTheory.continuous_pettisIntegral_of_bornological_seq`: uniform convergence,
  equicontinuity, and bornological sequential continuity criteria.
- `PaperLib.MeasureTheory.weakIntegral_prod_fubini`,
  `PaperLib.MeasureTheory.pettisIntegral_prod_swap`,
  `PaperLib.MeasureTheory.weakIntegral_prod_fubini_completion`: Pettis–Fubini's theorem on
  `s`-finite, `σ`-compact, and completed product measure spaces.

## References

- N. Bourbaki, *Integration*, Ch. III, §3; B. J. Pettis, Trans. Amer. Math. Soc. 44 (1938).
- W. Rudin, *Functional Analysis*, 2nd ed., 1991; H. H. Schaefer, *Topological Vector Spaces*.
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ComplexOrder Pointwise Uniformity

namespace PaperLib

namespace MeasureTheory

/-! ### Point separation and canonical evaluation into `(E')*` -/

section Separation

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T1Space E]

/-- In any `T1` locally convex topological vector space over `𝕜` (`[RCLike 𝕜]`), continuous
`𝕜`-linear functionals separate points. Stated as a theorem rather than a global instance to avoid
typeclass diamonds with Mathlib's real and normed-space instances. -/
theorem separatingDual_of_locallyConvexSpace : SeparatingDual 𝕜 E := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hx.symm
  exact ⟨φ, fun hzero ↦ by simp [hzero] at hφ⟩

/-- Two vectors in a `T1` locally convex space over `𝕜` that agree on all functionals agree. -/
theorem eq_of_forall_strongDual_eq {x y : E} (h : ∀ φ : StrongDual 𝕜 E, φ x = φ y) : x = y :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  SeparatingDual.eq_iff_forall_dual_eq.mpr h

end Separation

section EvalDual

/-- Canonical `𝕜`-linear evaluation map `ι_E : E →ₗ[𝕜] (E')*` sending `x : E` to `φ ↦ φ x`. -/
@[expose]
def evalDual (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousMul 𝕜]
    [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E] :
    E →ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 E) where
  toFun x :=
    { toFun := fun φ ↦ φ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' x y := by ext φ; exact map_add φ x y
  map_smul' c x := by ext φ; exact map_smul φ c x

/-- Evaluating `evalDual 𝕜 E x` at a continuous linear functional `φ` gives `φ x`. -/
@[simp, grind =]
lemma evalDual_apply {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousMul 𝕜] [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E] (x : E)
    (φ : StrongDual 𝕜 E) : evalDual 𝕜 E x φ = φ x := rfl

/-- Under `[SeparatingDual 𝕜 E]`, the canonical evaluation map `evalDual 𝕜 E` is injective. -/
theorem evalDual_injective (𝕜 E : Type*) [CommRing 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousMul 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [SeparatingDual 𝕜 E] :
    Function.Injective (evalDual 𝕜 E) := fun _ _ hxy ↦
  SeparatingDual.eq_iff_forall_dual_eq.mpr fun φ ↦ DFunLike.congr_fun hxy φ

/-- On a `T1` locally convex space over `𝕜` (`[RCLike 𝕜]`), `evalDual 𝕜 E` is injective. -/
theorem evalDual_injective_of_locallyConvexSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T1Space E] :
    Function.Injective (evalDual 𝕜 E) :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  evalDual_injective 𝕜 E

end EvalDual

/-! ### Weak integrability and weak integral in `(E')*` -/

/-- A function `f : X → E` into a topological `𝕜`-vector space is weakly `μ`-integrable if
`x ↦ φ (f x)` is Bochner integrable with respect to `μ` for every `φ : StrongDual 𝕜 E`. -/
@[expose]
def IsWeaklyIntegrable (𝕜 : Type*) [RCLike 𝕜] {X E : Type*} [MeasurableSpace X]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (f : X → E) (μ : Measure X) : Prop :=
  ∀ φ : StrongDual 𝕜 E, Integrable (fun x ↦ φ (f x)) μ

/-- The weak (algebraic-bidual) integral of `f : X → E` with respect to `μ`, valued in
`(E')* = Module.Dual 𝕜 (StrongDual 𝕜 E)`. It evaluates `φ ↦ ∫ x, φ (f x) ∂μ` when `f` is weakly
`μ`-integrable, and defaults to `0` otherwise. -/
noncomputable def weakIntegral (𝕜 : Type*) [RCLike 𝕜] {X E : Type*} [MeasurableSpace X]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (f : X → E) (μ : Measure X) :
    Module.Dual 𝕜 (StrongDual 𝕜 E) := by
  classical
  exact if hf : IsWeaklyIntegrable 𝕜 f μ then
    { toFun := fun φ ↦ ∫ x, φ (f x) ∂μ
      map_add' := fun φ ψ ↦ by simpa only [add_apply] using integral_add (hf φ) (hf ψ)
      map_smul' := fun c φ ↦ by
        simpa only [smul_apply, smul_eq_mul, RingHom.id_apply] using
          integral_smul c (fun x ↦ φ (f x)) }
  else 0

section WeakIntegralAPI

variable {𝕜 X E F : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Unfolding characterization of `PaperLib.MeasureTheory.IsWeaklyIntegrable`. -/
@[grind =]
lemma isWeaklyIntegrable_iff {f : X → E} :
    IsWeaklyIntegrable 𝕜 f μ ↔ ∀ φ : StrongDual 𝕜 E, Integrable (fun x ↦ φ (f x)) μ :=
  Iff.rfl

/-- Evaluating `weakIntegral 𝕜 f μ` at `φ : StrongDual 𝕜 E` yields `∫ x, φ (f x) ∂μ` whenever `f`
is weakly `μ`-integrable. -/
@[grind =]
lemma weakIntegral_apply {f : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ) (φ : StrongDual 𝕜 E) :
    weakIntegral 𝕜 f μ φ = ∫ x, φ (f x) ∂μ := by
  classical
  simp only [weakIntegral, hf, ↓reduceDIte]
  rfl

/-- Outside weak `μ`-integrability, `weakIntegral 𝕜 f μ` defaults to `0`. -/
lemma weakIntegral_of_not_isWeaklyIntegrable {f : X → E} (hf : ¬IsWeaklyIntegrable 𝕜 f μ) :
    weakIntegral 𝕜 f μ = 0 := by
  classical
  simp only [weakIntegral, hf, ↓reduceDIte]

/-- The zero function is weakly integrable with respect to any measure. -/
lemma isWeaklyIntegrable_zero : IsWeaklyIntegrable 𝕜 (0 : X → E) μ := fun φ ↦ by
  simpa only [Pi.zero_def, Pi.zero_apply, map_zero] using integrable_zero X 𝕜 μ

/-- The weak integral of the zero function is `0`. -/
@[simp]
lemma weakIntegral_zero : weakIntegral 𝕜 (0 : X → E) μ = 0 := by
  ext φ; simp [weakIntegral_apply isWeaklyIntegrable_zero]

/-- Every constant function is weakly integrable with respect to a finite measure. -/
lemma isWeaklyIntegrable_const [IsFiniteMeasure μ] (c : E) :
    IsWeaklyIntegrable 𝕜 (fun _ : X ↦ c) μ := fun φ ↦ integrable_const (φ c)

/-- The weak integral of a constant `c` against a finite measure `μ`. -/
lemma weakIntegral_const [IsFiniteMeasure μ] (c : E) :
    weakIntegral 𝕜 (fun _ : X ↦ c) μ = ((μ.real univ : ℝ) : 𝕜) • evalDual 𝕜 E c := by
  ext φ
  rw [weakIntegral_apply (isWeaklyIntegrable_const c), integral_const, LinearMap.smul_apply,
    evalDual_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]

/-- The pointwise sum of two weakly integrable functions is weakly integrable. -/
lemma IsWeaklyIntegrable.add {f g : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ)
    (hg : IsWeaklyIntegrable 𝕜 g μ) : IsWeaklyIntegrable 𝕜 (f + g) μ := fun φ ↦ by
  simpa only [Pi.add_def, Pi.add_apply, map_add] using (hf φ).add (hg φ)

/-- Additivity of `weakIntegral`. -/
lemma weakIntegral_add {f g : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ)
    (hg : IsWeaklyIntegrable 𝕜 g μ) :
    weakIntegral 𝕜 (f + g) μ = weakIntegral 𝕜 f μ + weakIntegral 𝕜 g μ := by
  ext φ
  simp only [weakIntegral_apply (hf.add hg), LinearMap.add_apply, weakIntegral_apply hf,
    weakIntegral_apply hg, Pi.add_apply, map_add]
  exact integral_add (hf φ) (hg φ)

/-- Negation preserves weak integrability. -/
lemma IsWeaklyIntegrable.neg {f : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ) :
    IsWeaklyIntegrable 𝕜 (-f) μ := fun φ ↦ by
  simpa only [Pi.neg_def, Pi.neg_apply, map_neg] using (hf φ).neg

/-- Negation law for `weakIntegral`. -/
lemma weakIntegral_neg {f : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ) :
    weakIntegral 𝕜 (-f) μ = -weakIntegral 𝕜 f μ := by
  ext φ
  simp only [weakIntegral_apply hf.neg, LinearMap.neg_apply, weakIntegral_apply hf,
    Pi.neg_apply, map_neg, integral_neg]

/-- The difference of two weakly integrable functions is weakly integrable. -/
lemma IsWeaklyIntegrable.sub {f g : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ)
    (hg : IsWeaklyIntegrable 𝕜 g μ) : IsWeaklyIntegrable 𝕜 (f - g) μ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Subtraction law for `weakIntegral`. -/
lemma weakIntegral_sub {f g : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ)
    (hg : IsWeaklyIntegrable 𝕜 g μ) :
    weakIntegral 𝕜 (f - g) μ = weakIntegral 𝕜 f μ - weakIntegral 𝕜 g μ := by
  rw [sub_eq_add_neg, weakIntegral_add hf hg.neg, weakIntegral_neg hg, sub_eq_add_neg]

/-- Scalar multiplication preserves weak integrability. -/
lemma IsWeaklyIntegrable.const_smul {f : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ) (c : 𝕜) :
    IsWeaklyIntegrable 𝕜 (fun x ↦ c • f x) μ := fun φ ↦ by
  simpa only [Pi.smul_def, smul_eq_mul, map_smul] using (hf φ).smul c

/-- Scalar homogeneity of `weakIntegral`. -/
lemma weakIntegral_const_smul {f : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ) (c : 𝕜) :
    weakIntegral 𝕜 (fun x ↦ c • f x) μ = c • weakIntegral 𝕜 f μ := by
  ext φ
  simp only [weakIntegral_apply (hf.const_smul c), LinearMap.smul_apply, weakIntegral_apply hf,
    map_smul]
  exact integral_smul c (fun x ↦ φ (f x))

/-- Weak integrability is invariant under `μ`-a.e. equality. -/
lemma IsWeaklyIntegrable.congr_ae {f g : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ)
    (hfg : f =ᵐ[μ] g) : IsWeaklyIntegrable 𝕜 g μ := fun φ ↦
  (hf φ).congr <| hfg.mono fun _ hx ↦ congrArg φ hx

/-- The weak integral is invariant under `μ`-a.e. equality. -/
lemma weakIntegral_congr_ae {f g : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ) (hfg : f =ᵐ[μ] g) :
    weakIntegral 𝕜 f μ = weakIntegral 𝕜 g μ := by
  ext φ; rw [weakIntegral_apply hf, weakIntegral_apply (hf.congr_ae hfg)]
  exact integral_congr_ae <| hfg.mono fun _ hx ↦ congrArg φ hx

/-- Postcomposition by a continuous linear map preserves weak integrability. -/
lemma IsWeaklyIntegrable.comp_continuousLinearMap {f : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ)
    (L : E →L[𝕜] F) : IsWeaklyIntegrable 𝕜 (fun x ↦ L (f x)) μ := fun ψ ↦ hf (ψ.comp L)

/-- Naturality of `weakIntegral` under postcomposition by a continuous linear map. -/
lemma weakIntegral_comp_continuousLinearMap {f : X → E} (hf : IsWeaklyIntegrable 𝕜 f μ)
    (L : E →L[𝕜] F) (ψ : StrongDual 𝕜 F) :
    weakIntegral 𝕜 (fun x ↦ L (f x)) μ ψ = weakIntegral 𝕜 f μ (ψ.comp L) := by
  rw [weakIntegral_apply (hf.comp_continuousLinearMap L), weakIntegral_apply hf]; rfl

/-- Every Bochner integrable function into a normed `𝕜`-space is weakly integrable. -/
lemma Integrable.isWeaklyIntegrable {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    {f : X → B} (hf : Integrable f μ) : IsWeaklyIntegrable 𝕜 f μ := fun φ ↦ φ.integrable_comp hf

end WeakIntegralAPI

/-! ### Pettis integrability and Pettis integral in `E` -/

/-- `v : E` is a Pettis integral of `f : X → E` with respect to `μ` over `𝕜` if `φ ∘ f` is
Bochner integrable and `∫ x, φ (f x) ∂μ = φ v` for every `φ : StrongDual 𝕜 E`. -/
@[expose]
def HasPettisIntegralAt (𝕜 : Type*) [RCLike 𝕜] {X E : Type*} [MeasurableSpace X]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (f : X → E) (μ : Measure X) (v : E) :
    Prop :=
  ∀ φ : StrongDual 𝕜 E, Integrable (fun x ↦ φ (f x)) μ ∧ ∫ x, φ (f x) ∂μ = φ v

/-- A function `f : X → E` has a Pettis integral in `E` with respect to `μ` if `f` is weakly
`μ`-integrable and there exists `z : E` with `φ z = ∫ x, φ (f x) ∂μ` for every
`φ : StrongDual 𝕜 E`. -/
@[expose]
def HasPettisIntegral (𝕜 : Type*) [RCLike 𝕜] {X E : Type*} [MeasurableSpace X]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (f : X → E) (μ : Measure X) : Prop :=
  IsWeaklyIntegrable 𝕜 f μ ∧ ∃ z : E, ∀ φ : StrongDual 𝕜 E, φ z = ∫ x, φ (f x) ∂μ

/-- The Pettis integral of `f : X → E` with respect to `μ`, valued in `E`. It selects a vector
`z : E` satisfying `φ z = ∫ x, φ (f x) ∂μ` for all `φ : StrongDual 𝕜 E` whenever
`HasPettisIntegral 𝕜 f μ` holds (unique whenever `StrongDual 𝕜 E` separates points), and defaults
to `0` otherwise. -/
noncomputable def pettisIntegral (𝕜 : Type*) [RCLike 𝕜] {X E : Type*} [MeasurableSpace X]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (f : X → E) (μ : Measure X) : E := by
  classical
  exact if h : HasPettisIntegral 𝕜 f μ then h.2.choose else 0

section PettisIntegralAPI

variable {𝕜 X E F : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Unfolding characterization of `PaperLib.MeasureTheory.HasPettisIntegralAt`. -/
@[grind =]
lemma hasPettisIntegralAt_iff {f : X → E} {v : E} :
    HasPettisIntegralAt 𝕜 f μ v ↔
      ∀ φ : StrongDual 𝕜 E, Integrable (fun x ↦ φ (f x)) μ ∧ ∫ x, φ (f x) ∂μ = φ v :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.MeasureTheory.HasPettisIntegral`. -/
@[grind =]
lemma hasPettisIntegral_iff {f : X → E} :
    HasPettisIntegral 𝕜 f μ ↔
      IsWeaklyIntegrable 𝕜 f μ ∧ ∃ z : E, ∀ φ : StrongDual 𝕜 E, φ z = ∫ x, φ (f x) ∂μ :=
  Iff.rfl

/-- Existence of a Pettis integral in `E` is equivalent to `∃ v, HasPettisIntegralAt 𝕜 f μ v`. -/
theorem hasPettisIntegral_iff_exists_hasPettisIntegralAt {f : X → E} :
    HasPettisIntegral 𝕜 f μ ↔ ∃ v : E, HasPettisIntegralAt 𝕜 f μ v :=
  ⟨fun ⟨hw, v, hv⟩ ↦ ⟨v, fun φ ↦ ⟨hw φ, (hv φ).symm⟩⟩,
    fun ⟨v, hv⟩ ↦ ⟨fun φ ↦ (hv φ).1, v, fun φ ↦ (hv φ).2.symm⟩⟩

/-- Any `HasPettisIntegralAt 𝕜 f μ v` witness yields `HasPettisIntegral 𝕜 f μ`. -/
theorem HasPettisIntegralAt.hasPettisIntegral {f : X → E} {v : E}
    (hf : HasPettisIntegralAt 𝕜 f μ v) : HasPettisIntegral 𝕜 f μ :=
  hasPettisIntegral_iff_exists_hasPettisIntegralAt.mpr ⟨v, hf⟩

/-- Every function with a Pettis integral is weakly integrable. -/
lemma HasPettisIntegral.isWeaklyIntegrable {f : X → E} (hf : HasPettisIntegral 𝕜 f μ) :
    IsWeaklyIntegrable 𝕜 f μ := hf.1

/-- `f` has a Pettis integral in `E` iff `f` is weakly integrable and `weakIntegral 𝕜 f μ` lies
in the range of `evalDual 𝕜 E`. -/
theorem hasPettisIntegral_iff_mem_range_evalDual {f : X → E} :
    HasPettisIntegral 𝕜 f μ ↔
      IsWeaklyIntegrable 𝕜 f μ ∧ weakIntegral 𝕜 f μ ∈ LinearMap.range (evalDual 𝕜 E) := by
  refine ⟨fun ⟨hw, z, hz⟩ ↦ ⟨hw, z, ?_⟩, fun ⟨hw, z, hz⟩ ↦ ⟨hw, z, fun φ ↦ ?_⟩⟩
  · ext φ; rw [evalDual_apply, weakIntegral_apply hw, hz φ]
  · rw [← weakIntegral_apply hw, ← hz, evalDual_apply]

/-- Defining scalar evaluation property of `PaperLib.MeasureTheory.pettisIntegral`: for every
`φ : StrongDual 𝕜 E`, `φ (pettisIntegral 𝕜 f μ) = ∫ x, φ (f x) ∂μ`. -/
@[grind =]
theorem apply_pettisIntegral {f : X → E} (hf : HasPettisIntegral 𝕜 f μ) (φ : StrongDual 𝕜 E) :
    φ (pettisIntegral 𝕜 f μ) = ∫ x, φ (f x) ∂μ := by
  classical
  simp only [pettisIntegral, hf, ↓reduceDIte]
  exact hf.2.choose_spec φ

/-- Whenever `f` has a Pettis integral, `pettisIntegral 𝕜 f μ` satisfies `HasPettisIntegralAt`. -/
theorem HasPettisIntegral.hasPettisIntegralAt {f : X → E} (hf : HasPettisIntegral 𝕜 f μ) :
    HasPettisIntegralAt 𝕜 f μ (pettisIntegral 𝕜 f μ) := fun φ ↦
  ⟨hf.1 φ, (apply_pettisIntegral hf φ).symm⟩

/-- Scalar compositions `φ ∘ f` are integrable whenever `HasPettisIntegralAt 𝕜 f μ v` holds. -/
theorem HasPettisIntegralAt.integrable_dual {f : X → E} {v : E}
    (hf : HasPettisIntegralAt 𝕜 f μ v) (φ : StrongDual 𝕜 E) :
    Integrable (fun x ↦ φ (f x)) μ := (hf φ).1

/-- Defining dual integral identity for `HasPettisIntegralAt`. -/
theorem HasPettisIntegralAt.integral_dual {f : X → E} {v : E}
    (hf : HasPettisIntegralAt 𝕜 f μ v) (φ : StrongDual 𝕜 E) : ∫ x, φ (f x) ∂μ = φ v := (hf φ).2

/-- On a space with separating continuous dual, `HasPettisIntegralAt` determines the vector
uniquely. -/
theorem HasPettisIntegralAt.unique [SeparatingDual 𝕜 E] {f : X → E} {v₁ v₂ : E}
    (h₁ : HasPettisIntegralAt 𝕜 f μ v₁) (h₂ : HasPettisIntegralAt 𝕜 f μ v₂) : v₁ = v₂ :=
  SeparatingDual.eq_iff_forall_dual_eq.mpr fun φ ↦
    (h₁.integral_dual φ).symm.trans (h₂.integral_dual φ)

/-- The evaluation image of `pettisIntegral 𝕜 f μ` in `(E')*` equals `weakIntegral 𝕜 f μ`. -/
theorem evalDual_pettisIntegral {f : X → E} (hf : HasPettisIntegral 𝕜 f μ) :
    evalDual 𝕜 E (pettisIntegral 𝕜 f μ) = weakIntegral 𝕜 f μ := by
  ext φ; rw [evalDual_apply, weakIntegral_apply hf.isWeaklyIntegrable, apply_pettisIntegral hf]

/-- Outside `HasPettisIntegral 𝕜 f μ`, `pettisIntegral 𝕜 f μ` defaults to `0`. -/
lemma pettisIntegral_of_not_hasPettisIntegral {f : X → E} (hf : ¬HasPettisIntegral 𝕜 f μ) :
    pettisIntegral 𝕜 f μ = 0 := by
  classical
  simp only [pettisIntegral, hf, ↓reduceDIte]

/-- Uniqueness of the Pettis integral under `[SeparatingDual 𝕜 E]`. -/
theorem eq_pettisIntegral_of_forall_apply_eq [SeparatingDual 𝕜 E] {f : X → E}
    (hw : IsWeaklyIntegrable 𝕜 f μ) {z : E} (hz : ∀ φ : StrongDual 𝕜 E, φ z = ∫ x, φ (f x) ∂μ) :
    z = pettisIntegral 𝕜 f μ :=
  HasPettisIntegralAt.unique (fun φ ↦ ⟨hw φ, (hz φ).symm⟩)
    (HasPettisIntegral.hasPettisIntegralAt ⟨hw, z, hz⟩)

/-- Symmetric uniqueness characterization of `pettisIntegral 𝕜 f μ` under `[SeparatingDual 𝕜 E]`. -/
theorem pettisIntegral_eq_of_forall_apply_eq [SeparatingDual 𝕜 E] {f : X → E}
    (hw : IsWeaklyIntegrable 𝕜 f μ) {z : E} (hz : ∀ φ : StrongDual 𝕜 E, φ z = ∫ x, φ (f x) ∂μ) :
    pettisIntegral 𝕜 f μ = z := (eq_pettisIntegral_of_forall_apply_eq hw hz).symm

/-- Identification of `pettisIntegral 𝕜 f μ` from `HasPettisIntegralAt 𝕜 f μ v`. -/
theorem HasPettisIntegralAt.pettisIntegral_eq [SeparatingDual 𝕜 E] {f : X → E} {v : E}
    (hf : HasPettisIntegralAt 𝕜 f μ v) : pettisIntegral 𝕜 f μ = v :=
  hf.hasPettisIntegral.hasPettisIntegralAt.unique hf

/-- Existence and uniqueness of the Pettis integral under `[SeparatingDual 𝕜 E]`. -/
theorem existsUnique_pettisIntegral [SeparatingDual 𝕜 E] {f : X → E}
    (hf : HasPettisIntegral 𝕜 f μ) :
    ∃! z : E, ∀ φ : StrongDual 𝕜 E, φ z = ∫ x, φ (f x) ∂μ :=
  ⟨pettisIntegral 𝕜 f μ, apply_pettisIntegral hf,
    fun _ hz ↦ eq_pettisIntegral_of_forall_apply_eq hf.isWeaklyIntegrable hz⟩

/-- Uniqueness of the Pettis integral in a `T1` locally convex space over `𝕜`. -/
theorem pettisIntegral_eq_of_forall_apply_eq_of_locallyConvexSpace [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] {f : X → E} (hw : IsWeaklyIntegrable 𝕜 f μ) {z : E}
    (hz : ∀ φ : StrongDual 𝕜 E, φ z = ∫ x, φ (f x) ∂μ) :
    pettisIntegral 𝕜 f μ = z :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  pettisIntegral_eq_of_forall_apply_eq hw hz

/-- Existence and uniqueness of the Pettis integral in a `T1` locally convex space over `𝕜`. -/
theorem existsUnique_pettisIntegral_of_locallyConvexSpace [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] {f : X → E} (hf : HasPettisIntegral 𝕜 f μ) :
    ∃! z : E, ∀ φ : StrongDual 𝕜 E, φ z = ∫ x, φ (f x) ∂μ :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  existsUnique_pettisIntegral hf

/-- The zero function has Pettis integral `0`. -/
lemma HasPettisIntegralAt.zero : HasPettisIntegralAt 𝕜 (0 : X → E) μ 0 := fun φ ↦
  ⟨by simpa only [Pi.zero_def, Pi.zero_apply, map_zero] using integrable_zero X 𝕜 μ, by simp⟩

/-- The zero function has a Pettis integral in `E`. -/
lemma hasPettisIntegral_zero : HasPettisIntegral 𝕜 (0 : X → E) μ :=
  HasPettisIntegralAt.zero.hasPettisIntegral

/-- Under `[SeparatingDual 𝕜 E]`, the Pettis integral of the zero function is `0`. -/
@[simp]
lemma pettisIntegral_zero [SeparatingDual 𝕜 E] : pettisIntegral 𝕜 (0 : X → E) μ = 0 :=
  HasPettisIntegralAt.zero.pettisIntegral_eq

/-- Any function has Pettis integral `0` against the zero measure. -/
lemma HasPettisIntegralAt.zero_measure (f : X → E) :
    HasPettisIntegralAt 𝕜 f (0 : Measure X) 0 := fun φ ↦ by simp

/-- Any function has a Pettis integral against the zero measure. -/
lemma hasPettisIntegral_zero_measure (f : X → E) :
    HasPettisIntegral 𝕜 f (0 : Measure X) :=
  (HasPettisIntegralAt.zero_measure f).hasPettisIntegral

/-- Under `[SeparatingDual 𝕜 E]`, the Pettis integral against the zero measure is `0`. -/
@[simp]
lemma pettisIntegral_zero_measure [SeparatingDual 𝕜 E] (f : X → E) :
    pettisIntegral 𝕜 f (0 : Measure X) = 0 :=
  (HasPettisIntegralAt.zero_measure f).pettisIntegral_eq

/-- A constant function `c` has Pettis integral `((μ.real univ : ℝ) : 𝕜) • c` against a finite
measure `μ`. -/
lemma HasPettisIntegralAt.const [IsFiniteMeasure μ] (c : E) :
    HasPettisIntegralAt 𝕜 (fun _ : X ↦ c) μ (((μ.real univ : ℝ) : 𝕜) • c) := fun φ ↦
  ⟨integrable_const (φ c), by
    rw [integral_const, map_smul, smul_eq_mul, RCLike.real_smul_eq_coe_mul]⟩

/-- Every constant function has a Pettis integral against a finite measure `μ`. -/
lemma hasPettisIntegral_const [IsFiniteMeasure μ] (c : E) :
    HasPettisIntegral 𝕜 (fun _ : X ↦ c) μ :=
  (HasPettisIntegralAt.const c).hasPettisIntegral

/-- Under `[SeparatingDual 𝕜 E]`, the Pettis integral of a constant `c` against a finite measure
`μ` is `((μ.real univ : ℝ) : 𝕜) • c`. -/
lemma pettisIntegral_const [SeparatingDual 𝕜 E] [IsFiniteMeasure μ] (c : E) :
    pettisIntegral 𝕜 (fun _ : X ↦ c) μ = ((μ.real univ : ℝ) : 𝕜) • c :=
  (HasPettisIntegralAt.const c).pettisIntegral_eq

/-- Pointwise addition preserves `HasPettisIntegralAt`. -/
lemma HasPettisIntegralAt.add {f g : X → E} {v w : E} (hf : HasPettisIntegralAt 𝕜 f μ v)
    (hg : HasPettisIntegralAt 𝕜 g μ w) : HasPettisIntegralAt 𝕜 (f + g) μ (v + w) := fun φ ↦
  ⟨by simpa only [Pi.add_def, Pi.add_apply, map_add] using
      (hf.integrable_dual φ).add (hg.integrable_dual φ),
    by simpa only [Pi.add_apply, map_add, hf.integral_dual φ, hg.integral_dual φ] using
      integral_add (hf.integrable_dual φ) (hg.integrable_dual φ)⟩

/-- The sum of two Pettis-integrable functions has a Pettis integral in `E`. -/
lemma HasPettisIntegral.add {f g : X → E} (hf : HasPettisIntegral 𝕜 f μ)
    (hg : HasPettisIntegral 𝕜 g μ) : HasPettisIntegral 𝕜 (f + g) μ :=
  (hf.hasPettisIntegralAt.add hg.hasPettisIntegralAt).hasPettisIntegral

/-- Additivity of `pettisIntegral` under `[SeparatingDual 𝕜 E]`. -/
lemma pettisIntegral_add [SeparatingDual 𝕜 E] {f g : X → E} (hf : HasPettisIntegral 𝕜 f μ)
    (hg : HasPettisIntegral 𝕜 g μ) :
    pettisIntegral 𝕜 (f + g) μ = pettisIntegral 𝕜 f μ + pettisIntegral 𝕜 g μ :=
  (hf.hasPettisIntegralAt.add hg.hasPettisIntegralAt).pettisIntegral_eq

/-- Negation preserves `HasPettisIntegralAt`. -/
lemma HasPettisIntegralAt.neg {f : X → E} {v : E} (hf : HasPettisIntegralAt 𝕜 f μ v) :
    HasPettisIntegralAt 𝕜 (-f) μ (-v) := fun φ ↦
  ⟨by simpa only [Pi.neg_def, Pi.neg_apply, map_neg] using (hf.integrable_dual φ).neg,
    by simp only [Pi.neg_apply, map_neg, integral_neg, hf.integral_dual φ]⟩

/-- Negation preserves `HasPettisIntegral`. -/
lemma HasPettisIntegral.neg {f : X → E} (hf : HasPettisIntegral 𝕜 f μ) :
    HasPettisIntegral 𝕜 (-f) μ :=
  hf.hasPettisIntegralAt.neg.hasPettisIntegral

/-- Negation law for `pettisIntegral` under `[SeparatingDual 𝕜 E]`. -/
lemma pettisIntegral_neg [SeparatingDual 𝕜 E] {f : X → E} (hf : HasPettisIntegral 𝕜 f μ) :
    pettisIntegral 𝕜 (-f) μ = -pettisIntegral 𝕜 f μ :=
  hf.hasPettisIntegralAt.neg.pettisIntegral_eq

/-- Subtraction preserves `HasPettisIntegralAt`. -/
lemma HasPettisIntegralAt.sub {f g : X → E} {v w : E} (hf : HasPettisIntegralAt 𝕜 f μ v)
    (hg : HasPettisIntegralAt 𝕜 g μ w) : HasPettisIntegralAt 𝕜 (f - g) μ (v - w) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Subtraction preserves `HasPettisIntegral`. -/
lemma HasPettisIntegral.sub {f g : X → E} (hf : HasPettisIntegral 𝕜 f μ)
    (hg : HasPettisIntegral 𝕜 g μ) : HasPettisIntegral 𝕜 (f - g) μ :=
  (hf.hasPettisIntegralAt.sub hg.hasPettisIntegralAt).hasPettisIntegral

/-- Subtraction law for `pettisIntegral` under `[SeparatingDual 𝕜 E]`. -/
lemma pettisIntegral_sub [SeparatingDual 𝕜 E] {f g : X → E} (hf : HasPettisIntegral 𝕜 f μ)
    (hg : HasPettisIntegral 𝕜 g μ) :
    pettisIntegral 𝕜 (f - g) μ = pettisIntegral 𝕜 f μ - pettisIntegral 𝕜 g μ :=
  (hf.hasPettisIntegralAt.sub hg.hasPettisIntegralAt).pettisIntegral_eq

/-- Scalar multiplication preserves `HasPettisIntegralAt`. -/
lemma HasPettisIntegralAt.const_smul {f : X → E} {v : E} (hf : HasPettisIntegralAt 𝕜 f μ v)
    (c : 𝕜) : HasPettisIntegralAt 𝕜 (fun x ↦ c • f x) μ (c • v) := fun φ ↦
  ⟨by simpa only [Pi.smul_def, smul_eq_mul, map_smul] using (hf.integrable_dual φ).smul c,
    by simp only [map_smul, integral_smul, hf.integral_dual φ]⟩

/-- Scalar multiplication preserves `HasPettisIntegral`. -/
lemma HasPettisIntegral.const_smul {f : X → E} (hf : HasPettisIntegral 𝕜 f μ) (c : 𝕜) :
    HasPettisIntegral 𝕜 (fun x ↦ c • f x) μ :=
  (hf.hasPettisIntegralAt.const_smul c).hasPettisIntegral

/-- Scalar homogeneity of `pettisIntegral` under `[SeparatingDual 𝕜 E]`. -/
lemma pettisIntegral_const_smul [SeparatingDual 𝕜 E] {f : X → E} (hf : HasPettisIntegral 𝕜 f μ)
    (c : 𝕜) : pettisIntegral 𝕜 (fun x ↦ c • f x) μ = c • pettisIntegral 𝕜 f μ :=
  (hf.hasPettisIntegralAt.const_smul c).pettisIntegral_eq

/-- `HasPettisIntegralAt` is invariant under `μ`-a.e. equality. -/
lemma HasPettisIntegralAt.congr_ae {f g : X → E} {v : E} (hf : HasPettisIntegralAt 𝕜 f μ v)
    (hfg : f =ᵐ[μ] g) : HasPettisIntegralAt 𝕜 g μ v := fun φ ↦
  ⟨(hf.integrable_dual φ).congr <| hfg.mono fun _ hx ↦ congrArg φ hx,
    (integral_congr_ae <| hfg.symm.mono fun _ hx ↦ congrArg φ hx).trans (hf.integral_dual φ)⟩

/-- `HasPettisIntegral` is invariant under `μ`-a.e. equality. -/
lemma HasPettisIntegral.congr_ae {f g : X → E} (hf : HasPettisIntegral 𝕜 f μ) (hfg : f =ᵐ[μ] g) :
    HasPettisIntegral 𝕜 g μ :=
  (hf.hasPettisIntegralAt.congr_ae hfg).hasPettisIntegral

/-- Under `[SeparatingDual 𝕜 E]`, `pettisIntegral` is invariant under `μ`-a.e. equality. -/
lemma pettisIntegral_congr_ae [SeparatingDual 𝕜 E] {f g : X → E} (hf : HasPettisIntegral 𝕜 f μ)
    (hfg : f =ᵐ[μ] g) : pettisIntegral 𝕜 f μ = pettisIntegral 𝕜 g μ :=
  (hf.hasPettisIntegralAt.congr_ae hfg).pettisIntegral_eq.symm

/-- Postcomposition by a continuous linear map preserves `HasPettisIntegralAt`. -/
lemma HasPettisIntegralAt.comp_continuousLinearMap {f : X → E} {v : E}
    (hf : HasPettisIntegralAt 𝕜 f μ v) (L : E →L[𝕜] F) :
    HasPettisIntegralAt 𝕜 (fun x ↦ L (f x)) μ (L v) := fun ψ ↦
  ⟨hf.integrable_dual (ψ.comp L), hf.integral_dual (ψ.comp L)⟩

/-- Postcomposition by a continuous linear map preserves `HasPettisIntegral`. -/
lemma HasPettisIntegral.comp_continuousLinearMap {f : X → E} (hf : HasPettisIntegral 𝕜 f μ)
    (L : E →L[𝕜] F) : HasPettisIntegral 𝕜 (fun x ↦ L (f x)) μ :=
  (hf.hasPettisIntegralAt.comp_continuousLinearMap L).hasPettisIntegral

/-- Continuous linear maps commute with the Pettis integral under `[SeparatingDual 𝕜 F]`. -/
theorem map_pettisIntegral [SeparatingDual 𝕜 F] (L : E →L[𝕜] F)
    {f : X → E} (hf : HasPettisIntegral 𝕜 f μ) :
    L (pettisIntegral 𝕜 f μ) = pettisIntegral 𝕜 (fun x ↦ L (f x)) μ :=
  (hf.hasPettisIntegralAt.comp_continuousLinearMap L).pettisIntegral_eq.symm

/-- Measure-preserving maps preserve `HasPettisIntegralAt`. -/
lemma HasPettisIntegralAt.comp_measurePreserving {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Y → E} {v : E} (hf : HasPettisIntegralAt 𝕜 f ν v) {φ : X → Y}
    (hmp : MeasurePreserving φ μ ν) :
    HasPettisIntegralAt 𝕜 (f ∘ φ) μ v := fun ψ ↦
  ⟨by simpa only [Function.comp_def, Function.comp_apply] using
      (integrable_map_measure (hmp.map_eq.symm ▸ (hf.integrable_dual ψ).aestronglyMeasurable)
        hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hf.integrable_dual ψ),
    (integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ (hf.integrable_dual ψ).aestronglyMeasurable)).symm.trans
      (by rw [hmp.map_eq]; exact hf.integral_dual ψ)⟩

/-- Measure-preserving maps preserve `HasPettisIntegral`. -/
lemma HasPettisIntegral.comp_measurePreserving {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Y → E} (hf : HasPettisIntegral 𝕜 f ν) {φ : X → Y} (hmp : MeasurePreserving φ μ ν) :
    HasPettisIntegral 𝕜 (f ∘ φ) μ :=
  (hf.hasPettisIntegralAt.comp_measurePreserving hmp).hasPettisIntegral

/-- Measure-preserving maps leave `pettisIntegral` invariant under `[SeparatingDual 𝕜 E]`. -/
lemma pettisIntegral_comp_measurePreserving [SeparatingDual 𝕜 E] {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f : Y → E} (hf : HasPettisIntegral 𝕜 f ν) {φ : X → Y}
    (hmp : MeasurePreserving φ μ ν) :
    pettisIntegral 𝕜 (f ∘ φ) μ = pettisIntegral 𝕜 f ν :=
  (hf.hasPettisIntegralAt.comp_measurePreserving hmp).pettisIntegral_eq

/-- Bochner integrable functions into a Banach space have Pettis integral equal to their Bochner
integral. -/
theorem HasPettisIntegralAt.of_bochnerIntegrable {B : Type*} [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] [NormedSpace ℝ B] [CompleteSpace B] {f : X → B} (hf : Integrable f μ) :
    HasPettisIntegralAt 𝕜 f μ (∫ x, f x ∂μ) := fun φ ↦
  ⟨φ.integrable_comp hf, φ.integral_comp_comm hf⟩

/-- Every Bochner integrable function into a Banach space over `𝕜` has a Pettis integral. -/
theorem Integrable.hasPettisIntegral {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedSpace ℝ B] [CompleteSpace B] {f : X → B} (hf : Integrable f μ) :
    HasPettisIntegral 𝕜 f μ :=
  (HasPettisIntegralAt.of_bochnerIntegrable hf).hasPettisIntegral

/-- On a Banach space over `𝕜`, the Pettis integral agrees with the Bochner integral. -/
@[simp, grind =]
theorem pettisIntegral_eq_integral {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedSpace ℝ B] [CompleteSpace B] {f : X → B} (hf : Integrable f μ) :
    pettisIntegral 𝕜 f μ = ∫ x, f x ∂μ :=
  (HasPettisIntegralAt.of_bochnerIntegrable hf).pettisIntegral_eq

end PettisIntegralAPI

/-! ### Continuous seminorm bounds for Pettis integrals -/

section SeminormBounds

private lemma empty_measure_eq_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (hX : IsEmpty X) : μ = 0 := by
  ext s _; simp [eq_empty_of_isEmpty s]

private lemma exists_strongDual_apply_eq_seminorm {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] {p : Seminorm 𝕜 E}
    (hp : Continuous p) {x₀ : E} (hx₀ : p x₀ ≠ 0) :
    ∃ φ : StrongDual 𝕜 E, ‖φ x₀‖ = p x₀ ∧ ∀ x, ‖φ x‖ ≤ p x := by
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hx₀ (by simp [h0])
  let e : 𝕜 ≃ₗ[𝕜] Submodule.span 𝕜 {x₀} := LinearEquiv.toSpanNonzeroSingleton 𝕜 E x₀ hx₀_ne
  let f₀ : Submodule.span 𝕜 {x₀} →ₗ[𝕜] 𝕜 := e.symm.toLinearMap.smulRight (p x₀ : 𝕜)
  have hf₀_le : ∀ y : Submodule.span 𝕜 {x₀}, ‖f₀ y‖ ≤ p y := fun y ↦ by
    obtain ⟨c, hc⟩ := e.surjective y
    have hy_val : (y : E) = c • x₀ := by rw [← hc]; rfl
    have hf₀_val : f₀ y = c * (p x₀ : 𝕜) := by
      rw [← hc, LinearMap.smulRight_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_apply,
        smul_eq_mul]
    rw [hf₀_val, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg p x₀),
      hy_val, map_smul_eq_mul]
  obtain ⟨g, hg_ext, hg_le⟩ :=
    Module.Dual.exists_extension_of_le_seminorm (Submodule.span 𝕜 {x₀}) f₀ hf₀_le
  have hg_cont : Continuous g := continuous_of_continuousAt_zero g <| by
    rw [ContinuousAt, map_zero]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hg_le (map_zero p ▸ hp.continuousAt (x := 0)))
  refine ⟨⟨g, hg_cont⟩, ?_, hg_le⟩
  have h1 := hg_ext ⟨x₀, Submodule.mem_span_singleton_self x₀⟩
  have he1 : e 1 = ⟨x₀, Submodule.mem_span_singleton_self x₀⟩ := by ext; simp [e]
  have hf1 : f₀ ⟨x₀, Submodule.mem_span_singleton_self x₀⟩ = (p x₀ : 𝕜) := by
    rw [← he1, LinearMap.smulRight_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_apply, one_smul]
  rw [ContinuousLinearMap.coe_mk', h1.trans hf1, RCLike.norm_ofReal,
    abs_of_nonneg (apply_nonneg p x₀)]

variable {𝕜 X E : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- **Continuous seminorm triangle inequality for Pettis integrals**: for every continuous
`𝕜`-seminorm `p` on `E` with `x ↦ p (f x)` integrable,
`p (pettisIntegral 𝕜 f μ) ≤ ∫ x, p (f x) ∂μ`. -/
theorem seminorm_pettisIntegral_le_integral {f : X → E} (hf : HasPettisIntegral 𝕜 f μ)
    {p : Seminorm 𝕜 E} (hp : Continuous p) (hp_int : Integrable (fun x ↦ p (f x)) μ) :
    p (pettisIntegral 𝕜 f μ) ≤ ∫ x, p (f x) ∂μ := by
  by_cases hx₀ : p (pettisIntegral 𝕜 f μ) = 0
  · rw [hx₀]; exact integral_nonneg fun x ↦ apply_nonneg p (f x)
  · obtain ⟨φ, hφ_x₀, hφ_le⟩ := exists_strongDual_apply_eq_seminorm hp hx₀
    calc p (pettisIntegral 𝕜 f μ)
        = ‖φ (pettisIntegral 𝕜 f μ)‖ := hφ_x₀.symm
      _ = ‖∫ x, φ (f x) ∂μ‖ := by rw [apply_pettisIntegral hf φ]
      _ ≤ ∫ x, ‖φ (f x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, p (f x) ∂μ :=
          integral_mono (hf.isWeaklyIntegrable φ).norm hp_int fun x ↦ hφ_le (f x)

/-- Uniform continuous seminorm bound for Pettis integrals: if `p (f x) ≤ C` for all `x : X`,
then `p (pettisIntegral 𝕜 f μ) ≤ μ.real univ * C`. -/
theorem seminorm_pettisIntegral_le_of_forall_le [IsFiniteMeasure μ] {f : X → E}
    (hf : HasPettisIntegral 𝕜 f μ) {p : Seminorm 𝕜 E} (hp : Continuous p) {C : ℝ}
    (hC : ∀ x, p (f x) ≤ C) :
    p (pettisIntegral 𝕜 f μ) ≤ μ.real univ * C := by
  by_cases hx₀ : p (pettisIntegral 𝕜 f μ) = 0
  · rw [hx₀]
    by_cases hX : Nonempty X
    · exact mul_nonneg ENNReal.toReal_nonneg ((apply_nonneg p (f hX.some)).trans (hC hX.some))
    · simp [empty_measure_eq_zero μ (not_nonempty_iff.mp hX)]
  · obtain ⟨φ, hφ_x₀, hφ_le⟩ := exists_strongDual_apply_eq_seminorm hp hx₀
    calc p (pettisIntegral 𝕜 f μ)
        = ‖φ (pettisIntegral 𝕜 f μ)‖ := hφ_x₀.symm
      _ = ‖∫ x, φ (f x) ∂μ‖ := by rw [apply_pettisIntegral hf φ]
      _ ≤ ∫ x, ‖φ (f x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : X, C ∂μ := integral_mono (hf.isWeaklyIntegrable φ).norm (integrable_const C)
          fun x ↦ (hφ_le (f x)).trans (hC x)
      _ = μ.real univ * C := by simp [smul_eq_mul]

end SeminormBounds

/-! ### Compact-domain continuous Pettis integration in quasi-complete spaces -/

section CompactContinuous

private lemma continuous_integrable_of_compact {X F : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup F] {g : X → F} (hg : Continuous g) :
    Integrable g μ := by
  simpa only [integrableOn_univ] using
    hg.continuousOn.integrableOn_compact' (μ := μ) isCompact_univ MeasurableSet.univ

private lemma absConvex_real_smul {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {s : Set E} (hs : AbsConvex 𝕜 s) (c : ℝ) :
    AbsConvex 𝕜 (c • s) := by
  refine ⟨fun a ha y hy ↦ ?_,
    (convex_RCLike_iff_convex_real (K := 𝕜)).mpr
      (((convex_RCLike_iff_convex_real (K := 𝕜)).mp hs.2).smul c)⟩
  rcases mem_smul_set.mp hy with ⟨x, hx, rfl⟩
  rcases mem_smul_set.mp hx with ⟨z, hz, rfl⟩
  refine ⟨a • z, hs.1 a ha (smul_mem_smul_set hz), ?_⟩
  dsimp only; rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c (a • z),
    RCLike.real_smul_eq_coe_smul (K := 𝕜) c z, smul_smul, smul_smul, mul_comm]

private lemma isClosed_real_smul {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousConstSMul ℝ E] {s : Set E} (hs : IsClosed s) {c : ℝ} (hc : c ≠ 0) :
    IsClosed (c • s) :=
  (Homeomorph.smulOfNeZero c hc).isClosedMap s hs

/-- Any continuous function from a compact space into a topological `𝕜`-vector space has
integrable scalar dual compositions against any finite measure. -/
theorem integrable_continuous_dual_comp {𝕜 X E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → E}
    (hf : Continuous f) (φ : StrongDual 𝕜 E) :
    Integrable (fun x ↦ φ (f x)) μ :=
  continuous_integrable_of_compact (φ.continuous.comp hf)

/-- Every continuous function from a compact space into a topological `𝕜`-vector space is weakly
integrable with respect to any finite measure. -/
theorem Continuous.isWeaklyIntegrable_of_compact {𝕜 X E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {f : X → E} (hf : Continuous f) : IsWeaklyIntegrable 𝕜 f μ := fun φ ↦
  integrable_continuous_dual_comp μ hf φ

private lemma exists_hasPettisIntegralAt_mem_hull_of_neZero {𝕜 X E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]
    [QuasiCompleteSpace 𝕜 E] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {f : X → E} (hf : Continuous f) :
    ∃ v ∈ (μ.real univ) • closedAbsConvexHull 𝕜 (range f), HasPettisIntegralAt 𝕜 f μ v := by
  classical
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  let K₀ : Set E := closedAbsConvexHull 𝕜 (range f)
  have hK₀_compact : IsCompact K₀ := (isCompact_range hf).closedAbsConvexHull_rclike
  have hK_compact : IsCompact ((μ.real univ) • K₀) := hK₀_compact.smul (μ.real univ)
  let piece : Finset (StrongDual 𝕜 E) → Set E :=
    fun S ↦ ((μ.real univ) • K₀) ∩ ⋂ φ ∈ S, {v : E | φ v = ∫ x, φ (f x) ∂μ}
  have h_nonempty : ∀ S : Finset (StrongDual 𝕜 E), (piece S).Nonempty := fun S ↦ by
    let πS : E →L[𝕜] (S → 𝕜) := ContinuousLinearMap.pi fun φ : S ↦ (φ : StrongDual 𝕜 E)
    have hπS_int : Integrable (fun x ↦ πS (f x)) μ :=
      continuous_integrable_of_compact (πS.continuous.comp hf)
    have hC₀_conv : Convex ℝ (πS '' K₀) :=
      ((convex_RCLike_iff_convex_real.mp absConvex_convexClosedHull.2)).linear_image
        (πS.toLinearMap.restrictScalars ℝ)
    have h_ae : ∀ᵐ x ∂μ, πS (f x) ∈ πS '' K₀ :=
      Eventually.of_forall fun x ↦ ⟨f x, subset_closedAbsConvexHull (mem_range_self x), rfl⟩
    have : NeZero μ := ⟨hμ⟩
    obtain ⟨w, hwK₀, hw_eq⟩ :=
      hC₀_conv.average_mem (hK₀_compact.image πS.continuous).isClosed h_ae hπS_int
    refine ⟨(μ.real univ) • w, smul_mem_smul_set hwK₀, mem_iInter₂.mpr fun φ hφ ↦ ?_⟩
    have hw_int : πS ((μ.real univ) • w) = ∫ x, πS (f x) ∂μ := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul,
        ← RCLike.real_smul_eq_coe_smul (K := 𝕜), hw_eq, measure_smul_average]
    let pφ := ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : S ↦ 𝕜) ⟨φ, hφ⟩
    calc φ ((μ.real univ) • w)
        = (∫ x, πS (f x) ∂μ) ⟨φ, hφ⟩ := congrArg (fun g : S → 𝕜 ↦ g ⟨φ, hφ⟩) hw_int
      _ = ∫ x, pφ (πS (f x)) ∂μ := (pφ.integral_comp_comm hπS_int).symm
      _ = ∫ x, φ (f x) ∂μ := rfl
  have h_dir : Directed (· ⊇ ·) piece := fun S₁ S₂ ↦ ⟨S₁ ∪ S₂,
    fun _ hv ↦ ⟨hv.1, mem_iInter₂.mpr fun φ h ↦ mem_iInter₂.mp hv.2 φ (Finset.mem_union_left S₂ h)⟩,
    fun _ hv ↦ ⟨hv.1, mem_iInter₂.mpr fun φ h ↦ mem_iInter₂.mp hv.2 φ
      (Finset.mem_union_right S₁ h)⟩⟩
  have h_comp : ∀ S, IsCompact (piece S) := fun S ↦ hK_compact.inter_right
    (isClosed_biInter fun (φ : StrongDual 𝕜 E) _ ↦ isClosed_eq φ.continuous continuous_const)
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    piece h_dir h_nonempty h_comp fun S ↦ (h_comp S).isClosed
  rw [mem_iInter] at hv
  exact ⟨v, (hv ∅).1, fun φ ↦ ⟨integrable_continuous_dual_comp μ hf φ,
    (mem_iInter₂.mp (hv {φ}).2 φ (Finset.mem_singleton_self φ)).symm⟩⟩

section QuasiCompleteCompactAPI

variable {𝕜 X E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Existence and uniqueness of the Pettis integral** for continuous functions on a compact space
with values in a quasi-complete Hausdorff locally convex space. -/
theorem existsUnique_hasPettisIntegralAt_of_continuous (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → E} (hf : Continuous f) :
    ∃! v : E, HasPettisIntegralAt 𝕜 f μ v := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  by_cases hμ : μ = 0
  · subst hμ
    exact ⟨0, HasPettisIntegralAt.zero_measure f,
      fun _ hy ↦ hy.unique (HasPettisIntegralAt.zero_measure f)⟩
  · obtain ⟨v, -, hv⟩ := exists_hasPettisIntegralAt_mem_hull_of_neZero (𝕜 := 𝕜) μ hμ hf
    exact ⟨v, hv, fun _ hy ↦ hy.unique hv⟩

/-- Every continuous function from a compact space into a quasi-complete Hausdorff locally convex
space is Pettis integrable. -/
theorem Continuous.hasPettisIntegral_of_compact {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → E} (hf : Continuous f) : HasPettisIntegral 𝕜 f μ :=
  let ⟨_, hv, _⟩ := existsUnique_hasPettisIntegralAt_of_continuous (𝕜 := 𝕜) μ hf
  hv.hasPettisIntegral

/-- Continuous linear functionals commute with `pettisIntegral` on compact spaces. -/
@[simp]
theorem apply_pettisIntegral_of_continuous (μ : Measure X) [IsFiniteMeasure μ] {f : X → E}
    (hf : Continuous f) (φ : StrongDual 𝕜 E) :
    φ (pettisIntegral 𝕜 f μ) = ∫ x, φ (f x) ∂μ :=
  apply_pettisIntegral (Continuous.hasPettisIntegral_of_compact hf) φ

/-- Additivity of the Pettis integral for continuous functions on compact spaces. -/
theorem pettisIntegral_add_of_continuous (μ : Measure X) [IsFiniteMeasure μ] {f g : X → E}
    (hf : Continuous f) (hg : Continuous g) :
    pettisIntegral 𝕜 (f + g) μ = pettisIntegral 𝕜 f μ + pettisIntegral 𝕜 g μ :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  pettisIntegral_add (Continuous.hasPettisIntegral_of_compact hf)
    (Continuous.hasPettisIntegral_of_compact hg)

/-- Negation of the Pettis integral for continuous functions on compact spaces. -/
theorem pettisIntegral_neg_of_continuous (μ : Measure X) [IsFiniteMeasure μ] {f : X → E}
    (hf : Continuous f) : pettisIntegral 𝕜 (-f) μ = -pettisIntegral 𝕜 f μ :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  pettisIntegral_neg (Continuous.hasPettisIntegral_of_compact hf)

/-- Subtraction of Pettis integrals for continuous functions on compact spaces. -/
theorem pettisIntegral_sub_of_continuous (μ : Measure X) [IsFiniteMeasure μ] {f g : X → E}
    (hf : Continuous f) (hg : Continuous g) :
    pettisIntegral 𝕜 (f - g) μ = pettisIntegral 𝕜 f μ - pettisIntegral 𝕜 g μ :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  pettisIntegral_sub (Continuous.hasPettisIntegral_of_compact hf)
    (Continuous.hasPettisIntegral_of_compact hg)

/-- `𝕜`-homogeneity of the Pettis integral for continuous functions on compact spaces. -/
theorem pettisIntegral_const_smul_of_continuous (μ : Measure X) [IsFiniteMeasure μ] {f : X → E}
    (hf : Continuous f) (c : 𝕜) :
    pettisIntegral 𝕜 (fun x ↦ c • f x) μ = c • pettisIntegral 𝕜 f μ :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  pettisIntegral_const_smul (Continuous.hasPettisIntegral_of_compact hf) c

/-- Continuous `𝕜`-linear maps commute with `pettisIntegral` on compact spaces. -/
theorem map_pettisIntegral_of_continuous {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F] [T1Space F]
    (μ : Measure X) [IsFiniteMeasure μ] (L : E →L[𝕜] F) {f : X → E} (hf : Continuous f) :
    L (pettisIntegral 𝕜 f μ) = pettisIntegral 𝕜 (fun x ↦ L (f x)) μ :=
  let _ : SeparatingDual 𝕜 F := separatingDual_of_locallyConvexSpace
  map_pettisIntegral L (Continuous.hasPettisIntegral_of_compact hf)

/-- Mean-value hull inclusion for continuous functions on nonempty compact spaces. -/
theorem pettisIntegral_mem_smul_closedAbsConvexHull_of_compact [Nonempty X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) :
    pettisIntegral 𝕜 f μ ∈ (μ.real univ) • closedAbsConvexHull 𝕜 (range f) := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  by_cases hμ : μ = 0
  · subst hμ; rw [pettisIntegral_zero_measure]
    exact ⟨0, absConvex_convexClosedHull.1.zero_mem
      ((range_nonempty f).mono subset_closedAbsConvexHull), smul_zero _⟩
  · obtain ⟨v, hv_mem, hv_int⟩ :=
      exists_hasPettisIntegralAt_mem_hull_of_neZero (𝕜 := 𝕜) μ hμ hf
    rwa [hv_int.pettisIntegral_eq]

/-- Mean-value hull inclusion for probability measures on nonempty compact spaces. -/
theorem pettisIntegral_mem_closedAbsConvexHull_of_compact [Nonempty X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → E} (hf : Continuous f) :
    pettisIntegral 𝕜 f μ ∈ closedAbsConvexHull 𝕜 (range f) := by
  simpa using pettisIntegral_mem_smul_closedAbsConvexHull_of_compact μ hf

/-- Mean-value inclusion into closed `𝕜`-absolutely convex subsets on compact spaces. -/
theorem pettisIntegral_mem_of_absConvex_isClosed_of_compact [Nonempty X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) {S : Set E}
    (hS_abs : AbsConvex 𝕜 S) (hS_closed : IsClosed S) (hfS : ∀ x, f x ∈ S) :
    pettisIntegral 𝕜 f μ ∈ (μ.real univ) • S :=
  smul_set_mono (closedAbsConvexHull_min (range_subset_iff.mpr hfS) hS_abs hS_closed)
    (pettisIntegral_mem_smul_closedAbsConvexHull_of_compact μ hf)

/-- Continuous seminorm triangle inequality for Pettis integrals on compact spaces. -/
theorem seminorm_pettisIntegral_le_integral_of_continuous (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → E} (hf : Continuous f) {p : Seminorm 𝕜 E} (hp : Continuous p) :
    p (pettisIntegral 𝕜 f μ) ≤ ∫ x, p (f x) ∂μ :=
  seminorm_pettisIntegral_le_integral (Continuous.hasPettisIntegral_of_compact hf) hp
    (continuous_integrable_of_compact (hp.comp hf))

/-- Uniform continuous seminorm bound for Pettis integrals on compact spaces. -/
theorem seminorm_pettisIntegral_le_of_forall_le_of_continuous (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → E} (hf : Continuous f) {p : Seminorm 𝕜 E} (hp : Continuous p) {C : ℝ}
    (hC : ∀ x, p (f x) ≤ C) :
    p (pettisIntegral 𝕜 f μ) ≤ μ.real univ * C :=
  seminorm_pettisIntegral_le_of_forall_le (Continuous.hasPettisIntegral_of_compact hf) hp hC

end QuasiCompleteCompactAPI

/-- Uniqueness criterion for `pettisIntegral` of a continuous function on a compact space. -/
theorem pettisIntegral_eq_of_forall_dual_of_continuous {𝕜 X E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatingDual 𝕜 E]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) {v : E}
    (hv : ∀ φ : StrongDual 𝕜 E, ∫ x, φ (f x) ∂μ = φ v) :
    pettisIntegral 𝕜 f μ = v :=
  pettisIntegral_eq_of_forall_apply_eq (Continuous.isWeaklyIntegrable_of_compact hf)
    fun φ ↦ (hv φ).symm

/-- Measure-preserving maps preserve `pettisIntegral` for continuous functions on compact spaces. -/
theorem pettisIntegral_comp_measurePreserving_of_continuous {𝕜 X Y E : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure ν] {φ : X → Y}
    (hmp : MeasurePreserving φ μ ν) [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E]
    {f : Y → E} (hf : Continuous f) :
    pettisIntegral 𝕜 (f ∘ φ) μ = pettisIntegral 𝕜 f ν :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  pettisIntegral_comp_measurePreserving (Continuous.hasPettisIntegral_of_compact hf) hmp

/-- On a Banach space over `𝕜`, the compact-domain Pettis integral agrees with Bochner integral. -/
theorem pettisIntegral_eq_integral_of_continuous {𝕜 X B : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedSpace ℝ B] [CompleteSpace B] {f : X → B} (hf : Continuous f) :
    pettisIntegral 𝕜 f μ = ∫ x, f x ∂μ :=
  pettisIntegral_eq_integral (continuous_integrable_of_compact hf)

end CompactContinuous

end MeasureTheory

/-! ### Bornological sequential continuity principles -/

namespace BornologicalSpace

section Sequential

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- **Sequential-to-continuous principle on bornological spaces** (polynormable target):
any `𝕜`-linear map from a bornological space into a polynormable space that preserves null
sequences is continuous. -/
theorem continuous_of_seq_tendsto_zero {F : Type*}
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [BornologicalSpace 𝕜 F] [PolynormableSpace 𝕜 E] (T : F →ₗ[𝕜] E)
    (hT : ∀ u : ℕ → F, Tendsto u atTop (𝓝 0) → Tendsto (fun n ↦ T (u n)) atTop (𝓝 0)) :
    Continuous T := by
  refine _root_.BornologicalSpace.continuous_of_isVonNBounded_image T fun B hB ↦ ?_
  let ε : ℕ → 𝕜 := fun n ↦ ((n : 𝕜) + 1)⁻¹
  have hε_norm : Tendsto (fun n : ℕ ↦ ‖ε n‖) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine hreal.congr fun n ↦ ?_
    have h_eq : ((n : 𝕜) + 1) = (((n : ℝ) + 1 : ℝ) : 𝕜) := by push_cast; rfl
    dsimp only [ε]; rw [norm_inv, h_eq, RCLike.norm_ofReal, abs_of_pos (by positivity)]
  have hε_nhds : Tendsto ε atTop (𝓝 (0 : 𝕜)) := tendsto_zero_iff_norm_tendsto_zero.mpr hε_norm
  have hε_within : Tendsto ε atTop (𝓝[≠] (0 : 𝕜)) := tendsto_nhdsWithin_iff.mpr
    ⟨hε_nhds, Eventually.of_forall fun n ↦ inv_ne_zero (Nat.cast_add_one_ne_zero n)⟩
  refine (isVonNBounded_iff_smul_tendsto_zero hε_within).mpr fun y hy ↦ ?_
  choose x hxB hTx using hy
  refine (hT (ε • x) (hB.smul_tendsto_zero (Eventually.of_forall hxB) hε_nhds)).congr fun n ↦ ?_
  change T (ε n • x n) = ε n • y n; rw [map_smul, hTx n]

/-- **Sequential-to-continuous principle on bornological spaces** (locally convex target):
any `𝕜`-linear map from a bornological space into a locally convex space over `𝕜` that maps null
sequences to null sequences is continuous. -/
theorem continuous_of_seq_tendsto_zero_locallyConvex [IsTopologicalAddGroup E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] {F : Type*}
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [BornologicalSpace 𝕜 F] (T : F →ₗ[𝕜] E)
    (hT : ∀ u : ℕ → F, Tendsto u atTop (𝓝 0) → Tendsto (fun n ↦ T (u n)) atTop (𝓝 0)) :
    Continuous T :=
  let _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  let _ : PolynormableSpace 𝕜 E := LocallyConvexSpace.toPolynormableSpace
  continuous_of_seq_tendsto_zero T hT

end Sequential

end BornologicalSpace

/-! ### Uniform convergence, equicontinuity, and bornological continuity of Pettis integrals -/

namespace MeasureTheory

section ContinuityAndBornological

variable {𝕜 X E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Uniform convergence of Pettis integrals**: if `F i → g` uniformly on compact `X`, then
`pettisIntegral 𝕜 (F i) μ → pettisIntegral 𝕜 g μ` in `E`. -/
theorem tendsto_pettisIntegral_of_tendstoUniformly (μ : Measure X) [IsFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {F : ι → X → E} {g : X → E}
    (hF : ∀ i, Continuous (F i)) (hg : Continuous g) (hunif : TendstoUniformly F g l) :
    Tendsto (fun i ↦ pettisIntegral 𝕜 (F i) μ) l (𝓝 (pettisIntegral 𝕜 g μ)) := by
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  let _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  rw [← tendsto_sub_nhds_zero_iff, tendsto_def]
  intro U hU
  obtain ⟨V, ⟨hV_nhds, hV_closed, hV_abs⟩, hVU⟩ :=
    (nhds_hasBasis_absConvex_closed 𝕜 E).mem_iff.mp hU
  by_cases hμ : μ = 0
  · subst hμ
    refine Filter.mem_of_superset univ_mem fun i _ ↦ ?_
    change pettisIntegral 𝕜 (F i) 0 - pettisIntegral 𝕜 g 0 ∈ U
    simpa [pettisIntegral_zero_measure] using mem_of_mem_nhds hU
  · have : Nonempty X := not_isEmpty_iff.mp fun h_empty ↦ hμ (empty_measure_eq_zero μ h_empty)
    let c : ℝ := μ.real univ
    have hc_pos : 0 < c := ENNReal.toReal_pos
      (fun h0 ↦ hμ (Measure.measure_univ_eq_zero.mp h0)) (measure_ne_top μ univ)
    let V' : Set E := c⁻¹ • V
    have hE_uni : { p : E × E | p.2 - p.1 ∈ V' } ∈ 𝓤 E := by
      rw [uniformity_eq_comap_nhds_zero E]
      exact preimage_mem_comap ((set_smul_mem_nhds_zero_iff (inv_ne_zero hc_pos.ne')).mpr hV_nhds)
    filter_upwards [hunif _ hE_uni] with i hi
    change pettisIntegral 𝕜 (F i) μ - pettisIntegral 𝕜 g μ ∈ U
    rw [← pettisIntegral_sub_of_continuous μ (hF i) hg]
    have hmem := pettisIntegral_mem_of_absConvex_isClosed_of_compact μ ((hF i).sub hg)
      (absConvex_real_smul hV_abs c⁻¹) (isClosed_real_smul hV_closed (inv_ne_zero hc_pos.ne')) hi
    have h_eq : c • V' = V := by simp [V', smul_smul, hc_pos.ne']
    exact hVU (h_eq ▸ hmem)

/-- **Equicontinuity continuity of parameter-dependent Pettis integrals at a point**. -/
theorem continuousAt_pettisIntegral_of_equicontinuousAt (μ : Measure X) [IsFiniteMeasure μ]
    {F : Type*} [TopologicalSpace F] {K : F → X → E} (hK : ∀ u, Continuous (K u))
    {u₀ : F} (hK_eq : EquicontinuousAt (fun x u ↦ K u x) u₀) :
    ContinuousAt (fun u ↦ pettisIntegral 𝕜 (K u) μ) u₀ :=
  tendsto_pettisIntegral_of_tendstoUniformly μ hK (hK u₀) hK_eq

/-- **Equicontinuity continuity of parameter-dependent Pettis integrals**. -/
theorem continuous_pettisIntegral_of_equicontinuous (μ : Measure X) [IsFiniteMeasure μ]
    {F : Type*} [TopologicalSpace F] {K : F → X → E} (hK : ∀ u, Continuous (K u))
    (hK_eq : Equicontinuous (fun x u ↦ K u x)) :
    Continuous (fun u ↦ pettisIntegral 𝕜 (K u) μ) :=
  continuous_iff_continuousAt.mpr fun u₀ ↦
    continuousAt_pettisIntegral_of_equicontinuousAt μ hK (hK_eq u₀)

/-- **Bornological sequential criterion for parameter-dependent Pettis integrals**:
if `F` is bornological and `u ↦ K u` is `𝕜`-linear and maps null sequences `u m → 0` to
sequences converging uniformly on `X` to `0`, then `u ↦ pettisIntegral 𝕜 (K u) μ` is
continuous. -/
theorem continuous_pettisIntegral_of_bornological_seq (μ : Measure X) [IsFiniteMeasure μ]
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [BornologicalSpace 𝕜 F] {K : F → X → E} (hK : ∀ u, Continuous (K u))
    (hK_add : ∀ u v x, K (u + v) x = K u x + K v x)
    (hK_smul : ∀ (c : 𝕜) u x, K (c • u) x = c • K u x)
    (hK_seq : ∀ u : ℕ → F, Tendsto u atTop (𝓝 0) →
      TendstoUniformly (fun m x ↦ K (u m) x) 0 atTop) :
    Continuous (fun u ↦ pettisIntegral 𝕜 (K u) μ) := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  let T : F →ₗ[𝕜] E :=
    { toFun := fun u ↦ pettisIntegral 𝕜 (K u) μ
      map_add' := fun u v ↦ by
        rw [show K (u + v) = K u + K v from funext (hK_add u v),
          pettisIntegral_add_of_continuous μ (hK u) (hK v)]
      map_smul' := fun c u ↦ by
        rw [show K (c • u) = fun x ↦ c • K u x from funext (hK_smul c u),
          pettisIntegral_const_smul_of_continuous μ (hK u) c, RingHom.id_apply] }
  change Continuous T
  refine BornologicalSpace.continuous_of_seq_tendsto_zero_locallyConvex T fun u hu ↦ ?_
  have h0 : Continuous (0 : X → E) := continuous_const
  simpa [T, pettisIntegral_zero] using
    tendsto_pettisIntegral_of_tendstoUniformly (𝕜 := 𝕜) μ (fun m ↦ hK (u m)) h0 (hK_seq u hu)

end ContinuityAndBornological

/-! ### Pettis–Fubini's Theorem -/

section PettisFubini

variable {𝕜 X Y E : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- First half of Pettis–Fubini: if `f : X × Y → E` is weakly `(μ ⊗ ν)`-integrable and each slice
`f (x, ·)` has a Pettis integral in `E`, then `x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν` is
weakly `μ`-integrable. -/
theorem isWeaklyIntegrable_pettisIntegral_right [SFinite ν] {f : X × Y → E}
    (hf : IsWeaklyIntegrable 𝕜 f (μ.prod ν))
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) :
    IsWeaklyIntegrable 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ := fun φ ↦
  (funext fun x ↦ apply_pettisIntegral (hfy x) φ :
      (fun x ↦ φ (pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν)) = fun x ↦ ∫ y, φ (f (x, y)) ∂ν) ▸
    (hf φ).integral_prod_left

/-- Second half of Pettis–Fubini: if `f : X × Y → E` is weakly `(μ ⊗ ν)`-integrable and each slice
`f (·, y)` has a Pettis integral in `E`, then `y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ` is
weakly `ν`-integrable. -/
theorem isWeaklyIntegrable_pettisIntegral_left [SFinite μ] [SFinite ν] {f : X × Y → E}
    (hf : IsWeaklyIntegrable 𝕜 f (μ.prod ν))
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) :
    IsWeaklyIntegrable 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν := fun φ ↦
  (funext fun y ↦ apply_pettisIntegral (hfx y) φ :
      (fun y ↦ φ (pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ)) = fun y ↦ ∫ x, φ (f (x, y)) ∂μ) ▸
    (hf φ).integral_prod_right

/-- Product weak integral equals the iterated weak integral integrating `Y` first in `(E')*`. -/
theorem weakIntegral_prod_eq_right [SFinite μ] [SFinite ν] {f : X × Y → E}
    (hf : IsWeaklyIntegrable 𝕜 f (μ.prod ν))
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) :
    weakIntegral 𝕜 f (μ.prod ν) =
      weakIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ := by
  ext φ
  rw [weakIntegral_apply hf, weakIntegral_apply (isWeaklyIntegrable_pettisIntegral_right hf hfy)]
  simp_rw [apply_pettisIntegral (hfy _) φ]; exact integral_prod (fun p ↦ φ (f p)) (hf φ)

/-- Product weak integral equals the iterated weak integral integrating `X` first in `(E')*`. -/
theorem weakIntegral_prod_eq_left [SFinite μ] [SFinite ν] {f : X × Y → E}
    (hf : IsWeaklyIntegrable 𝕜 f (μ.prod ν))
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) :
    weakIntegral 𝕜 f (μ.prod ν) =
      weakIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν := by
  ext φ
  rw [weakIntegral_apply hf, weakIntegral_apply (isWeaklyIntegrable_pettisIntegral_left hf hfx)]
  simp_rw [apply_pettisIntegral (hfx _) φ]; exact integral_prod_symm (fun p ↦ φ (f p)) (hf φ)

/-- Fubini swap for iterated weak integrals in `(E')*`. -/
theorem weakIntegral_prod_swap [SFinite μ] [SFinite ν] {f : X × Y → E}
    (hf : IsWeaklyIntegrable 𝕜 f (μ.prod ν))
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν)
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) :
    weakIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν =
      weakIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ :=
  (weakIntegral_prod_eq_left hf hfx).symm.trans (weakIntegral_prod_eq_right hf hfy)

/-- **Pettis–Fubini's Theorem** for `s`-finite product measures: if `f : X × Y → E` is weakly
`(μ ⊗ ν)`-integrable and both slices `f (x, ·)` and `f (·, y)` have Pettis integrals in `E`,
then both iterated slice functions are weakly integrable and all weak integrals agree in `(E')*`. -/
theorem weakIntegral_prod_fubini [SFinite μ] [SFinite ν] {f : X × Y → E}
    (hf : IsWeaklyIntegrable 𝕜 f (μ.prod ν))
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν)
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) :
    IsWeaklyIntegrable 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ ∧
      IsWeaklyIntegrable 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν ∧
      weakIntegral 𝕜 f (μ.prod ν) =
        weakIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν ∧
      weakIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν =
        weakIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ :=
  ⟨isWeaklyIntegrable_pettisIntegral_right hf hfy, isWeaklyIntegrable_pettisIntegral_left hf hfx,
    weakIntegral_prod_eq_left hf hfx, weakIntegral_prod_swap hf hfy hfx⟩

/-- If `f : X × Y → E` has a Pettis integral over `μ ⊗ ν` and each `Y`-slice has a Pettis
integral in `E`, then the `Y`-first iterated slice integral also has a Pettis integral in `E`. -/
theorem hasPettisIntegral_pettisIntegral_right [SFinite μ] [SFinite ν] {f : X × Y → E}
    (hf : HasPettisIntegral 𝕜 f (μ.prod ν))
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) :
    HasPettisIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ :=
  hasPettisIntegral_iff_mem_range_evalDual.mpr
    ⟨isWeaklyIntegrable_pettisIntegral_right hf.1 hfy, pettisIntegral 𝕜 f (μ.prod ν),
      by rw [evalDual_pettisIntegral hf, weakIntegral_prod_eq_right hf.1 hfy]⟩

/-- If `f : X × Y → E` has a Pettis integral over `μ ⊗ ν` and each `X`-slice has a Pettis
integral in `E`, then the `X`-first iterated slice integral also has a Pettis integral in `E`. -/
theorem hasPettisIntegral_pettisIntegral_left [SFinite μ] [SFinite ν] {f : X × Y → E}
    (hf : HasPettisIntegral 𝕜 f (μ.prod ν))
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) :
    HasPettisIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν :=
  hasPettisIntegral_iff_mem_range_evalDual.mpr
    ⟨isWeaklyIntegrable_pettisIntegral_left hf.1 hfx, pettisIntegral 𝕜 f (μ.prod ν),
      by rw [evalDual_pettisIntegral hf, weakIntegral_prod_eq_left hf.1 hfx]⟩

/-- Equality in `E` between the product Pettis integral and the `Y`-first iterated Pettis
integral under `[SeparatingDual 𝕜 E]`. -/
theorem pettisIntegral_prod_eq_right [SFinite μ] [SFinite ν] [SeparatingDual 𝕜 E] {f : X × Y → E}
    (hf : HasPettisIntegral 𝕜 f (μ.prod ν))
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) :
    pettisIntegral 𝕜 f (μ.prod ν) =
      pettisIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ :=
  evalDual_injective 𝕜 E <| by
    rw [evalDual_pettisIntegral hf,
      evalDual_pettisIntegral (hasPettisIntegral_pettisIntegral_right hf hfy),
      weakIntegral_prod_eq_right hf.1 hfy]

/-- Equality in `E` between the product Pettis integral and the `X`-first iterated Pettis
integral under `[SeparatingDual 𝕜 E]`. -/
theorem pettisIntegral_prod_eq_left [SFinite μ] [SFinite ν] [SeparatingDual 𝕜 E] {f : X × Y → E}
    (hf : HasPettisIntegral 𝕜 f (μ.prod ν))
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) :
    pettisIntegral 𝕜 f (μ.prod ν) =
      pettisIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν :=
  evalDual_injective 𝕜 E <| by
    rw [evalDual_pettisIntegral hf,
      evalDual_pettisIntegral (hasPettisIntegral_pettisIntegral_left hf hfx),
      weakIntegral_prod_eq_left hf.1 hfx]

/-- Fubini swap in `E` for Pettis integrals under `[SeparatingDual 𝕜 E]`. -/
theorem pettisIntegral_prod_swap [SFinite μ] [SFinite ν] [SeparatingDual 𝕜 E] {f : X × Y → E}
    (hf : HasPettisIntegral 𝕜 f (μ.prod ν))
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν)
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) :
    pettisIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν =
      pettisIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ :=
  (pettisIntegral_prod_eq_left hf hfx).symm.trans (pettisIntegral_prod_eq_right hf hfy)

/-- Fubini swap in `E` for Pettis integrals when the two iterated integrals lie in `E` and `f` is
weakly `(μ ⊗ ν)`-integrable. -/
theorem pettisIntegral_prod_swap_of_isWeaklyIntegrable [SFinite μ] [SFinite ν]
    [SeparatingDual 𝕜 E] {f : X × Y → E} (hf : IsWeaklyIntegrable 𝕜 f (μ.prod ν))
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν)
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ)
    (hR : HasPettisIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ)
    (hL : HasPettisIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν) :
    pettisIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν =
      pettisIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ :=
  evalDual_injective 𝕜 E <| by
    rw [evalDual_pettisIntegral hL, evalDual_pettisIntegral hR]
    exact weakIntegral_prod_swap hf hfy hfx

/-- Fubini swap in a `T1` locally convex space `E` over `𝕜`. -/
theorem pettisIntegral_prod_swap_of_locallyConvexSpace [SFinite μ] [SFinite ν]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] {f : X × Y → E}
    (hf : HasPettisIntegral 𝕜 f (μ.prod ν))
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν)
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) :
    pettisIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν =
      pettisIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  pettisIntegral_prod_swap hf hfy hfx

/-- **Pettis–Fubini's Theorem on `σ`-compact spaces**: for `σ`-compact spaces `X, Y` carrying
measures finite on compact sets, every weakly `(μ ⊗ ν)`-integrable function `f : X × Y → E` whose
slices have Pettis integrals in `E` satisfies the Pettis–Fubini identities in `(E')*`. -/
theorem weakIntegral_prod_fubini_of_sigmaCompact [TopologicalSpace X] [TopologicalSpace Y]
    [SigmaCompactSpace X] [SigmaCompactSpace Y]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] {f : X × Y → E}
    (hf : IsWeaklyIntegrable 𝕜 f (μ.prod ν))
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν)
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) :
    IsWeaklyIntegrable 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ ∧
      IsWeaklyIntegrable 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν ∧
      weakIntegral 𝕜 f (μ.prod ν) =
        weakIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν ∧
      weakIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν =
        weakIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ :=
  weakIntegral_prod_fubini hf hfy hfx

end PettisFubini

/-! ### Completed measures and completed product measures -/

section CompletedMeasure

private noncomputable def trimCompletion {α : Type*} [m₀ : MeasurableSpace α] (μ : Measure α) :
    @Measure α m₀ :=
  @Measure.trim α m₀ NullMeasurableSpace.instMeasurableSpace
    μ.completion (fun _ hs ↦ hs.nullMeasurableSet)

private lemma trimCompletion_eq {α : Type*} [m₀ : MeasurableSpace α] (μ : Measure α) :
    trimCompletion μ = μ := by
  refine @Measure.ext α m₀ _ _ fun s hs ↦ ?_
  rw [trimCompletion, @trim_measurableSet_eq α m₀ NullMeasurableSpace.instMeasurableSpace
    μ.completion s (fun _ ht ↦ ht.nullMeasurableSet) hs]
  exact μ.completion_apply s

private theorem aestronglyMeasurable_completion_aux {α B : Type*} {m₀ : MeasurableSpace α}
    {μ : @Measure α m₀} [NormedAddCommGroup B] {g : α → B}
    (hg : AEStronglyMeasurable (fun x : NullMeasurableSpace α μ ↦ g x) μ.completion) :
    @AEStronglyMeasurable α B _ m₀ m₀ g μ := by
  rcases hg with ⟨g₁, hg₁_sm, hgg₁⟩; borelize B
  have hmeas : @Measurable (NullMeasurableSpace α μ) B
      NullMeasurableSpace.instMeasurableSpace _ g₁ :=
    @StronglyMeasurable.measurable (NullMeasurableSpace α μ) B _
      NullMeasurableSpace.instMeasurableSpace _ _ _ _ hg₁_sm
  have hnull₁ : @NullMeasurable α B m₀ _ g₁ μ := fun _ hs ↦ hmeas hs
  have hgg₁' : g =ᵐ[μ] g₁ := hgg₁
  rw [@aestronglyMeasurable_iff_nullMeasurable_separable α B _ m₀ μ g _ _ _]
  exact ⟨hnull₁.congr hgg₁'.symm, range g₁, hg₁_sm.isSeparable_range,
    hgg₁'.mono fun _ hx ↦ hx ▸ mem_range_self _⟩

/-- Transfer of `AEStronglyMeasurable` between `μ.completion` and `μ` for maps into a normed
additive group `B`. -/
theorem aestronglyMeasurable_completion_iff {α B : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup B] {g : α → B} :
    AEStronglyMeasurable (fun x : NullMeasurableSpace α μ ↦ g x) μ.completion ↔
      AEStronglyMeasurable g μ :=
  ⟨aestronglyMeasurable_completion_aux,
    fun ⟨g₀, hg₀_sm, hgg₀⟩ ↦ ⟨g₀, hg₀_sm.mono fun _ hs ↦ hs.nullMeasurableSet, hgg₀⟩⟩

/-- Transfer of Bochner integrability between `μ.completion` and `μ`. -/
theorem integrable_completion_iff {α B : Type*} [m₀ : MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup B] {g : α → B} :
    Integrable (fun x : NullMeasurableSpace α μ ↦ g x) μ.completion ↔ Integrable g μ := by
  let m₁ : MeasurableSpace (NullMeasurableSpace α μ) := NullMeasurableSpace.instMeasurableSpace
  let hm : m₀ ≤ m₁ := fun _ hs ↦ hs.nullMeasurableSet
  have htrim : @Measure.trim α m₀ m₁ μ.completion hm = μ := trimCompletion_eq μ
  refine ⟨fun hg ↦ ?_, fun hg ↦
    @integrable_of_integrable_trim α m₀ B _ m₁ μ.completion g hm (htrim.symm ▸ hg)⟩
  have hsm := aestronglyMeasurable_completion_iff.mp hg.aestronglyMeasurable
  have hg0 : @Integrable B _ _ α m₀ (hsm.mk g) (@Measure.trim α m₀ m₁ μ.completion hm) :=
    @Integrable.trim α m₀ B _ m₁ μ.completion (hsm.mk g) hm (hg.congr hsm.ae_eq_mk)
      hsm.stronglyMeasurable_mk
  exact (htrim ▸ hg0).congr hsm.ae_eq_mk.symm

/-- Coincidence of Bochner integrals against `μ.completion` and `μ`. -/
theorem integral_completion {α B : Type*} [m₀ : MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup B] [NormedSpace ℝ B] (g : α → B) :
    ∫ x : NullMeasurableSpace α μ, g x ∂μ.completion = ∫ x, g x ∂μ := by
  let m₁ : MeasurableSpace (NullMeasurableSpace α μ) := NullMeasurableSpace.instMeasurableSpace
  let hm : m₀ ≤ m₁ := fun _ hs ↦ hs.nullMeasurableSet
  have htrim : @Measure.trim α m₀ m₁ μ.completion hm = μ := trimCompletion_eq μ
  by_cases hgm : AEStronglyMeasurable g μ
  · have h := @integral_trim_ae B _ _ α m₀ m₁ μ.completion hm g (by rwa [htrim])
    rwa [htrim] at h
  · have hgm' : ¬AEStronglyMeasurable (fun x : NullMeasurableSpace α μ ↦ g x) μ.completion :=
      fun h ↦ hgm (aestronglyMeasurable_completion_iff.mp h)
    rw [integral_non_aestronglyMeasurable hgm', integral_non_aestronglyMeasurable hgm]

/-- Weak integrability with respect to `μ.completion` is equivalent to weak integrability with
respect to `μ`. -/
theorem isWeaklyIntegrable_completion_iff {𝕜 α E : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {f : α → E} :
    IsWeaklyIntegrable 𝕜 (fun x : NullMeasurableSpace α μ ↦ f x) μ.completion ↔
      IsWeaklyIntegrable 𝕜 f μ :=
  forall_congr' fun _ ↦ integrable_completion_iff

/-- Weak integrals with respect to `μ.completion` and `μ` coincide in `(E')*`. -/
theorem weakIntegral_completion_eq {𝕜 α E : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (f : α → E) :
    weakIntegral 𝕜 (fun x : NullMeasurableSpace α μ ↦ f x) μ.completion =
      weakIntegral 𝕜 f μ := by
  classical
  by_cases hf : IsWeaklyIntegrable 𝕜 f μ
  · ext φ
    rw [weakIntegral_apply (isWeaklyIntegrable_completion_iff.mpr hf), weakIntegral_apply hf]
    exact integral_completion (fun x ↦ φ (f x))
  · have hf' : ¬IsWeaklyIntegrable 𝕜 (fun x : NullMeasurableSpace α μ ↦ f x) μ.completion :=
      fun h ↦ hf (isWeaklyIntegrable_completion_iff.mp h)
    rw [weakIntegral_of_not_isWeaklyIntegrable hf', weakIntegral_of_not_isWeaklyIntegrable hf]

/-- **Pettis–Fubini's Theorem for the completed product measure `(μ ⊗ ν).completion`**:
if `f : X × Y → E` is weakly `(μ.prod ν).completion`-integrable and every slice `f (x, ·)` and
`f (·, y)` has a Pettis integral in `E`, then both iterated slice functions are weakly integrable
and `weakIntegral 𝕜 f (μ.prod ν).completion` agrees with both iterated weak integrals in `(E')*`. -/
theorem weakIntegral_prod_fubini_completion {𝕜 X Y E : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {f : X × Y → E}
    (hf : IsWeaklyIntegrable 𝕜 (fun p : NullMeasurableSpace (X × Y) (μ.prod ν) ↦ f p)
      (μ.prod ν).completion)
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν)
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) :
    IsWeaklyIntegrable 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ ∧
      IsWeaklyIntegrable 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν ∧
      weakIntegral 𝕜 (fun p : NullMeasurableSpace (X × Y) (μ.prod ν) ↦ f p)
          (μ.prod ν).completion =
        weakIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν ∧
      weakIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν =
        weakIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ := by
  have hmain := weakIntegral_prod_fubini (isWeaklyIntegrable_completion_iff.mp hf) hfy hfx
  exact ⟨hmain.1, hmain.2.1, (weakIntegral_completion_eq _).trans hmain.2.2.1, hmain.2.2.2⟩

/-- Pettis integrability with respect to `μ.completion` is equivalent to Pettis integrability
with respect to `μ`. -/
theorem hasPettisIntegral_completion_iff {𝕜 α E : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {f : α → E} :
    HasPettisIntegral 𝕜 (fun x : NullMeasurableSpace α μ ↦ f x) μ.completion ↔
      HasPettisIntegral 𝕜 f μ := by
  refine and_congr isWeaklyIntegrable_completion_iff (exists_congr fun z ↦ forall_congr' fun φ ↦ ?_)
  rw [integral_completion (fun x ↦ φ (f x))]

/-- Under `[SeparatingDual 𝕜 E]`, Pettis integrals with respect to `μ.completion` and `μ` coincide
in `E`. -/
theorem pettisIntegral_completion_eq {𝕜 α E : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatingDual 𝕜 E]
    (f : α → E) :
    pettisIntegral 𝕜 (fun x : NullMeasurableSpace α μ ↦ f x) μ.completion =
      pettisIntegral 𝕜 f μ := by
  by_cases hf : HasPettisIntegral 𝕜 f μ
  · refine pettisIntegral_eq_of_forall_apply_eq
      (hasPettisIntegral_completion_iff.mpr hf).isWeaklyIntegrable fun φ ↦ ?_
    exact (apply_pettisIntegral hf φ).trans (integral_completion (fun x ↦ φ (f x))).symm
  · have hf' : ¬HasPettisIntegral 𝕜 (fun x : NullMeasurableSpace α μ ↦ f x) μ.completion :=
      fun h ↦ hf (hasPettisIntegral_completion_iff.mp h)
    rw [pettisIntegral_of_not_hasPettisIntegral hf', pettisIntegral_of_not_hasPettisIntegral hf]

/-- Pettis–Fubini's theorem formulated uniformly with completed measures `μ.completion`,
`ν.completion`, and `(μ.prod ν).completion`. -/
theorem weakIntegral_prod_fubini_completion_slices {𝕜 X Y E : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {f : X × Y → E}
    (hf : IsWeaklyIntegrable 𝕜 (fun p : NullMeasurableSpace (X × Y) (μ.prod ν) ↦ f p)
      (μ.prod ν).completion)
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y : NullMeasurableSpace Y ν ↦ f (x, y)) ν.completion)
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x : NullMeasurableSpace X μ ↦ f (x, y)) μ.completion) :
    IsWeaklyIntegrable 𝕜 (fun x : NullMeasurableSpace X μ ↦
        pettisIntegral 𝕜 (fun y : NullMeasurableSpace Y ν ↦ f (x, y)) ν.completion) μ.completion ∧
      IsWeaklyIntegrable 𝕜 (fun y : NullMeasurableSpace Y ν ↦
        pettisIntegral 𝕜 (fun x : NullMeasurableSpace X μ ↦ f (x, y)) μ.completion) ν.completion ∧
      weakIntegral 𝕜 (fun p : NullMeasurableSpace (X × Y) (μ.prod ν) ↦ f p)
          (μ.prod ν).completion =
        weakIntegral 𝕜 (fun y : NullMeasurableSpace Y ν ↦
          pettisIntegral 𝕜 (fun x : NullMeasurableSpace X μ ↦ f (x, y)) μ.completion) ν.completion ∧
      weakIntegral 𝕜 (fun y : NullMeasurableSpace Y ν ↦
          pettisIntegral 𝕜 (fun x : NullMeasurableSpace X μ ↦ f (x, y)) μ.completion) ν.completion =
        weakIntegral 𝕜 (fun x : NullMeasurableSpace X μ ↦
          pettisIntegral 𝕜 (fun y : NullMeasurableSpace Y ν ↦ f (x, y)) ν.completion)
          μ.completion := by
  have hf₀ := isWeaklyIntegrable_completion_iff.mp hf
  let sliceR : X → E := fun x ↦
    pettisIntegral 𝕜 (fun y : NullMeasurableSpace Y ν ↦ f (x, y)) ν.completion
  let sliceL : Y → E := fun y ↦
    pettisIntegral 𝕜 (fun x : NullMeasurableSpace X μ ↦ f (x, y)) μ.completion
  have hEqR (φ : StrongDual 𝕜 E) : (fun x ↦ φ (sliceR x)) = fun x ↦ ∫ y, φ (f (x, y)) ∂ν :=
    funext fun x ↦ (apply_pettisIntegral (hfy x) φ).trans (integral_completion _)
  have hEqL (φ : StrongDual 𝕜 E) : (fun y ↦ φ (sliceL y)) = fun y ↦ ∫ x, φ (f (x, y)) ∂μ :=
    funext fun y ↦ (apply_pettisIntegral (hfx y) φ).trans (integral_completion _)
  have hR₀ : IsWeaklyIntegrable 𝕜 sliceR μ := fun φ ↦ (hEqR φ).symm ▸ (hf₀ φ).integral_prod_left
  have hL₀ : IsWeaklyIntegrable 𝕜 sliceL ν := fun φ ↦ (hEqL φ).symm ▸ (hf₀ φ).integral_prod_right
  refine ⟨isWeaklyIntegrable_completion_iff.mpr hR₀, isWeaklyIntegrable_completion_iff.mpr hL₀,
    ?_, ?_⟩
  · rw [weakIntegral_completion_eq f, weakIntegral_completion_eq sliceL]
    ext φ; rw [weakIntegral_apply hf₀, weakIntegral_apply hL₀, hEqL φ]
    exact integral_prod_symm (fun p ↦ φ (f p)) (hf₀ φ)
  · rw [weakIntegral_completion_eq sliceL, weakIntegral_completion_eq sliceR]
    ext φ; rw [weakIntegral_apply hL₀, weakIntegral_apply hR₀, hEqL φ, hEqR φ]
    exact (integral_prod_symm (fun p ↦ φ (f p)) (hf₀ φ)).symm.trans
      (integral_prod (fun p ↦ φ (f p)) (hf₀ φ))

/-- Pettis–Fubini's theorem for completed locally finite measures on `σ`-compact topological
spaces. -/
theorem weakIntegral_prod_fubini_completion_of_sigmaCompact {𝕜 X Y E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [TopologicalSpace Y] [SigmaCompactSpace X] [SigmaCompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {f : X × Y → E}
    (hf : IsWeaklyIntegrable 𝕜 (fun p : NullMeasurableSpace (X × Y) (μ.prod ν) ↦ f p)
      (μ.prod ν).completion)
    (hfy : ∀ x, HasPettisIntegral 𝕜 (fun y : NullMeasurableSpace Y ν ↦ f (x, y)) ν.completion)
    (hfx : ∀ y, HasPettisIntegral 𝕜 (fun x : NullMeasurableSpace X μ ↦ f (x, y)) μ.completion) :
    IsWeaklyIntegrable 𝕜 (fun x : NullMeasurableSpace X μ ↦
        pettisIntegral 𝕜 (fun y : NullMeasurableSpace Y ν ↦ f (x, y)) ν.completion) μ.completion ∧
      IsWeaklyIntegrable 𝕜 (fun y : NullMeasurableSpace Y ν ↦
        pettisIntegral 𝕜 (fun x : NullMeasurableSpace X μ ↦ f (x, y)) μ.completion) ν.completion ∧
      weakIntegral 𝕜 (fun p : NullMeasurableSpace (X × Y) (μ.prod ν) ↦ f p)
          (μ.prod ν).completion =
        weakIntegral 𝕜 (fun y : NullMeasurableSpace Y ν ↦
          pettisIntegral 𝕜 (fun x : NullMeasurableSpace X μ ↦ f (x, y)) μ.completion) ν.completion ∧
      weakIntegral 𝕜 (fun y : NullMeasurableSpace Y ν ↦
          pettisIntegral 𝕜 (fun x : NullMeasurableSpace X μ ↦ f (x, y)) μ.completion) ν.completion =
        weakIntegral 𝕜 (fun x : NullMeasurableSpace X μ ↦
          pettisIntegral 𝕜 (fun y : NullMeasurableSpace Y ν ↦ f (x, y)) ν.completion)
          μ.completion :=
  weakIntegral_prod_fubini_completion_slices hf hfy hfx

end CompletedMeasure

end MeasureTheory

end PaperLib
