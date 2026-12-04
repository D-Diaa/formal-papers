/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.AutomorphicFlow
public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent

import TauCeti.Geometry.Lie.Subgroup.Differential

/-!
# Lie Systems, Vessiot--Guldberg Algebras, First Integrals, and Automorphic Reduction

Smooth Lie systems on finite-dimensional real manifolds and Lie groups: right-invariant integral
curves, minimal and Vessiot--Guldberg Lie algebras in `(TauCeti.LieAlgebroid.tangent I M).Sections`,
equivalence with `TauCeti.timeDependentFlowOf`, first integrals
(`LieSystem.firstIntegralSubalgebra`), superposition rules, automorphic Lie systems and action
reduction, `Rˣ`/`GL(n, ℝ)` realizations with closed-subgroup invariance, and a non-abelian
`aff(1) ≤ GL(2, ℝ)` witness.

## Main declarations

* `LieSystem.mulRightInvariantIntegralCurve`,
  `LieSystem.isMIntegralCurve_mulRightInvariantIntegralCurve`,
  `LieSystem.eq_mulRightInvariantIntegralCurve`, `LieSystem.mulRightInvariantIntegralCurve_smul`
* `LieSystem.minimalLieAlgebra`, `LieSystem.IsVGLieAlgebra`, `LieSystem.IsLieSystem`,
  `LieSystem.isLieSystem_iff_finiteDimensional_minimalLieAlgebra`
* `LieSystem.IsTimeDependentIntegralCurve`,
  `LieSystem.isTimeDependentIntegralCurve_Ioo_iff_timeDependentFlowOf`
* `LieSystem.IsFirstIntegral`, `LieSystem.firstIntegralSubalgebra`,
  `LieSystem.forall_isFirstIntegral_minimalLieAlgebra_iff`,
  `LieSystem.const_of_isFirstIntegral_of_isTimeDependentIntegralCurve`
* `LieSystem.IsSuperpositionRule`, `LieSystem.IsSuperpositionRule.eqOn_of_eq`,
  `LieSystem.not_isSuperpositionRule_fst`
* `LieSystem.automorphicField`, `LieSystem.isLieSystem_automorphicField`,
  `LieSystem.automorphic_mul_right_solution`, `LieSystem.fundamentalActionField`,
  `LieSystem.isLieSystem_fundamentalActionField`, `LieSystem.automorphic_action_solution`
* `LieSystem.existsUnique_automorphicField_units`,
  `LieSystem.mem_closed_subgroup_of_automorphicField_units`,
  `LieSystem.matrix_automorphic_linear_ode_solution`, `LieSystem.aff1Witness`
-/

@[expose] public section

noncomputable section

open Bundle Function Manifold NormedSpace Set TauCeti LieGroup
open scoped ContDiff LieGroup Manifold NNReal Topology

namespace LieSystem

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Right-Invariant Integral Curves on Lie Groups -/

section RightInvariantIntegralCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]

/-- Canonical global integral curve `t ↦ exp(t v) * g` of `mulRightInvariantVectorField v`. -/
def mulRightInvariantIntegralCurve (v : GroupLieAlgebra I G) (g : G) (t : ℝ) : G :=
  mulInvariantExp (t • v) * g

/-- Defining formula for `mulRightInvariantIntegralCurve`. -/
theorem mulRightInvariantIntegralCurve_def (v : GroupLieAlgebra I G) (g : G) (t : ℝ) :
    mulRightInvariantIntegralCurve (I := I) v g t = mulInvariantExp (t • v) * g := rfl

/-- Evaluation rule for `mulRightInvariantIntegralCurve`. -/
@[grind =]
theorem mulRightInvariantIntegralCurve_apply (v : GroupLieAlgebra I G) (g : G) (t : ℝ) :
    mulRightInvariantIntegralCurve (I := I) v g t = mulInvariantExp (t • v) * g := rfl

/-- At `t = 0`, `mulRightInvariantIntegralCurve v g` equals `g`. -/
@[simp]
theorem mulRightInvariantIntegralCurve_zero (v : GroupLieAlgebra I G) (g : G) :
    mulRightInvariantIntegralCurve (I := I) v g 0 = g := by
  rw [mulRightInvariantIntegralCurve_apply, zero_smul, mulInvariantExp_zero, one_mul]

/-- Expressing `mulInvariantExp (s • a)` as `mulRightInvariantIntegralCurve a 1 s`. -/
theorem mulInvariantExp_smul_eq_mulRightInvariantIntegralCurve (a : GroupLieAlgebra I G) (s : ℝ) :
    mulInvariantExp (I := I) (s • a) = mulRightInvariantIntegralCurve (I := I) a 1 s := by
  rw [mulRightInvariantIntegralCurve_apply, mul_one]

/-- `t ↦ exp(t v) * g` is a global integral curve of `mulRightInvariantVectorField v`. -/
theorem isMIntegralCurve_mulRightInvariantIntegralCurve (v : GroupLieAlgebra I G) (g : G) :
    IsMIntegralCurve (mulRightInvariantIntegralCurve (I := I) v g)
      (mulRightInvariantVectorField v) := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := minSmoothness ℝ 3)
    ((show (1 : ℕ∞ω) ≤ 3 by norm_num).trans le_minSmoothness)
  intro t; set y : G := mulRightInvariantIntegralCurve (I := I) v g t
  have hexp : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ mulInvariantExp (I := I) (G := G) (s • v))
      (t - t) ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
    rw [sub_self]; exact hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) v
  have hexp' := (hexp.comp (f := fun s : ℝ ↦ s - t) t
    ((hasFDerivAt_id t).sub_const t).hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.comp_id _)
  have hcomp := (mdifferentiableAt_mul_right (a := y)).hasMFDerivAt.comp t hexp'
  have hfun : ((fun x : G ↦ x * y) ∘ (fun s : ℝ ↦ mulInvariantExp (I := I) (G := G) (s • v)) ∘
      fun s : ℝ ↦ s - t) = mulRightInvariantIntegralCurve (I := I) v g := funext fun s ↦ by
    simp only [comp_apply, y, mulRightInvariantIntegralCurve_apply, ← mul_assoc,
      ← mulInvariantExp_add_smul, sub_add_cancel]
  have key : ∀ (e : G), e = 1 → ∀ (w : TangentSpace I e), w = v →
      (mfderiv I I (fun x : G ↦ x * y) e).comp ((1 : ℝ →L[ℝ] ℝ).smulRight w) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (mulRightInvariantVectorField v y) := by
    rintro _ rfl _ rfl; exact ContinuousLinearMap.ext fun (s : ℝ) ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, mulRightInvariantVectorField_apply, map_smul]; rfl
  exact (hfun ▸ hcomp).congr_mfderiv (key _ (by simp) _ rfl)

/-- Uniqueness of global integral curves of `mulRightInvariantVectorField v`. -/
theorem eq_mulRightInvariantIntegralCurve (v : GroupLieAlgebra I G) (g : G) {γ : ℝ → G}
    (hγ0 : γ 0 = g) (hγ : IsMIntegralCurve γ (mulRightInvariantVectorField v)) :
    γ = mulRightInvariantIntegralCurve (I := I) v g := by
  have hv : CMDiff 1 (fun x : G ↦ (⟨x, mulRightInvariantVectorField v x⟩ : TangentBundle I G)) :=
    fun _ ↦ (GroupLieAlgebra.contMDiffAt_mulRightInvariantVectorField v).of_le
      ((show (1 : ℕ∞ω) ≤ 2 by norm_num).trans le_minSmoothness)
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv hγ
    (isMIntegralCurve_mulRightInvariantIntegralCurve (I := I) v g) (by simp [hγ0])

/-- Scaling the generator rescales time along `mulRightInvariantIntegralCurve`. -/
theorem mulRightInvariantIntegralCurve_smul (a : GroupLieAlgebra I G) (g : G) (s t : ℝ) :
    mulRightInvariantIntegralCurve (I := I) (s • a) g t =
      mulRightInvariantIntegralCurve (I := I) a g (s * t) := by
  rw [mulRightInvariantIntegralCurve_apply, mulRightInvariantIntegralCurve_apply, smul_smul,
    mul_comm t s]

end RightInvariantIntegralCurve

section SmoothRightInvariantIntegralCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- On a smooth Lie group, `mulRightInvariantIntegralCurve v g` is `C^∞` in time. -/
theorem contMDiff_mulRightInvariantIntegralCurve (v : GroupLieAlgebra I G) (g : G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (mulRightInvariantIntegralCurve (I := I) v g) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞; dsimp only
  rw [show mulRightInvariantIntegralCurve (I := I) v g =
      fun t : ℝ ↦ mulInvariantExp (I := I) (G := G) (t • v) * g from
    funext (mulRightInvariantIntegralCurve_apply v g)]
  exact (contMDiff_mulInvariantExp_smul (I := I) (G := G) v).mul contMDiff_const

end SmoothRightInvariantIntegralCurve

/-! ### 2. Smooth Lie Systems, Vessiot--Guldberg Algebras, First Integrals, and Superposition -/

section TimeDependentCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Time-dependent integral curve of `X : ℝ → (x : M) → TangentSpace I x` on `s : Set ℝ`. -/
def IsTimeDependentIntegralCurve (X : ℝ → (x : M) → TangentSpace I x) (γ : ℝ → M)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))

/-- Defining formula for `IsTimeDependentIntegralCurve`. -/
theorem isTimeDependentIntegralCurve_def (X : ℝ → (x : M) → TangentSpace I x) (γ : ℝ → M)
    (s : Set ℝ) : IsTimeDependentIntegralCurve X γ s =
      (∀ t ∈ s, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) := rfl

/-- Characterization of `IsTimeDependentIntegralCurve`. -/
@[simp, grind =]
theorem isTimeDependentIntegralCurve_iff {X : ℝ → (x : M) → TangentSpace I x} {γ : ℝ → M}
    {s : Set ℝ} : IsTimeDependentIntegralCurve X γ s ↔
      ∀ t ∈ s, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))) := Iff.rfl

/-- Restricting a time-dependent integral curve to a subset of times. -/
theorem IsTimeDependentIntegralCurve.mono {X : ℝ → (x : M) → TangentSpace I x} {γ : ℝ → M}
    {s₁ s₂ : Set ℝ} (h : s₁ ⊆ s₂) (hγ : IsTimeDependentIntegralCurve X γ s₂) :
    IsTimeDependentIntegralCurve X γ s₁ := fun t ht ↦ hγ t (h ht)

section FlowEquiv

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]

/-- **Equivalence with `TauCeti.timeDependentFlowOf` on open intervals.** -/
theorem isTimeDependentIntegralCurve_Ioo_iff_timeDependentFlowOf
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {γ : ℝ → M} {a b s : ℝ} (hs : s ∈ Ioo a b) :
    IsTimeDependentIntegralCurve X γ (Ioo a b) ↔
      (∀ t ∈ Ioo a b, ((s, t), γ s) ∈ timeDependentFlowDomain X) ∧
        Set.EqOn γ (fun t ↦ timeDependentFlowOf X s t (γ s)) (Ioo a b) := by
  refine ⟨fun hγ ↦ ⟨fun _ ht ↦ mem_timeDependentFlowDomain_of_hasMFDerivAt hγ hs ht,
    fun _ ht ↦ (timeDependentFlowOf_eq_of_hasMFDerivAt hX hγ hs ht).symm⟩, ?_⟩
  rintro ⟨hdom, heq⟩ t ht
  have hcongr := (hasMFDerivAt_timeDependentFlowOf hX (hdom t ht)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) heq)
  have key : ∀ y : M, y = γ t →
      HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t y)) →
      HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))) := by
    rintro _ rfl h; exact h
  exact key _ (heq ht).symm hcongr

/-- Global solutions for complete suspensions are global flow trajectories. -/
theorem isTimeDependentIntegralCurve_univ_iff_timeDependentFlowOf
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
    {γ : ℝ → M} (s : ℝ) :
    IsTimeDependentIntegralCurve X γ Set.univ ↔ γ = fun t ↦ timeDependentFlowOf X s t (γ s) := by
  refine ⟨fun hγ ↦ funext fun t ↦ ?_, fun h t _ ↦ ?_⟩
  · exact ((isTimeDependentIntegralCurve_Ioo_iff_timeDependentFlowOf hX (s := s)
      (a := min s t - 1) (b := max s t + 1)
      ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩).mp
      (hγ.mono (Set.subset_univ _))).2
      ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  · rw [h]; exact hasMFDerivAt_timeDependentFlowOf hX
      (timeDependentFlowDomain_eq_univ hcomplete ▸ mem_univ _)

end FlowEquiv

end TimeDependentCurves

section LieSystemDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Minimal Lie algebra of `X : ℝ → (LieAlgebroid.tangent I M).Sections`. -/
def minimalLieAlgebra (X : ℝ → (LieAlgebroid.tangent I M).Sections) :
    LieSubalgebra ℝ (LieAlgebroid.tangent I M).Sections :=
  LieSubalgebra.lieSpan ℝ _ (Set.range X)

/-- Defining formula for `minimalLieAlgebra`. -/
theorem minimalLieAlgebra_def (X : ℝ → (LieAlgebroid.tangent I M).Sections) :
    minimalLieAlgebra X = LieSubalgebra.lieSpan ℝ _ (Set.range X) := rfl

/-- Every `X t` belongs to `minimalLieAlgebra X`. -/
@[simp]
theorem mem_minimalLieAlgebra_of_time (X : ℝ → (LieAlgebroid.tangent I M).Sections) (t : ℝ) :
    X t ∈ minimalLieAlgebra X := LieSubalgebra.subset_lieSpan ⟨t, rfl⟩

/-- Universal property of `minimalLieAlgebra X`. -/
theorem minimalLieAlgebra_le_iff {X : ℝ → (LieAlgebroid.tangent I M).Sections}
    {V : LieSubalgebra ℝ (LieAlgebroid.tangent I M).Sections} :
    minimalLieAlgebra X ≤ V ↔ ∀ t : ℝ, X t ∈ V := by
  rw [minimalLieAlgebra_def, LieSubalgebra.lieSpan_le, Set.range_subset_iff]; exact Iff.rfl

/-- `V` is a **Vessiot--Guldberg Lie algebra** for `X`. -/
def IsVGLieAlgebra (X : ℝ → (LieAlgebroid.tangent I M).Sections)
    (V : LieSubalgebra ℝ (LieAlgebroid.tangent I M).Sections) : Prop :=
  (∀ t : ℝ, X t ∈ V) ∧ FiniteDimensional ℝ V

/-- Defining formula for `IsVGLieAlgebra`. -/
theorem isVGLieAlgebra_def (X : ℝ → (LieAlgebroid.tangent I M).Sections)
    (V : LieSubalgebra ℝ (LieAlgebroid.tangent I M).Sections) :
    IsVGLieAlgebra X V = ((∀ t : ℝ, X t ∈ V) ∧ FiniteDimensional ℝ V) := rfl

/-- Characterization of `IsVGLieAlgebra`. -/
@[simp, grind =]
theorem isVGLieAlgebra_iff {X : ℝ → (LieAlgebroid.tangent I M).Sections}
    {V : LieSubalgebra ℝ (LieAlgebroid.tangent I M).Sections} :
    IsVGLieAlgebra X V ↔ (∀ t : ℝ, X t ∈ V) ∧ FiniteDimensional ℝ V := Iff.rfl

/-- Minimal Lie algebra containment in any Vessiot--Guldberg Lie algebra. -/
theorem minimalLieAlgebra_le_of_isVGLieAlgebra {X : ℝ → (LieAlgebroid.tangent I M).Sections}
    {V : LieSubalgebra ℝ (LieAlgebroid.tangent I M).Sections} (hV : IsVGLieAlgebra X V) :
    minimalLieAlgebra X ≤ V := minimalLieAlgebra_le_iff.mpr hV.1

/-- Finite-dimensionality of `minimalLieAlgebra X` from a Vessiot--Guldberg Lie algebra. -/
theorem finiteDimensional_minimalLieAlgebra_of_isVGLieAlgebra
    {X : ℝ → (LieAlgebroid.tangent I M).Sections}
    {V : LieSubalgebra ℝ (LieAlgebroid.tangent I M).Sections} (hV : IsVGLieAlgebra X V) :
    FiniteDimensional ℝ (minimalLieAlgebra X) := by
  have _ : FiniteDimensional ℝ V := hV.2
  have hle : (minimalLieAlgebra X).toSubmodule ≤ V.toSubmodule :=
    minimalLieAlgebra_le_of_isVGLieAlgebra hV
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- `X` is a **Lie system** if it admits a Vessiot--Guldberg Lie algebra. -/
def IsLieSystem (X : ℝ → (LieAlgebroid.tangent I M).Sections) : Prop := ∃ V, IsVGLieAlgebra X V

/-- Defining formula for `IsLieSystem`. -/
theorem isLieSystem_def (X : ℝ → (LieAlgebroid.tangent I M).Sections) :
    IsLieSystem X = ∃ V, IsVGLieAlgebra X V := rfl

/-- Characterization of `IsLieSystem`. -/
@[simp, grind =]
theorem isLieSystem_iff {X : ℝ → (LieAlgebroid.tangent I M).Sections} :
    IsLieSystem X ↔ ∃ V, IsVGLieAlgebra X V := Iff.rfl

/-- **Characterization of Lie systems:** `IsLieSystem X` iff `minimalLieAlgebra X` is finite-dim. -/
theorem isLieSystem_iff_finiteDimensional_minimalLieAlgebra
    (X : ℝ → (LieAlgebroid.tangent I M).Sections) :
    IsLieSystem X ↔ FiniteDimensional ℝ (minimalLieAlgebra X) :=
  ⟨fun ⟨_, hV⟩ ↦ finiteDimensional_minimalLieAlgebra_of_isVGLieAlgebra hV,
    fun hfin ↦ ⟨minimalLieAlgebra X, mem_minimalLieAlgebra_of_time X, hfin⟩⟩

end LieSystemDefs

section FirstIntegrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth function `f : C^∞⟮I, M; ℝ⟯` is a **first integral** of `V` if `df(V) = 0` on `M`. -/
def IsFirstIntegral (V : ∀ x : M, TangentSpace I x) (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  ∀ x : M, mvfderiv I f x (V x) = 0

/-- Defining formula for `IsFirstIntegral`. -/
theorem isFirstIntegral_def (V : ∀ x : M, TangentSpace I x) (f : C^∞⟮I, M; ℝ⟯) :
    IsFirstIntegral V f = ∀ x : M, mvfderiv I f x (V x) = 0 := rfl

/-- Characterization of `IsFirstIntegral`. -/
@[simp, grind =]
theorem isFirstIntegral_iff {V : ∀ x : M, TangentSpace I x} {f : C^∞⟮I, M; ℝ⟯} :
    IsFirstIntegral V f ↔ ∀ x : M, mvfderiv I f x (V x) = 0 := Iff.rfl

/-- Time derivative of a smooth function `f` along a time-dependent integral curve. -/
theorem hasDerivAt_comp_of_isTimeDependentIntegralCurve
    {X : ℝ → (x : M) → TangentSpace I x} {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsTimeDependentIntegralCurve X γ s) (f : C^∞⟮I, M; ℝ⟯) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (f ∘ γ) (mvfderiv I f (γ t) (X t (γ t))) t := by
  have hf := (f.contMDiff.mdifferentiableAt (x := γ t) (by simp)).hasMFDerivAt
  refine hasDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1
    (hf.comp t (hγ t ht))).congr_fderiv (ContinuousLinearMap.ext fun (r : ℝ) ↦ ?_))
  change (mfderiv I 𝓘(ℝ, ℝ) f (γ t)) (((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))) r) =
    r • mvfderiv I f (γ t) (X t (γ t))
  rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, map_smul,
    mvfderiv_apply_eq_mfderiv_apply]; rfl

/-- A first integral on a convex time set `s` is constant along time-dependent integral curves. -/
theorem const_of_isFirstIntegral_of_isTimeDependentIntegralCurve
    {X : ℝ → (x : M) → TangentSpace I x} {γ : ℝ → M} {s : Set ℝ}
    (hs : Convex ℝ s) (hγ : IsTimeDependentIntegralCurve X γ s)
    {f : C^∞⟮I, M; ℝ⟯} (hf : ∀ t ∈ s, IsFirstIntegral (X t) f)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : f (γ t₁) = f (γ t₂) := by
  have hderiv : ∀ t ∈ s, HasDerivAt (f ∘ γ) 0 t := fun t ht ↦ by
    simpa only [hf t ht (γ t)] using hasDerivAt_comp_of_isTimeDependentIntegralCurve hγ f ht
  have aux : ∀ {a b : ℝ}, a ∈ s → b ∈ s → a ≤ b → f (γ a) = f (γ b) := fun {a b} ha hb hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hsub : Icc a b ⊆ s := hs.ordConnected.out ha hb
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (f ∘ γ) (f' := fun _ ↦ 0) hlt
        (fun t ht ↦ (hderiv t (hsub ht)).continuousAt.continuousWithinAt)
        fun t ht ↦ hderiv t (hsub ⟨ht.1.le, ht.2.le⟩)
      exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right
        (sub_ne_zero.mpr hlt.ne'))).symm
  exact (le_total t₁ t₂).elim (aux ht₁ ht₂) fun h ↦ (aux ht₂ ht₁ h).symm

section FirstIntegralSubalgebra

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- In `(LieAlgebroid.tangent I M).Sections`, `⁅V, f⁆ = 0` iff `f` is a first integral of `V`. -/
theorem lie_eq_zero_iff_isFirstIntegral
    (V : (LieAlgebroid.tangent I M).Sections) (f : C^∞⟮I, M; ℝ⟯) :
    ⁅V, f⁆ = 0 ↔ IsFirstIntegral ((LieAlgebroid.tangent I M).sectionsEquiv V) f := by
  rw [DFunLike.ext_iff]; refine forall_congr' fun x ↦ ?_
  rw [LieAlgebroid.Sections.lie_apply, LieAlgebroid.tangent_anchor_apply]; rfl

variable (I M) in
/-- **Lie subalgebra of first integrals** of `f : C^∞⟮I, M; ℝ⟯` via `leibniz_lie`. -/
def firstIntegralSubalgebra (f : C^∞⟮I, M; ℝ⟯) :
    LieSubalgebra ℝ (LieAlgebroid.tangent I M).Sections where
  carrier := {V | ⁅V, f⁆ = 0}
  zero_mem' := zero_lie f
  add_mem' {u v} hu hv := by change ⁅u + v, f⁆ = 0; rw [add_lie, hu, hv, add_zero]
  smul_mem' c {u} hu := by change ⁅c • u, f⁆ = 0; rw [smul_lie, hu, smul_zero]
  lie_mem' {u v} hu hv := by
    change ⁅⁅u, v⁆, f⁆ = 0
    have hleib := leibniz_lie u v f
    rw [hu, hv, lie_zero, lie_zero, add_zero] at hleib; exact hleib.symm

/-- Membership in `firstIntegralSubalgebra I M f`. -/
@[simp, grind =]
theorem mem_firstIntegralSubalgebra_iff (f : C^∞⟮I, M; ℝ⟯)
    (V : (LieAlgebroid.tangent I M).Sections) : V ∈ firstIntegralSubalgebra I M f ↔
      IsFirstIntegral ((LieAlgebroid.tangent I M).sectionsEquiv V) f :=
  lie_eq_zero_iff_isFirstIntegral V f

/-- `f` is a first integral of `minimalLieAlgebra X` iff it is a first integral of each `X t`. -/
theorem forall_isFirstIntegral_minimalLieAlgebra_iff
    (X : ℝ → (LieAlgebroid.tangent I M).Sections) (f : C^∞⟮I, M; ℝ⟯) :
    (∀ V ∈ minimalLieAlgebra X,
      IsFirstIntegral ((LieAlgebroid.tangent I M).sectionsEquiv V) f) ↔
      ∀ t : ℝ, IsFirstIntegral ((LieAlgebroid.tangent I M).sectionsEquiv (X t)) f := by
  have h1 : (∀ V ∈ minimalLieAlgebra X,
      IsFirstIntegral ((LieAlgebroid.tangent I M).sectionsEquiv V) f) ↔
      minimalLieAlgebra X ≤ firstIntegralSubalgebra I M f :=
    forall₂_congr fun V _ ↦ (mem_firstIntegralSubalgebra_iff f V).symm
  rw [h1, minimalLieAlgebra_le_iff]
  exact forall_congr' fun t ↦ mem_firstIntegralSubalgebra_iff f (X t)

end FirstIntegralSubalgebra

end FirstIntegrals

section SuperpositionRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A **superposition rule** for `X` on an open nonempty domain `D ⊆ M^m × M`. -/
def IsSuperpositionRule {m : ℕ} (X : ℝ → (x : M) → TangentSpace I x)
    (D : Set ((Fin m → M) × M)) (Φ : (Fin m → M) → M → M) : Prop :=
  IsOpen D ∧ D.Nonempty ∧ ContMDiffOn ((ModelWithCorners.pi fun _ : Fin m ↦ I).prod I) I ∞
      (fun p : (Fin m → M) × M ↦ Φ p.1 p.2) D ∧
    (∀ (s : Set ℝ) (x : Fin m → ℝ → M) (k : M), (∀ i, IsTimeDependentIntegralCurve X (x i) s) →
      (∀ t ∈ s, (fun i ↦ x i t, k) ∈ D) →
      IsTimeDependentIntegralCurve X (fun t ↦ Φ (fun i ↦ x i t) k) s) ∧
    (∀ p ∈ D, Function.Bijective (mfderiv I I (Φ p.1) p.2))

/-- Defining formula for `IsSuperpositionRule`. -/
theorem isSuperpositionRule_def {m : ℕ} (X : ℝ → (x : M) → TangentSpace I x)
    (D : Set ((Fin m → M) × M)) (Φ : (Fin m → M) → M → M) : IsSuperpositionRule X D Φ =
      (IsOpen D ∧ D.Nonempty ∧ ContMDiffOn ((ModelWithCorners.pi fun _ : Fin m ↦ I).prod I) I ∞
          (fun p : (Fin m → M) × M ↦ Φ p.1 p.2) D ∧
        (∀ (s : Set ℝ) (x : Fin m → ℝ → M) (k : M),
          (∀ i, IsTimeDependentIntegralCurve X (x i) s) →
          (∀ t ∈ s, (fun i ↦ x i t, k) ∈ D) →
          IsTimeDependentIntegralCurve X (fun t ↦ Φ (fun i ↦ x i t) k) s) ∧
        (∀ p ∈ D, Function.Bijective (mfderiv I I (Φ p.1) p.2))) := rfl

/-- Characterization of `IsSuperpositionRule`. -/
@[simp, grind =]
theorem isSuperpositionRule_iff {m : ℕ} {X : ℝ → (x : M) → TangentSpace I x}
    {D : Set ((Fin m → M) × M)} {Φ : (Fin m → M) → M → M} : IsSuperpositionRule X D Φ ↔
      IsOpen D ∧ D.Nonempty ∧ ContMDiffOn ((ModelWithCorners.pi fun _ : Fin m ↦ I).prod I) I ∞
          (fun p : (Fin m → M) × M ↦ Φ p.1 p.2) D ∧
        (∀ (s : Set ℝ) (x : Fin m → ℝ → M) (k : M),
          (∀ i, IsTimeDependentIntegralCurve X (x i) s) →
          (∀ t ∈ s, (fun i ↦ x i t, k) ∈ D) →
          IsTimeDependentIntegralCurve X (fun t ↦ Φ (fun i ↦ x i t) k) s) ∧
        (∀ p ∈ D, Function.Bijective (mfderiv I I (Φ p.1) p.2)) := Iff.rfl

/-- Uniqueness of superposition representations on open intervals. -/
theorem IsSuperpositionRule.eqOn_of_eq [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
    {m : ℕ} {X : ℝ → (x : M) → TangentSpace I x} {D : Set ((Fin m → M) × M)}
    {Φ : (Fin m → M) → M → M} (h : IsSuperpositionRule X D Φ)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {y : ℝ → M} {x : Fin m → ℝ → M} {k : M}
    (hy : IsTimeDependentIntegralCurve X y (Ioo a b))
    (hx : ∀ i, IsTimeDependentIntegralCurve X (x i) (Ioo a b))
    (hD : ∀ t ∈ Ioo a b, (fun i ↦ x i t, k) ∈ D) (h0 : y t₀ = Φ (fun i ↦ x i t₀) k) :
    Set.EqOn y (fun t ↦ Φ (fun i ↦ x i t) k) (Ioo a b) := by
  have hyflow := ((isTimeDependentIntegralCurve_Ioo_iff_timeDependentFlowOf hX ht₀).mp hy).2
  have hΦflow := ((isTimeDependentIntegralCurve_Ioo_iff_timeDependentFlowOf hX ht₀).mp
    (h.2.2.2.1 (Ioo a b) x k hx hD)).2
  intro t ht; rw [hyflow ht, hΦflow ht, h0]

/-- On a positive-dimensional manifold, a map ignoring `k` cannot be a superposition rule. -/
theorem not_isSuperpositionRule_fst [Nontrivial E] {m : ℕ} (hm : 0 < m)
    (X : ℝ → (x : M) → TangentSpace I x) (D : Set ((Fin m → M) × M)) :
    ¬ IsSuperpositionRule X D (fun x _ ↦ x ⟨0, hm⟩) := by
  intro h; obtain ⟨p, hp⟩ := h.2.1
  have hbij := h.2.2.2.2 p hp; rw [mfderiv_const] at hbij
  have _ : Nontrivial (TangentSpace I p.2) :=
    (tangentSpaceCastModel I p.2).symm.injective.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I p.2)
  exact hv (hbij.1 (by simp))

end SuperpositionRule

/-! ### 3. Automorphic Lie Systems, Action Reduction, Matrix Realization, and `aff(1)` -/

section SectionSumHelper

private theorem tangentSections_sum_apply {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {α : Type*} (s : Finset α) (f : α → (LieAlgebroid.tangent I M).Sections) (x : M) :
    ((LieAlgebroid.tangent I M).sectionsEquiv (∑ i ∈ s, f i)) x =
      ∑ i ∈ s, ((LieAlgebroid.tangent I M).sectionsEquiv (f i)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, map_add, Finset.sum_insert ha, ← ih]; rfl

end SectionSumHelper

section AutomorphicSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- A right-invariant vector field on `G` as a section of `LieAlgebroid.tangent I G`. -/
def rightInvariantSection (v : GroupLieAlgebra I G) : (LieAlgebroid.tangent I G).Sections :=
  (LieAlgebroid.tangent I G).sectionsEquiv.symm
    ⟨mulRightInvariantVectorField v, contMDiff_mulRightInvariantVectorField_infty v⟩

/-- Evaluation of `rightInvariantSection` at `g : G`. -/
@[simp, grind =]
theorem rightInvariantSection_apply (v : GroupLieAlgebra I G) (g : G) :
    ((LieAlgebroid.tangent I G).sectionsEquiv (rightInvariantSection (I := I) (G := G) v)) g =
      mulRightInvariantVectorField v g := by
  rw [rightInvariantSection, LinearEquiv.apply_symm_apply]; rfl

private theorem rightInvariantSection_lie (v w : GroupLieAlgebra I G) :
    ⁅rightInvariantSection (I := I) (G := G) v, rightInvariantSection (I := I) (G := G) w⁆ =
      rightInvariantSection (I := I) (G := G) (-⁅v, w⁆) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  apply (LieAlgebroid.tangent I G).sectionsEquiv.injective; ext g
  rw [LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply]
  have hbr := GroupLieAlgebra.mlieBracket_mulRightInvariantVectorField (I := I) (G := G) v w
  have hneg : (-mulRightInvariantVectorField (I := I) ⁅v, w⁆ : ∀ x : G, TangentSpace I x) =
      mulRightInvariantVectorField (I := I) (-⁅v, w⁆) := funext fun x ↦ by
    simp only [Pi.neg_apply, mulRightInvariantVectorField_apply, map_neg]; rfl
  rw [show ⇑((LieAlgebroid.tangent I G).sectionsEquiv (rightInvariantSection v)) =
      mulRightInvariantVectorField v from funext (rightInvariantSection_apply v),
    show ⇑((LieAlgebroid.tangent I G).sectionsEquiv (rightInvariantSection w)) =
      mulRightInvariantVectorField w from funext (rightInvariantSection_apply w),
    hbr, hneg, rightInvariantSection_apply]

variable (I G) in
/-- Linear map `v ↦ rightInvariantSection v`. -/
def rightInvariantLinearMap : GroupLieAlgebra I G →ₗ[ℝ] (LieAlgebroid.tangent I G).Sections where
  toFun := rightInvariantSection (I := I) (G := G)
  map_add' v w := by
    apply (LieAlgebroid.tangent I G).sectionsEquiv.injective; ext g
    simp [mulRightInvariantVectorField_add]
  map_smul' c v := by
    apply (LieAlgebroid.tangent I G).sectionsEquiv.injective; ext g
    rw [LinearMapClass.map_smul_of_tower]
    change _ = c • ((LieAlgebroid.tangent I G).sectionsEquiv (rightInvariantSection v)) g
    simp [mulRightInvariantVectorField_smul]

variable (I G) in
/-- The finite-dimensional Lie subalgebra of right-invariant vector fields on `G`. -/
def rightInvariantLieSubalgebra : LieSubalgebra ℝ (LieAlgebroid.tangent I G).Sections where
  toSubmodule := LinearMap.range (rightInvariantLinearMap I G)
  lie_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨-⁅v, w⁆, (rightInvariantSection_lie v w).symm⟩

/-- The **automorphic Lie system** `t ↦ ∑ α, b α t • (v α)^R` on `G`. -/
def automorphicField {r : ℕ} (b : Fin r → ℝ → ℝ) (v : Fin r → GroupLieAlgebra I G) (t : ℝ) :
    (LieAlgebroid.tangent I G).Sections :=
  ∑ α : Fin r, b α t • rightInvariantSection (I := I) (G := G) (v α)

/-- Defining formula for `automorphicField`. -/
theorem automorphicField_def {r : ℕ} (b : Fin r → ℝ → ℝ) (v : Fin r → GroupLieAlgebra I G)
    (t : ℝ) : automorphicField (I := I) (G := G) b v t =
      ∑ α : Fin r, b α t • rightInvariantSection (I := I) (G := G) (v α) := rfl

/-- Evaluation of `automorphicField b v t` at `g : G`. -/
@[simp, grind =]
theorem automorphicField_apply {r : ℕ} (b : Fin r → ℝ → ℝ) (v : Fin r → GroupLieAlgebra I G)
    (t : ℝ) (g : G) :
    ((LieAlgebroid.tangent I G).sectionsEquiv (automorphicField (I := I) (G := G) b v t)) g =
      ∑ α : Fin r, b α t • mulRightInvariantVectorField (v α) g := by
  rw [automorphicField_def, tangentSections_sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [LinearMapClass.map_smul_of_tower]
  change b α t • ((LieAlgebroid.tangent I G).sectionsEquiv (rightInvariantSection (v α))) g = _
  rw [rightInvariantSection_apply]

/-- `automorphicField b v t` equals `mulRightInvariantVectorField (∑ α, b α t • v α)`. -/
theorem automorphicField_eq_mulRightInvariantVectorField {r : ℕ} (b : Fin r → ℝ → ℝ)
    (v : Fin r → GroupLieAlgebra I G) (t : ℝ) :
    ⇑((LieAlgebroid.tangent I G).sectionsEquiv (automorphicField (I := I) (G := G) b v t)) =
      mulRightInvariantVectorField (∑ α : Fin r, b α t • v α) := by
  ext g; rw [automorphicField_apply, mulRightInvariantVectorField_apply, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [map_smul, mulRightInvariantVectorField_apply]; rfl

/-- Every automorphic field is a Lie system via `rightInvariantLieSubalgebra I G`. -/
theorem isLieSystem_automorphicField {r : ℕ} (b : Fin r → ℝ → ℝ)
    (v : Fin r → GroupLieAlgebra I G) : IsLieSystem (automorphicField (I := I) (G := G) b v) :=
  ⟨rightInvariantLieSubalgebra I G, fun _ ↦
    Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ ⟨v α, rfl⟩,
    LinearMap.finiteDimensional_range (rightInvariantLinearMap I G)⟩

/-- Joint `C^n` regularity of `automorphicField b v` when each `b α` is `C^n`. -/
theorem contMDiff_automorphicField {r : ℕ} {b : Fin r → ℝ → ℝ} {n : ℕ∞}
    (hb : ∀ α, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n (b α)) (v : Fin r → GroupLieAlgebra I G) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n (fun p : ℝ × G ↦ (⟨p.2,
      ((LieAlgebroid.tangent I G).sectionsEquiv (automorphicField (I := I) (G := G) b v p.1))
        p.2⟩ : TangentBundle I G)) := by
  have hgen : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, E).prod I) n
      (fun p : ℝ × G ↦ (∑ α : Fin r, b α p.1 • tangentSpaceCastModel I (1 : G) (v α), p.2)) :=
    ((ContMDiff.sum fun α _ ↦ (hb α).smul contMDiff_const).comp contMDiff_fst).prodMk contMDiff_snd
  refine ((contMDiff_mulRightInvariantVectorField_modelSpace (I := I) (G := G)
    (m := (n : ℕ∞ω)) (n := ∞) (by simp)).comp hgen).congr fun p ↦ ?_
  simp only [comp_apply, automorphicField_eq_mulRightInvariantVectorField]; rfl

/-- Solving `automorphicField b v` at `t` is equivalent to
`rightLogDeriv g t = ∑ α, b α t • v α`. -/
theorem hasMFDerivAt_automorphicField_iff_rightLogDeriv {r : ℕ}
    (b : Fin r → ℝ → ℝ) (v : Fin r → GroupLieAlgebra I G) {g : ℝ → G} {t : ℝ} :
    HasMFDerivAt 𝓘(ℝ, ℝ) I g t ((1 : ℝ →L[ℝ] ℝ).smulRight (((LieAlgebroid.tangent I G).sectionsEquiv
      (automorphicField (I := I) (G := G) b v t)) (g t))) ↔
      MDifferentiableAt 𝓘(ℝ, ℝ) I g t ∧ rightLogDeriv (I := I) g t = ∑ α : Fin r, b α t • v α := by
  rw [automorphicField_eq_mulRightInvariantVectorField]
  refine ⟨fun hg ↦ ⟨hg.mdifferentiableAt, ?_⟩, fun ⟨hg, hlog⟩ ↦ by
    simpa only [hlog] using hasMFDerivAt_of_rightLogDeriv (I := I) hg⟩
  have h1 : mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm 1) =
      mulRightInvariantVectorField (∑ α : Fin r, b α t • v α) (g t) := by
    have h0 := DFunLike.congr_fun hg.mfderiv (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm 1) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight _) (1 : ℝ) at h0
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using h0
  rw [rightLogDeriv_apply, h1, mulRightInvariantVectorField_apply]
  have hid : ((fun x : G ↦ x * (g t)⁻¹) ∘ fun x : G ↦ x * g t) = id := funext fun x ↦ by simp
  have hcomp := mfderiv_comp_apply_of_eq (1 : G)
    ((contMDiff_mul_right (I := I) (n := ∞) (a := (g t)⁻¹)).mdifferentiableAt (by simp))
    ((contMDiff_mul_right (I := I) (n := ∞) (a := g t)).mdifferentiableAt (by simp))
    (one_mul (g t)) (∑ α : Fin r, b α t • v α)
  rw [← hcomp, hid, mfderiv_id, ContinuousLinearMap.id_apply]

/-- Solving `automorphicField b v` on `s` in terms of `rightLogDeriv`. -/
theorem isTimeDependentIntegralCurve_automorphicField_iff_rightLogDeriv {r : ℕ}
    (b : Fin r → ℝ → ℝ) (v : Fin r → GroupLieAlgebra I G) {g : ℝ → G} {s : Set ℝ} :
    IsTimeDependentIntegralCurve (fun t ↦ ⇑((LieAlgebroid.tangent I G).sectionsEquiv
        (automorphicField (I := I) (G := G) b v t))) g s ↔
      ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I g t ∧
        rightLogDeriv (I := I) g t = ∑ α : Fin r, b α t • v α :=
  forall₂_congr fun _ _ ↦ hasMFDerivAt_automorphicField_iff_rightLogDeriv b v

omit [FiniteDimensional ℝ E] in
private theorem mfderiv_mul_right_mulRightInvariantVectorField
    (w : GroupLieAlgebra I G) (x h : G) :
    mfderiv I I (fun z : G ↦ z * h) x (mulRightInvariantVectorField w x) =
      mulRightInvariantVectorField w (x * h) := by
  rw [mulRightInvariantVectorField_apply, mulRightInvariantVectorField_apply,
    ← mfderiv_comp_apply_of_eq (1 : G)
      ((contMDiff_mul_right (I := I) (n := ∞) (a := h)).mdifferentiableAt (by simp))
      ((contMDiff_mul_right (I := I) (n := ∞) (a := x)).mdifferentiableAt (by simp))
      (one_mul x) w,
    show ((fun z : G ↦ z * h) ∘ fun z : G ↦ z * x) = fun z : G ↦ z * (x * h) from
      funext fun z ↦ mul_assoc z x h]

/-- **Automorphic Lie systems on `G`:** right-translation invariance on any set `s`, global
uniqueness on `ℝ` (`h t = g t * ((g t₀)⁻¹ * h t₀)`), and global superposition `Φ(g, h) = g * h`. -/
theorem automorphic_mul_right_solution {r : ℕ}
    (b : Fin r → ℝ → ℝ) (v : Fin r → GroupLieAlgebra I G) :
    let X : ℝ → (x : G) → TangentSpace I x := fun t ↦
      ⇑((LieAlgebroid.tangent I G).sectionsEquiv (automorphicField (I := I) (G := G) b v t))
    (∀ (s : Set ℝ) (g : ℝ → G) (h : G),
      IsTimeDependentIntegralCurve X g s → IsTimeDependentIntegralCurve X (fun t ↦ g t * h) s) ∧
    (∀ {g h : ℝ → G} {t₀ : ℝ}, IsTimeDependentIntegralCurve X g Set.univ →
      IsTimeDependentIntegralCurve X h Set.univ → ∀ t : ℝ, h t = g t * ((g t₀)⁻¹ * h t₀)) ∧
    IsSuperpositionRule X (Set.univ : Set ((Fin 1 → G) × G)) (fun g h ↦ g 0 * h) := by
  intro X
  have hright : ∀ (s : Set ℝ) (g : ℝ → G) (h : G),
      IsTimeDependentIntegralCurve X g s → IsTimeDependentIntegralCurve X (fun t ↦ g t * h) s := by
    intro s g h hg t ht
    have hR := ((contMDiff_mul_right (I := I) (n := ∞) (a := h)).mdifferentiableAt
      (by simp)).hasMFDerivAt (x := g t)
    refine (hR.comp t (hg t ht)).congr_mfderiv (ContinuousLinearMap.ext fun (c : ℝ) ↦ ?_)
    have hX : ∀ y : G, X t y = mulRightInvariantVectorField (∑ α : Fin r, b α t • v α) y :=
      fun y ↦ congrFun (automorphicField_eq_mulRightInvariantVectorField b v t) y
    change (mfderiv I I (fun x : G ↦ x * h) (g t)) (((1 : ℝ →L[ℝ] ℝ).smulRight (X t (g t))) c) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (g t * h))) c
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, map_smul, hX,
      mfderiv_mul_right_mulRightInvariantVectorField]
  refine ⟨hright, ?_, isOpen_univ, ⟨(fun _ ↦ 1, 1), mem_univ _⟩,
    (((contMDiff_apply (Ii := fun _ : Fin 1 ↦ I) (i := (0 : Fin 1))).comp
      contMDiff_fst).mul contMDiff_snd).contMDiffOn,
    fun s x k hx _ ↦ hright s (x 0) k (hx 0), ?_⟩
  · intro g h t₀ hg hh t
    have h1 := (isTimeDependentIntegralCurve_automorphicField_iff_rightLogDeriv b v).mp hh
    have h2 := (isTimeDependentIntegralCurve_automorphicField_iff_rightLogDeriv b v).mp
      (hright Set.univ g ((g t₀)⁻¹ * h t₀) hg)
    exact eq_of_rightLogDeriv_eq (I := I) (fun s ↦ (h1 s (mem_univ s)).1)
      (fun s ↦ (h2 s (mem_univ s)).1)
      (fun s ↦ (h1 s (mem_univ s)).2.trans (h2 s (mem_univ s)).2.symm) (t₀ := t₀) (by simp) t
  · rintro ⟨g, h⟩ _
    have hL := mfderiv_comp h
      ((contMDiff_mul_left (I := I) (n := ∞) (a := (g 0)⁻¹)).mdifferentiableAt (by simp))
      ((contMDiff_mul_left (I := I) (n := ∞) (a := g 0)).mdifferentiableAt (by simp))
    have hR := mfderiv_comp (g 0 * h)
      ((contMDiff_mul_left (I := I) (n := ∞) (a := g 0)).mdifferentiableAt (by simp))
      ((contMDiff_mul_left (I := I) (n := ∞) (a := (g 0)⁻¹)).mdifferentiableAt (by simp))
    rw [show ((fun y : G ↦ (g 0)⁻¹ * y) ∘ fun y : G ↦ g 0 * y) = id from
      funext (inv_mul_cancel_left (g 0)), mfderiv_id] at hL
    rw [show ((fun y : G ↦ g 0 * y) ∘ fun y : G ↦ (g 0)⁻¹ * y) = id from
      funext (mul_inv_cancel_left (g 0)), mfderiv_id] at hR
    refine ⟨fun u v huv ↦ ?_, fun w ↦ ⟨mfderiv I I (fun y : G ↦ (g 0)⁻¹ * y) (g 0 * h) w, ?_⟩⟩
    · have hLu := DFunLike.congr_fun hL.symm u; have hLv := DFunLike.congr_fun hL.symm v
      simp only [ContinuousLinearMap.id_apply] at hLu hLv
      exact hLu.symm.trans ((congrArg (mfderiv I I (fun y : G ↦ (g 0)⁻¹ * y) (g 0 * h)) huv).trans
        hLv)
    · have key : ∀ (z₁ z₂ : G), z₁ = g 0 * h → z₂ = h →
          (mfderiv I I (fun y : G ↦ g 0 * y) z₂)
            (mfderiv I I (fun y : G ↦ (g 0)⁻¹ * y) (g 0 * h) w) = w →
          (mfderiv I I (fun y : G ↦ g 0 * y) h)
            (mfderiv I I (fun y : G ↦ (g 0)⁻¹ * y) (g 0 * h) w) = w := by
        rintro _ _ _ rfl h'; exact h'
      exact key (id (g 0 * h)) ((g 0)⁻¹ * (g 0 * h)) rfl (inv_mul_cancel_left _ _)
        (DFunLike.congr_fun hR.symm w)

end AutomorphicSystem

section ActionReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

variable (I G I' M) in
/-- Fundamental vector field of `G ↷ M` as a section of `LieAlgebroid.tangent I' M`. -/
def fundamentalActionSection (ξ : GroupLieAlgebra I G) : (LieAlgebroid.tangent I' M).Sections :=
  (LieAlgebroid.tangent I' M).sectionsEquiv.symm
    ⟨fundamentalVectorField I' ξ, contMDiff_fundamentalVectorField (m := ∞) (n := ∞) (by simp) ξ⟩

omit [FiniteDimensional ℝ E] in
/-- Evaluation of `fundamentalActionSection`. -/
@[simp, grind =]
theorem fundamentalActionSection_apply (ξ : GroupLieAlgebra I G) (x : M) :
    ((LieAlgebroid.tangent I' M).sectionsEquiv (fundamentalActionSection I G I' M ξ)) x =
      fundamentalVectorField I' ξ x := by
  rw [fundamentalActionSection, LinearEquiv.apply_symm_apply]; rfl

private theorem fundamentalActionSection_lie (ξ η : GroupLieAlgebra I G) :
    ⁅fundamentalActionSection I G I' M ξ, fundamentalActionSection I G I' M η⁆ =
      fundamentalActionSection I G I' M (-⁅ξ, η⁆) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [_root_.minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
  have _ : IsManifold I' (minSmoothness ℝ 2) M := .of_le h2
  have _ : ContMDiffSMul I I' (minSmoothness ℝ 2) G M := ContMDiffSMul.of_le (M := M) h2
  apply (LieAlgebroid.tangent I' M).sectionsEquiv.injective; ext x
  rw [LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply]
  have hbr := mlieBracket_fundamentalVectorField (I := I) (G := G) (I' := I') (M := M) ξ η
  have hneg : (-fundamentalVectorField (M := M) I' ⁅ξ, η⁆ : ∀ y : M, TangentSpace I' y) =
      fundamentalVectorField I' (-⁅ξ, η⁆) := funext fun y ↦ by
    rw [Pi.neg_apply, fundamentalVectorField_neg, Pi.neg_apply]
  rw [show ⇑((LieAlgebroid.tangent I' M).sectionsEquiv (fundamentalActionSection I G I' M ξ)) =
      fundamentalVectorField I' ξ from funext (fundamentalActionSection_apply ξ),
    show ⇑((LieAlgebroid.tangent I' M).sectionsEquiv (fundamentalActionSection I G I' M η)) =
      fundamentalVectorField I' η from funext (fundamentalActionSection_apply η),
    hbr, hneg, fundamentalActionSection_apply]

variable (I G I' M) in
/-- Linear map `ξ ↦ fundamentalActionSection I G I' M ξ`. -/
def fundamentalActionLinearMap :
    GroupLieAlgebra I G →ₗ[ℝ] (LieAlgebroid.tangent I' M).Sections where
  toFun := fundamentalActionSection I G I' M
  map_add' ξ η := by
    apply (LieAlgebroid.tangent I' M).sectionsEquiv.injective; ext x
    simp [fundamentalVectorField_add]
  map_smul' c ξ := by
    apply (LieAlgebroid.tangent I' M).sectionsEquiv.injective; ext x
    rw [LinearMapClass.map_smul_of_tower]
    change _ = c • ((LieAlgebroid.tangent I' M).sectionsEquiv
      (fundamentalActionSection I G I' M ξ)) x
    simp [fundamentalVectorField_smul]

variable (I G I' M) in
/-- The finite-dimensional Lie subalgebra of fundamental vector fields of `G ↷ M`. -/
def fundamentalActionLieSubalgebra : LieSubalgebra ℝ (LieAlgebroid.tangent I' M).Sections where
  toSubmodule := LinearMap.range (fundamentalActionLinearMap I G I' M)
  lie_mem' := by
    rintro _ _ ⟨ξ, rfl⟩ ⟨η, rfl⟩; exact ⟨-⁅ξ, η⁆, (fundamentalActionSection_lie ξ η).symm⟩

variable (I G I' M) in
/-- Action-induced Lie system `t ↦ ∑ α, b α t • (v α)_M` on `M`. -/
def fundamentalActionField {r : ℕ} (b : Fin r → ℝ → ℝ) (v : Fin r → GroupLieAlgebra I G)
    (t : ℝ) : (LieAlgebroid.tangent I' M).Sections :=
  ∑ α : Fin r, b α t • fundamentalActionSection I G I' M (v α)

omit [FiniteDimensional ℝ E] in
/-- Defining formula for `fundamentalActionField`. -/
theorem fundamentalActionField_def {r : ℕ} (b : Fin r → ℝ → ℝ) (v : Fin r → GroupLieAlgebra I G)
    (t : ℝ) : fundamentalActionField I G I' M b v t =
      ∑ α : Fin r, b α t • fundamentalActionSection I G I' M (v α) := rfl

omit [FiniteDimensional ℝ E] in
/-- Evaluation of `fundamentalActionField` at `x : M`. -/
@[simp, grind =]
theorem fundamentalActionField_apply {r : ℕ} (b : Fin r → ℝ → ℝ) (v : Fin r → GroupLieAlgebra I G)
    (t : ℝ) (x : M) :
    ((LieAlgebroid.tangent I' M).sectionsEquiv (fundamentalActionField I G I' M b v t)) x =
      ∑ α : Fin r, b α t • fundamentalVectorField I' (v α) x := by
  rw [fundamentalActionField_def, tangentSections_sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [LinearMapClass.map_smul_of_tower]
  change b α t • ((LieAlgebroid.tangent I' M).sectionsEquiv
    (fundamentalActionSection I G I' M (v α))) x = _
  rw [fundamentalActionSection_apply]

omit [FiniteDimensional ℝ E] in
/-- `fundamentalActionField` equals `fundamentalVectorField I' (∑ α, b α t • v α)`. -/
theorem fundamentalActionField_eq_fundamentalVectorField {r : ℕ} (b : Fin r → ℝ → ℝ)
    (v : Fin r → GroupLieAlgebra I G) (t : ℝ) :
    ⇑((LieAlgebroid.tangent I' M).sectionsEquiv (fundamentalActionField I G I' M b v t)) =
      fundamentalVectorField I' (∑ α : Fin r, b α t • v α) := by
  ext x; rw [fundamentalActionField_apply, fundamentalVectorField_apply, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [map_smul, fundamentalVectorField_apply]; rfl

/-- Every action-induced field `fundamentalActionField I G I' M b v` is a Lie system on `M`. -/
theorem isLieSystem_fundamentalActionField {r : ℕ} (b : Fin r → ℝ → ℝ)
    (v : Fin r → GroupLieAlgebra I G) : IsLieSystem (fundamentalActionField I G I' M b v) :=
  ⟨fundamentalActionLieSubalgebra I G I' M, fun _ ↦
    Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ ⟨v α, rfl⟩,
    LinearMap.finiteDimensional_range (fundamentalActionLinearMap I G I' M)⟩

/-- **Action reduction of automorphic Lie systems:** if `g : ℝ → G` solves `automorphicField b v`
on `s`, then `x(t) = g(t) • x₀` solves `fundamentalActionField I G I' M b v` on `s`, stays in
`MulAction.orbit G x₀`, and preserves every `G`-invariant function. -/
theorem automorphic_action_solution {r : ℕ} (b : Fin r → ℝ → ℝ) (v : Fin r → GroupLieAlgebra I G)
    {g : ℝ → G} {s : Set ℝ}
    (hg : IsTimeDependentIntegralCurve (fun t ↦ ⇑((LieAlgebroid.tangent I G).sectionsEquiv
        (automorphicField (I := I) (G := G) b v t))) g s) (x₀ : M) :
    IsTimeDependentIntegralCurve (fun t ↦ ⇑((LieAlgebroid.tangent I' M).sectionsEquiv
        (fundamentalActionField I G I' M b v t))) (fun t ↦ g t • x₀) s ∧
    (∀ t : ℝ, g t • x₀ ∈ MulAction.orbit G x₀) ∧
    (∀ {Y : Type*} (f : M → Y), (∀ (k : G) (y : M), f (k • y) = f y) →
      ∀ t : ℝ, f (g t • x₀) = f x₀) := by
  have hg_log := (isTimeDependentIntegralCurve_automorphicField_iff_rightLogDeriv b v).mp hg
  have : ContMDiffSMul I I' 1 G M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  refine ⟨fun t ht ↦ ?_, fun t ↦ MulAction.mem_orbit_iff.mpr ⟨g t, rfl⟩, fun f hf t ↦ hf (g t) x₀⟩
  obtain ⟨hdiff, hlog⟩ := hg_log t ht
  have hac := hasMFDerivAt_action_curve (I := I) (I' := I') hdiff x₀
  rwa [hlog, ← fundamentalActionField_eq_fundamentalVectorField] at hac

end ActionReduction

section UnitsAndMatrixRealization

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem continuous_finSum {α : Type*} {r : ℕ} [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] {f : Fin r → ℝ → α} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i : Fin r, f i t) :=
  Finset.univ.induction_on continuous_const fun i s his ih ↦ by
    rw [show (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t from
      funext fun t ↦ Finset.sum_insert his]
    exact (hf i).add ih

private theorem units_mdiffAt {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {g : ℝ → Rˣ} {t : ℝ}
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ (g s : R)) t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R) g t := by
  rw [mdifferentiableAt_iff]
  refine ⟨Units.isOpenEmbedding_val.isInducing.continuousAt_iff.mpr hg.continuousAt, ?_⟩
  have hw : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R) t g = fun s : ℝ ↦ (g s : R) := by
    funext s; simp only [writtenInExtChartAt, extChartAt_coe, Function.comp_apply,
      modelWithCornersSelf_coe, id_eq, Units.chartAt_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe]
  rw [hw]; simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  exact hg.differentiableWithinAt

/-- On `Rˣ`, solving `automorphicField` is equivalent to `g'(t) = (∑ α, b α t • v α) * g(t)`. -/
theorem isTimeDependentIntegralCurve_automorphicField_units_iff
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    {r : ℕ} (b : Fin r → ℝ → ℝ) (v : Fin r → R) {g : ℝ → Rˣ} {s : Set ℝ} :
    IsTimeDependentIntegralCurve (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, R) Rˣ).sectionsEquiv
      (automorphicField (I := 𝓘(ℝ, R)) (G := Rˣ) b
        (fun α ↦ (v α : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) t))) g s ↔
      ∀ t ∈ s, HasDerivAt (fun u : ℝ ↦ (g u : R)) ((∑ α : Fin r, b α t • v α) * (g t : R)) t := by
  let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  rw [isTimeDependentIntegralCurve_automorphicField_iff_rightLogDeriv
    (v := fun α ↦ (v α : GroupLieAlgebra 𝓘(ℝ, R) Rˣ))]
  refine forall₂_congr fun t _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hdiff, hlog⟩
    have hval_diff : DifferentiableAt ℝ (fun u : ℝ ↦ (g u : R)) t := by
      have hcomp := ((Units.contMDiff_val (𝕜 := ℝ) (R := R) (n := ∞)).mdifferentiableAt
        (x := g t) (by simp)).comp t hdiff
      rwa [mdifferentiableAt_iff_differentiableAt] at hcomp
    have hunit := units_rightLogDeriv_eq hval_diff.hasDerivAt
    have hlogR : (show R from rightLogDeriv (I := 𝓘(ℝ, R)) g t) = ∑ α : Fin r, b α t • v α :=
      congrArg (fun z : GroupLieAlgebra 𝓘(ℝ, R) Rˣ ↦ (show R from z)) hlog
    rw [hlogR] at hunit
    have hmul := congrArg (· * (g t : R)) hunit
    rw [mul_assoc, Units.inv_mul, mul_one] at hmul; rw [hmul]; exact hval_diff.hasDerivAt
  · intro hg; refine ⟨units_mdiffAt hg.differentiableAt, ?_⟩
    have hunit := units_rightLogDeriv_eq hg
    rw [mul_assoc, Units.mul_inv, mul_one] at hunit; exact hunit

/-- **Global existence and uniqueness on `Rˣ`:** for continuous `b` and `v : Fin r → R`, there
is a unique global solution `g : ℝ → Rˣ` with `g 0 = g₀` to `automorphicField`. -/
theorem existsUnique_automorphicField_units
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    {r : ℕ} {b : Fin r → ℝ → ℝ} (hb : ∀ α, Continuous (b α)) (v : Fin r → R) (g₀ : Rˣ) :
    ∃! g : ℝ → Rˣ, g 0 = g₀ ∧
      IsTimeDependentIntegralCurve
        (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, R) Rˣ).sectionsEquiv
          (automorphicField (I := 𝓘(ℝ, R)) (G := Rˣ) b
            (fun α ↦ (v α : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) t))) g Set.univ := by
  obtain ⟨g, ⟨hg0, hgd⟩, huniq⟩ := existsUnique_units_ode
    (fun t ↦ ∑ α : Fin r, b α t • v α) (continuous_finSum fun α ↦ (hb α).smul continuous_const) g₀
  refine ⟨g, ⟨hg0, (isTimeDependentIntegralCurve_automorphicField_units_iff b v).mpr
    fun t _ ↦ hgd t⟩, fun g' ⟨hg'0, hg'⟩ ↦ huniq g' ⟨hg'0, fun t ↦
      (isTimeDependentIntegralCurve_automorphicField_units_iff b v).mp hg' t (mem_univ t)⟩⟩

private theorem exists_local_integralCurve_automorphicField
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H' K] [Group K] [LieGroup J ∞ K]
    [BoundarylessManifold J K] {r : ℕ} {b : Fin r → ℝ → ℝ} (hb : ∀ α, Continuous (b α))
    (y : Fin r → GroupLieAlgebra J K) (t₁ : ℝ) (k₁ : K) :
    ∃ (δ : ℝ), 0 < δ ∧ ∃ k : ℝ → K, k t₁ = k₁ ∧
      IsTimeDependentIntegralCurve (fun t ↦ ⇑((LieAlgebroid.tangent J K).sectionsEquiv
        (automorphicField (I := J) (G := K) b y t))) k (Ioo (t₁ - δ) (t₁ + δ)) := by
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let φ := extChartAt J k₁; let c₀ : E' := φ k₁
  let V : Fin r → E' → E' := fun α z ↦ tangentCoordChange J (φ.symm z) k₁ (φ.symm z)
    (tangentSpaceCastModel J (φ.symm z) (mulRightInvariantVectorField (y α) (φ.symm z)))
  have hV_lip : ∀ α : Fin r, ∃ (L : ℝ≥0) (s : Set E'), s ∈ 𝓝 c₀ ∧ LipschitzOnWith L (V α) s :=
    fun α ↦ by
      have hv := (contMDiff_mulRightInvariantVectorField_infty (I := J) (G := K) (y α)).contMDiffAt
        (x := k₁)
      rw [contMDiffAt_iff] at hv
      exact ((hv.2.contDiffAt (range_mem_nhds_isInteriorPoint
        (BoundarylessManifold.isInteriorPoint (I := J) (x := k₁)))).snd.of_le
        (by simp)).exists_lipschitzOnWith
  choose L_α s_α hs_α hlip_α using hV_lip
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem
    (isOpen_interior.mem_nhds (J.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint))
    (Filter.iInter_mem.mpr hs_α))
  let ρnn : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
  have hV_bd : ∀ α : Fin r, ∃ B : ℝ≥0, ∀ z ∈ Metric.closedBall c₀ ρnn, ‖V α z‖ ≤ B := fun α ↦ by
    obtain ⟨B, hB⟩ := (isCompact_closedBall c₀ ρ).bddAbove_image ((hlip_α α).continuousOn.mono
      (hρ_sub.trans (Set.inter_subset_right.trans (Set.iInter_subset _ α)))).norm
    exact ⟨⟨max B 0, le_max_right _ _⟩, fun z hz ↦ (hB ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
  choose B_α hB_α using hV_bd
  have hb_bd : ∀ α : Fin r, ∃ M : ℝ≥0, ∀ t ∈ Icc (t₁ - 1) (t₁ + 1), ‖b α t‖ ≤ M := fun α ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hb α).continuousOn.norm
    exact ⟨⟨max M 0, le_max_right _ _⟩, fun t ht ↦ (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
  choose M_α hM_α using hb_bd
  let L_tot : ℝ≥0 := ∑ α : Fin r, M_α α * B_α α; let K_tot : ℝ≥0 := ∑ α : Fin r, M_α α * L_α α
  let δ : ℝ := min (1 : ℝ) (ρ / ((L_tot : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hρ_pos (by positivity))
  let F : ℝ → E' → E' := fun t z ↦ ∑ α : Fin r, b α t • V α z
  have htIcc_sub : ∀ {t : ℝ}, t ∈ Icc (t₁ - δ) (t₁ + δ) → t ∈ Icc (t₁ - 1) (t₁ + 1) :=
    fun ht ↦ ⟨by linarith [ht.1, min_le_left (1 : ℝ) (ρ / ((L_tot : ℝ) + 1))],
      by linarith [ht.2, min_le_left (1 : ℝ) (ρ / ((L_tot : ℝ) + 1))]⟩
  let t0_sub : Icc (t₁ - δ) (t₁ + δ) := ⟨t₁, ⟨by linarith, by linarith⟩⟩
  have hpic : IsPicardLindelof F t0_sub c₀ ρnn 0 L_tot K_tot :=
    { lipschitzOnWith t ht := by
        rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy; rw [dist_eq_norm, dist_eq_norm]
        have hsub : F t x - F t y = ∑ α : Fin r, b α t • (V α x - V α y) := by
          simp only [F, ← Finset.sum_sub_distrib, smul_sub]
        have hle : (∑ α : Fin r, ‖b α t • (V α x - V α y)‖) ≤
            ∑ α : Fin r, (M_α α : ℝ) * ((L_α α : ℝ) * ‖x - y‖) := Finset.sum_le_sum fun α _ ↦ by
          rw [norm_smul]
          have hlip := (hlip_α α).dist_le_mul x (Set.mem_iInter.mp (hρ_sub hx).2 α)
            y (Set.mem_iInter.mp (hρ_sub hy).2 α)
          rw [dist_eq_norm, dist_eq_norm] at hlip
          exact mul_le_mul (hM_α α t (htIcc_sub ht)) hlip (norm_nonneg _) (M_α α).coe_nonneg
        refine hsub ▸ (norm_sum_le _ _).trans (hle.trans_eq ?_)
        simp only [← mul_assoc, ← Finset.sum_mul, NNReal.coe_sum, NNReal.coe_mul, K_tot]
      continuousOn z _ := (continuous_finSum fun α ↦ (hb α).smul continuous_const).continuousOn
      norm_le t ht z hz := by
        have hle : (∑ α : Fin r, ‖b α t • V α z‖) ≤ ∑ α : Fin r, (M_α α : ℝ) * (B_α α : ℝ) :=
          Finset.sum_le_sum fun α _ ↦ by
            rw [norm_smul]; exact mul_le_mul (hM_α α t (htIcc_sub ht)) (hB_α α z hz)
              (norm_nonneg _) (M_α α).coe_nonneg
        exact (norm_sum_le _ _).trans (by
          simpa only [NNReal.coe_sum, NNReal.coe_mul, L_tot] using hle)
      mul_max_le := by
        have hmax : max (t₁ + δ - t0_sub) (t0_sub - (t₁ - δ)) ≤ δ :=
          max_le (by linarith) (by linarith)
        have h1 : (L_tot : ℝ) * max (t₁ + δ - t0_sub) (t0_sub - (t₁ - δ)) ≤ ρnn :=
          (mul_le_mul_of_nonneg_left hmax L_tot.coe_nonneg).trans
            ((mul_le_mul_of_nonneg_left (min_le_right _ _) L_tot.coe_nonneg).trans (by
              rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (L_tot : ℝ) + 1)]
              change (L_tot : ℝ) * ρ ≤ ρ * ((L_tot : ℝ) + 1); nlinarith [L_tot.coe_nonneg, hρ_pos]))
        simpa only [NNReal.coe_zero, sub_zero] using h1 }
  obtain ⟨f, hf_t1, hf_deriv⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hf_cont : ContinuousAt f t₁ := (hf_deriv t₁ ⟨by linarith, by linarith⟩).hasDerivAt
    (Icc_mem_nhds (by linarith) (by linarith)) |>.continuousAt
  have hc₀_int : c₀ ∈ interior φ.target := (hρ_sub (Metric.mem_closedBall_self hρ_pos.le)).1
  have hpre : f ⁻¹' interior φ.target ∈ 𝓝 t₁ :=
    hf_cont.preimage_mem_nhds (hf_t1 ▸ isOpen_interior.mem_nhds hc₀_int)
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨min δ δ', lt_min hδ_pos hδ'_pos, φ.symm ∘ f, ?_, fun t ht ↦ ?_⟩
  · simp only [comp_apply, show f t₁ = c₀ from hf_t1, c₀,
      φ.left_inv (mem_extChartAt_source (I := J) k₁)]
  · have htIcc : t ∈ Icc (t₁ - δ) (t₁ + δ) :=
      ⟨by linarith [ht.1, min_le_left δ δ'], by linarith [ht.2, min_le_left δ δ']⟩
    have hf_t := (hf_deriv t htIcc).hasDerivAt (Icc_mem_nhds
      (by linarith [ht.1, min_le_left δ δ']) (by linarith [ht.2, min_le_left δ δ']))
    have hf_int : f t ∈ interior φ.target := hδ'_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, min_le_right δ δ'], by linarith [ht.2, min_le_right δ δ']⟩)
    have hf_tgt : f t ∈ φ.target := interior_subset hf_int
    have hf_src : φ.symm (f t) ∈ φ.source := φ.map_target hf_tgt
    have hmf_inv : HasFDerivWithinAt (extChartAt J (φ.symm (f t)) ∘ φ.symm)
        (tangentCoordChange J k₁ (φ.symm (f t)) (φ.symm (f t))) (range J) (f t) := by
      have h1 := hasFDerivWithinAt_tangentCoordChange (I := J) (x := k₁)
        (y := φ.symm (f t)) (z := φ.symm (f t)) ⟨hf_src, mem_extChartAt_source (I := J) _⟩
      have hrf : extChartAt J k₁ (φ.symm (f t)) = f t := φ.right_inv hf_tgt
      simpa only [hrf] using h1
    have hcomp_deriv := (hmf_inv.hasFDerivAt (mem_nhds_iff.mpr ⟨interior φ.target,
      subset_trans interior_subset (extChartAt_target_subset_range ..),
      isOpen_interior, hf_int⟩)).comp_hasDerivAt t hf_t
    have hcoord_eq : tangentCoordChange J k₁ (φ.symm (f t)) (φ.symm (f t)) (F t (f t)) =
        tangentSpaceCastModel J (φ.symm (f t))
          (∑ α : Fin r, b α t • mulRightInvariantVectorField (y α) (φ.symm (f t))) := by
      simp only [F, map_sum, map_smul, V]
      refine Finset.sum_congr rfl fun α _ ↦ congrArg (b α t • ·) ?_
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source (I := J) _, hf_src⟩,
        mem_extChartAt_source (I := J) _⟩]
      exact tangentCoordChange_self (mem_extChartAt_source (I := J) _)
    rw [hcoord_eq] at hcomp_deriv
    refine ⟨(continuousAt_extChartAt_symm'' hf_tgt).comp hf_t.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, modelWithCornersSelf_coe, comp_def, id_eq, range_id,
      hasFDerivWithinAt_univ]
    change HasFDerivAt (fun x ↦ extChartAt J (φ.symm (f t)) (φ.symm (f x)))
      (ContinuousLinearMap.toSpanSingleton ℝ (tangentSpaceCastModel J (φ.symm (f t))
        (((LieAlgebroid.tangent J K).sectionsEquiv (automorphicField (I := J) (G := K) b y t))
          (φ.symm (f t))))) t
    rw [automorphicField_apply]; exact hcomp_deriv.hasFDerivAt

/-- **Closed-subgroup invariance for automorphic Lie systems on `Rˣ` (`GL(n, ℝ)`).** -/
theorem mem_closed_subgroup_of_automorphicField_units
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    {K : Subgroup Rˣ} (hK : IsClosed (K : Set Rˣ))
    {r : ℕ} {b : Fin r → ℝ → ℝ} (hb : ∀ α, Continuous (b α)) {v : Fin r → R}
    (hv : ∀ α, (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm (v α) ∈
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K)
    {g : ℝ → Rˣ} (hg0 : g 0 ∈ K)
    (hg : IsTimeDependentIntegralCurve (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, R) Rˣ).sectionsEquiv
      (automorphicField (I := 𝓘(ℝ, R)) (G := Rˣ) b
        (fun α ↦ (v α : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) t))) g Set.univ) :
    ∀ t : ℝ, g t ∈ K := by
  let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  let _ : T2Space Rˣ := (𝓘(ℝ, R)).t2Space_of_lieGroup ∞
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, R)) hK
  let E' := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K).toSubmodule
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  let _ : FiniteDimensional ℝ E' := TauCeti.Lie.finiteDimensional_lieSubalgebraOfSubgroup K
  have hY : ∀ α : Fin r, ∃ Y : LeftInvariantDerivation 𝓘(ℝ, E') K,
      d.lieMapSubtypeVal Y = (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm (v α) := by
    intro α; rw [← d.range_lieMapSubtypeVal_eq] at hv; exact hv α
  choose Y hY using hY
  let y : Fin r → GroupLieAlgebra 𝓘(ℝ, E') K := fun α ↦
    leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E')) (G := K)
      BoundarylessManifold.isInteriorPoint (Y α)
  have hy_map : ∀ α : Fin r, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, R) d.subtypeVal 1 (y α) =
      (v α : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) := fun α ↦ by
    have h1 := congrArg (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)) (hY α)
    simp only [TauCeti.Lie.unitsLieAlgebraLieEquiv_apply,
      TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.apply_symm_apply,
      unitsLieAlgebraEquiv_apply, TauCeti.Lie.EmbeddedLieSubgroupData.lieMapSubtypeVal_apply] at h1
    have hlie := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap d.subtypeVal (Y α)
    simp only [leftInvariantDerivationLieEquivGroupLieAlgebra_apply] at hlie
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := R) (1 : Rˣ)).injective (hlie.symm.trans h1)
  have hg_ode : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (g s : R))
      ((∑ α : Fin r, b α t • v α) * (g t : R)) t :=
    fun t ↦ (isTimeDependentIntegralCurve_automorphicField_units_iff b v).mp hg t (mem_univ t)
  have hg_cont : Continuous g := Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    (continuous_iff_continuousAt.mpr fun t ↦ (hg_ode t).continuousAt)
  let S : Set ℝ := {t : ℝ | g t ∈ K}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro t₁ (ht₁ : g t₁ ∈ K)
    obtain ⟨δ, hδ_pos, k, hk_t1, hk_curve⟩ :=
      exists_local_integralCurve_automorphicField (J := 𝓘(ℝ, E')) (K := K) hb y t₁ ⟨g t₁, ht₁⟩
    refine mem_nhds_iff.mpr ⟨Ioo (t₁ - δ) (t₁ + δ), fun t ht ↦ ?_, isOpen_Ioo,
      ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩⟩
    have hgk_curve : ∀ s ∈ Ioo (t₁ - δ) (t₁ + δ),
        HasDerivAt (fun u : ℝ ↦ (d.subtypeVal (k u) : R))
          ((∑ α : Fin r, b α s • v α) * (d.subtypeVal (k s) : R)) s := by
      intro s hs
      have hk_diff_log :=
        (isTimeDependentIntegralCurve_automorphicField_iff_rightLogDeriv b y).mp hk_curve s hs
      have hcomp_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R) (fun u ↦ d.subtypeVal (k u)) s :=
        (d.subtypeVal.contMDiff_toFun.mdifferentiableAt (x := k s) (by simp)).comp s hk_diff_log.1
      have hlog_comp : rightLogDeriv (I := 𝓘(ℝ, R)) (fun u ↦ d.subtypeVal (k u)) s =
          mfderiv 𝓘(ℝ, E') 𝓘(ℝ, R) d.subtypeVal 1 (rightLogDeriv (I := 𝓘(ℝ, E')) k s) :=
        rightLogDeriv_comp_hom (I := 𝓘(ℝ, E')) (I' := 𝓘(ℝ, R)) d.subtypeVal hk_diff_log.1
      rw [hk_diff_log.2, map_sum] at hlog_comp; simp only [map_smul, hy_map] at hlog_comp
      have hlogR : (show R from rightLogDeriv (I := 𝓘(ℝ, R)) (fun u ↦ d.subtypeVal (k u)) s) =
          ∑ α : Fin r, b α s • v α :=
        congrArg (fun z : GroupLieAlgebra 𝓘(ℝ, R) Rˣ ↦ (show R from z)) hlog_comp
      have hgk_val_diff : DifferentiableAt ℝ (fun u : ℝ ↦ (d.subtypeVal (k u) : R)) s := by
        have hcomp := ((Units.contMDiff_val (𝕜 := ℝ) (R := R) (n := ∞)).mdifferentiableAt
          (x := d.subtypeVal (k s)) (by simp)).comp s hcomp_diff
        rwa [mdifferentiableAt_iff_differentiableAt] at hcomp
      have hunit := units_rightLogDeriv_eq hgk_val_diff.hasDerivAt
      rw [hlogR] at hunit
      have hmul := congrArg (· * (d.subtypeVal (k s) : R)) hunit
      rw [mul_assoc, Units.inv_mul, mul_one] at hmul; rw [hmul]; exact hgk_val_diff.hasDerivAt
    let A : ℝ → R := fun s ↦ ∑ α : Fin r, b α s • v α
    have hA_cont : Continuous A := continuous_finSum fun α ↦ (hb α).smul continuous_const
    obtain ⟨s_max, _, hM_max⟩ := isCompact_Icc.exists_isMaxOn
      (⟨t₁, ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩⟩ : (Icc (t₁ - δ) (t₁ + δ)).Nonempty)
      hA_cont.norm.continuousOn
    let M : ℝ≥0 := ⟨max ‖A s_max‖ 0, le_max_right _ _⟩
    have hLip : ∀ s ∈ Ioo (t₁ - δ) (t₁ + δ), LipschitzOnWith M (fun w : R ↦ A s * w) univ :=
      fun s hs ↦ (LipschitzWith.of_dist_le_mul fun x w ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((hM_max ⟨hs.1.le, hs.2.le⟩).trans (le_max_left _ _)) (norm_nonneg _))).lipschitzOnWith
    have hgt : g t = d.subtypeVal (k t) := Units.ext (ODE_solution_unique_of_mem_Ioo (t₀ := t₁)
      hLip ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩ (fun s _ ↦ ⟨hg_ode s, trivial⟩)
      (fun s hs ↦ ⟨hgk_curve s hs, trivial⟩) (by simp [hk_t1]) ht)
    change g t ∈ K; rw [hgt, TauCeti.Lie.EmbeddedLieSubgroupData.subtypeVal_apply]
    exact (k t).property
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hK.preimage hg_cont, hS_open⟩ ⟨0, hg0⟩
  intro t; have htS : t ∈ S := by rw [hS_univ]; trivial
  exact htS

/-- Closed-subgroup invariance in terms of `TauCeti.expUnit` membership. -/
theorem mem_closed_subgroup_of_forall_expUnit_mem
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    {K : Subgroup Rˣ} (hK : IsClosed (K : Set Rˣ))
    {r : ℕ} {b : Fin r → ℝ → ℝ} (hb : ∀ α, Continuous (b α))
    {v : Fin r → R} (hv : ∀ α (s : ℝ), TauCeti.expUnit (s • v α) ∈ K)
    {g : ℝ → Rˣ} (hg0 : g 0 ∈ K)
    (hg : IsTimeDependentIntegralCurve (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, R) Rˣ).sectionsEquiv
      (automorphicField (I := 𝓘(ℝ, R)) (G := Rˣ) b
        (fun α ↦ (v α : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) t))) g Set.univ) :
    ∀ t : ℝ, g t ∈ K :=
  mem_closed_subgroup_of_automorphicField_units hK hb
    (fun α ↦ (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff hK _).mpr
      (hv α)) hg0 hg

section MatrixRealization

open Matrix
open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- For `GL(n, ℝ)` acting linearly on `n → ℝ` via `(g : Matrix n n ℝ) *ᵥ x`, the fundamental
vector field of `A : Matrix n n ℝ` at `x : n → ℝ` is `A *ᵥ x`. -/
theorem fundamentalVectorField_generalLinearGroup_apply
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (x : n → ℝ) :
    fundamentalVectorField (I := 𝓘(ℝ, Matrix n n ℝ)) (G := GL n ℝ) 𝓘(ℝ, n → ℝ)
      (A : GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ)) x = A *ᵥ x := by
  rw [fundamentalVectorField_apply (I := 𝓘(ℝ, Matrix n n ℝ)) (G := GL n ℝ) (I' := 𝓘(ℝ, n → ℝ))
    (ξ := (A : GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ)))]
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix n n ℝ ↦ M *ᵥ x
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ x
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M x }
  have hval := ((Units.contMDiff_val (𝕜 := ℝ) (R := Matrix n n ℝ) (n := ∞)).mdifferentiableAt
    (x := (1 : GL n ℝ)) (by simp)).hasMFDerivAt
  have hcomp : HasMFDerivAt 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, n → ℝ) (fun g : GL n ℝ ↦ g • x) 1
      (L.comp (mfderiv 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, Matrix n n ℝ)
        (Units.val : GL n ℝ → Matrix n n ℝ) 1)) :=
    (L.hasFDerivAt.hasMFDerivAt.comp (1 : GL n ℝ) hval).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun g ↦ by simp [L, Units.smul_def, Matrix.smul_eq_mulVec])
  have hc : (extChartAt 𝓘(ℝ, Matrix n n ℝ) (1 : GL n ℝ)) =
      (Units.val : GL n ℝ → Matrix n n ℝ) := by
    funext g; simp only [extChartAt_coe, Function.comp_apply, Units.chartAt_apply,
      modelWithCornersSelf_coe, id_eq]
  have hmv : mfderiv 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Units.val : GL n ℝ → Matrix n n ℝ) 1 A = A := by rw [← hc, mfderiv_extChartAt_self]; rfl
  have hcompA : (L.comp (mfderiv 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Units.val : GL n ℝ → Matrix n n ℝ) 1)) A = A *ᵥ x := by
    change L (mfderiv 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Units.val : GL n ℝ → Matrix n n ℝ) 1 A) = A *ᵥ x
    rw [hmv]; rfl
  rw [hcomp.mfderiv]; exact hcompA

/-- Smoothness of the linear action of `GL(n, ℝ)` on `n → ℝ` via `Matrix.mulVec`. -/
theorem contMDiffSMul_generalLinearGroup_fun {n : Type*} [Fintype n] [DecidableEq n] :
    ContMDiffSMul 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, n → ℝ) ∞ (GL n ℝ) (n → ℝ) := by
  let B : Matrix n n ℝ →L[ℝ] (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  refine ⟨(B.isBoundedBilinearMap.contDiff.contMDiff.comp
    ((Units.contMDiff_val.comp contMDiff_fst).prodMk_space contMDiff_snd)).congr fun p ↦ ?_⟩
  simp [B, Units.smul_def, Matrix.smul_eq_mulVec]

/-- **Matrix Lie group realization and linear ODE solution.** -/
theorem matrix_automorphic_linear_ode_solution
    {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    {b : Fin r → ℝ → ℝ} (hb : ∀ α, Continuous (b α))
    (A : Fin r → Matrix n n ℝ) (g₀ : GL n ℝ) (x₀ : n → ℝ) :
    let v : Fin r → GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) := fun α ↦ A α
    ∃! g : ℝ → GL n ℝ, g 0 = g₀ ∧
      IsTimeDependentIntegralCurve
        (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ)).sectionsEquiv
          (automorphicField (I := 𝓘(ℝ, Matrix n n ℝ)) (G := GL n ℝ) b v t))) g Set.univ ∧
      (let x : ℝ → (n → ℝ) := fun t ↦ (g t : Matrix n n ℝ) *ᵥ x₀
       x 0 = (g₀ : Matrix n n ℝ) *ᵥ x₀ ∧
       (∀ t : ℝ, HasDerivAt x ((∑ α : Fin r, b α t • A α) *ᵥ x t) t) ∧
       (∀ (K : Subgroup (GL n ℝ)), IsClosed (K : Set (GL n ℝ)) → g₀ ∈ K →
         (∀ α (s : ℝ), TauCeti.expUnit (s • A α) ∈ K) →
         (∀ t : ℝ, g t ∈ K) ∧
         (∀ {Y : Type*} (f : (n → ℝ) → Y),
           (∀ k ∈ K, ∀ y : n → ℝ, f ((k : Matrix n n ℝ) *ᵥ y) = f y) →
           ∀ t : ℝ, f (x t) = f x₀))) := by
  intro v
  obtain ⟨g, ⟨hg0, hg_curve⟩, huniq⟩ := existsUnique_automorphicField_units hb A g₀
  refine ⟨g, ⟨hg0, hg_curve, ?_⟩, fun g' ⟨hg'0, hg'_curve, _⟩ ↦ huniq g' ⟨hg'0, hg'_curve⟩⟩
  dsimp only
  refine ⟨by rw [hg0], fun t ↦ ?_, fun K hK hg0K hKA ↦ ?_⟩
  · have hg_deriv := (isTimeDependentIntegralCurve_automorphicField_units_iff b A).mp
      hg_curve t (mem_univ t)
    let L : Matrix n n ℝ →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun M : Matrix n n ℝ ↦ M *ᵥ x₀
        map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ x₀
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M x₀ }
    refine (L.hasFDerivAt.comp_hasDerivAt t hg_deriv).congr_deriv ?_
    change ((∑ α : Fin r, b α t • A α) * (g t : Matrix n n ℝ)) *ᵥ x₀ =
      (∑ α : Fin r, b α t • A α) *ᵥ ((g t : Matrix n n ℝ) *ᵥ x₀)
    rw [Matrix.mulVec_mulVec]
  · have hgK := mem_closed_subgroup_of_forall_expUnit_mem hK hb hKA (hg0.symm ▸ hg0K) hg_curve
    exact ⟨hgK, fun f hf t ↦ hf (g t) (hgK t) x₀⟩

end MatrixRealization

end UnitsAndMatrixRealization

/-! ### 4. Concrete Non-Abelian `aff(1) ≤ GL(2, ℝ)` Witness -/

section Aff1Witness

open Matrix
open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Diagonal generator `D = E₀₀` of `aff(1) ≤ gl_2(ℝ)`. -/
def aff1D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1

/-- Nilpotent generator `X = E₀₁` of `aff(1) ≤ gl_2(ℝ)`. -/
def aff1X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1

/-- Time-dependent coefficient pair `(1, exp t)` for the `aff(1)` witness. -/
def aff1B : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, Real.exp]

/-- Pair of generators `(D, X)` in the Lie algebra of `GL(2, ℝ)`. -/
def aff1V : Fin 2 → GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ) :=
  ![aff1D, aff1X]

/-- Closed upper-affine subgroup `Aff⁺(1) = {A ∈ GL(2, ℝ) | A₁₀ = 0 ∧ A₁₁ = 1}`. -/
def aff1Subgroup : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g : GL (Fin 2) ℝ | (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1}
  mul_mem' {a b} ha hb := ⟨by simp [Matrix.mul_apply, ha.1, ha.2, hb.1],
    by simp [Matrix.mul_apply, ha.1, ha.2, hb.2]⟩
  one_mem' := by simp
  inv_mem' {a} ha := by
    have hmul : (a⁻¹ : GL (Fin 2) ℝ) * a = 1 := inv_mul_cancel a
    have h10 := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) hmul
    have h11 := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1) hmul
    simp only [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_one, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, ha.1, ha.2, mul_zero, mul_one, add_zero] at h10 h11
    have hdet : (a : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := fun h00 ↦ by
      have hdet0 := a.det_ne_zero; rw [Matrix.det_fin_two, ha.1, h00] at hdet0; simp at hdet0
    have ha10 : ((a⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 :=
      (mul_eq_zero.mp h10).resolve_right hdet
    rw [ha10, zero_mul, zero_add] at h11; exact ⟨ha10, h11⟩

private theorem aff1_mul_table :
    aff1D * aff1D = aff1D ∧ aff1D * aff1X = aff1X ∧ aff1X * aff1D = 0 ∧ aff1X * aff1X = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [aff1D, aff1X, Matrix.mul_apply, Matrix.single_apply]

private theorem aff1_poly_mul (a b c d : ℝ) :
    (1 + a • aff1D + b • aff1X) * (1 + c • aff1D + d • aff1X) =
      1 + (a + c + a * c) • aff1D + (b + d + a * d) • aff1X := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [aff1D, aff1X, Matrix.mul_apply, Matrix.single_apply] <;> ring

private theorem aff1_poly_inv {a b c d : ℝ} (hab : a * b = 1) (hcd : c + d + (a - 1) * d = 0) :
    (1 + (a - 1) • aff1D + c • aff1X) * (1 + (b - 1) • aff1D + d • aff1X) = 1 := by
  rw [aff1_poly_mul]
  have h1 : (a - 1) + (b - 1) + (a - 1) * (b - 1) = 0 := by linear_combination hab
  rw [h1, hcd, zero_smul, zero_smul, add_zero, add_zero]

/-- Explicit global solution `g(t) = [[exp t, t exp t], [0, 1]] ∈ GL(2, ℝ)` for the non-autonomous
`aff(1)` Lie system `g'(t) = (D + exp(t) X) g(t)`. -/
def aff1Sol (t : ℝ) : GL (Fin 2) ℝ where
  val := 1 + (Real.exp t - 1) • aff1D + (t * Real.exp t) • aff1X
  inv := 1 + (Real.exp (-t) - 1) • aff1D + (-t) • aff1X
  val_inv := by
    exact aff1_poly_inv (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]) (by ring)
  inv_val := by
    have hexp : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact aff1_poly_inv hexp (by linear_combination t * hexp)

/-- At `t = 0`, `aff1Sol 0 = 1`. -/
@[simp]
theorem aff1Sol_zero : aff1Sol 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [aff1Sol, aff1D, aff1X]

/-- Every point on `aff1Sol` belongs to `aff1Subgroup`. -/
theorem aff1Sol_mem_aff1Subgroup (t : ℝ) : aff1Sol t ∈ aff1Subgroup := by
  refine ⟨?_, ?_⟩ <;> simp [aff1Sol, aff1D, aff1X]

/-- **Non-degenerate non-abelian `aff(1) ≤ GL(2, ℝ)` witness:** `[D, X] = X ≠ 0`,
`minimalLieAlgebra` is non-abelian, `aff1Sol` solves `automorphicField` in `aff1Subgroup`, and
`f(x) = x 1` is a smooth first integral of the induced action Lie system on `Fin 2 → ℝ`. -/
theorem aff1Witness :
    let X_G := automorphicField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := GL (Fin 2) ℝ)
      aff1B aff1V
    let _ : ContMDiffSMul 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞
        (GL (Fin 2) ℝ) (Fin 2 → ℝ) := contMDiffSMul_generalLinearGroup_fun
    let X_M := fundamentalActionField 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ)
      𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) aff1B aff1V
    (aff1D * aff1X - aff1X * aff1D = aff1X ∧ aff1X ≠ 0) ∧
    (IsLieSystem X_G ∧ ∃ U ∈ minimalLieAlgebra X_G, ∃ W ∈ minimalLieAlgebra X_G, ⁅U, W⁆ ≠ 0) ∧
    (IsTimeDependentIntegralCurve
      (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ)).sectionsEquiv
        (X_G t))) aff1Sol Set.univ ∧
      ∀ t : ℝ, aff1Sol t ∈ aff1Subgroup) ∧
    (let f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯ :=
        ⟨fun x ↦ x 1, (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2)
          (φ := fun _ ↦ ℝ) 1).contDiff.contMDiff⟩;
      (∀ V ∈ minimalLieAlgebra X_M,
        IsFirstIntegral ((LieAlgebroid.tangent 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ)).sectionsEquiv V) f) ∧
      (∀ (x₀ : Fin 2 → ℝ) (t : ℝ),
        ((aff1Sol t : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x₀) 0 = Real.exp t * (x₀ 0 + t * x₀ 1) ∧
        f ((aff1Sol t : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x₀) = f x₀)) := by
  intro X_G _ X_M
  have hcomm : aff1D * aff1X - aff1X * aff1D = aff1X := by
    rw [aff1_mul_table.2.1, aff1_mul_table.2.2.1, sub_zero]
  have hXne : aff1X ≠ 0 := fun h ↦ by
    have h01 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ ↦ m 0 1) h; simp [aff1X] at h01
  let Dg : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ) := aff1D
  let Xg : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ) := aff1X
  have hZ0 : X_G 0 = rightInvariantSection Dg + rightInvariantSection Xg := by
    apply (LieAlgebroid.tangent _ _).sectionsEquiv.injective; ext g
    rw [automorphicField_apply, Fin.sum_univ_two, map_add]
    change (1 : ℝ) • mulRightInvariantVectorField Dg g +
        Real.exp 0 • mulRightInvariantVectorField Xg g =
      ((LieAlgebroid.tangent _ _).sectionsEquiv (rightInvariantSection Dg)) g +
        ((LieAlgebroid.tangent _ _).sectionsEquiv (rightInvariantSection Xg)) g
    simp only [Real.exp_zero, one_smul, rightInvariantSection_apply]
  have hZ1 : X_G 1 = rightInvariantSection Dg + Real.exp 1 • rightInvariantSection Xg := by
    apply (LieAlgebroid.tangent _ _).sectionsEquiv.injective; ext g
    rw [automorphicField_apply, Fin.sum_univ_two, map_add, LinearMapClass.map_smul_of_tower]
    change (1 : ℝ) • mulRightInvariantVectorField Dg g +
        Real.exp 1 • mulRightInvariantVectorField Xg g =
      ((LieAlgebroid.tangent _ _).sectionsEquiv (rightInvariantSection Dg)) g +
        Real.exp 1 • ((LieAlgebroid.tangent _ _).sectionsEquiv (rightInvariantSection Xg)) g
    simp only [one_smul, rightInvariantSection_apply]
  have hexp_ne : Real.exp 1 - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos; linarith
  have hX_mem : rightInvariantSection Xg ∈ minimalLieAlgebra X_G := by
    have hsub := (minimalLieAlgebra X_G).sub_mem (mem_minimalLieAlgebra_of_time X_G 1)
      (mem_minimalLieAlgebra_of_time X_G 0)
    have heq : (Real.exp 1 - 1)⁻¹ • (X_G 1 - X_G 0) = rightInvariantSection Xg := by
      rw [hZ1, hZ0]
      have h1 : (rightInvariantSection Dg + Real.exp 1 • rightInvariantSection Xg) -
          (rightInvariantSection Dg + rightInvariantSection Xg) =
          (Real.exp 1 - 1) • rightInvariantSection Xg := by rw [sub_smul, one_smul]; abel
      rw [h1, smul_smul, inv_mul_cancel₀ hexp_ne, one_smul]
    exact heq ▸ (minimalLieAlgebra X_G).smul_mem (Real.exp 1 - 1)⁻¹ hsub
  have hD_mem : rightInvariantSection Dg ∈ minimalLieAlgebra X_G := by
    have hD_eq : rightInvariantSection Dg = X_G 0 - rightInvariantSection Xg := by rw [hZ0]; abel
    rw [hD_eq]; exact (minimalLieAlgebra X_G).sub_mem (mem_minimalLieAlgebra_of_time X_G 0) hX_mem
  have hbr_ne : ⁅rightInvariantSection Dg, rightInvariantSection Xg⁆ ≠ 0 := fun h0 ↦ by
    have hlie : ⁅Dg, Xg⁆ = Xg := by
      have had := TauCeti.Lie.groupLieAlgebra_units_ad_apply (R := Matrix (Fin 2) (Fin 2) ℝ)
        aff1D aff1X
      rw [hcomm] at had; exact had
    have hval := congrArg (fun s : (LieAlgebroid.tangent _ _).Sections ↦
      ((LieAlgebroid.tangent _ _).sectionsEquiv s) (1 : GL (Fin 2) ℝ)) h0
    rw [rightInvariantSection_lie, hlie, rightInvariantSection_apply,
      mulRightInvariantVectorField_one] at hval
    simp only [map_zero, ContMDiffSection.coe_zero, Pi.zero_apply] at hval
    have hneg : (-aff1X : Matrix (Fin 2) (Fin 2) ℝ) = 0 := hval
    exact hXne (neg_eq_zero.mp hneg)
  have hsol : IsTimeDependentIntegralCurve
      (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ)).sectionsEquiv
        (X_G t))) aff1Sol Set.univ := by
    have hV_eq : (fun α ↦ ((![aff1D, aff1X] α : Matrix (Fin 2) (Fin 2) ℝ) :
        GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ))) = aff1V := rfl
    rw [show X_G = automorphicField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := GL (Fin 2) ℝ)
        aff1B (fun α ↦ ((![aff1D, aff1X] α : Matrix (Fin 2) (Fin 2) ℝ) :
          GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ))) by rw [hV_eq],
      isTimeDependentIntegralCurve_automorphicField_units_iff]
    intro t _
    rw [show ∑ α : Fin 2, aff1B α t • ![aff1D, aff1X] α = aff1D + Real.exp t • aff1X by
      simp [aff1B, Fin.sum_univ_two]]
    have hd1 : HasDerivAt (fun u : ℝ ↦ (Real.exp u - 1) • aff1D) (Real.exp t • aff1D) t := by
      simpa using ((Real.hasDerivAt_exp t).sub_const 1).smul_const aff1D
    have hd2 : HasDerivAt (fun u : ℝ ↦ (u * Real.exp u) • aff1X)
        ((1 * Real.exp t + t * Real.exp t) • aff1X) t :=
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_exp t)).smul_const aff1X
    refine (((hasDerivAt_const t (1 : Matrix (Fin 2) (Fin 2) ℝ)).add hd1).add hd2).congr_deriv ?_
    obtain ⟨hDD, hDX, hXD, hXX⟩ := aff1_mul_table
    rw [show (aff1Sol t : Matrix (Fin 2) (Fin 2) ℝ) =
        1 + (Real.exp t - 1) • aff1D + (t * Real.exp t) • aff1X from rfl]
    simp only [mul_add, add_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      hDD, hDX, hXD, hXX, smul_zero, add_zero]
    rw [zero_add]
    calc Real.exp t • aff1D + (1 * Real.exp t + t * Real.exp t) • aff1X
        = (1 + (Real.exp t - 1)) • aff1D + (Real.exp t + t * Real.exp t) • aff1X := by
            simp only [one_mul]; ring_nf
      _ = aff1D + Real.exp t • aff1X + (Real.exp t - 1) • aff1D + (t * Real.exp t) • aff1X := by
            rw [add_smul, add_smul, one_smul]; abel
  refine ⟨⟨hcomm, hXne⟩, ⟨isLieSystem_automorphicField aff1B aff1V,
    _, hD_mem, _, hX_mem, hbr_ne⟩, ⟨hsol, aff1Sol_mem_aff1Subgroup⟩, ?_⟩
  dsimp only
  refine ⟨(forall_isFirstIntegral_minimalLieAlgebra_iff X_M _).mpr fun t y ↦ ?_,
    fun x₀ t ↦ ⟨?_, ?_⟩⟩
  · change mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (fun z : Fin 2 → ℝ ↦ z 1) y
        ((LieAlgebroid.tangent 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ)).sectionsEquiv (X_M t) y) = 0
    have hL : (fun z : Fin 2 → ℝ ↦ z 1) =
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1 :
          (Fin 2 → ℝ) →L[ℝ] ℝ) := rfl
    rw [hL, mvfderiv_apply_eq_mfderiv_apply,
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2)
        (φ := fun _ ↦ ℝ) 1).hasFDerivAt.hasMFDerivAt.mfderiv]
    change (((LieAlgebroid.tangent 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ)).sectionsEquiv (X_M t) y) :
      Fin 2 → ℝ) 1 = 0
    rw [fundamentalActionField_apply, Fin.sum_univ_two]
    change ((1 : ℝ) • fundamentalVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
        (G := GL (Fin 2) ℝ) 𝓘(ℝ, Fin 2 → ℝ) Dg y +
        Real.exp t • fundamentalVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
          (G := GL (Fin 2) ℝ) 𝓘(ℝ, Fin 2 → ℝ) Xg y) 1 = 0
    rw [fundamentalVectorField_generalLinearGroup_apply,
      fundamentalVectorField_generalLinearGroup_apply]
    change ((1 : ℝ) • (aff1D *ᵥ y) + Real.exp t • (aff1X *ᵥ y)) 1 = 0
    simp [aff1D, aff1X, Matrix.mulVec, dotProduct]
  · simp [aff1Sol, aff1D, aff1X, Matrix.mulVec, dotProduct, Matrix.single_apply, Fin.sum_univ_two]
    ring
  · change ((aff1Sol t : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x₀) 1 = x₀ 1
    simp only [aff1Sol, aff1D, aff1X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp

end Aff1Witness

end LieSystem
