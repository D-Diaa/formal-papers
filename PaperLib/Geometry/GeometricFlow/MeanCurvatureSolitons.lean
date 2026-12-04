/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlow.MeanCurvatureFlows
public import PaperLib.Geometry.Riemannian.SelfShrinker
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Self-Similar Mean Curvature Flow Solitons

Euclidean self-shrinkers, self-expanders, and translating solitons for mean curvature flow
under standard Lean axioms, together with their induced normal-velocity flows, the exact
scaling bridge to `TauCeti.Manifold.IsSelfShrinker`, and non-degenerate geometric witnesses
(round sphere self-shrinker of radius `√(2 n)`, linear isometric subspace self-expanders,
round-sphere self-expander negative witness, and the Grim Reaper translating soliton).

## Main declarations

* `CurvatureFlows.IsSelfShrinkerImmersion`, `CurvatureFlows.IsSelfExpanderImmersion`,
  `CurvatureFlows.IsTranslatingSolitonImmersion` and their `_iff` characterizations.
* `CurvatureFlows.isSelfShrinker_iff_isSelfShrinkerImmersion_sqrt_two_smul`: exact `√2`
  scaling equivalence with `TauCeti.Manifold.IsSelfShrinker`.
* `CurvatureFlows.isNormalRescaledMeanCurvatureFlowOn_const_time_iff`: stationary rescaled
  MCF solutions are precisely self-shrinkers.
* `CurvatureFlows.IsSelfShrinkerImmersion.isNormalMeanCurvatureFlowOn_sqrt_one_sub`,
  `CurvatureFlows.IsSelfExpanderImmersion.isNormalMeanCurvatureFlowOn_sqrt_one_add`,
  `CurvatureFlows.IsTranslatingSolitonImmersion.isNormalMeanCurvatureFlowOn_add_smul`.
* `CurvatureFlows.isSelfShrinkerImmersion_sphere_sqrt_two_mul`,
  `CurvatureFlows.isSelfExpanderImmersion_linearIsometry`,
  `CurvatureFlows.not_isSelfExpanderImmersion_sphere_radius`,
  `CurvatureFlows.grimReaper`, `CurvatureFlows.grimReaper_graph_eq`,
  `CurvatureFlows.euclideanMeanCurvature_grimReaper`,
  `CurvatureFlows.isTranslatingSolitonImmersion_grimReaper`,
  `CurvatureFlows.isNormalMeanCurvatureFlowOn_grimReaper_translate`,
  `CurvatureFlows.isSmoothMeanCurvatureFlowOn_grimReaperFlow`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace PaperLib.CurvatureFlows

private lemma starProjection_orth_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K₁ K₂ : Submodule ℝ E} (h : K₁ = K₂) (v : E) :
    K₁ᗮ.starProjection v = K₂ᗮ.starProjection v := by subst h; rfl

private lemma injective_mfderiv_of_inner {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {f : M₁ → M₂} {x : M₁}
    (hi : ∀ u v : TangentSpace I₁ x,
      inner ℝ (mfderiv I₁ I₂ f x u) (mfderiv I₁ I₂ f x v) = inner ℝ u v) :
    Function.Injective (mfderiv I₁ I₂ f x) := fun u v huv ↦ by
  have h0 : inner ℝ (u - v) (u - v) = 0 := by rw [← hi, map_sub, huv, sub_self, inner_zero_left]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

section MvfHelpers
variable {E_N H_N N E : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [TopologicalSpace H_N]
  {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N] [ChartedSpace H_N N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma injective_mfderiv_iff_mvfderiv {f : N → E} {x : N} :
    Function.Injective (mfderiv I_N 𝓘(ℝ, E) f x) ↔ Function.Injective (mvfderiv I_N f x) :=
  ⟨fun h ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).injective.comp h,
    fun h _ _ huv ↦ h (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)) huv)⟩

private lemma mvfderiv_smul_add {f : N → E} {x : N} (hf : MDifferentiableAt I_N 𝓘(ℝ, E) f x)
    (c : ℝ) (b : E) : mvfderiv I_N (fun y ↦ c • f y + b) x = c • mvfderiv I_N f x := by
  have haff : HasFDerivAt (fun z : E ↦ c • z + b) (c • ContinuousLinearMap.id ℝ E) (f x) :=
    ((hasFDerivAt_id (f x)).const_smul c).add_const b
  ext v; exact DFunLike.congr_fun (haff.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv v

private lemma injective_mvfderiv_smul_add {f : N → E} {x : N}
    (hf : MDifferentiableAt I_N 𝓘(ℝ, E) f x) (hinj : Function.Injective (mvfderiv I_N f x))
    {c : ℝ} (hc : c ≠ 0) (b : E) :
    Function.Injective (mvfderiv I_N (fun y ↦ c • f y + b) x) := fun u v huv ↦ by
  rw [mvfderiv_smul_add hf c b] at huv; exact hinj (smul_right_injective E hc huv)

private lemma range_mvfderiv_smul_add {f : N → E} {x : N} (hf : MDifferentiableAt I_N 𝓘(ℝ, E) f x)
    {c : ℝ} (hc : c ≠ 0) (b : E) :
    LinearMap.range (mvfderiv I_N (fun y ↦ c • f y + b) x).toLinearMap =
      LinearMap.range (mvfderiv I_N f x).toLinearMap := by
  ext w
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, mvfderiv_smul_add hf c b, smul_apply]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨c • u, by rw [map_smul, hu]⟩,
    fun ⟨u, hu⟩ ↦ ⟨c⁻¹ • u, by rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hu]⟩⟩

end MvfHelpers

private lemma mvfderiv_real_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {y : ℝ} (hγ : DifferentiableAt ℝ γ y) (v : TangentSpace 𝓘(ℝ, ℝ) y) :
    mvfderiv 𝓘(ℝ, ℝ) γ y v = NormedSpace.fromTangentSpace y v • deriv γ y := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hγ.hasDerivAt.hasFDerivAt.fderiv]; simp

private lemma injective_mvfderiv_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {y : ℝ} (hγ : DifferentiableAt ℝ γ y) (hreg : deriv γ y ≠ 0) :
    Function.Injective (mvfderiv 𝓘(ℝ, ℝ) γ y) := fun a b hab ↦ by
  rw [mvfderiv_real_apply hγ, mvfderiv_real_apply hγ] at hab
  exact (NormedSpace.fromTangentSpace y).injective (smul_left_injective ℝ hreg hab)


section Solitons

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Euclidean self-shrinker** (`t = 1` normalization): `H_{F₀}(x) + (1 / 2) • (F₀ x)^⊥ = 0`. -/
def IsSelfShrinkerImmersion (F₀ : N → E) : Prop :=
  ContMDiff I_N 𝓘(ℝ, E) ∞ F₀ ∧
    (∀ x : N, Function.Injective (mvfderiv I_N F₀ x)) ∧
    ∀ x : N, euclideanMeanCurvature I_N F₀ x + (1 / 2 : ℝ) • positionNormal I_N F₀ x = 0

/-- **Euclidean self-expander**: `H_{F₀}(x) - (1 / 2) • (F₀ x)^⊥ = 0`. -/
def IsSelfExpanderImmersion (F₀ : N → E) : Prop :=
  ContMDiff I_N 𝓘(ℝ, E) ∞ F₀ ∧
    (∀ x : N, Function.Injective (mvfderiv I_N F₀ x)) ∧
    ∀ x : N, euclideanMeanCurvature I_N F₀ x - (1 / 2 : ℝ) • positionNormal I_N F₀ x = 0

/-- **Euclidean translating soliton** with velocity `v : E`: `H_{F₀}(x) = v^⊥`. -/
def IsTranslatingSolitonImmersion (v : E) (F₀ : N → E) : Prop :=
  ContMDiff I_N 𝓘(ℝ, E) ∞ F₀ ∧
    (∀ x : N, Function.Injective (mvfderiv I_N F₀ x)) ∧
    ∀ x : N, euclideanMeanCurvature I_N F₀ x =
      (LinearMap.range (mvfderiv I_N F₀ x).toLinearMap)ᗮ.starProjection v


variable {I_N}

@[grind =]
theorem isSelfShrinkerImmersion_iff {F₀ : N → E} :
    IsSelfShrinkerImmersion I_N F₀ ↔
      ContMDiff I_N 𝓘(ℝ, E) ∞ F₀ ∧ (∀ x : N, Function.Injective (mvfderiv I_N F₀ x)) ∧
        ∀ x : N, euclideanMeanCurvature I_N F₀ x + (1 / 2 : ℝ) • positionNormal I_N F₀ x = 0 :=
  Iff.rfl

@[grind =]
theorem isSelfExpanderImmersion_iff {F₀ : N → E} :
    IsSelfExpanderImmersion I_N F₀ ↔
      ContMDiff I_N 𝓘(ℝ, E) ∞ F₀ ∧ (∀ x : N, Function.Injective (mvfderiv I_N F₀ x)) ∧
        ∀ x : N, euclideanMeanCurvature I_N F₀ x - (1 / 2 : ℝ) • positionNormal I_N F₀ x = 0 :=
  Iff.rfl

@[grind =]
theorem isTranslatingSolitonImmersion_iff {v : E} {F₀ : N → E} :
    IsTranslatingSolitonImmersion I_N v F₀ ↔
      ContMDiff I_N 𝓘(ℝ, E) ∞ F₀ ∧ (∀ x : N, Function.Injective (mvfderiv I_N F₀ x)) ∧
        ∀ x : N, euclideanMeanCurvature I_N F₀ x =
          (LinearMap.range (mvfderiv I_N F₀ x).toLinearMap)ᗮ.starProjection v := Iff.rfl

/-- **Exact bridge to `TauCeti.Manifold.IsSelfShrinker`**: scaling by `√2` converts `H + x^⊥ = 0`
into `H + (1 / 2) • F^⊥ = 0`. -/
theorem isSelfShrinker_iff_isSelfShrinkerImmersion_sqrt_two_smul [I_N.Boundaryless] [T2Space N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
    {x : N → E} (hx : IsIsometricImmersion I_N 𝓘(ℝ, E) ∞ x) :
    TauCeti.Manifold.IsSelfShrinker I_N x ↔
      IsSelfShrinkerImmersion I_N (fun p ↦ Real.sqrt 2 • x p) := by
  have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [TauCeti.Manifold.isSelfShrinker_iff, isSelfShrinkerImmersion_iff]
  have hcont : ContMDiff I_N 𝓘(ℝ, E) ∞ (fun p ↦ Real.sqrt 2 • x p) :=
    (contDiff_const_smul (Real.sqrt 2)).contMDiff.comp hx.contMDiff
  have hinj_x : ∀ y : N, Function.Injective (mvfderiv I_N x y) := fun y ↦
    injective_mfderiv_iff_mvfderiv.mp (injective_mfderiv_of_inner (hx.inner_mfderiv y))
  have hinj : ∀ p : N, Function.Injective (mvfderiv I_N (fun q ↦ Real.sqrt 2 • x q) p) := fun p ↦ by
    simpa using injective_mvfderiv_smul_add (hx.contMDiff.mdifferentiable (by simp) p)
      (hinj_x p) hsq 0
  have hH_all (p : N) : euclideanMeanCurvature I_N (fun q ↦ Real.sqrt 2 • x q) p =
      (Real.sqrt 2)⁻¹ • CovariantDerivative.manifoldMeanCurvature I_N x p := by
    rw [euclideanMeanCurvature_smul I_N hx.contMDiff hinj_x hsq p, euclideanMeanCurvature_apply,
      inducedMeanCurvature_eq_immersionMeanCurvature I_N 𝓘(ℝ, E) hx p,
      immersionMeanCurvature_eq_tensionField (I_N := I_N) (I_M := 𝓘(ℝ, E)) (hx.of_le (by simp)) p,
      fromTangentSpace_tensionField_eq_manifoldMeanCurvature (I := I_N) x p]
  have hpos_all (p : N) : positionNormal I_N (fun q ↦ Real.sqrt 2 • x q) p =
      Real.sqrt 2 • positionNormal I_N x p := by
    have hr := range_mvfderiv_smul_add (hx.contMDiff.mdifferentiable (by simp) p) hsq 0
    simp only [add_zero] at hr
    rw [positionNormal_def, positionNormal_def, starProjection_orth_congr hr, map_smul]
  have hcoeff : (1 / 2 : ℝ) * Real.sqrt 2 = (Real.sqrt 2)⁻¹ := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two; field_simp; linarith
  refine ⟨fun ⟨_, hsh⟩ ↦ ⟨hcont, hinj, fun p ↦ ?_⟩, fun ⟨_, _, hsh⟩ ↦ ⟨hx, fun p ↦ ?_⟩⟩
  · rw [hH_all p, hpos_all p, smul_smul, hcoeff, ← smul_add, hsh p, smul_zero]
  · have hp := hsh p; rw [hH_all p, hpos_all p, smul_smul, hcoeff, ← smul_add] at hp
    exact smul_right_injective E (inv_ne_zero hsq) (by simpa using hp)

/-- **Stationary rescaled MCF solutions are precisely Euclidean self-shrinkers.** -/
theorem isNormalRescaledMeanCurvatureFlowOn_const_time_iff {F₀ : N → E} {s : Set ℝ}
    (hs : s.Nonempty) :
    IsNormalRescaledMeanCurvatureFlowOn I_N (fun _ ↦ F₀) s ↔ IsSelfShrinkerImmersion I_N F₀ := by
  rw [isNormalRescaledMeanCurvatureFlowOn_iff, isSelfShrinkerImmersion_iff]
  constructor
  · rintro ⟨hsm, himm, hfl⟩; obtain ⟨τ₀, hτ₀⟩ := hs
    refine ⟨contMDiffOn_univ.mp <| hsm.comp
        ((contMDiff_const (c := τ₀)).prodMk contMDiff_id).contMDiffOn fun x _ ↦
          ⟨hτ₀, Set.mem_univ x⟩,
      himm τ₀ hτ₀, fun x ↦ ?_⟩
    obtain ⟨v, hv, hproj⟩ := hfl τ₀ hτ₀ x
    rw [hv.unique (hasDerivAt_const τ₀ (F₀ x)), map_zero] at hproj; exact hproj.symm
  · rintro ⟨hF₀, hinj, hsh⟩
    exact ⟨(hF₀.comp contMDiff_snd).contMDiffOn, fun _ _ ↦ hinj, fun τ _ x ↦
      ⟨0, hasDerivAt_const τ (F₀ x), by rw [map_zero, hsh x]⟩⟩

/-- **Self-shrinkers generate shrinking MCF on `(-∞, 1)`**: `F(t, x) = √(1 - t) • F₀(x)`. -/
theorem IsSelfShrinkerImmersion.isNormalMeanCurvatureFlowOn_sqrt_one_sub
    [I_N.Boundaryless] [T2Space N] {F₀ : N → E} (hF₀ : IsSelfShrinkerImmersion I_N F₀) :
    IsNormalMeanCurvatureFlowOn I_N (fun t x ↦ Real.sqrt (1 - t) • F₀ x) (Set.Iio 1) := by
  rw [isNormalMeanCurvatureFlowOn_iff]
  obtain ⟨hsm, hinj, hsh⟩ := hF₀
  have hsqrt_sm : ContMDiffOn (𝓘(ℝ).prod I_N) 𝓘(ℝ) ∞
      (fun p : ℝ × N ↦ Real.sqrt (1 - p.1)) (Set.Iio 1 ×ˢ Set.univ) := fun p hp ↦
    (((contDiffAt_const.sub contDiffAt_id).sqrt (sub_pos.mpr hp.1).ne').contMDiffAt.comp p
      contMDiffAt_fst).contMDiffWithinAt
  refine ⟨hsqrt_sm.smul (hsm.comp contMDiff_snd).contMDiffOn,
    fun t ht x ↦ by
      simpa using injective_mvfderiv_smul_add (hsm.mdifferentiable (by simp) x) (hinj x)
        (Real.sqrt_pos.mpr (sub_pos.mpr ht)).ne' 0,
    fun t ht x ↦ ?_⟩
  have hpos : 0 < 1 - t := sub_pos.mpr ht
  have hr : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨((-1 : ℝ) / (2 * Real.sqrt (1 - t))) • F₀ x,
    ((((hasDerivAt_id t).const_sub 1).sqrt hpos.ne').smul_const (F₀ x)), ?_⟩
  have hrg := range_mvfderiv_smul_add (hsm.mdifferentiable (by simp) x) hr 0
  simp only [add_zero] at hrg
  rw [starProjection_orth_congr hrg, euclideanMeanCurvature_smul I_N hsm hinj hr x, map_smul,
    ← positionNormal_def, eq_neg_of_add_eq_zero_left (hsh x), smul_neg, smul_smul, ← neg_smul]
  congr 1; ring

/-- **Self-expanders generate expanding MCF on `(-1, ∞)`**: `F(t, x) = √(1 + t) • F₀(x)`. -/
theorem IsSelfExpanderImmersion.isNormalMeanCurvatureFlowOn_sqrt_one_add
    [I_N.Boundaryless] [T2Space N] {F₀ : N → E} (hF₀ : IsSelfExpanderImmersion I_N F₀) :
    IsNormalMeanCurvatureFlowOn I_N (fun t x ↦ Real.sqrt (1 + t) • F₀ x) (Set.Ioi (-1)) := by
  rw [isNormalMeanCurvatureFlowOn_iff]
  obtain ⟨hsm, hinj, hexp⟩ := hF₀
  have hsqrt_sm : ContMDiffOn (𝓘(ℝ).prod I_N) 𝓘(ℝ) ∞
      (fun p : ℝ × N ↦ Real.sqrt (1 + p.1)) (Set.Ioi (-1) ×ˢ Set.univ) := fun p hp ↦ by
    have hpos : 0 < 1 + p.1 := by linarith [Set.mem_Ioi.mp hp.1]
    exact (((contDiffAt_const.add contDiffAt_id).sqrt hpos.ne').contMDiffAt.comp p
      contMDiffAt_fst).contMDiffWithinAt
  refine ⟨hsqrt_sm.smul (hsm.comp contMDiff_snd).contMDiffOn,
    fun t ht x ↦ by
      simpa using injective_mvfderiv_smul_add (hsm.mdifferentiable (by simp) x) (hinj x)
        (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp ht])).ne' 0,
    fun t ht x ↦ ?_⟩
  have hpos : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
  have hr : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨((1 : ℝ) / (2 * Real.sqrt (1 + t))) • F₀ x,
    ((((hasDerivAt_id t).const_add 1).sqrt hpos.ne').smul_const (F₀ x)), ?_⟩
  have hrg := range_mvfderiv_smul_add (hsm.mdifferentiable (by simp) x) hr 0
  simp only [add_zero] at hrg
  rw [starProjection_orth_congr hrg, euclideanMeanCurvature_smul I_N hsm hinj hr x, map_smul,
    ← positionNormal_def, sub_eq_zero.mp (hexp x), smul_smul]
  congr 1; ring

/-- **Translating solitons generate translating MCF on `ℝ`**: `F(t, x) = F₀(x) + t • v`. -/
theorem IsTranslatingSolitonImmersion.isNormalMeanCurvatureFlowOn_add_smul
    [I_N.Boundaryless] [T2Space N] {v : E} {F₀ : N → E}
    (hF₀ : IsTranslatingSolitonImmersion I_N v F₀) :
    IsNormalMeanCurvatureFlowOn I_N (fun t x ↦ F₀ x + t • v) Set.univ := by
  rw [isNormalMeanCurvatureFlowOn_iff]
  obtain ⟨hsm, hinj, htr⟩ := hF₀
  have hvel : ContMDiff (𝓘(ℝ).prod I_N) 𝓘(ℝ, E) ∞ (fun p : ℝ × N ↦ p.1 • v) :=
    (contDiff_id.smul contDiff_const).contMDiff.comp contMDiff_fst
  refine ⟨((hsm.comp contMDiff_snd).add hvel).contMDiffOn, fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩
  · simpa using injective_mvfderiv_smul_add (hsm.mdifferentiable (by simp) x) (hinj x)
      one_ne_zero (t • v)
  · refine ⟨v, (((hasDerivAt_id t).smul_const v).const_add (F₀ x)).congr_deriv (one_smul ℝ v), ?_⟩
    have hrg := range_mvfderiv_smul_add (hsm.mdifferentiable (by simp) x) one_ne_zero (t • v)
    have hH := euclideanMeanCurvature_smul_add I_N hsm hinj one_ne_zero (t • v) x
    simp only [one_smul, inv_one] at hrg hH
    rw [starProjection_orth_congr hrg, hH, htr x]


end Solitons

/-! ### Non-Degenerate Soliton Witnesses -/

section SolitonWitnesses

private lemma isIsometricImmersion_sphere_coe {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n + 1)] :
    IsIsometricImmersion (𝓡 n) 𝓘(ℝ, E) ∞ ((↑) : Metric.sphere (0 : E) 1 → E) :=
  (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr
    ⟨contMDiff_coe_sphere, fun q v w ↦ (inner_tangentSpace_sphere (E := E) (n := n) q v w).symm⟩

private lemma injective_mvfderiv_sphere_smul {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n + 1)] {r : ℝ} (hr : r ≠ 0) (p : Metric.sphere (0 : E) 1) :
    Function.Injective (mvfderiv (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ r • (q : E)) p) := by
  have hiso := isIsometricImmersion_sphere_coe (n := n) (E := E)
  simpa using injective_mvfderiv_smul_add (hiso.contMDiff.mdifferentiable (by simp) p)
    (injective_mfderiv_iff_mvfderiv.mp (injective_mfderiv_of_inner (hiso.inner_mfderiv p))) hr 0


/-- **Positive witness 2 (Self-shrinking round sphere of radius `√(2 n)`)**. -/
theorem isSelfShrinkerImmersion_sphere_sqrt_two_mul {n : ℕ} (hn : 1 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n + 1)] :
    IsSelfShrinkerImmersion (𝓡 n)
      (fun p : Metric.sphere (0 : E) 1 ↦ Real.sqrt (2 * (n : ℝ)) • (p : E)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hr : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr h2n_pos
  have hiso := isIsometricImmersion_sphere_coe (n := n) (E := E)
  rw [isSelfShrinkerImmersion_iff]
  refine ⟨(contDiff_const_smul (Real.sqrt (2 * (n : ℝ)))).contMDiff.comp contMDiff_coe_sphere,
    fun p ↦ injective_mvfderiv_sphere_smul hr.ne' p, fun p ↦ ?_⟩
  rw [euclideanMeanCurvature_sphere_radius hr p]
  have hpos : positionNormal (𝓡 n)
      (fun q : Metric.sphere (0 : E) 1 ↦ Real.sqrt (2 * (n : ℝ)) • (q : E)) p =
      Real.sqrt (2 * (n : ℝ)) • (p : E) := by
    have hrg := range_mvfderiv_smul_add (hiso.contMDiff.mdifferentiable (by simp) p) hr.ne' 0
    simp only [add_zero] at hrg
    rw [positionNormal_def, starProjection_orth_congr hrg]
    refine Submodule.starProjection_eq_self_iff.mpr ?_
    rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    rw [real_inner_smul_right, real_inner_comm]
    change Real.sqrt (2 * (n : ℝ)) * inner ℝ (p : E) (mvfderiv (𝓡 n) Subtype.val p v) = 0
    rw [inner_coe_mvfderiv_subtypeVal_sphere (E := E) (n := n) p v, mul_zero]
  rw [hpos, smul_smul, ← add_smul]
  have hsq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt h2n_pos.le
  rw [show -((n : ℝ) / Real.sqrt (2 * (n : ℝ))) + 1 / 2 * Real.sqrt (2 * (n : ℝ)) = 0 by
    field_simp; rw [mul_comm (n : ℝ) 2]; linarith, zero_smul]

/-- **Positive self-expander witness (Linear isometric subspaces through the origin)**:
any linear isometry `L : E_N →ₗᵢ[ℝ] E` between finite-dimensional real inner product spaces
(in particular every hyperplane `ℝⁿ ↪ ℝⁿ⁺¹` through the origin) is a Euclidean self-expander
immersion, since `H_L = 0` and `(L p)^⊥ = 0`. -/
theorem isSelfExpanderImmersion_linearIsometry
    {E_N : Type*} [NormedAddCommGroup E_N] [InnerProductSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E_N →ₗᵢ[ℝ] E) :
    IsSelfExpanderImmersion 𝓘(ℝ, E_N) L := by
  have hL_sm : ContMDiff 𝓘(ℝ, E_N) 𝓘(ℝ, E) ∞ L := L.toContinuousLinearMap.contDiff.contMDiff
  have hmvf (p : E_N) (v : TangentSpace 𝓘(ℝ, E_N) p) :
      mvfderiv 𝓘(ℝ, E_N) L p v = L (NormedSpace.fromTangentSpace p v) := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (⇑L.toContinuousLinearMap) p (NormedSpace.fromTangentSpace p v) = _
    rw [L.toContinuousLinearMap.fderiv]; rfl
  have hinj (p : E_N) : Function.Injective (mvfderiv 𝓘(ℝ, E_N) L p) := fun u v huv ↦ by
    rw [hmvf p u, hmvf p v] at huv
    exact (NormedSpace.fromTangentSpace p).injective (L.injective huv)
  have hiso : IsIsometricImmersion 𝓘(ℝ, E_N) 𝓘(ℝ, E) ∞ L :=
    (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr ⟨hL_sm, fun p u v ↦ by
      change inner ℝ (mvfderiv 𝓘(ℝ, E_N) L p u) (mvfderiv 𝓘(ℝ, E_N) L p v) =
        inner ℝ (NormedSpace.fromTangentSpace p u) (NormedSpace.fromTangentSpace p v)
      rw [hmvf p u, hmvf p v, L.inner_map_map]⟩
  refine ⟨hL_sm, hinj, fun p ↦ ?_⟩
  have hH : euclideanMeanCurvature 𝓘(ℝ, E_N) L p = 0 := by
    rw [euclideanMeanCurvature_apply,
      inducedMeanCurvature_eq_immersionMeanCurvature 𝓘(ℝ, E_N) 𝓘(ℝ, E) hiso p,
      immersionMeanCurvature_eq_tensionField (I_N := 𝓘(ℝ, E_N)) (I_M := 𝓘(ℝ, E))
        (hiso.of_le (by simp)) p,
      fromTangentSpace_tensionField_eq_manifoldMeanCurvature (I := 𝓘(ℝ, E_N)) L p,
      CovariantDerivative.manifoldMeanCurvature_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    let u : TangentSpace 𝓘(ℝ, E_N) p := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E_N) p) k
    let V : Π y : E_N, TangentSpace 𝓘(ℝ, E_N) y := fun _ ↦ NormedSpace.fromTangentSpace p u
    have hV_diff : DifferentiableAt ℝ V p := differentiableAt_const _
    have hV_md : MDiffAt (T% V) p :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr hV_diff
    have hlc : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E_N) E_N V p u = 0 := by
      have hconn := leviCivitaConnection_eq_fderiv_model_space (V := V) hV_diff
        (NormedSpace.fromTangentSpace p u)
      rw [fderiv_const_apply, zero_apply] at hconn
      apply (tangentSpaceCastModel 𝓘(ℝ, E_N) p).injective
      simpa only [map_zero, NormedSpace.fromTangentSpace,
        ContinuousLinearEquiv.symm_apply_apply] using hconn
    have hconst : (fun y : E_N ↦ mvfderiv 𝓘(ℝ, E_N) L y (V y)) =
        fun _ ↦ L (NormedSpace.fromTangentSpace p u) :=
      funext fun y ↦ by rw [hmvf y (V y)]; rfl
    change CovariantDerivative.manifoldSecondFundamentalForm 𝓘(ℝ, E_N) L p u (V p) = 0
    rw [CovariantDerivative.manifoldSecondFundamentalForm_apply_of_mdifferentiableAt
        (hL_sm.of_le (by simp)).contMDiffAt u hV_md,
      hconst, mvfderiv_const, hlc, map_zero, zero_apply, sub_zero]
  have hmem : L p ∈ LinearMap.range (mvfderiv 𝓘(ℝ, E_N) L p).toLinearMap := by
    refine ⟨(NormedSpace.fromTangentSpace p).symm p, ?_⟩
    change mvfderiv 𝓘(ℝ, E_N) L p ((NormedSpace.fromTangentSpace p).symm p) = L p
    rw [hmvf, ContinuousLinearEquiv.apply_symm_apply]
  rw [hH, positionNormal_def, Submodule.starProjection_orthogonal_apply_eq_zero hmem,
    smul_zero, sub_zero]

/-- **Negative self-expander witness (Round spheres fail `IsSelfExpanderImmersion`)**:
for any `n ≥ 1`, `dim E = n + 1`, and radius `r > 0`, the round sphere `p ↦ r • p` fails
`IsSelfExpanderImmersion`, since `H = -(n / r) • p` points inward while
`(1 / 2) • F^⊥ = (r / 2) • p` points outward. -/
theorem not_isSelfExpanderImmersion_sphere_radius {n : ℕ} (hn : 1 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n + 1)] {r : ℝ} (hr : 0 < r) :
    ¬ IsSelfExpanderImmersion (𝓡 n) (fun p : Metric.sphere (0 : E) 1 ↦ r • (p : E)) := by
  intro hexp
  have : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  obtain ⟨e, he⟩ := exists_norm_eq (E := E) zero_le_one
  let p : Metric.sphere (0 : E) 1 := ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
  have heq := hexp.2.2 p
  have hiso := isIsometricImmersion_sphere_coe (n := n) (E := E)
  have hpos : positionNormal (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ r • (q : E)) p =
      r • (p : E) := by
    have hrg := range_mvfderiv_smul_add (hiso.contMDiff.mdifferentiable (by simp) p) hr.ne' 0
    simp only [add_zero] at hrg
    rw [positionNormal_def, starProjection_orth_congr hrg]
    refine Submodule.starProjection_eq_self_iff.mpr ?_
    rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    rw [real_inner_smul_right, real_inner_comm]
    change r * inner ℝ (p : E) (mvfderiv (𝓡 n) Subtype.val p v) = 0
    rw [inner_coe_mvfderiv_subtypeVal_sphere (E := E) (n := n) p v, mul_zero]
  rw [euclideanMeanCurvature_sphere_radius hr p, hpos, smul_smul, ← sub_smul] at heq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoeff : -((n : ℝ) / r) - 1 / 2 * r ≠ 0 := by
    have : 0 < (n : ℝ) / r + 1 / 2 * r := by positivity
    linarith
  have he0 : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he; exact zero_ne_one he
  exact smul_ne_zero hcoeff he0 heq

/-- **Grim Reaper curve** `u ↦ (arctan u, (1 / 2) log(1 + u²))`, tracing `y = -log(cos x)`. -/
def grimReaper (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.arctan u • EuclideanSpace.single (0 : Fin 2) 1 +
    ((1 / 2 : ℝ) * Real.log (1 + u ^ 2)) • EuclideanSpace.single (1 : Fin 2) 1

theorem grimReaper_def :
    grimReaper = fun u : ℝ ↦
      Real.arctan u • EuclideanSpace.single (0 : Fin 2) 1 +
        ((1 / 2 : ℝ) * Real.log (1 + u ^ 2)) • EuclideanSpace.single (1 : Fin 2) 1 := by rfl

@[simp, grind =]
theorem grimReaper_apply (u : ℝ) :
    grimReaper u = Real.arctan u • EuclideanSpace.single (0 : Fin 2) 1 +
      ((1 / 2 : ℝ) * Real.log (1 + u ^ 2)) • EuclideanSpace.single (1 : Fin 2) 1 := by rfl

/-- The Grim Reaper curve lies on the exact graph `y = -log(cos x)`. -/
theorem grimReaper_graph_eq (u : ℝ) :
    grimReaper u 1 = -Real.log (Real.cos (grimReaper u 0)) := by
  simp only [grimReaper_apply, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
    PiLp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_ne_one, smul_eq_mul, mul_zero,
    mul_one, zero_add, add_zero]
  rw [Real.cos_arctan, Real.log_div one_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne',
    Real.log_one, zero_sub, neg_neg, Real.log_sqrt (by positivity)]; ring

private lemma hasDerivAt_grimReaper (u : ℝ) :
    HasDerivAt grimReaper ((1 + u ^ 2)⁻¹ •
      (EuclideanSpace.single (0 : Fin 2) 1 + u • EuclideanSpace.single (1 : Fin 2) 1)) u := by
  have hx : HasDerivAt Real.arctan (1 + u ^ 2)⁻¹ u := by
    simpa [one_div] using Real.hasDerivAt_arctan u
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * u) u :=
    ((hasDerivAt_pow 2 u).const_add (1 : ℝ)).congr_deriv (by ring)
  have hy : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + s ^ 2))
      (u * (1 + u ^ 2)⁻¹) u :=
    ((h1.log (by positivity)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  exact ((hx.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hy.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_deriv
      (by rw [smul_add, smul_smul, mul_comm])

private lemma hasDerivAt_deriv_grimReaper (u : ℝ) :
    HasDerivAt (deriv grimReaper)
      ((-2 * u / (1 + u ^ 2) ^ 2) • EuclideanSpace.single (0 : Fin 2) 1 +
        ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) • EuclideanSpace.single (1 : Fin 2) 1) u := by
  have hfun : deriv grimReaper = fun s : ℝ ↦
      (1 + s ^ 2)⁻¹ • EuclideanSpace.single (0 : Fin 2) 1 +
        (s / (1 + s ^ 2)) • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext s i; rw [(hasDerivAt_grimReaper s).deriv]; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
  rw [hfun]
  have hden : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
  have h0 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * u) u :=
    ((hasDerivAt_pow 2 u).const_add (1 : ℝ)).congr_deriv (by ring)
  exact (((h0.inv hden).congr_deriv (by ring)).smul_const _).add
    ((((hasDerivAt_id u).div h0 hden).congr_deriv (by dsimp only [id]; ring)).smul_const _)

private lemma contDiff_grimReaper : ContDiff ℝ ∞ grimReaper :=
  (Real.contDiff_arctan.smul contDiff_const).add
    ((contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).log
      fun _ ↦ by positivity)).smul contDiff_const)

private lemma deriv_grimReaper_ne_zero (s : ℝ) : deriv grimReaper s ≠ 0 := fun h0 ↦ by
  have hs := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) h0) 0
  rw [(hasDerivAt_grimReaper s).deriv] at hs
  simp only [PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one, smul_eq_mul, mul_zero, add_zero, mul_one,
    PiLp.zero_apply] at hs
  exact (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + s ^ 2)).ne' hs

private lemma grimReaper_normal_orth (u : ℝ) :
    ((-u) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) 1) ∈
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        u • EuclideanSpace.single (1 : Fin 2) 1})ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [EuclideanSpace.single, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]

/-- Exact mean curvature vector of the Grim Reaper curve: `H(u) = (1 + u²)⁻¹ • (-u, 1)`. -/
theorem euclideanMeanCurvature_grimReaper (u : ℝ) :
    euclideanMeanCurvature 𝓘(ℝ, ℝ) grimReaper u =
      (1 + u ^ 2)⁻¹ •
        ((-u) • EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1) := by
  let tvec : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single (0 : Fin 2) 1 + u • EuclideanSpace.single (1 : Fin 2) 1
  let nvec : EuclideanSpace ℝ (Fin 2) :=
    (-u) • EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1
  rw [euclideanMeanCurvature_curve contDiff_grimReaper deriv_grimReaper_ne_zero u,
    (hasDerivAt_grimReaper u).deriv, (hasDerivAt_deriv_grimReaper u).deriv]
  have hden : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have hnorm_sq : ‖(1 + u ^ 2)⁻¹ • tvec‖ ^ 2 = (1 + u ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden), mul_pow,
      EuclideanSpace.norm_sq_eq]
    simp [tvec, EuclideanSpace.single, Fin.sum_univ_two]; field_simp
  have hdecomp :
      (-2 * u / (1 + u ^ 2) ^ 2) • EuclideanSpace.single (0 : Fin 2) 1 +
        ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) • EuclideanSpace.single (1 : Fin 2) 1 =
      (-u / (1 + u ^ 2) ^ 2) • tvec + ((1 + u ^ 2) ^ 2)⁻¹ • nvec := by
    ext i; fin_cases i <;> simp [tvec, nvec, EuclideanSpace.single] <;> ring
  rw [hnorm_sq, inv_inv,
    starProjection_orth_congr
      (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_pos.mpr hden).ne') _),
    hdecomp, map_add, map_smul, map_smul,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span (Set.mem_singleton _))),
    smul_zero, zero_add, Submodule.starProjection_eq_self_iff.mpr (grimReaper_normal_orth u),
    smul_smul]
  congr 1; field_simp

/-- **Positive witness 3 (Grim Reaper translating soliton)** with velocity `e₁ = (0, 1)`. -/
theorem isTranslatingSolitonImmersion_grimReaper :
    IsTranslatingSolitonImmersion 𝓘(ℝ, ℝ) (EuclideanSpace.single (1 : Fin 2) 1) grimReaper := by
  refine ⟨contDiff_grimReaper.contMDiff,
    fun u ↦ injective_mvfderiv_real (hasDerivAt_grimReaper u).differentiableAt
      (deriv_grimReaper_ne_zero u),
    fun u ↦ ?_⟩
  let tvec : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single (0 : Fin 2) 1 + u • EuclideanSpace.single (1 : Fin 2) 1
  let nvec : EuclideanSpace ℝ (Fin 2) :=
    (-u) • EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1
  have hden : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have hrange : LinearMap.range (mvfderiv 𝓘(ℝ, ℝ) grimReaper u).toLinearMap =
      Submodule.span ℝ {tvec} := by
    ext z; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Submodule.mem_span_singleton]
    simp_rw [mvfderiv_real_apply (hasDerivAt_grimReaper u).differentiableAt,
      (hasDerivAt_grimReaper u).deriv, smul_smul]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨NormedSpace.fromTangentSpace u a * (1 + u ^ 2)⁻¹, ha⟩,
      fun ⟨c, hc⟩ ↦ ⟨(NormedSpace.fromTangentSpace u).symm (c * (1 + u ^ 2)), by
        rw [ContinuousLinearEquiv.apply_symm_apply, mul_assoc, mul_inv_cancel₀ hden.ne', mul_one]
        exact hc⟩⟩
  have hdecomp : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) =
      (u / (1 + u ^ 2)) • tvec + (1 + u ^ 2)⁻¹ • nvec := by
    ext i; fin_cases i <;> simp [tvec, nvec, EuclideanSpace.single] <;> field_simp <;> ring
  have hproj : (LinearMap.range (mvfderiv 𝓘(ℝ, ℝ) grimReaper u).toLinearMap)ᗮ.starProjection
      (EuclideanSpace.single (1 : Fin 2) 1) = (1 + u ^ 2)⁻¹ • nvec := by
    rw [starProjection_orth_congr hrange, hdecomp, map_add, map_smul, map_smul,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr
        (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span (Set.mem_singleton _))),
      smul_zero, zero_add, Submodule.starProjection_eq_self_iff.mpr (grimReaper_normal_orth u)]
  rw [euclideanMeanCurvature_grimReaper u, hproj]

/-- **Grim Reaper translating normal-velocity MCF on `ℝ`.** -/
theorem isNormalMeanCurvatureFlowOn_grimReaper_translate :
    IsNormalMeanCurvatureFlowOn 𝓘(ℝ, ℝ)
      (fun t u ↦ grimReaper u + t • EuclideanSpace.single (1 : Fin 2) 1) Set.univ :=
  isTranslatingSolitonImmersion_grimReaper.isNormalMeanCurvatureFlowOn_add_smul

/-- **Positive witness 4 (Parametrized Grim Reaper smooth MCF on `ℝ`)**:
`γ(t, u) = grimReaper(e^{-t} u) + t • e₁` solves `∂_t γ = H_γ` on `ℝ`. -/
theorem isSmoothMeanCurvatureFlowOn_grimReaperFlow :
    IsSmoothMeanCurvatureFlowOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun t u ↦ grimReaper (Real.exp (-t) * u) + t • EuclideanSpace.single (1 : Fin 2) 1)
      Set.univ := by
  rw [isSmoothMeanCurvatureFlowOn_euclidean_iff]
  have harg : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ ↦ Real.exp (-p.1) * p.2) :=
    ((Real.contDiff_exp.comp contDiff_neg).contMDiff.comp contMDiff_fst).mul contMDiff_snd
  have hvel : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun p : ℝ × ℝ ↦ p.1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
    (contDiff_id.smul contDiff_const).contMDiff.comp contMDiff_fst
  have hd_slice (t s : ℝ) :
      HasDerivAt (fun r : ℝ ↦ grimReaper (Real.exp (-t) * r) +
          t • EuclideanSpace.single (1 : Fin 2) 1)
        (Real.exp (-t) • deriv grimReaper (Real.exp (-t) * s)) s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ Real.exp (-t) * r) (Real.exp (-t)) s := by
      simpa using (hasDerivAt_id s).const_mul (Real.exp (-t))
    have hcomp := ((hasDerivAt_grimReaper (Real.exp (-t) * s)).scomp s hlin).add_const
      (t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    rw [(hasDerivAt_grimReaper (Real.exp (-t) * s)).deriv]; exact hcomp
  refine ⟨((contDiff_grimReaper.contMDiff.comp harg).add hvel).contMDiffOn,
    fun t _ u ↦ injective_mvfderiv_real (hd_slice t u).differentiableAt (by
      rw [(hd_slice t u).deriv]
      exact smul_ne_zero (Real.exp_pos _).ne' (deriv_grimReaper_ne_zero _)),
    fun t _ u ↦ ?_⟩
  let c : ℝ := Real.exp (-t)
  have hc : 0 < c := Real.exp_pos (-t)
  have h1 : ContDiff ℝ ∞
      (fun s : ℝ ↦ grimReaper (c * s) + t • EuclideanSpace.single (1 : Fin 2) 1) :=
    (contDiff_grimReaper.comp (contDiff_const.mul contDiff_id)).add contDiff_const
  have hd2 : HasDerivAt (deriv fun r ↦ grimReaper (c * r) +
        t • EuclideanSpace.single (1 : Fin 2) 1)
      (c ^ 2 • deriv (deriv grimReaper) (c * u)) u := by
    rw [show (deriv fun r ↦ grimReaper (c * r) + t • EuclideanSpace.single (1 : Fin 2) 1) =
        fun s ↦ c • deriv grimReaper (c * s) from funext fun s ↦ (hd_slice t s).deriv]
    have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c u := by simpa using (hasDerivAt_id u).const_mul c
    have hcomp := ((hasDerivAt_deriv_grimReaper (c * u)).scomp u hlin).const_smul c
    rw [(hasDerivAt_deriv_grimReaper (c * u)).deriv, sq, mul_smul]; exact hcomp
  have hreg : ∀ s, deriv (fun r ↦ grimReaper (c * r) +
      t • EuclideanSpace.single (1 : Fin 2) 1) s ≠ 0 :=
    fun s ↦ by rw [(hd_slice t s).deriv]; exact smul_ne_zero hc.ne' (deriv_grimReaper_ne_zero _)
  rw [euclideanMeanCurvature_curve h1 hreg u, (hd_slice t u).deriv, hd2.deriv,
    norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow, mul_inv,
    starProjection_orth_congr (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc.ne') _),
    map_smul, smul_smul,
    show (c ^ 2)⁻¹ * (‖deriv grimReaper (c * u)‖ ^ 2)⁻¹ * c ^ 2 =
      (‖deriv grimReaper (c * u)‖ ^ 2)⁻¹ by field_simp,
    ← euclideanMeanCurvature_curve contDiff_grimReaper deriv_grimReaper_ne_zero (c * u),
    euclideanMeanCurvature_grimReaper (c * u)]
  have hdt_arg : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ) * u) (-(c * u)) t := by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-c) t := by
      simpa [c] using (hasDerivAt_neg t).exp
    simpa [neg_mul] using hexp.mul_const u
  have hdt_vel : HasDerivAt (fun τ : ℝ ↦ τ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) 1) t := by
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  refine (((hasDerivAt_grimReaper (c * u)).scomp t hdt_arg).add hdt_vel).congr_deriv ?_
  ext i; fin_cases i
  · simp [EuclideanSpace.single]; field_simp
  · simp [EuclideanSpace.single]; field_simp; ring


end SolitonWitnesses

end PaperLib.CurvatureFlows
