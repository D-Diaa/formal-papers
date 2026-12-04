/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.HermitianForm
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Projectivization.ProjectiveLine
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian

import PaperLib.Geometry.HermitianManifold.GauduchonExistence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.Geometry.Symplectic.Darboux.Basis
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Smooth Hermitian Metrics, Wirtinger Volume, Non-Kähler Metric Classes, and Gauduchon's Theorem

Develops the manifold-level metric/form dictionary and non-Kähler special Hermitian hierarchy on
smooth complex manifolds modelled without boundary on a complex normed space `E`:

1. **Smooth Hermitian metrics and the fundamental `2`-form bijection**: `IsHermitianTangentMetric`,
   bundled `HermitianMetric`, construction of the smooth `2`-form `ω_g(u, v) = g(J u, v)`
   (`IsHermitianTangentMetric.fundamentalForm`), mutually inverse equivalence
   `hermitianFormEquivMetric`, conformal rescaling compatibility, and the canonical Levi-Civita
   connection `SmoothTwoForm.IsHermitian.leviCivitaConnection` of a Hermitian `2`-form.
2. **Partition-of-unity existence and Wirtinger's volume identity**: every `σ`-compact Hausdorff
   finite-dimensional smooth complex manifold admits a smooth Hermitian metric and Hermitian
   fundamental `2`-form (`exists_isHermitianTangentMetric`, `nonempty_hermitianMetric`,
   `exists_isHermitian_smoothTwoForm`), and `(σ.volumeForm n).1 = riemannianVolumeForm o` holds
   identically (`SmoothTwoForm.IsHermitian.volumeForm_eq_riemannianVolumeForm`).
3. **Non-Kähler special Hermitian metric classes**: balanced (`SmoothTwoForm.IsBalanced`), strong
   Kähler with torsion / pluriclosed (`SmoothTwoForm.IsSKT`), astheno-Kähler
   (`SmoothTwoForm.IsAsthenoKahler`), locally conformally Kähler (`SmoothTwoForm.IsLCKWith`),
   Vaisman (`SmoothTwoForm.IsVaismanWith`), `∂∂̄` characterization of Gauduchon forms, hierarchy
   implications `IsKahler → IsBalanced → IsGauduchon → IsHermitian`, low-dimensional coincidences
   (`n = 1, 2, 3`), conformal covariance of LCK forms, and exact-Lee-form conformal Kähler
   equivalence.
4. **Gauduchon's conformal metric theorem**: unconditional proof under standard Lean axioms
   (`propext`, `Classical.choice`, `Quot.sound`) of `gauduchon_conformal_form_exists` and its
   ergonomic interfaces (`IsHermitian.exists_conformal_gauduchon`,
   `IsHermitian.conformal_gauduchon_unique_up_to_const`,
   `HermitianMetric.exists_conformal_gauduchon`),
   together with the dimension-`1` base case and hypothesis-sharpness counterexample to uniqueness
   in dimension `1` on the compact connected projective line `ℙ ℂ (Fin 2 → ℂ)`.

## Main declarations

- `HermitianManifold.IsHermitianTangentMetric`, `HermitianManifold.HermitianMetric`,
  `HermitianManifold.IsHermitianTangentMetric.fundamentalForm`,
  `HermitianManifold.hermitianFormEquivMetric`,
  `TauCeti.SmoothTwoForm.IsHermitian.leviCivitaConnection`.
- `HermitianManifold.exists_isHermitianTangentMetric`, `HermitianManifold.nonempty_hermitianMetric`,
  `HermitianManifold.exists_isHermitian_smoothTwoForm`,
  `TauCeti.SmoothTwoForm.IsHermitian.volumeForm_eq_riemannianVolumeForm`.
- `TauCeti.SmoothTwoForm.IsBalanced`, `TauCeti.SmoothTwoForm.IsSKT`,
  `TauCeti.SmoothTwoForm.IsAsthenoKahler`, `TauCeti.SmoothTwoForm.IsLCKWith`,
  `TauCeti.SmoothTwoForm.IsVaismanWith`,
  `TauCeti.SmoothTwoForm.isGauduchon_iff_del_delBar_eq_zero`,
  `HermitianManifold.del_delBar_mapCoeff_of_isClosed`,
  `TauCeti.SmoothTwoForm.IsHermitian.isKahler_of_finrank_eq_one`,
  `TauCeti.SmoothTwoForm.isBalanced_iff_isKahler_of_finrank_eq_two`,
  `TauCeti.SmoothTwoForm.isSKT_iff_isGauduchon_of_finrank_eq_two`,
  `TauCeti.SmoothTwoForm.isAsthenoKahler_iff_isSKT_of_finrank_eq_three`,
  `TauCeti.SmoothTwoForm.IsLCKWith.conformal_exp`,
  `TauCeti.SmoothTwoForm.IsLCKWith.isKahler_conformal_exp_neg`.
- `HermitianManifold.gauduchon_conformal_form_exists`,
  `TauCeti.SmoothTwoForm.IsHermitian.exists_conformal_gauduchon`,
  `TauCeti.SmoothTwoForm.IsHermitian.conformal_gauduchon_unique_up_to_const`,
  `HermitianManifold.HermitianMetric.exists_conformal_gauduchon`.
- `TauCeti.SmoothTwoForm.IsHermitian.isGauduchon_conformal_exp_of_finrank_eq_one`,
  `HermitianManifold.exists_nonconstant_gauduchon_conformal_projectiveLine`.
-/

public section
noncomputable section

open Bundle CovariantDerivative Module Set TauCeti
open scoped ComplexConjugate ContDiff InnerProductSpace LinearAlgebra.Projectivization Manifold
open scoped TauCeti.ComplexManifold Topology

open SmoothAlmostComplexStructure

namespace HermitianManifold

/-! ### 1. Smooth Hermitian Metrics and the Fundamental `2`-Form Bijection -/

section MetricFormBijection

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A smooth Riemannian metric `g` on the real tangent bundle of `M` is **Hermitian**
(`J_M`-invariant) if `g_x(J_M u, J_M v) = g_x(u, v)` for all `x ∈ M` and `u, v ∈ T_x M`. -/
def IsHermitianTangentMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) : Prop :=
  ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
    g.inner x (ofComplexManifold E M x u) (ofComplexManifold E M x v) = g.inner x u v

/-- Definitional formula for `HermitianManifold.IsHermitianTangentMetric`. -/
theorem isHermitianTangentMetric_def
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) :
    IsHermitianTangentMetric E g ↔
      ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
        g.inner x (ofComplexManifold E M x u) (ofComplexManifold E M x v) = g.inner x u v :=
  Iff.rfl

/-- Simplification `iff` for `HermitianManifold.IsHermitianTangentMetric`. -/
@[simp, grind =]
theorem isHermitianTangentMetric_iff
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)} :
    IsHermitianTangentMetric E g ↔
      ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
        g.inner x (ofComplexManifold E M x u) (ofComplexManifold E M x v) = g.inner x u v :=
  Iff.rfl

variable (M) in
/-- Bundled smooth Hermitian metric on the complex manifold `M` modelled on `E`. -/
@[ext]
structure HermitianMetric where
  /-- Underlying smooth Riemannian metric on the real tangent bundle of `M`. -/
  toRiemannianMetric : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  /-- Pointwise `J_M`-invariance `g_x(J_M u, J_M v) = g_x(u, v)`. -/
  isHermitian : IsHermitianTangentMetric E toRiemannianMetric

variable {E}

/-- Alternatizing a fiberwise bilinear map yields a continuous alternating `2`-form with evaluation
`(B x v w - B x w v) / 2`. -/
private def fiberAlternatizeBilin (x : M)
    (Bx : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ :=
  let φx := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace 𝓘(ℝ, E)) x
  ((2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
    ((ContinuousLinearMap.precomp ℝ φx.symm.toContinuousLinearMap).comp
      (Bx.comp φx.symm.toContinuousLinearMap))).compContinuousLinearMap φx.toContinuousLinearMap

private theorem fiberAlternatizeBilin_apply (x : M)
    (Bx : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (v : Fin 2 → TangentSpace 𝓘(ℝ, E) x) :
    fiberAlternatizeBilin x Bx v = (2⁻¹ : ℝ) * (Bx (v 0) (v 1) - Bx (v 1) (v 0)) := by
  let φx := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace 𝓘(ℝ, E)) x
  change (((2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
    ((ContinuousLinearMap.precomp ℝ φx.symm.toContinuousLinearMap).comp
      (Bx.comp φx.symm.toContinuousLinearMap))).compContinuousLinearMap
        φx.toContinuousLinearMap) v = _
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.alternatizeBilinCLM_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearEquiv.coe_coe, Function.comp_apply, φx.symm_apply_apply, smul_eq_mul]

/-- Alternatizing a smooth section of `Hom(TM, Hom(TM, ℝ))` yields a smooth differential `2`-form
with evaluation `(B x v w - B x w v) / 2`. -/
private def smoothTwoFormOfBilinSection
    (B : Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] E →L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ⟯) :
    SmoothTwoForm 𝓘(ℝ, E) M :=
  ⟨fun x ↦ fiberAlternatizeBilin x (B x), by
    have hsm : IsSmoothBundleForm (I := 𝓘(ℝ, E)) (F := ℝ) (V := Trivial M ℝ) (k := 2) ∞
        (fun x ↦ fiberAlternatizeBilin x (B x)) := by
      rw [isSmoothBundleForm_def]
      intro x₀
      have hB' := (contMDiffAt_hom_bundle _).1 (B.contMDiff x₀)
      refine (contMDiffAt_continuousAlternatingMap_bundle _).2 ⟨hB'.1, ?_⟩
      refine (((2⁻¹ : ℝ) •
        ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ).contDiff.comp_contMDiffAt
          hB'.2).congr_of_eventuallyEq ?_
      filter_upwards [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀)] with x hx
      ext v
      simp only [Function.comp_apply, smul_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.alternatizeBilinCLM_apply, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousAlternatingMap.inCoordinates,
        ContinuousLinearMap.id_compContinuousAlternatingMap,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, fiberAlternatizeBilin_apply]
      have htriv : x ∈ (trivializationAt ℝ (Trivial M ℝ) x₀).baseSet :=
        mem_baseSet_trivializationAt ℝ (Trivial M ℝ) x₀
      have heq01 := inCoordinates_apply_eq₂ (F₁ := E) (E₁ := TangentSpace 𝓘(ℝ, E))
        (F₂ := E) (E₂ := TangentSpace 𝓘(ℝ, E)) (F₃ := ℝ) (E₃ := Trivial M ℝ)
        (ϕ := B x) hx hx htriv (v := v 0) (w := v 1)
      have heq10 := inCoordinates_apply_eq₂ (F₁ := E) (E₁ := TangentSpace 𝓘(ℝ, E))
        (F₂ := E) (E₂ := TangentSpace 𝓘(ℝ, E)) (F₃ := ℝ) (E₃ := Trivial M ℝ)
        (ϕ := B x) hx hx htriv (v := v 1) (w := v 0)
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_coe, id_eq] at heq01 heq10
      rw [heq01, heq10]
      simp [Trivialization.symmL_apply _ hx]
    exact (mem_smoothBundleForms (I := 𝓘(ℝ, E))).mpr hsm⟩

private theorem smoothTwoFormOfBilinSection_eval₂
    (B : Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] E →L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ⟯)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (smoothTwoFormOfBilinSection B).eval₂ x u v = (2⁻¹ : ℝ) * (B x u v - B x v u) := by
  rw [SmoothBundleForm.eval₂_apply]
  exact fiberAlternatizeBilin_apply x (B x) ![u, v]

/-- Fundamental smooth `2`-form `ω_g(u, v) = g(J_M u, v)` of a `J_M`-invariant smooth Riemannian
metric `g`. -/
def IsHermitianTangentMetric.fundamentalForm
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
    (_hg : IsHermitianTangentMetric E g) : SmoothTwoForm 𝓘(ℝ, E) M :=
  let gSec : Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] E →L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ⟯ :=
    ⟨g.inner, g.contMDiff⟩
  smoothTwoFormOfBilinSection (gSec.clmComp (ofComplexManifold E M).toEndomorphism)

/-- Pointwise evaluation of `IsHermitianTangentMetric.fundamentalForm`. -/
@[grind =]
theorem IsHermitianTangentMetric.fundamentalForm_eval₂
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
    (hg : IsHermitianTangentMetric E g) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    hg.fundamentalForm.eval₂ x u v = g.inner x (ofComplexManifold E M x u) v := by
  let J := ofComplexManifold E M
  have hskew : g.inner x (J x v) u = -g.inner x (J x u) v := by
    have h1 := hg x (J x v) u
    rw [J.apply_apply, map_neg, _root_.neg_apply, g.symm] at h1
    exact h1.symm
  rw [fundamentalForm, smoothTwoFormOfBilinSection_eval₂]
  simp only [ContMDiffSection.clmComp_apply, ContinuousLinearMap.comp_apply]
  change (2⁻¹ : ℝ) * (g.inner x (J x u) v - g.inner x (J x v) u) = g.inner x (J x u) v
  rw [hskew]; ring

/-- The fundamental `2`-form `ω_g` of a Hermitian metric `g` is a smooth Hermitian form. -/
theorem IsHermitianTangentMetric.isHermitian_fundamentalForm
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
    (hg : IsHermitianTangentMetric E g) : hg.fundamentalForm.IsHermitian E := by
  let J := ofComplexManifold E M
  refine SmoothTwoForm.isHermitian_iff.mpr ⟨SmoothTwoForm.invariant_iff.mpr fun x u v ↦ ?_,
    SmoothTwoForm.tames_iff.mpr fun x v hv ↦ ?_⟩
  · rw [hg.fundamentalForm_eval₂, hg.fundamentalForm_eval₂, J.apply_apply, map_neg,
      _root_.neg_apply]
    have h1 := hg x u (J x v)
    rw [J.apply_apply, map_neg] at h1
    linarith
  · rw [hg.fundamentalForm_eval₂, hg x v v]
    exact g.pos x v hv

/-- Fundamental `2`-form of a bundled `HermitianMetric`. -/
def HermitianMetric.fundamentalForm (g : HermitianMetric E M) : SmoothTwoForm 𝓘(ℝ, E) M :=
  g.isHermitian.fundamentalForm

/-- The fundamental `2`-form of a bundled `HermitianMetric` is Hermitian. -/
theorem HermitianMetric.isHermitian_fundamentalForm (g : HermitianMetric E M) :
    g.fundamentalForm.IsHermitian E :=
  g.isHermitian.isHermitian_fundamentalForm

/-- Pointwise evaluation of `HermitianMetric.fundamentalForm`. -/
@[grind =]
theorem HermitianMetric.fundamentalForm_eval₂ (g : HermitianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.fundamentalForm.eval₂ x u v = g.toRiemannianMetric.inner x (ofComplexManifold E M x u) v :=
  g.isHermitian.fundamentalForm_eval₂ x u v

/-- Conformal rescaling `f • g` of a `HermitianMetric` by a positive smooth real function `f`. -/
def HermitianMetric.rescale (g : HermitianMetric E M) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hf_pos : ∀ x, 0 < f x) : HermitianMetric E M where
  toRiemannianMetric := g.toRiemannianMetric.rescale f f.contMDiff hf_pos
  isHermitian x u v := by
    rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.rescale_inner,
      g.isHermitian x u v]

/-- Conformal rescaling of a `HermitianMetric` multiplies its fundamental `2`-form by `f`. -/
@[simp]
theorem HermitianMetric.fundamentalForm_rescale (g : HermitianMetric E M)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hf_pos : ∀ x, 0 < f x) :
    (g.rescale f hf_pos).fundamentalForm = SmoothForm.funSMulₗ f g.fundamentalForm := by
  refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
  rw [HermitianMetric.fundamentalForm_eval₂]
  change (g.toRiemannianMetric.rescale f f.contMDiff hf_pos).inner x
      (ofComplexManifold E M x u) v = _
  rw [ContMDiffRiemannianMetric.rescale_inner, SmoothBundleForm.eval₂_apply,
    SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ← SmoothBundleForm.eval₂_apply, g.fundamentalForm_eval₂]

/-- Reconstructing the Riemannian metric from `ω_g` recovers `g`. -/
@[simp, grind =]
theorem IsHermitianTangentMetric.toContMDiffRiemannianMetric_fundamentalForm
    [FiniteDimensional ℂ E]
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
    (hg : IsHermitianTangentMetric E g) :
    hg.isHermitian_fundamentalForm.toContMDiffRiemannianMetric = g := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  ext x u v
  rw [SmoothTwoForm.IsHermitian.toContMDiffRiemannianMetric_inner, hg.fundamentalForm_eval₂,
    hg x u v]

end MetricFormBijection

end HermitianManifold

namespace TauCeti.SmoothTwoForm

section MetricBridge

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local instance instBasicFiniteDimReal : FiniteDimensional ℝ E := .trans ℝ ℂ E

/-- The Riemannian metric `g_σ(u, v) = σ(u, J_M v)` of a Hermitian form `σ` is `J_M`-invariant. -/
theorem IsHermitian.isHermitianTangentMetric_toContMDiffRiemannianMetric
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    HermitianManifold.IsHermitianTangentMetric E hσ.toContMDiffRiemannianMetric := by
  intro x u v
  rw [hσ.toContMDiffRiemannianMetric_inner, hσ.toContMDiffRiemannianMetric_inner]
  exact SmoothTwoForm.invariant_iff.mp (SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne) x u _

/-- Reconstructing the fundamental `2`-form from `g_σ` recovers `σ`. -/
@[simp, grind =]
theorem IsHermitian.fundamentalForm_toContMDiffRiemannianMetric
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    hσ.isHermitianTangentMetric_toContMDiffRiemannianMetric.fundamentalForm = σ := by
  refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
  rw [HermitianManifold.IsHermitianTangentMetric.fundamentalForm_eval₂,
    hσ.toContMDiffRiemannianMetric_inner]
  exact SmoothTwoForm.invariant_iff.mp (SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne) x u v

/-- The canonical Levi-Civita covariant derivative on `TM` induced by the smooth Riemannian metric
`g_σ(u, v) = σ(u, J_M v)` of a Hermitian `2`-form `σ`. -/
def IsHermitian.leviCivitaConnection {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    CovariantDerivative 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

end MetricBridge

end TauCeti.SmoothTwoForm

namespace HermitianManifold

section BijectionAndExistence

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable (E M) in
/-- Canonical bijection between smooth Hermitian `2`-forms `σ` and smooth Hermitian metrics `g` on
`M`, sending `σ ↦ g_σ` and `g ↦ ω_g`. -/
def hermitianFormEquivMetric :
    {σ : SmoothTwoForm 𝓘(ℝ, E) M // σ.IsHermitian E} ≃ HermitianMetric E M where
  toFun σ := ⟨σ.2.toContMDiffRiemannianMetric,
    σ.2.isHermitianTangentMetric_toContMDiffRiemannianMetric⟩
  invFun g := ⟨g.isHermitian.fundamentalForm, g.isHermitian.isHermitian_fundamentalForm⟩
  left_inv σ := Subtype.ext σ.2.fundamentalForm_toContMDiffRiemannianMetric
  right_inv g := HermitianMetric.ext g.isHermitian.toContMDiffRiemannianMetric_fundamentalForm

/-- Every `σ`-compact Hausdorff finite-dimensional smooth complex manifold admits a smooth
`J_M`-invariant Riemannian metric on its real tangent bundle. -/
theorem exists_isHermitianTangentMetric [T2Space M] [SigmaCompactSpace M] :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x),
      IsHermitianTangentMetric E g := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let J := ofComplexManifold E M
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) (F := E)
    (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  let A (x : M) : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    { toFun := J.toEndomorphism x
      map_add' := map_add (J.toEndomorphism x)
      map_smul' := map_smul (J.toEndomorphism x)
      invFun := -(J.toEndomorphism x)
      left_inv := fun v ↦ by
        change -(J x (J x v)) = v; rw [J.apply_apply x v, _root_.neg_neg]
      right_inv := fun v ↦ by
        change J x (-(J x v)) = v
        change J.toEndomorphism x (-(J x v)) = v
        rw [map_neg]; exact neg_eq_iff_eq_neg.mpr (J.apply_apply x v)
      continuous_toFun := (J.toEndomorphism x).continuous
      continuous_invFun := (-(J.toEndomorphism x)).continuous }
  have hA : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ (⟨x, (A x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E)
          (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y))) :=
    J.toEndomorphism.contMDiff
  let g := meanRiemannianMetric (fun b : Bool ↦ if b then g₀.pullbackBundleEquiv A hA else g₀)
  refine ⟨g, fun x u v ↦ ?_⟩
  simp only [g, meanRiemannianMetric_inner, Fintype.card_bool, Nat.cast_ofNat,
    Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    ContMDiffRiemannianMetric.pullbackBundleEquiv_inner]
  have hA_eq (w : TangentSpace 𝓘(ℝ, E) x) : A x w = J x w := rfl
  rw [hA_eq, hA_eq, hA_eq, hA_eq, J.apply_apply, J.apply_apply, map_neg, map_neg,
    _root_.neg_apply, _root_.neg_neg]
  ring

/-- Every `σ`-compact Hausdorff finite-dimensional smooth complex manifold carries a bundled
`HermitianMetric`. -/
theorem nonempty_hermitianMetric [T2Space M] [SigmaCompactSpace M] :
    Nonempty (HermitianMetric E M) := by
  obtain ⟨g, hg⟩ := exists_isHermitianTangentMetric (E := E) (M := M)
  exact ⟨⟨g, hg⟩⟩

/-- Every `σ`-compact Hausdorff finite-dimensional smooth complex manifold admits a smooth
Hermitian fundamental `2`-form `σ ∈ Ω²(M; ℝ)`. -/
theorem exists_isHermitian_smoothTwoForm [T2Space M] [SigmaCompactSpace M] :
    ∃ σ : SmoothTwoForm 𝓘(ℝ, E) M, σ.IsHermitian E := by
  obtain ⟨g⟩ := nonempty_hermitianMetric (E := E) (M := M)
  exact ⟨g.fundamentalForm, g.isHermitian_fundamentalForm⟩

end BijectionAndExistence

/-- Smooth exponential `x ↦ exp(u x)` of a smooth real function `u`. -/
def smoothExpReal {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (u : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ Real.exp (u x), Real.contDiff_exp.contMDiff.comp u.contMDiff⟩

/-- Definitional formula for `HermitianManifold.smoothExpReal`. -/
theorem smoothExpReal_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (u : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    smoothExpReal u = ⟨fun x ↦ Real.exp (u x), Real.contDiff_exp.contMDiff.comp u.contMDiff⟩ := by
  rfl

/-- Pointwise value of `HermitianManifold.smoothExpReal u`. -/
@[simp, grind =]
theorem smoothExpReal_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (u : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) : smoothExpReal u x = Real.exp (u x) := by rfl

/-- Strict positivity of `smoothExpReal u` at every point. -/
theorem smoothExpReal_pos {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (u : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) : 0 < smoothExpReal u x :=
  Real.exp_pos (u x)

/-- If a real smooth `k`-form `α` is `d`-closed, then `∂ ∂̄ (α_ℂ) = 0`. -/
theorem del_delBar_mapCoeff_of_isClosed {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {k : ℕ} {α : SmoothForm 𝓘(ℝ, E) M ℝ k} (hα : α.IsClosed) :
    (ofComplexManifold E M).del
      ((ofComplexManifold E M).delBar (SmoothForm.mapCoeff Complex.ofRealCLM α)) = 0 := by
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h0 : mextDerivₗ 𝓘(ℝ, E) k (SmoothForm.mapCoeff Complex.ofRealCLM α) = 0 := by
    rw [SmoothForm.mextDerivₗ_mapCoeff,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero α).mp hα, map_zero]
  have hdc := dC_mextDerivₗ_ofComplexManifold (SmoothForm.mapCoeff Complex.ofRealCLM α)
  rw [h0, map_zero, eq_comm, neg_eq_zero, mextDerivₗ_dC_ofComplexManifold, smul_eq_zero] at hdc
  exact hdc.resolve_left h2i

end HermitianManifold

namespace TauCeti.SmoothTwoForm

/-! ### 2. Wirtinger's Volume Identity and Non-Kähler Special Hermitian Metric Classes -/

section WirtingerVolume

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Multiplying a Hermitian form `σ` by a positive smooth real function `f` yields a Hermitian
form. -/
theorem IsHermitian.funSMul_of_pos
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    {f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hf_pos : ∀ x, 0 < f x) :
    SmoothTwoForm.IsHermitian E (SmoothForm.funSMulₗ f σ) := by
  let g : HermitianManifold.HermitianMetric E M :=
    HermitianManifold.hermitianFormEquivMetric E M ⟨σ, hσ⟩
  have heq : SmoothForm.funSMulₗ f σ = (g.rescale f hf_pos).fundamentalForm := by
    rw [g.fundamentalForm_rescale]; congr 1
    exact hσ.fundamentalForm_toContMDiffRiemannianMetric.symm
  rw [heq]; exact (g.rescale f hf_pos).isHermitian_fundamentalForm

/-- **Wirtinger's volume identity**: if the ambient Riemannian bundle on `T M` satisfies
`⟪u, v⟫ = σ(u, J_M v)` for a Hermitian `2`-form `σ`, then `σ^n / n! = vol_g` at every point of `M`
(for every `n : ℕ`, including `n = 0`). -/
theorem IsHermitian.volumeForm_eq_riemannianVolumeForm
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hg : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      ⟪u, v⟫_ℝ = σ.eval₂ x u (ofComplexManifold E M x v))
    {n : ℕ} (hn : finrank ℂ E = n) (x : M) :
    (σ.volumeForm n).1 x =
      riemannianVolumeForm ((complexManifoldOrientation E M).reindex
        (finCongr (congrArg (2 * ·) hn))) x := by
  have hnR : finrank ℝ E = 2 * n := (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  let J := ofComplexManifold E M
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  have hJ_iso (u v : TangentSpace 𝓘(ℝ, E) x) : ⟪J x u, J x v⟫_ℝ = ⟪u, v⟫_ℝ := by
    rw [hg x (J x u) (J x v), hg x u v]
    exact SmoothTwoForm.invariant_iff.mp (SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne) x u
      (J x v)
  have hJ_norm (v : TangentSpace 𝓘(ℝ, E) x) : ‖(J.almostComplexStructureAt x) v‖ = ‖v‖ := by
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    have hsq : ‖J x v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ_iso]
    nlinarith [norm_nonneg (J x v), norm_nonneg v]
  obtain ⟨b, hbJ⟩ := (J.almostComplexStructureAt x).exists_adapted_orthonormalBasis hJ_norm n hnR
  have hbJ' (k : Fin n) : b ⟨2 * k.val + 1, by omega⟩ = J x (b ⟨2 * k.val, by omega⟩) := by
    simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hbJ k
  have hσ_eq (u v : TangentSpace 𝓘(ℝ, E) x) : σ.eval₂ x u v = ⟪J x u, v⟫_ℝ := by
    have hneg : J x (-(J x v)) = v := by
      change J.toEndomorphism x (-(J x v)) = v
      rw [map_neg]; exact neg_eq_iff_eq_neg.mpr (J.apply_apply x v)
    have h1 := hg x u (-(J x v))
    rw [hneg, inner_neg_right] at h1
    have h2 := hJ_iso u (J x v)
    rw [J.apply_apply, inner_neg_right] at h2
    linarith
  let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  let bPair : Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x) := b.toBasis.reindex eIdx.symm
  have heIdx0 (k : Fin n) : eIdx (k, 0) = ⟨2 * k.val, by omega⟩ := by
    ext; simp [eIdx, finProdFinEquiv]
  have heIdx1 (k : Fin n) : eIdx (k, 1) = ⟨2 * k.val + 1, by omega⟩ := by
    ext; simp [eIdx, finProdFinEquiv]; omega
  have hbPair0 (k : Fin n) : bPair (k, 0) = b ⟨2 * k.val, by omega⟩ := by simp [bPair, heIdx0]
  have hbPair1 (k : Fin n) : bPair (k, 1) = b ⟨2 * k.val + 1, by omega⟩ := by simp [bPair, heIdx1]
  have hdarboux : (hσ.isNondegenerate.symplecticFormAt x).IsDarbouxBasis bPair := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hσ_eq, hbPair0, hbPair0, ← hbJ' i]
      exact b.orthonormal.2 (by simp [Fin.ext_iff]; omega)
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hσ_eq, hbPair1, hbPair1, hbJ' i,
        J.apply_apply, inner_neg_left]
      simp [b.orthonormal.2 (show (⟨2 * i.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val + 1, by omega⟩
        by simp [Fin.ext_iff]; omega)]
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hσ_eq, hbPair0, hbPair1, ← hbJ' i]
      by_cases hij : i = j
      · subst hij; simp [b.orthonormal.1]
      · have hne : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
          intro h; apply hij; ext
          have hv : 2 * i.val + 1 = 2 * j.val + 1 := Fin.mk.inj h
          omega
        simp [hij, b.orthonormal.2 hne]
  have hreidx : bPair.reindex eIdx = b.toBasis := by ext r; simp [bPair]
  have hvol1 : (σ.volumeForm n).1 x b = 1 := by
    have hv := SmoothTwoForm.IsNondegenerate.volumeForm_apply_reindex hσ.isNondegenerate hdarboux
    rwa [hreidx] at hv
  have ho_eq : hσ.isNondegenerate.volumeOrientation hnR = o :=
    hσ.tames.volumeOrientation_eq_complexManifoldOrientation hn
  have hbo : b.toBasis.orientation = o.orientationAt x := by
    rw [← ho_eq]
    exact (hσ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b.toBasis).2
      (by simpa only [OrthonormalBasis.coe_toBasis, hvol1] using zero_lt_one)
  exact eq_riemannianVolumeForm_of_apply_orthonormal o x ((σ.volumeForm n).1 x) b hbo hvol1

end WirtingerVolume

section SpecialClasses

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A smooth real `2`-form `σ` on an `n`-dimensional complex manifold (`finrank ℂ E = n`) is
**balanced** (or *semi-Kähler*, Michelsohn) if `σ` is Hermitian and `d(σ^{n-1}) = 0`. -/
def IsBalanced {n : ℕ} (_hn : finrank ℂ E = n) (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  σ.IsHermitian E ∧ (σ.wedgePow (n - 1)).IsClosed

/-- A smooth real `2`-form `σ` on a complex manifold `M` is **strong Kähler with torsion**
(*SKT* or *pluriclosed*) if `σ` is Hermitian and `∂ ∂̄ (σ_ℂ) = 0`. -/
def IsSKT (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  σ.IsHermitian E ∧
    (ofComplexManifold E M).del
      ((ofComplexManifold E M).delBar (SmoothForm.mapCoeff Complex.ofRealCLM σ)) = 0

/-- A smooth real `2`-form `σ` on an `n`-dimensional complex manifold (`finrank ℂ E = n`) is
**astheno-Kähler** (Jost–Yau) if `σ` is Hermitian and `∂ ∂̄ ((σ^{n-2})_ℂ) = 0`. -/
def IsAsthenoKahler {n : ℕ} (_hn : finrank ℂ E = n) (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  σ.IsHermitian E ∧
    (ofComplexManifold E M).del
      ((ofComplexManifold E M).delBar
        (SmoothForm.mapCoeff Complex.ofRealCLM (σ.wedgePow (n - 2)))) = 0

/-- A smooth real `2`-form `σ` on `M` is **locally conformally Kähler** (*LCK*) **with Lee `1`-form
`θ ∈ Ω¹(M; ℝ)`** if `σ` is Hermitian, `θ` is `d`-closed, and `dσ = θ ∧ σ`. -/
def IsLCKWith (θ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  σ.IsHermitian E ∧ θ.IsClosed ∧
    mextDerivₗ 𝓘(ℝ, E) 2 σ = SmoothForm.wedge θ σ

/-- A smooth real `2`-form `σ` on a finite-dimensional complex manifold `M` is **Vaisman with Lee
`1`-form `θ ∈ Ω¹(M; ℝ)`** if `σ` is LCK with Lee form `θ` and `θ` is parallel under the Levi-Civita
connection `∇^{LC}` of `g_σ` (`(∇^{LC}_u θ)(Y) = u(θ(Y)) - θ(∇^{LC}_u Y) = 0` for all differentiable
vector fields `Y`). -/
def IsVaismanWith [FiniteDimensional ℂ E]
    (θ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  ∃ h : σ.IsLCKWith E θ,
    ∀ ⦃Y : Π y : M, TangentSpace 𝓘(ℝ, E) y⦄ ⦃x : M⦄,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (Y y)) x →
      ∀ u : TangentSpace 𝓘(ℝ, E) x,
        mvfderiv 𝓘(ℝ, E) (fun y ↦ θ.1 y ![Y y]) x u =
          θ.1 x ![h.1.leviCivitaConnection Y x u]

variable {E} {n : ℕ} {hn : finrank ℂ E = n} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
  {θ : SmoothForm 𝓘(ℝ, E) M ℝ 1}

/-- Definitional formula for `TauCeti.SmoothTwoForm.IsBalanced`. -/
theorem isBalanced_def (hn : finrank ℂ E = n) (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsBalanced E hn ↔ σ.IsHermitian E ∧ (σ.wedgePow (n - 1)).IsClosed := Iff.rfl

/-- Simplification `iff` for `TauCeti.SmoothTwoForm.IsBalanced`. -/
@[simp, grind =]
theorem isBalanced_iff :
    σ.IsBalanced E hn ↔ σ.IsHermitian E ∧ (σ.wedgePow (n - 1)).IsClosed := Iff.rfl

/-- Definitional formula for `TauCeti.SmoothTwoForm.IsSKT`. -/
theorem isSKT_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsSKT E ↔ σ.IsHermitian E ∧
      (ofComplexManifold E M).del
        ((ofComplexManifold E M).delBar (SmoothForm.mapCoeff Complex.ofRealCLM σ)) = 0 := Iff.rfl

/-- Simplification `iff` for `TauCeti.SmoothTwoForm.IsSKT`. -/
@[simp, grind =]
theorem isSKT_iff :
    σ.IsSKT E ↔ σ.IsHermitian E ∧
      (ofComplexManifold E M).del
        ((ofComplexManifold E M).delBar (SmoothForm.mapCoeff Complex.ofRealCLM σ)) = 0 := Iff.rfl

/-- Definitional formula for `TauCeti.SmoothTwoForm.IsAsthenoKahler`. -/
theorem isAsthenoKahler_def (hn : finrank ℂ E = n) (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsAsthenoKahler E hn ↔ σ.IsHermitian E ∧
      (ofComplexManifold E M).del
        ((ofComplexManifold E M).delBar
          (SmoothForm.mapCoeff Complex.ofRealCLM (σ.wedgePow (n - 2)))) = 0 := Iff.rfl

/-- Simplification `iff` for `TauCeti.SmoothTwoForm.IsAsthenoKahler`. -/
@[simp, grind =]
theorem isAsthenoKahler_iff :
    σ.IsAsthenoKahler E hn ↔ σ.IsHermitian E ∧
      (ofComplexManifold E M).del
        ((ofComplexManifold E M).delBar
          (SmoothForm.mapCoeff Complex.ofRealCLM (σ.wedgePow (n - 2)))) = 0 := Iff.rfl

/-- Definitional formula for `TauCeti.SmoothTwoForm.IsLCKWith`. -/
theorem isLCKWith_def (θ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsLCKWith E θ ↔
      σ.IsHermitian E ∧ θ.IsClosed ∧ mextDerivₗ 𝓘(ℝ, E) 2 σ = SmoothForm.wedge θ σ := Iff.rfl

/-- Simplification `iff` for `TauCeti.SmoothTwoForm.IsLCKWith`. -/
@[simp, grind =]
theorem isLCKWith_iff :
    σ.IsLCKWith E θ ↔
      σ.IsHermitian E ∧ θ.IsClosed ∧ mextDerivₗ 𝓘(ℝ, E) 2 σ = SmoothForm.wedge θ σ := Iff.rfl

/-- Definitional formula for `TauCeti.SmoothTwoForm.IsVaismanWith`. -/
theorem isVaismanWith_def [FiniteDimensional ℂ E]
    (θ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsVaismanWith E θ ↔
      ∃ h : σ.IsLCKWith E θ,
        ∀ ⦃Y : Π y : M, TangentSpace 𝓘(ℝ, E) y⦄ ⦃x : M⦄,
          MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (Y y)) x →
          ∀ u : TangentSpace 𝓘(ℝ, E) x,
            mvfderiv 𝓘(ℝ, E) (fun y ↦ θ.1 y ![Y y]) x u =
              θ.1 x ![(isLCKWith_iff.mp h).1.leviCivitaConnection Y x u] := Iff.rfl

/-- Simplification `iff` for `TauCeti.SmoothTwoForm.IsVaismanWith`. -/
@[simp, grind =]
theorem isVaismanWith_iff [FiniteDimensional ℂ E] :
    σ.IsVaismanWith E θ ↔
      ∃ h : σ.IsLCKWith E θ,
        ∀ ⦃Y : Π y : M, TangentSpace 𝓘(ℝ, E) y⦄ ⦃x : M⦄,
          MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (Y y)) x →
          ∀ u : TangentSpace 𝓘(ℝ, E) x,
            mvfderiv 𝓘(ℝ, E) (fun y ↦ θ.1 y ![Y y]) x u =
              θ.1 x ![(isLCKWith_iff.mp h).1.leviCivitaConnection Y x u] := Iff.rfl

/-- Every balanced form is Hermitian. -/
theorem IsBalanced.isHermitian (h : σ.IsBalanced E hn) : σ.IsHermitian E :=
  (isBalanced_iff.mp h).1

/-- Every SKT form is Hermitian. -/
theorem IsSKT.isHermitian (h : σ.IsSKT E) : σ.IsHermitian E :=
  (isSKT_iff.mp h).1

/-- Every astheno-Kähler form is Hermitian. -/
theorem IsAsthenoKahler.isHermitian (h : σ.IsAsthenoKahler E hn) : σ.IsHermitian E :=
  (isAsthenoKahler_iff.mp h).1

/-- Every LCK form is Hermitian. -/
theorem IsLCKWith.isHermitian (h : σ.IsLCKWith E θ) : σ.IsHermitian E :=
  (isLCKWith_iff.mp h).1

/-- Every Vaisman form is LCK with the same Lee `1`-form. -/
theorem IsVaismanWith.isLCKWith [FiniteDimensional ℂ E] (h : σ.IsVaismanWith E θ) :
    σ.IsLCKWith E θ :=
  (isVaismanWith_iff.mp h).1

private theorem mextDerivₗ_dC_eq_zero_iff_del_delBar_eq_zero {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    mextDerivₗ 𝓘(ℝ, E) (k + 1) ((ofComplexManifold E M).dC φ) = 0 ↔
      (ofComplexManifold E M).del ((ofComplexManifold E M).delBar φ) = 0 := by
  rw [mextDerivₗ_dC_ofComplexManifold, smul_eq_zero]
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact ⟨fun h ↦ h.resolve_left h2i, Or.inr⟩

/-- Characterization of `IsGauduchon` via `∂ ∂̄ ((σ^{n-1})_ℂ) = 0`. -/
theorem isGauduchon_iff_del_delBar_eq_zero :
    σ.IsGauduchon E hn ↔ σ.IsHermitian E ∧
      (ofComplexManifold E M).del
        ((ofComplexManifold E M).delBar
          (SmoothForm.mapCoeff Complex.ofRealCLM (σ.wedgePow (n - 1)))) = 0 := by
  rw [isGauduchon_iff, mextDerivₗ_dC_eq_zero_iff_del_delBar_eq_zero]

/-- Characterization of `IsSKT` via `d d^c (σ_ℂ) = 0`. -/
theorem isSKT_iff_mextDerivₗ_dC_eq_zero :
    σ.IsSKT E ↔ σ.IsHermitian E ∧
      mextDerivₗ 𝓘(ℝ, E) 3
        ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM σ)) = 0 := by
  rw [isSKT_iff, ← mextDerivₗ_dC_eq_zero_iff_del_delBar_eq_zero]

/-- Every Kähler form on an `n`-dimensional complex manifold is balanced. -/
theorem IsKahler.isBalanced (hn : finrank ℂ E = n) (hσ : σ.IsKahler E) :
    σ.IsBalanced E hn :=
  ⟨hσ.isHermitian, (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr <|
    (mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, E) _).mp <|
      SmoothForm.wedgePow_mem_closedForms
        ((mem_closedForms 𝓘(ℝ, E) σ).mpr (σ.isClosed_def.mp hσ.isClosed)) (n - 1)⟩

/-- Every balanced form on an `n`-dimensional complex manifold is Gauduchon. -/
theorem IsBalanced.isGauduchon (hσ : σ.IsBalanced E hn) : σ.IsGauduchon E hn :=
  isGauduchon_iff_del_delBar_eq_zero.mpr
    ⟨(isBalanced_iff.mp hσ).1,
      HermitianManifold.del_delBar_mapCoeff_of_isClosed (isBalanced_iff.mp hσ).2⟩

/-- Every Kähler form is SKT (`∂ ∂̄ σ_ℂ = 0`). -/
theorem IsKahler.isSKT (hσ : σ.IsKahler E) : σ.IsSKT E :=
  ⟨hσ.isHermitian, HermitianManifold.del_delBar_mapCoeff_of_isClosed hσ.isClosed⟩

/-- Every Kähler form on an `n`-dimensional complex manifold is astheno-Kähler. -/
theorem IsKahler.isAsthenoKahler (hn : finrank ℂ E = n) (hσ : σ.IsKahler E) :
    σ.IsAsthenoKahler E hn :=
  ⟨hσ.isHermitian, HermitianManifold.del_delBar_mapCoeff_of_isClosed <|
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr <|
      (mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, E) _).mp <|
        SmoothForm.wedgePow_mem_closedForms
          ((mem_closedForms 𝓘(ℝ, E) σ).mpr (σ.isClosed_def.mp hσ.isClosed)) (n - 2)⟩

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem roughWedgeWith_apply_zero_left {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {l : ℕ} (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : RoughForm 𝓘(ℝ, E) M F₁ 0) (ψ : RoughForm 𝓘(ℝ, E) M F₂ l)
    (x : M) (v : Fin (0 + l) → TangentSpace 𝓘(ℝ, E) x) :
    φ.wedgeWith μ ψ x v = μ (φ x 0) (ψ x (v ∘ Fin.cast (Nat.zero_add l).symm)) := by
  rw [RoughForm.wedgeWith_flip, RoughForm.wedgeWith_apply_zero_right]
  simp only [Nat.zero_mul, pow_zero, one_smul, ContinuousLinearMap.flip_apply]

/-- Every Kähler form is locally conformally Kähler with zero Lee `1`-form. -/
theorem IsKahler.isLCKWith_zero (hσ : σ.IsKahler E) : σ.IsLCKWith E 0 :=
  ⟨hσ.isHermitian, SmoothForm.isClosed_zero, by
    rw [(SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).mp hσ.isClosed]
    ext x v
    have h0 : (0 : SmoothForm 𝓘(ℝ, E) M ℝ 1).1 = 0 := rfl
    have h0' : (0 : SmoothForm 𝓘(ℝ, E) M ℝ 3).1 x v = 0 := rfl
    rw [h0', SmoothForm.coe_wedge, h0, RoughForm.wedge_zero_left]
    rfl⟩

/-- Every Kähler form on a finite-dimensional complex manifold is Vaisman with zero Lee
`1`-form. -/
theorem IsKahler.isVaismanWith_zero [FiniteDimensional ℂ E] (hσ : σ.IsKahler E) :
    σ.IsVaismanWith E 0 := by
  refine ⟨hσ.isLCKWith_zero, fun Y x _ u ↦ ?_⟩
  have h0 : (fun y ↦ (0 : SmoothForm 𝓘(ℝ, E) M ℝ 1).1 y ![Y y]) = fun _ : M ↦ (0 : ℝ) := rfl
  have h0' :
      (0 : SmoothForm 𝓘(ℝ, E) M ℝ 1).1 x
        ![(isLCKWith_iff.mp hσ.isLCKWith_zero).1.leviCivitaConnection Y x u] = 0 := rfl
  rw [h0, h0', mvfderiv_const (I := 𝓘(ℝ, E)) (0 : ℝ), _root_.zero_apply]

/-- **Dimension `1` collapse**: on any complex curve (`finrank ℂ E = 1`), every smooth Hermitian
form is Kähler (`dσ = 0` because `3 > 2 = finrank ℝ E`). -/
theorem IsHermitian.isKahler_of_finrank_eq_one [FiniteDimensional ℂ E]
    (hn : finrank ℂ E = 1) (hσ : σ.IsHermitian E) : σ.IsKahler E := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hdim : finrank ℝ E < 3 := by
    have hR := (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn); omega
  exact isKahler_iff_isClosed_and_isHermitian.mpr
    ⟨(SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).mpr
      (SmoothForm.eq_zero_of_finrank_lt hdim (mextDerivₗ 𝓘(ℝ, E) 2 σ)), hσ⟩

/-- In complex dimension `2`, balanced forms coincide with Kähler forms (`σ^{2-1} = σ`). -/
theorem isBalanced_iff_isKahler_of_finrank_eq_two (hn : finrank ℂ E = 2) :
    σ.IsBalanced E hn ↔ σ.IsKahler E := by
  rw [isBalanced_iff, show (2 - 1 : ℕ) = 1 from rfl, SmoothForm.wedgePow_one_twoForm,
    isKahler_iff_isClosed_and_isHermitian, and_comm]

/-- In complex dimension `2`, SKT forms coincide with Gauduchon forms (`σ^{2-1} = σ`). -/
theorem isSKT_iff_isGauduchon_of_finrank_eq_two (hn : finrank ℂ E = 2) :
    σ.IsSKT E ↔ σ.IsGauduchon E hn := by
  rw [isSKT_iff, isGauduchon_iff_del_delBar_eq_zero, show (2 - 1 : ℕ) = 1 from rfl,
    SmoothForm.wedgePow_one_twoForm]

/-- In complex dimension `3`, astheno-Kähler forms coincide with SKT forms (`σ^{3-2} = σ`). -/
theorem isAsthenoKahler_iff_isSKT_of_finrank_eq_three (hn : finrank ℂ E = 3) :
    σ.IsAsthenoKahler E hn ↔ σ.IsSKT E := by
  rw [isAsthenoKahler_iff, isSKT_iff, show (3 - 2 : ℕ) = 1 from rfl,
    SmoothForm.wedgePow_one_twoForm]

/-- **Conformal covariance of LCK forms**: if `σ` is LCK with Lee `1`-form `θ` and
`u ∈ C^∞(M, ℝ)`, then `e^u • σ` is LCK with Lee `1`-form `θ + du`. -/
theorem IsLCKWith.conformal_exp [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {θ : SmoothForm 𝓘(ℝ, E) M ℝ 1} (h : σ.IsLCKWith E θ)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothTwoForm.IsLCKWith E (θ + mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u))
      (SmoothForm.funSMulₗ (HermitianManifold.smoothExpReal u) σ) := by
  rcases isLCKWith_iff.mp h with ⟨hHerm, hθ, hdσ⟩
  let expU := HermitianManifold.smoothExpReal u
  have hfun_eq : SmoothForm.funSMulₗ expU σ =
      SmoothForm.wedge (SmoothForm.ofFunction expU) σ := by
    ext x v
    rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      SmoothForm.coe_wedge, RoughForm.wedge_def, SmoothForm.coe_ofFunction,
      roughWedgeWith_apply_zero_left]
    simp only [RoughForm.ofFunction_apply, ContinuousLinearMap.mul_apply']
    rfl
  refine ⟨hHerm.funSMul_of_pos (HermitianManifold.smoothExpReal_pos u), ?_, ?_⟩
  · rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_add,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero θ).mp hθ, zero_add]
    exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ 𝓘(ℝ, E) 0) _
  · rw [hfun_eq]
    have hleib := SmoothForm.mextDerivₗ_wedge (SmoothForm.ofFunction expU) σ
    simp only [pow_zero, one_smul] at hleib
    have hcast1 (α : SmoothForm 𝓘(ℝ, E) M ℝ 3) (hc : 3 = 3) :
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, E) M ℝ q) hc α = α := rfl
    rw [hleib, hcast1, hcast1, hdσ]
    have hdexp : mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction expU) =
        SmoothForm.funSMulₗ expU (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) := by
      ext x v
      rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
        SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, mextDerivₗ_apply,
        SmoothForm.coe_ofFunction, mextDeriv_ofFunction]
      simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        mvfderiv_apply_eq_mfderiv_apply]
      have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x := u.contMDiff.mdifferentiable (by simp) x
      have hexpAt : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.exp (u x)
          (Real.exp (u x) • ContinuousLinearMap.id ℝ ℝ) := by
        have h1 := (Real.hasDerivAt_exp (u x)).hasFDerivAt.hasMFDerivAt
        have h2 : ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (u x)) =
            Real.exp (u x) • ContinuousLinearMap.id ℝ ℝ := by ext; simp [mul_comm]
        rwa [h2] at h1
      have hcomp := hexpAt.comp x hd.hasMFDerivAt
      have heq_f : (expU : M → ℝ) = Real.exp ∘ u := rfl
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) expU x (v 0) =
        Real.exp (u x) • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x (v 0)
      rw [heq_f, hcomp.mfderiv]
      rfl
    rw [hdexp, ← hfun_eq]
    ext x v
    have h0w : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (RoughForm.ofFunction 𝓘(ℝ, E) expU x)
        ((SmoothForm.wedge θ σ).1 x) v = expU x * (SmoothForm.wedge θ σ).1 x v := by
      rw [← RoughForm.wedgeWith_apply', roughWedgeWith_apply_zero_left]
      simp only [RoughForm.ofFunction_apply, ContinuousLinearMap.mul_apply']
      rfl
    have hlhs : ((SmoothForm.wedge
        (SmoothForm.funSMulₗ expU (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u))) σ +
      SmoothForm.wedge (SmoothForm.ofFunction expU) (SmoothForm.wedge θ σ)).1 x) v =
      expU x * (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) σ).1 x v +
        expU x * (SmoothForm.wedge θ σ).1 x v := by
      rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
        SmoothForm.coe_wedge, SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedge_def,
        RoughForm.wedgeWith_apply', RoughForm.wedgeWith_apply', SmoothForm.coe_funSMulₗ,
        SmoothForm.coe_ofFunction, h0w]
      congr 1
      change (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (expU x • (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)).1 x) (σ.1 x)) v = _
      rw [ContinuousAlternatingMap.pairedWedge_smul_left,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, SmoothForm.coe_wedge,
        RoughForm.wedge_def, RoughForm.wedgeWith_apply']
    have hrhs : ((SmoothForm.wedge (θ + mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u))
        (SmoothForm.funSMulₗ expU σ)).1 x) v =
      expU x * (SmoothForm.wedge θ σ).1 x v +
        expU x * (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) σ).1 x v := by
      rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
        SmoothForm.add_toRoughForm, Pi.add_apply, SmoothForm.coe_funSMulₗ]
      change (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (θ.1 x + (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)).1 x)
          (expU x • σ.1 x)) v = _
      rw [ContinuousAlternatingMap.pairedWedge_add_left, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.pairedWedge_smul_right,
        ContinuousAlternatingMap.pairedWedge_smul_right,
        ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, smul_eq_mul, SmoothForm.coe_wedge, SmoothForm.coe_wedge,
        RoughForm.wedge_def, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
        RoughForm.wedgeWith_apply']
    rw [hlhs, hrhs]; ring

/-- If `σ` is LCK with exact Lee `1`-form `df`, then the globally rescaled form `e^{-f} • σ` is
Kähler. -/
theorem IsLCKWith.isKahler_conformal_exp_neg [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (h : σ.IsLCKWith E (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f))) :
    SmoothTwoForm.IsKahler E (SmoothForm.funSMulₗ (HermitianManifold.smoothExpReal (-f)) σ) := by
  have hc := h.conformal_exp (-f)
  have hof_neg : SmoothForm.ofFunction (-f) = -SmoothForm.ofFunction f := by
    ext x v; simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  rw [hof_neg, map_neg, add_neg_cancel] at hc
  rcases isLCKWith_iff.mp hc with ⟨hcHerm, _, hcd⟩
  refine isKahler_iff_isClosed_and_isHermitian.mpr ⟨?_, hcHerm⟩
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, hcd]
  ext x v
  have h0 : (0 : SmoothForm 𝓘(ℝ, E) M ℝ 1).1 = 0 := rfl
  have h0' : (0 : SmoothForm 𝓘(ℝ, E) M ℝ 3).1 x v = 0 := rfl
  rw [h0', SmoothForm.coe_wedge, h0, RoughForm.wedge_zero_left]
  rfl

/-- Conversely, if `e^{-f} • σ` is Kähler for a smooth function `f : M → ℝ`, then `σ` is LCK with
exact Lee `1`-form `df`. -/
theorem isLCKWith_mextDeriv_of_isKahler_conformal_exp_neg [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hk : SmoothTwoForm.IsKahler E
      (SmoothForm.funSMulₗ (HermitianManifold.smoothExpReal (-f)) σ)) :
    σ.IsLCKWith E (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)) := by
  have hc := hk.isLCKWith_zero.conformal_exp f
  rw [zero_add] at hc
  have hcancel : SmoothForm.funSMulₗ (HermitianManifold.smoothExpReal f)
      (SmoothForm.funSMulₗ (HermitianManifold.smoothExpReal (-f)) σ) = σ := by
    ext x v
    rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul,
      HermitianManifold.smoothExpReal_apply, HermitianManifold.smoothExpReal_apply,
      ContMDiffMap.coe_neg, Pi.neg_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  rwa [hcancel] at hc

end SpecialClasses

end TauCeti.SmoothTwoForm

/-! ### 3. Gauduchon's Conformal Metric Theorem, Base Case, and Uniqueness Sharpness -/

namespace HermitianManifold

/-- **Gauduchon's Conformal Metric Theorem** (P. Gauduchon, *Le théorème de l'excentricité nulle*,
C. R. Acad. Sci. Paris Sér. A-B 285 (1977), A387–A390, Théorème 1):
on a compact Hausdorff smooth complex manifold `M` of complex dimension `n` (`finrank ℂ E = n`),
every smooth Hermitian `2`-form `σ` admits a smooth conformal factor `exp(u)` making `exp(u) • σ`
Gauduchon; when `M` is connected and `2 ≤ n`, the exponent `u` is unique up to an additive real
constant. -/
theorem gauduchon_conformal_form_exists
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn : finrank ℂ E = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    (∃ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      SmoothTwoForm.IsGauduchon E hn (SmoothForm.funSMulₗ (smoothExpReal u) σ)) ∧
    (ConnectedSpace M → 2 ≤ n →
      ∀ u₁ u₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        SmoothTwoForm.IsGauduchon E hn (SmoothForm.funSMulₗ (smoothExpReal u₁) σ) →
        SmoothTwoForm.IsGauduchon E hn (SmoothForm.funSMulₗ (smoothExpReal u₂) σ) →
        ∃ c : ℝ, ∀ x : M, u₁ x - u₂ x = c) :=
  ⟨exists_conformal_gauduchon_of_compact hn hσ,
    fun _ hn2 _ _ hu₁ hu₂ ↦ conformal_gauduchon_unique_of_connected hn hn2 hσ hu₁ hu₂⟩

end HermitianManifold

namespace TauCeti.SmoothTwoForm

/-- Every smooth Hermitian form on a compact Hausdorff complex manifold is conformally equivalent
to a Gauduchon form. -/
theorem IsHermitian.exists_conformal_gauduchon
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn : finrank ℂ E = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    ∃ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      SmoothTwoForm.IsGauduchon E hn
        (SmoothForm.funSMulₗ (HermitianManifold.smoothExpReal u) σ) :=
  (HermitianManifold.gauduchon_conformal_form_exists hn hσ).1

/-- On a connected compact Hausdorff complex manifold of dimension `n ≥ 2`, conformal Gauduchon
exponents for a given Hermitian form are unique up to an additive constant. -/
theorem IsHermitian.conformal_gauduchon_unique_up_to_const
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn : finrank ℂ E = n) (hn2 : 2 ≤ n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    {u₁ u₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hu₁ : SmoothTwoForm.IsGauduchon E hn
      (SmoothForm.funSMulₗ (HermitianManifold.smoothExpReal u₁) σ))
    (hu₂ : SmoothTwoForm.IsGauduchon E hn
      (SmoothForm.funSMulₗ (HermitianManifold.smoothExpReal u₂) σ)) :
    ∃ c : ℝ, ∀ x : M, u₁ x - u₂ x = c :=
  (HermitianManifold.gauduchon_conformal_form_exists hn hσ).2 inferInstance hn2 u₁ u₂ hu₁ hu₂

/-- **Unconditional base case (`n = 1`, under standard Lean axioms)**: on any complex curve
(`finrank ℂ E = 1`), *every* smooth conformal rescaling `exp(u) • σ` of a Hermitian form `σ` is
Gauduchon (in fact Kähler). -/
theorem IsHermitian.isGauduchon_conformal_exp_of_finrank_eq_one
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (hn : finrank ℂ E = 1) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothTwoForm.IsGauduchon E hn
      (SmoothForm.funSMulₗ (HermitianManifold.smoothExpReal u) σ) :=
  (hσ.funSMul_of_pos (HermitianManifold.smoothExpReal_pos u)).isGauduchon_of_finrank_eq_one hn

end TauCeti.SmoothTwoForm

namespace HermitianManifold

/-- Every bundled `HermitianMetric` on a compact Hausdorff complex manifold admits a conformal
rescaling whose fundamental `2`-form is Gauduchon; in particular, every compact Hausdorff
finite-dimensional complex manifold carries a smooth Gauduchon form. -/
theorem HermitianMetric.exists_conformal_gauduchon
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn : finrank ℂ E = n) (g : HermitianMetric E M) :
    ∃ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (g.rescale (smoothExpReal u) (smoothExpReal_pos u)).fundamentalForm.IsGauduchon E hn := by
  obtain ⟨u, hu⟩ := g.isHermitian_fundamentalForm.exists_conformal_gauduchon hn
  refine ⟨u, ?_⟩
  rw [SmoothTwoForm.isGauduchon_iff, g.fundamentalForm_rescale]
  exact (SmoothTwoForm.isGauduchon_iff).mp hu

/-- **Sharpness of `2 ≤ n` in Gauduchon uniqueness (under standard Lean axioms)**: on the compact
connected complex projective line `ℙ ℂ (Fin 2 → ℂ)` (`finrank ℂ (Fin 1 → ℂ) = 1`), there exist a
smooth Hermitian `2`-form `σ` and two smooth exponents `u₁, u₂` such that both `exp(u₁) • σ` and
`exp(u₂) • σ` are Gauduchon, yet `u₁ - u₂` is *not* constant. -/
theorem exists_nonconstant_gauduchon_conformal_projectiveLine :
    ∃ (hn : finrank ℂ (Fin 1 → ℂ) = 1)
      (σ : SmoothTwoForm 𝓘(ℝ, Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)))
      (u₁ u₂ : C^∞⟮𝓘(ℝ, Fin 1 → ℂ), ℙ ℂ (Fin 2 → ℂ); 𝓘(ℝ, ℝ), ℝ⟯),
      σ.IsHermitian (Fin 1 → ℂ) ∧
      SmoothTwoForm.IsGauduchon (Fin 1 → ℂ) hn (SmoothForm.funSMulₗ (smoothExpReal u₁) σ) ∧
      SmoothTwoForm.IsGauduchon (Fin 1 → ℂ) hn (SmoothForm.funSMulₗ (smoothExpReal u₂) σ) ∧
      ¬ ∃ c : ℝ, ∀ x : ℙ ℂ (Fin 2 → ℂ), u₁ x - u₂ x = c := by
  have hn : finrank ℂ (Fin 1 → ℂ) = 1 := Module.finrank_fin_fun ℂ
  obtain ⟨σ, hσ⟩ := exists_isHermitian_smoothTwoForm (E := Fin 1 → ℂ) (M := ℙ ℂ (Fin 2 → ℂ))
  have hnsq : ContDiff ℝ ∞ Complex.normSq := by
    have heq : (Complex.normSq : ℂ → ℝ) = fun z ↦ z.re * z.re + z.im * z.im :=
      funext Complex.normSq_apply
    rw [heq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  let u₀ : ℂ → ℝ := fun z ↦ (1 + Complex.normSq z)⁻¹
  have hu₀ : ContDiff ℝ ∞ u₀ :=
    (contDiff_const.add hnsq).inv fun z ↦
      (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)).ne'
  have hinv_eq : Function.update (fun s : ℂ ↦ u₀ s⁻¹) 0 0 =
      fun s : ℂ ↦ Complex.normSq s * (1 + Complex.normSq s)⁻¹ := by
    funext s
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · rw [Function.update_of_ne hs]
      dsimp only [u₀]
      rw [map_inv₀]
      have hpos : (0 : ℝ) < Complex.normSq s := Complex.normSq_pos.mpr hs
      field_simp [hpos.ne', (add_pos zero_lt_one hpos).ne']
      ring
  have hinv : ContDiff ℝ ∞ (Function.update (fun s : ℂ ↦ u₀ s⁻¹) 0 0) :=
    hinv_eq ▸ hnsq.mul hu₀
  let u₁ : C^∞⟮𝓘(ℝ, Fin 1 → ℂ), ℙ ℂ (Fin 2 → ℂ); 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨(Projectivization.affineOpen (K := ℂ) 0).indicator
      (fun x ↦ u₀ (Projectivization.affineChart (K := ℂ) (n := 1) 0 x 0)),
      ProjectiveLine.contMDiff_indicator_affineOpen 0 hu₀ hinv⟩
  let u₂ : C^∞⟮𝓘(ℝ, Fin 1 → ℂ), ℙ ℂ (Fin 2 → ℂ); 𝓘(ℝ, ℝ), ℝ⟯ := 0
  refine ⟨hn, σ, u₁, u₂, hσ, hσ.isGauduchon_conformal_exp_of_finrank_eq_one hn u₁,
    hσ.isGauduchon_conformal_exp_of_finrank_eq_one hn u₂, ?_⟩
  rintro ⟨c, hc⟩
  have hval0 : u₁ (ProjectiveLine.affineParam 0 0) = 1 :=
    (congrFun (ProjectiveLine.indicator_affineOpen_comp_affineParam 0 u₀) 0).trans (by simp [u₀])
  have hval1 : u₁ (ProjectiveLine.affineParam 1 0) = 0 := by
    have h := congrFun (ProjectiveLine.indicator_affineOpen_comp_affineParam_of_ne
      (show (0 : Fin 2) ≠ 1 by decide) u₀) 0
    simpa [u₁] using h
  have hc0 := hc (ProjectiveLine.affineParam 0 0)
  have hc1 := hc (ProjectiveLine.affineParam 1 0)
  simp only [u₂, ContMDiffMap.coe_zero, Pi.zero_apply, sub_zero, hval0, hval1] at hc0 hc1
  linarith

end HermitianManifold
