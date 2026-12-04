/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Hyperbolic.MeanCurvature.Killing
public import PaperLib.Geometry.Hyperbolic.MeanCurvature.Tangency
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback

/-!
# Translating Solitons, Conformal Minimality, and Graph PDEs in $\mathbb{H}^3$

Codimension-one $X$-translating solitons `TauCeti.Manifold.IsTranslator` satisfying
$H(\nu) = \langle \nu, X \rangle$ for every unit normal $\nu$, their conformal minimality
characterization (`isTranslator_mgradient_iff_minimal_rescale`) and hyperbolic specializations for
$\pm \partial_z$, parabolic $\xi$-translators `TauCeti.UpperHalfSpace.IsParabolicTranslator` in the
upper half-space model, and the uniformly elliptic vertical and lateral graph PDE equivalences.

## Main declarations

* `TauCeti.Manifold.IsTranslator`, `TauCeti.Manifold.isTranslator_def`,
  `TauCeti.Manifold.isTranslator_iff`, `TauCeti.Manifold.IsTranslator.neg_normal`,
  `TauCeti.Manifold.isTranslator_of_exists_unitNormal`,
  `TauCeti.Manifold.IsTranslator.comp_isom`,
  `TauCeti.Manifold.isTranslator_comp_localIsometry_iff`,
  `TauCeti.Manifold.isTranslator_mgradient_iff_minimal_rescale`.
* `TauCeti.UpperHalfSpace.hypSmoothMetric`,
  `TauCeti.UpperHalfSpace.isTranslator_conformalVerticalField_iff_minimal_rescale`,
  `TauCeti.UpperHalfSpace.isTranslator_neg_conformalVerticalField_iff_minimal_rescale`.
* `TauCeti.UpperHalfSpace.IsParabolicTranslator`,
  `TauCeti.UpperHalfSpace.IsParamParabolicTranslatorOn`,
  `TauCeti.UpperHalfSpace.IsParabolicTranslator.comp_similarity`,
  `TauCeti.UpperHalfSpace.isParamParabolicTranslatorOn_of_isParabolicTranslator`,
  `TauCeti.UpperHalfSpace.isParabolicTranslator_withMetric`.
* `TauCeti.UpperHalfSpace.graphEllipticMatrix`, `TauCeti.UpperHalfSpace.verticalGraphParam`,
  `TauCeti.UpperHalfSpace.verticalGraphHyp`, `TauCeti.UpperHalfSpace.lateralGraphParam`,
  `TauCeti.UpperHalfSpace.lateralGraphHyp`,
  `TauCeti.UpperHalfSpace.meanCurvature_verticalGraphParam`,
  `TauCeti.UpperHalfSpace.meanCurvature_lateralGraphParam`,
  `TauCeti.UpperHalfSpace.verticalGraph_isParamParabolicTranslatorOn_iff`,
  `TauCeti.UpperHalfSpace.lateralGraph_isParamParabolicTranslatorOn_iff`.
-/

@[expose] public section

open Bundle CovariantDerivative Function Manifold Metric Set WithLp
open PaperLib.Geometry.Riemannian
open scoped ContDiff Gradient InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Codimension-One Translating Solitons and Conformal Minimality -/

section IsTranslator

section Basic

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- A `C²` isometric immersion `φ : M → N` is an **`X`-translator** if for every `x : M` and
every unit normal `ν ∈ (range dφ_x)ᗮ`, the normalized mean curvature satisfies
`H(ν) = ⟪ν, X (φ x)⟫`. -/
def IsTranslator (φ : M → N) (X : Π y : N, TangentSpace I_N y) : Prop :=
  IsIsometricImmersion I_M I_N 2 φ ∧
    ∀ (x : M) (ν : TangentSpace I_N (φ x)),
      ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ → ‖ν‖ = 1 →
        normalizedMeanCurvature I_M I_N φ x ν = inner ℝ ν (X (φ x))

variable {I_M I_N}

/-- Definitional unfolding of `TauCeti.Manifold.IsTranslator`. -/
theorem isTranslator_def (φ : M → N) (X : Π y : N, TangentSpace I_N y) :
    IsTranslator I_M I_N φ X =
      (IsIsometricImmersion I_M I_N 2 φ ∧
        ∀ (x : M) (ν : TangentSpace I_N (φ x)),
          ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ → ‖ν‖ = 1 →
            normalizedMeanCurvature I_M I_N φ x ν = inner ℝ ν (X (φ x))) := rfl

/-- Characterization of `TauCeti.Manifold.IsTranslator`. -/
@[simp, grind =]
theorem isTranslator_iff (φ : M → N) (X : Π y : N, TangentSpace I_N y) :
    IsTranslator I_M I_N φ X ↔
      IsIsometricImmersion I_M I_N 2 φ ∧
        ∀ (x : M) (ν : TangentSpace I_N (φ x)),
          ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ → ‖ν‖ = 1 →
            normalizedMeanCurvature I_M I_N φ x ν = inner ℝ ν (X (φ x)) := Iff.rfl

/-- Orientation invariance of the translator equation under normal negation `ν ↦ -ν`. -/
theorem IsTranslator.neg_normal {φ : M → N} {X : Π y : N, TangentSpace I_N y}
    (h : IsTranslator I_M I_N φ X) {x : M} {ν : TangentSpace I_N (φ x)}
    (hν : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ) (hnorm : ‖ν‖ = 1) :
    normalizedMeanCurvature I_M I_N φ x (-ν) = inner ℝ (-ν) (X (φ x)) := by
  rw [normalizedMeanCurvature_neg, inner_neg_left, h.2 x ν hν hnorm]

/-- In codimension one (`dim E_N = dim E_M + 1`), checking `H(ν) = ⟪ν, X⟫` for a single unit
normal `ν₀` at each point `x : M` suffices for `IsTranslator I_M I_N φ X`. -/
theorem isTranslator_of_exists_unitNormal
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {X : Π y : N, TangentSpace I_N y}
    (hpt : ∀ x : M, ∃ ν₀ : TangentSpace I_N (φ x),
      ν₀ ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ ∧ ‖ν₀‖ = 1 ∧
        normalizedMeanCurvature I_M I_N φ x ν₀ = inner ℝ ν₀ (X (φ x))) :
    IsTranslator I_M I_N φ X := by
  refine ⟨hφ, fun x ν hν _ ↦ ?_⟩
  obtain ⟨ν₀, hν₀_mem, hν₀_norm, hν₀_eq⟩ := hpt x
  have hdim_orth :
      Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1 :=
    (finrank_orthogonal_range_mfderiv_eq_one_iff hφ x).mpr hcodim
  have hcol : ν = inner ℝ ν ν₀ • ν₀ :=
    eq_inner_smul_of_finrank_orthogonal_eq_one hdim_orth hν₀_mem hν₀_norm hν
  conv_lhs => rw [hcol]
  conv_rhs => rw [hcol]
  rw [normalizedMeanCurvature_smul, real_inner_smul_left, hν₀_eq]

/-- Equivariance of `IsTranslator` under a global Riemannian isometry `Φ : Isom I_N N`. -/
theorem IsTranslator.comp_isom [I_M.Boundaryless] [I_N.Boundaryless] [T2Space M]
    (Φ : Isom I_N N) {φ : M → N} {X : Π y : N, TangentSpace I_N y}
    (h : IsTranslator I_M I_N φ X) :
    IsTranslator I_M I_N (Φ ∘ φ) (isomPushforward Φ X) := by
  refine ⟨?_, fun x ν hν hν_norm ↦ ?_⟩
  · have hΦ_cd : ContMDiff I_N I_N 2 (Φ : N → N) := by
      rw [← Φ.coe_toDiffeomorph]
      exact Φ.toDiffeomorph.contMDiff.of_le (by simp)
    refine (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr
      ⟨hΦ_cd.comp h.1.contMDiff, fun z u v ↦ ?_⟩
    have hmd : MDifferentiableAt I_M I_N φ z := h.1.contMDiff.mdifferentiable (by norm_num) z
    rw [mfderiv_comp_apply z (Φ.mdifferentiableAt (φ z)) hmd u,
      mfderiv_comp_apply z (Φ.mdifferentiableAt (φ z)) hmd v,
      Φ.inner_mfderiv (φ z), h.1.inner_mfderiv z u v]
  · have hΦ_loc : IsLocalRiemannianIsometry I_N I_N (Φ : N → N) :=
      Φ.isLocalRiemannianIsometry
    let ν₀ : TangentSpace I_N (φ x) := mfderiv I_N I_N (Φ.symm : N → N) (Φ (φ x)) ν
    have hν_eq : mfderiv I_N I_N (Φ : N → N) (φ x) ν₀ = ν := by
      have hid : (Φ : N → N) ∘ (Φ.symm : N → N) = id := funext Φ.apply_symm_apply
      have hcomp := mfderiv_comp_apply (Φ (φ x)) (Φ.mdifferentiableAt (Φ.symm (Φ (φ x))))
        (Φ.symm.mdifferentiableAt (Φ (φ x))) ν
      have hcast : ∀ (y : N) (hy : y = φ x) (u : TangentSpace I_N y),
          mfderiv I_N I_N (Φ : N → N) y u =
            mfderiv I_N I_N (Φ : N → N) (φ x) (by rw [← hy]; exact u) := by
        rintro y rfl u; rfl
      have hν_comp :
          mfderiv I_N I_N ((Φ : N → N) ∘ (Φ.symm : N → N)) (Φ (φ x)) ν =
            mfderiv I_N I_N (Φ : N → N) (φ x) ν₀ := by
        rw [hcomp, hcast (Φ.symm (Φ (φ x))) (Φ.symm_apply_apply (φ x))]
        rfl
      rw [← hν_comp, hid, mfderiv_id, ContinuousLinearMap.id_apply]
    have hν₀_mem : ν₀ ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨u, rfl⟩
      have hmd : MDifferentiableAt I_M I_N φ x := h.1.contMDiff.mdifferentiable (by norm_num) x
      change inner ℝ (mfderiv I_M I_N φ x u) ν₀ = 0
      rw [← Φ.inner_mfderiv (φ x), hν_eq,
        ← mfderiv_comp_apply x (Φ.mdifferentiableAt (φ x)) hmd u]
      exact (Submodule.mem_orthogonal _ _).mp hν _ ⟨u, rfl⟩
    have hν₀_norm : ‖ν₀‖ = 1 := by
      rw [← Φ.norm_mfderiv (φ x) ν₀, hν_eq, hν_norm]
    have hH := normalizedMeanCurvature_comp_isometry hΦ_loc h.1.contMDiff x ν₀
    rw [hν_eq] at hH
    rw [hH, h.2 x ν₀ hν₀_mem hν₀_norm]
    change inner ℝ ν₀ (X (φ x)) =
      inner ℝ ν (mfderiv I_N I_N (Φ : N → N) (Φ.symm (Φ (φ x))) (X (Φ.symm (Φ (φ x)))))
    rw [Φ.symm_apply_apply, ← Φ.inner_mfderiv (φ x), hν_eq]

/-- Equivalence of `IsTranslator` under any local Riemannian isometry `Φ : N → N'` intertwining
smooth vector fields `X` and `X'`. -/
theorem isTranslator_comp_localIsometry_iff [I_M.Boundaryless] [I_N.Boundaryless] [T2Space M]
    {E_N' : Type*} [NormedAddCommGroup E_N'] [NormedSpace ℝ E_N'] [FiniteDimensional ℝ E_N']
    {H_N' : Type*} [TopologicalSpace H_N'] {I_N' : ModelWithCorners ℝ E_N' H_N'}
    [I_N'.Boundaryless]
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace H_N' N'] [IsManifold I_N' ∞ N']
    [RiemannianBundle (fun z : N' ↦ TangentSpace I_N' z)]
    [IsContMDiffRiemannianBundle I_N' ∞ E_N' (fun z : N' ↦ TangentSpace I_N' z)]
    {Φ : N → N'} (hΦ : IsLocalRiemannianIsometry I_N I_N' Φ)
    {φ : M → N} (hφ : ContMDiff I_M I_N 2 φ)
    {X : Π y : N, TangentSpace I_N y} {X' : Π z : N', TangentSpace I_N' z}
    (hX : ∀ y : N, X' (Φ y) = mfderiv I_N I_N' Φ y (X y)) :
    IsTranslator I_M I_N φ X ↔ IsTranslator I_M I_N' (Φ ∘ φ) X' := by
  have hiso_iff : IsIsometricImmersion I_M I_N 2 φ ↔
      IsIsometricImmersion I_M I_N' 2 (Φ ∘ φ) := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp),
      isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    constructor
    · rintro ⟨_, h1⟩
      refine ⟨(hΦ.contMDiff.of_le (by simp)).comp hφ, fun x u v ↦ ?_⟩
      have hmd : MDifferentiableAt I_M I_N φ x := hφ.mdifferentiable (by norm_num) x
      rw [mfderiv_comp_apply x (hΦ.mdifferentiableAt (φ x)) hmd u,
        mfderiv_comp_apply x (hΦ.mdifferentiableAt (φ x)) hmd v,
        hΦ.inner_mfderiv, h1 x u v]
    · rintro ⟨_, h2⟩
      refine ⟨hφ, fun x u v ↦ ?_⟩
      have hmd : MDifferentiableAt I_M I_N φ x := hφ.mdifferentiable (by norm_num) x
      have h3 := h2 x u v
      rwa [mfderiv_comp_apply x (hΦ.mdifferentiableAt (φ x)) hmd u,
        mfderiv_comp_apply x (hΦ.mdifferentiableAt (φ x)) hmd v, hΦ.inner_mfderiv] at h3
  constructor
  · intro h1
    refine ⟨hiso_iff.mp h1.1, fun x ν' hν' hν'_norm ↦ ?_⟩
    obtain ⟨e, he⟩ := hΦ.exists_linearIsometryEquiv_eq_mfderiv (φ x)
    let ν : TangentSpace I_N (φ x) := e.symm ν'
    have hν_eq : mfderiv I_N I_N' Φ (φ x) ν = ν' := by
      rw [← he]; exact e.apply_symm_apply ν'
    have hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
      have hmd : MDifferentiableAt I_M I_N φ x := hφ.mdifferentiable (by norm_num) x
      change inner ℝ (mfderiv I_M I_N φ x u) ν = 0
      rw [← hΦ.inner_mfderiv (φ x), hν_eq,
        ← mfderiv_comp_apply x (hΦ.mdifferentiableAt (φ x)) hmd u]
      exact (Submodule.mem_orthogonal _ _).mp hν' _ ⟨u, rfl⟩
    have hν_norm : ‖ν‖ = 1 := by
      simpa [ν, e.norm_map] using hν'_norm
    have hH := normalizedMeanCurvature_comp_isometry hΦ hφ x ν
    rw [hν_eq] at hH
    rw [hH, h1.2 x ν hν_mem hν_norm]
    change inner ℝ ν (X (φ x)) = inner ℝ ν' (X' (Φ (φ x)))
    rw [hX (φ x), ← hν_eq]
    exact (hΦ.inner_mfderiv (φ x) ν (X (φ x))).symm
  · intro h2
    refine ⟨hiso_iff.mpr h2.1, fun x ν hν hν_norm ↦ ?_⟩
    let ν' : TangentSpace I_N' (Φ (φ x)) := mfderiv I_N I_N' Φ (φ x) ν
    have hν'_mem : ν' ∈ (LinearMap.range (mfderiv I_M I_N' (Φ ∘ φ) x).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
      have hmd : MDifferentiableAt I_M I_N φ x := hφ.mdifferentiable (by norm_num) x
      change inner ℝ (mfderiv I_M I_N' (Φ ∘ φ) x u) ν' = 0
      rw [mfderiv_comp_apply x (hΦ.mdifferentiableAt (φ x)) hmd u, hΦ.inner_mfderiv]
      exact (Submodule.mem_orthogonal _ _).mp hν _ ⟨u, rfl⟩
    have hν'_norm : ‖ν'‖ = 1 := by
      obtain ⟨e, he⟩ := hΦ.exists_linearIsometryEquiv_eq_mfderiv (φ x)
      simpa [ν', ← he, e.norm_map] using hν_norm
    have hH := normalizedMeanCurvature_comp_isometry hΦ hφ x ν
    rw [← hH, h2.2 x ν' hν'_mem hν'_norm]
    change inner ℝ ν' (X' (Φ (φ x))) = inner ℝ ν (X (φ x))
    rw [hX (φ x)]
    exact hΦ.inner_mfderiv (φ x) ν (X (φ x))

end Basic

section ConformalMinimal

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [I_M.Boundaryless] [T2Space M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [I_N.Boundaryless]

/-- **Conformal minimality characterization of gradient translators.** For `ψ ∈ C^∞(N)` and a
`C^∞` isometric immersion `φ : (M, g_M) → (N, g_N)` with `0 < dim M`, `φ` is minimal in
`(N, e^{2ψ} g_N)` if and only if `φ` is a `(grad^{g_N} ψ)`-translator in `(N, g_N)`. -/
theorem isTranslator_mgradient_iff_minimal_rescale
    (g_M : ContMDiffRiemannianMetric I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x))
    (g_N : ContMDiffRiemannianMetric I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y))
    {ψ : N → ℝ} (hψ : ContMDiff I_N 𝓘(ℝ) ∞ ψ)
    {φ : M → N} (hφ : ContMDiff I_M I_N ∞ φ)
    (hiso : ∀ (x : M) (u v : TangentSpace I_M x),
      g_N.inner (φ x) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) = g_M.inner x u v)
    (hdim : 0 < Module.finrank ℝ E_M) :
    let f_N : N → ℝ := fun y ↦ Real.exp (2 * ψ y)
    let hf_N : ContMDiff I_N 𝓘(ℝ) ∞ f_N :=
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hψ)
    let hf_N_pos : ∀ y, 0 < f_N y := fun _ ↦ Real.exp_pos _
    let f_M : M → ℝ := fun z ↦ Real.exp (2 * ψ (φ z))
    let hf_M : ContMDiff I_M 𝓘(ℝ) ∞ f_M :=
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (hψ.comp hφ))
    let hf_M_pos : ∀ z, 0 < f_M z := fun _ ↦ Real.exp_pos _
    let g_N' := g_N.rescale f_N hf_N hf_N_pos
    let g_M' := g_M.rescale f_M hf_M hf_M_pos
    (∀ (x : M) (ν : TangentSpace I_N (φ x)),
      (∀ u : TangentSpace I_M x, g_N.inner (φ x) (mfderiv I_M I_N φ x u) ν = 0) →
        g_N.inner (φ x) ν ν = 1 →
          (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
             Bundle.instIsContMDiffRiemannianBundle g_M'
           let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y) :=
             Bundle.instIsContMDiffRiemannianBundle g_N'
           normalizedMeanCurvature I_M I_N φ x (Real.exp (-ψ (φ x)) • ν)) = 0) ↔
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y) :=
         Bundle.instIsContMDiffRiemannianBundle g_N
       IsTranslator I_M I_N φ (mgradient I_N ψ)) := by
  intro f_N hf_N hf_N_pos f_M hf_M hf_M_pos g_N' g_M'
  have hform (x : M) (ν : TangentSpace I_N (φ x))
      (hν_orth : ∀ u : TangentSpace I_M x, g_N.inner (φ x) (mfderiv I_M I_N φ x u) ν = 0) :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M'
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y) :=
         Bundle.instIsContMDiffRiemannianBundle g_N'
       normalizedMeanCurvature I_M I_N φ x (Real.exp (-ψ (φ x)) • ν)) =
      Real.exp (-ψ (φ x)) *
        ((let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
          let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
            Bundle.instIsContMDiffRiemannianBundle g_M
          let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
          let _ : IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y) :=
            Bundle.instIsContMDiffRiemannianBundle g_N
          normalizedMeanCurvature I_M I_N φ x ν) -
         (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
          g_N.inner (φ x) ν (mgradient I_N ψ (φ x)))) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
      Bundle.instIsContMDiffRiemannianBundle g_M'
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y) :=
      Bundle.instIsContMDiffRiemannianBundle g_N'
    exact normalizedMeanCurvature_rescale_exp_two_mul g_M g_N hψ hφ hiso hdim x hν_orth
  have himm :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
       IsIsometricImmersion I_M I_N 2 φ) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
    exact (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr
      ⟨hφ.of_le (by simp), hiso⟩
  constructor
  · intro hmin
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
      Bundle.instIsContMDiffRiemannianBundle g_M
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y) :=
      Bundle.instIsContMDiffRiemannianBundle g_N
    refine ⟨himm, fun x ν hν_mem hν_norm ↦ ?_⟩
    have hν_orth : ∀ u, g_N.inner (φ x) (mfderiv I_M I_N φ x u) ν = 0 := fun u ↦
      (Submodule.mem_orthogonal _ _).mp hν_mem _ ⟨u, rfl⟩
    have hν_n1 : g_N.inner (φ x) ν ν = 1 := by
      change inner ℝ ν ν = 1
      rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
    have h0 := hmin x ν hν_orth hν_n1
    rw [hform x ν hν_orth] at h0
    rcases mul_eq_zero.mp h0 with hexp | hdiff
    · exact absurd hexp (Real.exp_ne_zero _)
    · exact sub_eq_zero.mp hdiff
  · intro htr x ν hν_orth hν_n1
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
      Bundle.instIsContMDiffRiemannianBundle g_M
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y) :=
      Bundle.instIsContMDiffRiemannianBundle g_N
    have hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩; exact hν_orth u
    have hν_norm : ‖ν‖ = 1 := by
      rw [norm_eq_sqrt_real_inner]; change Real.sqrt (g_N.inner (φ x) ν ν) = 1
      rw [hν_n1, Real.sqrt_one]
    have htr_x := htr.2 x ν hν_mem hν_norm
    have hfx := hform x ν hν_orth
    change _ = Real.exp (-ψ (φ x)) *
      (normalizedMeanCurvature I_M I_N φ x ν - inner ℝ ν (mgradient I_N ψ (φ x))) at hfx
    rw [hfx, sub_eq_zero.mpr htr_x, mul_zero]

end ConformalMinimal

end IsTranslator

end TauCeti.Manifold

namespace TauCeti.UpperHalfSpace

open TauCeti.Manifold

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P₃" => WithLp 2 (ℝ² × ℝ)
local notation "J₃" => 𝓘(ℝ, P₃)
local notation "H³" => UpperHalfSpace ℝ²

/-! ### 2. Conformal Minimality of `±∂_z`-Translators and Parabolic `ξ`-Translators -/

section HyperbolicSolitons

private lemma contMDiff_mul_inv_height {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) : ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ) ∞
      (fun y : UpperHalfSpace E ↦ c * (height y)⁻¹) := by
  intro y
  have hs : ContDiffAt ℝ ∞ (fun p : WithLp 2 (E × ℝ) ↦ c * p.snd⁻¹) (y : WithLp 2 (E × ℝ)) :=
    contDiffAt_const.mul
      (((WithLp.sndL 2 ℝ E ℝ).contDiff.contDiffAt).inv (by simp [(height_pos y).ne']))
  have heq : (fun z : UpperHalfSpace E ↦ c * (height z)⁻¹) =
      (fun p : WithLp 2 (E × ℝ) ↦ c * p.snd⁻¹) ∘ coe :=
    funext fun z ↦ by simp only [Function.comp_apply, snd_coe]
  rw [heq]
  exact hs.contMDiffAt.comp y (contMDiff_coe.of_le le_top y)

/-- The standard upper-half-space hyperbolic metric viewed at smoothness order `∞`. -/
def hypSmoothMetric (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContMDiffRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞ (WithLp 2 (E × ℝ))
      (fun x : UpperHalfSpace E ↦ TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) where
  inner := (riemannianMetric (E := E)).inner
  symm := (riemannianMetric (E := E)).symm
  pos := (riemannianMetric (E := E)).pos
  isVonNBounded := (riemannianMetric (E := E)).isVonNBounded
  contMDiff := (riemannianMetric (E := E)).contMDiff.of_le le_top

section ConformalVertical

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [I_M.Boundaryless] [T2Space M]

/-- A `C^∞` isometric immersion `φ : M → UpperHalfSpace E` is minimal in
`(UpperHalfSpace E, e^{-2/z} g_hyp)` if and only if it is a `∂_z`-translator in
`UpperHalfSpace E`. -/
theorem isTranslator_conformalVerticalField_iff_minimal_rescale
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (g_M : ContMDiffRiemannianMetric I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x))
    {φ : M → UpperHalfSpace E} (hφ : ContMDiff I_M 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞ φ)
    (hiso : ∀ (x : M) (u v : TangentSpace I_M x),
      (hypSmoothMetric E).inner (φ x)
          (mfderiv I_M 𝓘(ℝ, WithLp 2 (E × ℝ)) φ x u)
          (mfderiv I_M 𝓘(ℝ, WithLp 2 (E × ℝ)) φ x v) = g_M.inner x u v)
    (hdim : 0 < Module.finrank ℝ E_M) :
    let J := 𝓘(ℝ, WithLp 2 (E × ℝ))
    let g_N := hypSmoothMetric E
    let ψ : UpperHalfSpace E → ℝ := fun y ↦ -(height y)⁻¹
    let hψ : ContMDiff J 𝓘(ℝ) ∞ ψ := by
      simpa only [neg_one_mul] using contMDiff_mul_inv_height (E := E) (-1)
    let f_N : UpperHalfSpace E → ℝ := fun y ↦ Real.exp (2 * ψ y)
    let hf_N : ContMDiff J 𝓘(ℝ) ∞ f_N := Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hψ)
    let f_M : M → ℝ := fun z ↦ Real.exp (2 * ψ (φ z))
    let hf_M : ContMDiff I_M 𝓘(ℝ) ∞ f_M :=
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (hψ.comp hφ))
    let g_N' := g_N.rescale f_N hf_N (fun y ↦ Real.exp_pos _)
    let g_M' := g_M.rescale f_M hf_M (fun z ↦ Real.exp_pos _)
    (∀ (x : M) (ν : TangentSpace J (φ x)),
      (∀ u : TangentSpace I_M x, g_N.inner (φ x) (mfderiv I_M J φ x u) ν = 0) →
        g_N.inner (φ x) ν ν = 1 →
          (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
             Bundle.instIsContMDiffRiemannianBundle g_M'
           let _ : RiemannianBundle (fun y : UpperHalfSpace E ↦ TangentSpace J y) :=
             ⟨g_N'.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle J ∞ (WithLp 2 (E × ℝ))
               (fun y : UpperHalfSpace E ↦ TangentSpace J y) :=
             Bundle.instIsContMDiffRiemannianBundle g_N'
           normalizedMeanCurvature I_M J φ x (Real.exp (-ψ (φ x)) • ν)) = 0) ↔
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M
       IsTranslator I_M J φ conformalVerticalField) := by
  intro J g_N ψ hψ f_N hf_N f_M hf_M g_N' g_M'
  have hmain := isTranslator_mgradient_iff_minimal_rescale g_M g_N hψ hφ hiso hdim
  dsimp only at hmain ⊢
  refine hmain.trans ?_
  have hgrad : mgradient J ψ = conformalVerticalField := by
    funext y
    exact mgradient_neg_inv_height y
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
    Bundle.instIsContMDiffRiemannianBundle g_M
  change IsTranslator I_M J φ (mgradient J ψ) ↔ _
  rw [hgrad]

/-- A `C^∞` isometric immersion `φ : M → UpperHalfSpace E` is minimal in
`(UpperHalfSpace E, e^{2/z} g_hyp)` if and only if it is a `(-∂_z)`-translator in
`UpperHalfSpace E`. -/
theorem isTranslator_neg_conformalVerticalField_iff_minimal_rescale
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (g_M : ContMDiffRiemannianMetric I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x))
    {φ : M → UpperHalfSpace E} (hφ : ContMDiff I_M 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞ φ)
    (hiso : ∀ (x : M) (u v : TangentSpace I_M x),
      (hypSmoothMetric E).inner (φ x)
          (mfderiv I_M 𝓘(ℝ, WithLp 2 (E × ℝ)) φ x u)
          (mfderiv I_M 𝓘(ℝ, WithLp 2 (E × ℝ)) φ x v) = g_M.inner x u v)
    (hdim : 0 < Module.finrank ℝ E_M) :
    let J := 𝓘(ℝ, WithLp 2 (E × ℝ))
    let g_N := hypSmoothMetric E
    let ψ : UpperHalfSpace E → ℝ := fun y ↦ (height y)⁻¹
    let hψ : ContMDiff J 𝓘(ℝ) ∞ ψ := by
      simpa only [one_mul] using contMDiff_mul_inv_height (E := E) 1
    let f_N : UpperHalfSpace E → ℝ := fun y ↦ Real.exp (2 * ψ y)
    let hf_N : ContMDiff J 𝓘(ℝ) ∞ f_N := Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hψ)
    let f_M : M → ℝ := fun z ↦ Real.exp (2 * ψ (φ z))
    let hf_M : ContMDiff I_M 𝓘(ℝ) ∞ f_M :=
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (hψ.comp hφ))
    let g_N' := g_N.rescale f_N hf_N (fun y ↦ Real.exp_pos _)
    let g_M' := g_M.rescale f_M hf_M (fun z ↦ Real.exp_pos _)
    (∀ (x : M) (ν : TangentSpace J (φ x)),
      (∀ u : TangentSpace I_M x, g_N.inner (φ x) (mfderiv I_M J φ x u) ν = 0) →
        g_N.inner (φ x) ν ν = 1 →
          (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
             Bundle.instIsContMDiffRiemannianBundle g_M'
           let _ : RiemannianBundle (fun y : UpperHalfSpace E ↦ TangentSpace J y) :=
             ⟨g_N'.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle J ∞ (WithLp 2 (E × ℝ))
               (fun y : UpperHalfSpace E ↦ TangentSpace J y) :=
             Bundle.instIsContMDiffRiemannianBundle g_N'
           normalizedMeanCurvature I_M J φ x (Real.exp (-ψ (φ x)) • ν)) = 0) ↔
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M
       IsTranslator I_M J φ (-conformalVerticalField)) := by
  intro J g_N ψ hψ f_N hf_N f_M hf_M g_N' g_M'
  have hmain := isTranslator_mgradient_iff_minimal_rescale g_M g_N hψ hφ hiso hdim
  dsimp only at hmain ⊢
  refine hmain.trans ?_
  have hgrad : mgradient J ψ = -conformalVerticalField := by
    funext y
    exact mgradient_inv_height y
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
    Bundle.instIsContMDiffRiemannianBundle g_M
  change IsTranslator I_M J φ (mgradient J ψ) ↔ _
  rw [hgrad]

end ConformalVertical

section ParabolicDef

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]

/-- A **parabolic `ξ`-translator** on `H³ = UpperHalfSpace ℝ²` for `ξ = a ∂_x + b ∂_y`
(`v = (a, b)`): a `C²` isometric surface immersion solving `H = ⟪N, constantHorizField v⟫`. -/
def IsParabolicTranslator [IsManifold I_M ∞ M]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    (φ : M → H³) (v : ℝ²) : Prop :=
  IsTranslator I_M J₃ φ (constantHorizField v)

variable {I_M}

theorem isParabolicTranslator_def [IsManifold I_M ∞ M]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    (φ : M → H³) (v : ℝ²) :
    IsParabolicTranslator I_M φ v = IsTranslator I_M J₃ φ (constantHorizField v) := rfl

@[simp, grind =]
theorem isParabolicTranslator_iff [IsManifold I_M ∞ M]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    (φ : M → H³) (v : ℝ²) :
    IsParabolicTranslator I_M φ v ↔ IsTranslator I_M J₃ φ (constantHorizField v) := Iff.rfl

/-- Similarity equivariance of parabolic translators: `similarity c hc A b` sends a `v`-translator
to a `(c • A v)`-translator. -/
theorem IsParabolicTranslator.comp_similarity [IsManifold I_M ∞ M]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    [I_M.Boundaryless] [T2Space M]
    {φ : M → H³} {v : ℝ²}
    (h : IsParabolicTranslator I_M φ v) (c : ℝ) (hc : 0 < c) (A : ℝ² ≃ₗᵢ[ℝ] ℝ²) (b : ℝ²) :
    IsParabolicTranslator I_M (similarity c hc A b ∘ φ) (c • A v) := by
  have hpush : isomPushforward (similarity c hc A b) (constantHorizField v) =
      constantHorizField (c • A v) := by
    funext y
    apply (tangentSpaceCastModel J₃ y).injective
    rw [isomPushforward_apply, tangentSpaceCastModel_constantHorizField]
    have hsim := tangentSpaceCastModel_mfderiv_similarity c hc A b
      ((similarity c hc A b).symm y) (constantHorizField v ((similarity c hc A b).symm y))
    have hvec :
        c • LinearIsometryEquiv.withLpProdCongr 2 A (.refl ℝ ℝ)
            (tangentSpaceCastModel J₃ ((similarity c hc A b).symm y)
              (constantHorizField v ((similarity c hc A b).symm y))) =
          toLp 2 (c • A v, (0 : ℝ)) := by
      rw [tangentSpaceCastModel_constantHorizField]
      apply (WithLp.ext_iff 2).mpr
      refine Prod.ext ?_ (by simp)
      ext k; fin_cases k <;> simp [LinearIsometryEquiv.withLpProdCongr_apply]
    have hcomp_id :
        ∀ (w : H³) (hw : w = y) (u : TangentSpace J₃ w),
          tangentSpaceCastModel J₃ w u = toLp 2 (c • A v, (0 : ℝ)) →
            tangentSpaceCastModel J₃ y (by rw [← hw]; exact u) = toLp 2 (c • A v, (0 : ℝ)) := by
      rintro w rfl u hu; exact hu
    exact hcomp_id _ (RiemannianIsometry.apply_symm_apply _ y) _ (hsim.trans hvec)
  rw [isParabolicTranslator_def, ← hpush]
  exact h.comp_isom (similarity c hc A b)

end ParabolicDef

end HyperbolicSolitons

section ParametricParabolicTranslator

/-- Local parametric parabolic `ξ`-translator condition on `s ⊆ ℝ²`: `φ : ℝ² → H³` is regular
on `s` and solves `H = ((N^e)₀ v₀ + (N^e)₁ v₁) / z` on `s`. -/
def IsParamParabolicTranslatorOn (φ : ℝ² → H³) (v : ℝ²) (s : Set ℝ²) : Prop :=
  ∀ p ∈ s, ParametricSurface.normalCross (euclideanParam φ) p ≠ 0 ∧
    hypParamMeanCurvature φ p =
      (ParametricSurface.unitNormal (euclideanParam φ) p 0 * v 0 +
        ParametricSurface.unitNormal (euclideanParam φ) p 1 * v 1) / height (φ p)

theorem isParamParabolicTranslatorOn_def (φ : ℝ² → H³) (v : ℝ²) (s : Set ℝ²) :
    IsParamParabolicTranslatorOn φ v s =
      (∀ p ∈ s, ParametricSurface.normalCross (euclideanParam φ) p ≠ 0 ∧
        hypParamMeanCurvature φ p =
          (ParametricSurface.unitNormal (euclideanParam φ) p 0 * v 0 +
            ParametricSurface.unitNormal (euclideanParam φ) p 1 * v 1) / height (φ p)) := rfl

@[simp, grind =]
theorem isParamParabolicTranslatorOn_iff (φ : ℝ² → H³) (v : ℝ²) (s : Set ℝ²) :
    IsParamParabolicTranslatorOn φ v s ↔
      ∀ p ∈ s, ParametricSurface.normalCross (euclideanParam φ) p ≠ 0 ∧
        hypParamMeanCurvature φ p =
          (ParametricSurface.unitNormal (euclideanParam φ) p 0 * v 0 +
            ParametricSurface.unitNormal (euclideanParam φ) p 1 * v 1) / height (φ p) := Iff.rfl

/-- Restricting the parameter domain preserves `IsParamParabolicTranslatorOn`. -/
theorem IsParamParabolicTranslatorOn.mono {φ : ℝ² → H³} {v : ℝ²} {s t : Set ℝ²}
    (h : IsParamParabolicTranslatorOn φ v s) (hts : t ⊆ s) :
    IsParamParabolicTranslatorOn φ v t := fun p hp ↦ h p (hts hp)

private lemma inner_hypUnitNormal_constantHorizField (φ : ℝ² → H³) (p : ℝ²) (v : ℝ²) :
    inner ℝ (hypUnitNormal φ p) (constantHorizField v (φ p)) =
      (ParametricSurface.unitNormal (euclideanParam φ) p 0 * v 0 +
        ParametricSurface.unitNormal (euclideanParam φ) p 1 * v 1) / height (φ p) := by
  rw [inner_def, ← hypModelToFin3.inner_map_map,
    hypModelToFin3_tangentSpaceCastModel_hypUnitNormal,
    tangentSpaceCastModel_constantHorizField, real_inner_smul_left]
  have hfin3 : hypModelToFin3 (toLp 2 (v, (0 : ℝ))) = toLp 2 ![v 0, v 1, 0] := rfl
  rw [hfin3, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  have hz : (height (φ p)) ≠ 0 := (height_pos (φ p)).ne'
  have htop :
      height (φ p) * (∑ i : Fin 3, ParametricSurface.unitNormal (euclideanParam φ) p i *
        ![v 0, v 1, 0] i) / height (φ p) ^ 2 =
      (ParametricSurface.unitNormal (euclideanParam φ) p 0 * v 0 +
        ParametricSurface.unitNormal (euclideanParam φ) p 1 * v 1) / height (φ p) := by
    rw [Fin.sum_univ_three]
    have hcomm :
        ParametricSurface.unitNormal (euclideanParam φ) p 0 * ![v 0, v 1, 0] 0 +
            ParametricSurface.unitNormal (euclideanParam φ) p 1 * ![v 0, v 1, 0] 1 +
          ParametricSurface.unitNormal (euclideanParam φ) p 2 * ![v 0, v 1, 0] 2 =
        ParametricSurface.unitNormal (euclideanParam φ) p 0 * v 0 +
          ParametricSurface.unitNormal (euclideanParam φ) p 1 * v 1 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hcomm]
    field_simp [hz]
  simpa only [Fin.sum_univ_three, mul_comm] using htop

/-- `C²` reparametrization invariance of `IsParamParabolicTranslatorOn` (for both orientation-
preserving and orientation-reversing diffeomorphisms with `det ≠ 0`). -/
theorem IsParamParabolicTranslatorOn.comp_reparam {φ : ℝ² → H³} {v : ℝ²} {s t : Set ℝ²}
    {ψ : ℝ² → ℝ²} (h : IsParamParabolicTranslatorOn φ v s) (hmaps : MapsTo ψ t s)
    (hφ : ∀ p ∈ t, ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 φ (ψ p)) (hψ : ∀ p ∈ t, ContDiffAt ℝ 2 ψ p)
    (hdet : ∀ p ∈ t, (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ ψ p)).det ≠ 0) :
    IsParamParabolicTranslatorOn (φ ∘ ψ) v t := by
  intro p hp
  obtain ⟨hnc, hH⟩ := h (ψ p) (hmaps hp)
  have heu : euclideanParam (φ ∘ ψ) = euclideanParam φ ∘ ψ := rfl
  have hσd : DifferentiableAt ℝ (euclideanParam φ) (ψ p) :=
    (contDiffAt_euclideanParam (hφ p hp)).differentiableAt (by norm_num)
  have hψd : DifferentiableAt ℝ ψ p := (hψ p hp).differentiableAt (by norm_num)
  have hσ2 : ContDiffAt ℝ 2 (euclideanParam φ) (ψ p) := contDiffAt_euclideanParam (hφ p hp)
  rw [heu, ParametricSurface.normalCross_comp hσd hψd]
  refine ⟨smul_ne_zero (hdet p hp) hnc, ?_⟩
  rw [← heu, hypParamMeanCurvature_def, heu]
  rcases lt_or_gt_of_ne (hdet p hp) with hneg | hpos
  · rw [ParametricSurface.meanCurvature_comp_of_det_neg hσ2 (hψ p hp) hneg,
      ParametricSurface.unitNormal_comp_of_det_neg hσd hψd hneg]
    have hneg_eq :
        height ((φ ∘ ψ) p) * (-ParametricSurface.meanCurvature (euclideanParam φ) (ψ p)) +
          (-ParametricSurface.unitNormal (euclideanParam φ) (ψ p)) 2 =
        -hypParamMeanCurvature φ (ψ p) := by
      rw [hypParamMeanCurvature_def]; simp; ring
    rw [hneg_eq, hH]
    simp only [PiLp.neg_apply, Function.comp_apply]
    ring
  · rw [ParametricSurface.meanCurvature_comp_of_det_pos hσ2 (hψ p hp) hpos,
      ParametricSurface.unitNormal_comp_of_det_pos hσd hψd hpos]
    exact hH

/-- **Intrinsic-to-parametric parabolic translator bridge.** If `φ : M → H³` is a parabolic
`v`-translator on a boundaryless 2-manifold `M` and `u : ℝ² → M` is a `C²` local parametrization
regular on `s ⊆ ℝ²`, then `φ ∘ u` satisfies `IsParamParabolicTranslatorOn (φ ∘ u) v s`. -/
theorem isParamParabolicTranslatorOn_of_isParabolicTranslator
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [I_M.Boundaryless] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    (hdim : Module.finrank ℝ E_M = 2)
    {φ : M → H³} {v : ℝ²} (h : IsParabolicTranslator I_M φ v)
    {u : ℝ² → M} {s : Set ℝ²} (hu : ∀ p ∈ s, ContMDiffAt 𝓘(ℝ, ℝ²) I_M 2 u p)
    (hnc : ∀ p ∈ s, ParametricSurface.normalCross (euclideanParam (φ ∘ u)) p ≠ 0) :
    IsParamParabolicTranslatorOn (φ ∘ u) v s := by
  intro p hp
  refine ⟨hnc p hp, ?_⟩
  have hφu : ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 (φ ∘ u) p :=
    (h.1.contMDiff (u p)).comp p (hu p hp)
  have hnc_p := hnc p hp
  have hbridge := normalizedMeanCurvature_comp_localParam_eq_hypParamMeanCurvature hdim h.1
    (hu p hp) hnc_p
  have hrange : LinearMap.range (mfderiv I_M J₃ φ (u p)).toLinearMap =
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ²) J₃ (φ ∘ u) p).toLinearMap := by
    have hφ_md : MDifferentiableAt I_M J₃ φ (u p) :=
      (h.1.contMDiff (u p)).mdifferentiableAt (by norm_num)
    have hu_md : MDifferentiableAt 𝓘(ℝ, ℝ²) I_M u p := (hu p hp).mdifferentiableAt (by norm_num)
    have hcomp_inj : Injective (mfderiv 𝓘(ℝ, ℝ²) J₃ (φ ∘ u) p) := fun v₁ v₂ hv ↦ by
      have hinj_e := (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero
        (euclideanParam (φ ∘ u)) p).mpr hnc_p
      have hφu_md : MDifferentiableAt 𝓘(ℝ, ℝ²) J₃ (φ ∘ u) p := hφu.mdifferentiableAt (by norm_num)
      apply hinj_e
      rw [← hypModelToFin3_tangentSpaceCastModel_mfderiv hφu_md v₁,
        ← hypModelToFin3_tangentSpaceCastModel_mfderiv hφu_md v₂, hv]
    have hu_inj : Injective (mfderiv 𝓘(ℝ, ℝ²) I_M u p) := fun v₁ v₂ hv ↦ by
      apply hcomp_inj
      rw [mfderiv_comp p hφ_md hu_md, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hv]
    have hfin_tan : Module.finrank ℝ (TangentSpace I_M (u p)) = Module.finrank ℝ ℝ² := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin, hdim]
    have hu_bij : Bijective (mfderiv 𝓘(ℝ, ℝ²) I_M u p) :=
      ⟨hu_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_tan.symm).mp hu_inj⟩
    ext z
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    refine ⟨fun ⟨w, hw⟩ ↦ let ⟨q, hq⟩ := hu_bij.2 w; ⟨q, ?_⟩,
      fun ⟨q, hq⟩ ↦ ⟨mfderiv 𝓘(ℝ, ℝ²) I_M u p q, ?_⟩⟩
    · rw [mfderiv_comp_apply p hφ_md hu_md, hq, hw]
    · rw [← mfderiv_comp_apply p hφ_md hu_md, hq]
  have hν_mem : hypUnitNormal (φ ∘ u) p ∈
      (LinearMap.range (mfderiv I_M J₃ φ (u p)).toLinearMap)ᗮ := by
    rw [hrange]
    exact hypUnitNormal_mem_orthogonal (hφu.mdifferentiableAt (by norm_num))
  have htr : normalizedMeanCurvature I_M J₃ φ (u p) (hypUnitNormal (φ ∘ u) p) =
      inner ℝ (hypUnitNormal (φ ∘ u) p) (constantHorizField v ((φ ∘ u) p)) :=
    h.2 (u p) (hypUnitNormal (φ ∘ u) p) hν_mem (norm_hypUnitNormal hnc_p)
  rw [← hbridge, htr, inner_hypUnitNormal_constantHorizField]

/-- Helper for `isParabolicTranslator_withMetric`: local inverse chart on `WithMetric g` over
an open subset `U : Opens ℝ²` maps `(extChartAt 𝓘(ℝ, ℝ²) x).symm` smoothly back to `id` in `ℝ²`. -/
private lemma ofWithMetric_extChartAt_symm_eq {U : TopologicalSpace.Opens ℝ²}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ²) ∞ ℝ² (fun x : U ↦ TangentSpace 𝓘(ℝ, ℝ²) x))
    (x : WithMetric g) :
    (fun q : ℝ² ↦ (((extChartAt 𝓘(ℝ, ℝ²) x).symm q).ofWithMetric : ℝ²)) =ᶠ[𝓝 (x.ofWithMetric : ℝ²)]
      id := by
  have htarget : (x.ofWithMetric : ℝ²) ∈ (extChartAt 𝓘(ℝ, ℝ²) x.ofWithMetric).target := by
    have hch : extChartAt 𝓘(ℝ, ℝ²) x.ofWithMetric x.ofWithMetric = (x.ofWithMetric : ℝ²) := by
      simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
    rw [← hch]
    exact mem_extChartAt_target x.ofWithMetric
  filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, ℝ²)) x.ofWithMetric).mem_nhds htarget]
    with q hq
  rw [WithMetric.extChartAt_symm_apply x q, WithMetric.ofWithMetric_toWithMetric]
  exact (extChartAt 𝓘(ℝ, ℝ²) x.ofWithMetric).right_inv hq

/-- **Converse parametric-to-intrinsic parabolic translator builder.** Given a smooth regular
immersion `φ : U → H³` on an open subset `U : Opens ℝ²`, endowing `U` with the pulled-back
hyperbolic metric turns `φ ∘ WithMetric.ofWithMetric` into an `IsParabolicTranslator` whenever
the parametric parabolic translator equation holds on `U`. -/
theorem isParabolicTranslator_withMetric {U : TopologicalSpace.Opens ℝ²} {φ : ℝ² → H³} {v : ℝ²}
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ ∞ φ U)
    (hnc : ∀ p ∈ U, ParametricSurface.normalCross (euclideanParam φ) p ≠ 0)
    (hpar : IsParamParabolicTranslatorOn φ v U) :
    let g_H := hypSmoothMetric ℝ²
    let φU : U → H³ := fun x ↦ φ x.1
    let hφU : ContMDiff 𝓘(ℝ, ℝ²) J₃ (∞ + 1) φU := by
      have hcd : ContMDiff 𝓘(ℝ, ℝ²) J₃ ∞ φU := fun x ↦
        (hφ.contMDiffAt (U.isOpen.mem_nhds x.2)).comp x
          (contMDiff_subtype_val (U := U).contMDiffAt (x := x))
      simpa only [show (∞ : ℕ∞ω) + 1 = ∞ from rfl] using hcd
    let hinj : ∀ x : U, Injective (mfderiv 𝓘(ℝ, ℝ²) J₃ φU x) := fun x v₁ v₂ hv ↦ by
      have hmdφ : MDifferentiableAt 𝓘(ℝ, ℝ²) J₃ φ x.1 :=
        (hφ.contMDiffAt (U.isOpen.mem_nhds x.2)).mdifferentiableAt (by simp)
      have hsub : mfderiv 𝓘(ℝ, ℝ²) J₃ φU x =
          (mfderiv 𝓘(ℝ, ℝ²) J₃ φ x.1).comp (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) Subtype.val x) :=
        mfderiv_comp x hmdφ (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      have hsub_inj : Injective (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) (Subtype.val : U → ℝ²) x) :=
        TauCeti.Manifold.mfderiv_subtype_val_injective x
      have hφ_inj : Injective (mfderiv 𝓘(ℝ, ℝ²) J₃ φ x.1) := fun w₁ w₂ hw ↦ by
        have hinj_e := (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero
          (euclideanParam φ) x.1).mpr (hnc x.1 x.2)
        apply hinj_e
        rw [← hypModelToFin3_tangentSpaceCastModel_mfderiv hmdφ w₁,
          ← hypModelToFin3_tangentSpaceCastModel_mfderiv hmdφ w₂, hw]
      apply hsub_inj; apply hφ_inj
      simpa only [hsub, ContinuousLinearMap.comp_apply] using hv
    let gU := g_H.pullback φU hφU hinj
    IsParabolicTranslator (I_M := 𝓘(ℝ, ℝ²)) (M := WithMetric gU)
      (fun x ↦ φ x.ofWithMetric.1) v := by
  intro g_H φU hφU hinj gU
  let Ψ : WithMetric gU → H³ := fun x ↦ φ x.ofWithMetric.1
  have hΨ_imm : IsIsometricImmersion 𝓘(ℝ, ℝ²) J₃ 2 Ψ := by
    refine (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr
      ⟨((hφU.of_le (by simp : (2 : ℕ∞ω) ≤ ∞ + 1)).comp
        (WithMetric.contMDiff_ofWithMetric (g := gU))).of_le (by simp), fun x u₁ u₂ ↦ ?_⟩
    rw [WithMetric.inner_def x u₁ u₂]
    have hcomp1 : mfderiv 𝓘(ℝ, ℝ²) J₃ Ψ x u₁ =
        mfderiv 𝓘(ℝ, ℝ²) J₃ φU x.ofWithMetric
          (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) WithMetric.ofWithMetric x u₁) :=
      mfderiv_comp_apply x ((hφU.of_le le_self_add).mdifferentiable (by simp : (∞ + 1 : ℕ∞ω) ≠ 0) _)
        (WithMetric.contMDiff_ofWithMetric.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0) x) u₁
    have hcomp2 : mfderiv 𝓘(ℝ, ℝ²) J₃ Ψ x u₂ =
        mfderiv 𝓘(ℝ, ℝ²) J₃ φU x.ofWithMetric
          (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) WithMetric.ofWithMetric x u₂) :=
      mfderiv_comp_apply x ((hφU.of_le le_self_add).mdifferentiable (by simp : (∞ + 1 : ℕ∞ω) ≠ 0) _)
        (WithMetric.contMDiff_ofWithMetric.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0) x) u₂
    rw [hcomp1, hcomp2]
    change inner ℝ (mfderiv 𝓘(ℝ, ℝ²) J₃ φU x.ofWithMetric
          (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) WithMetric.ofWithMetric x u₁))
        (mfderiv 𝓘(ℝ, ℝ²) J₃ φU x.ofWithMetric
          (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) WithMetric.ofWithMetric x u₂)) =
      gU.inner x.ofWithMetric _ _
    exact (g_H.pullback_inner φU hφU hinj x.ofWithMetric _ _).symm
  have hdimP : Module.finrank ℝ P₃ = Module.finrank ℝ ℝ² + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ² × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  rw [isParabolicTranslator_iff]
  refine isTranslator_of_exists_unitNormal hdimP hΨ_imm fun x ↦ ?_
  let p : ℝ² := x.ofWithMetric.1
  have hp : p ∈ (U : Set ℝ²) := x.ofWithMetric.2
  let u : ℝ² → WithMetric gU := (extChartAt 𝓘(ℝ, ℝ²) x).symm
  have hext_x : extChartAt 𝓘(ℝ, ℝ²) x x = p := by
    rw [WithMetric.extChartAt_apply]
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, p]
  have hu_at : u p = x := by
    rw [← hext_x]
    exact (extChartAt 𝓘(ℝ, ℝ²) x).left_inv (mem_extChartAt_source x)
  have hu_cd : ContMDiffAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) 2 u p := by
    rw [← hext_x]
    exact (contMDiffWithinAt_extChartAt_symm_target_self (n := 2) x).contMDiffAt
      (extChartAt_target_mem_nhds x)
  have hΨu_ev : Ψ ∘ u =ᶠ[𝓝 p] φ := by
    filter_upwards [ofWithMetric_extChartAt_symm_eq gU x] with q hq
    exact congrArg φ hq
  have heu_ev : euclideanParam (Ψ ∘ u) =ᶠ[𝓝 p] euclideanParam φ := by
    filter_upwards [hΨu_ev] with q hq
    have hqu : Ψ (u q) = φ q := hq
    simp [euclideanParam_def, hqu]
  have hnc_u : ParametricSurface.normalCross (euclideanParam (Ψ ∘ u)) p ≠ 0 := by
    have hfd : fderiv ℝ (euclideanParam (Ψ ∘ u)) p = fderiv ℝ (euclideanParam φ) p :=
      heu_ev.fderiv_eq
    have hnc_eq : ParametricSurface.normalCross (euclideanParam (Ψ ∘ u)) p =
        ParametricSurface.normalCross (euclideanParam φ) p := by
      simp [ParametricSurface.normalCross_def, ParametricSurface.paramTangent_def, hfd]
    rw [hnc_eq]
    exact hnc p hp
  have hH_eq : hypParamMeanCurvature (Ψ ∘ u) p = hypParamMeanCurvature φ p := by
    have hfd : fderiv ℝ (euclideanParam (Ψ ∘ u)) =ᶠ[𝓝 p] fderiv ℝ (euclideanParam φ) :=
      Filter.EventuallyEq.fderiv heu_ev
    have hun_eq : ParametricSurface.unitNormal (euclideanParam (Ψ ∘ u)) p =
        ParametricSurface.unitNormal (euclideanParam φ) p := by
      simp [ParametricSurface.unitNormal_def, ParametricSurface.normalCross_def,
        ParametricSurface.paramTangent_def, hfd.eq_of_nhds]
    have hff1 : ParametricSurface.firstFundForm (euclideanParam (Ψ ∘ u)) p =
        ParametricSurface.firstFundForm (euclideanParam φ) p := by
      ext i j
      simp [ParametricSurface.firstFundForm_apply, ParametricSurface.paramTangent_def,
        hfd.eq_of_nhds]
    have hsd : ∀ i j, ParametricSurface.paramSecondDeriv (euclideanParam (Ψ ∘ u)) p i j =
        ParametricSurface.paramSecondDeriv (euclideanParam φ) p i j := fun i j ↦ by
      have htan : (fun q ↦ ParametricSurface.paramTangent (euclideanParam (Ψ ∘ u)) q j) =ᶠ[𝓝 p]
          fun q ↦ ParametricSurface.paramTangent (euclideanParam φ) q j := by
        filter_upwards [hfd] with q hq
        simp [ParametricSurface.paramTangent_def, hq]
      simp [ParametricSurface.paramSecondDeriv_def, htan.fderiv_eq]
    have hff2 : ParametricSurface.secondFundFormMat (euclideanParam (Ψ ∘ u)) p =
        ParametricSurface.secondFundFormMat (euclideanParam φ) p := by
      ext i j; simp [ParametricSurface.secondFundFormMat_apply, hsd i j, hun_eq]
    have hmc : ParametricSurface.meanCurvature (euclideanParam (Ψ ∘ u)) p =
        ParametricSurface.meanCurvature (euclideanParam φ) p := by
      simp [ParametricSurface.meanCurvature_def, ParametricSurface.weingartenMatrix_def, hff1, hff2]
    have hval : (Ψ ∘ u) p = φ p := by rw [Function.comp_apply, hu_at]
    rw [hypParamMeanCurvature_def, hypParamMeanCurvature_def, hmc, hun_eq, hval]
  have hrange : LinearMap.range (mfderiv 𝓘(ℝ, ℝ²) J₃ Ψ (u p)).toLinearMap =
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ²) J₃ (Ψ ∘ u) p).toLinearMap := by
    have hΨ_md : MDifferentiableAt 𝓘(ℝ, ℝ²) J₃ Ψ (u p) :=
      (hΨ_imm.contMDiff (u p)).mdifferentiableAt (by norm_num)
    have hu_md : MDifferentiableAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) u p := hu_cd.mdifferentiableAt (by norm_num)
    have hcomp_inj : Injective (mfderiv 𝓘(ℝ, ℝ²) J₃ (Ψ ∘ u) p) := fun v₁ v₂ hv ↦ by
      have hΨu_md : MDifferentiableAt 𝓘(ℝ, ℝ²) J₃ (Ψ ∘ u) p :=
        hΨ_md.comp p hu_md
      have hinj_e := (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero
        (euclideanParam (Ψ ∘ u)) p).mpr hnc_u
      apply hinj_e
      rw [← hypModelToFin3_tangentSpaceCastModel_mfderiv hΨu_md v₁,
        ← hypModelToFin3_tangentSpaceCastModel_mfderiv hΨu_md v₂, hv]
    have hu_inj : Injective (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) u p) := fun v₁ v₂ hv ↦ by
      apply hcomp_inj
      rw [mfderiv_comp p hΨ_md hu_md, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hv]
    have hu_bij : Bijective (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) u p) :=
      ⟨hu_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hu_inj⟩
    ext z
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    refine ⟨fun ⟨w, hw⟩ ↦ let ⟨q, hq⟩ := hu_bij.2 w; ⟨q, ?_⟩,
      fun ⟨q, hq⟩ ↦ ⟨mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) u p q, ?_⟩⟩
    · rw [mfderiv_comp_apply p hΨ_md hu_md, hq, hw]
    · rw [← mfderiv_comp_apply p hΨ_md hu_md, hq]
  have hT2 : T2Space (WithMetric gU) :=
    (WithMetric.homeomorph gU).symm.t2Space
  let ν_u : TangentSpace J₃ (Ψ (u p)) := hypUnitNormal (Ψ ∘ u) p
  have hνu_mem : ν_u ∈ (LinearMap.range (mfderiv 𝓘(ℝ, ℝ²) J₃ Ψ (u p)).toLinearMap)ᗮ := by
    rw [hrange]
    have hΨu_md : MDifferentiableAt 𝓘(ℝ, ℝ²) J₃ (Ψ ∘ u) p :=
      ((hΨ_imm.contMDiff (u p)).comp p hu_cd).mdifferentiableAt (by norm_num)
    exact hypUnitNormal_mem_orthogonal hΨu_md
  have hνu_norm : ‖ν_u‖ = 1 := norm_hypUnitNormal hnc_u
  have hbridge := normalizedMeanCurvature_comp_localParam_eq_hypParamMeanCurvature
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hΨ_imm hu_cd hnc_u
  have hνu_eq : normalizedMeanCurvature 𝓘(ℝ, ℝ²) J₃ Ψ (u p) ν_u =
      inner ℝ ν_u (constantHorizField v (Ψ (u p))) := by
    rw [hbridge, hH_eq, (hpar p hp).2]
    have hfd : fderiv ℝ (euclideanParam (Ψ ∘ u)) p = fderiv ℝ (euclideanParam φ) p :=
      heu_ev.fderiv_eq
    have hun_eq : ParametricSurface.unitNormal (euclideanParam (Ψ ∘ u)) p =
        ParametricSurface.unitNormal (euclideanParam φ) p := by
      simp [ParametricSurface.unitNormal_def, ParametricSurface.normalCross_def,
        ParametricSurface.paramTangent_def, hfd]
    have hval : (Ψ ∘ u) p = φ p := by rw [Function.comp_apply, hu_at]
    rw [← hun_eq, ← hval]
    exact (inner_hypUnitNormal_constantHorizField (Ψ ∘ u) p v).symm
  have hcast : ∀ (y : WithMetric gU) (hy : y = x) (w : TangentSpace J₃ (Ψ y)),
      w ∈ (LinearMap.range (mfderiv 𝓘(ℝ, ℝ²) J₃ Ψ y).toLinearMap)ᗮ → ‖w‖ = 1 →
      normalizedMeanCurvature 𝓘(ℝ, ℝ²) J₃ Ψ y w =
        inner ℝ w (constantHorizField v (Ψ y)) →
      ∃ ν₀ : TangentSpace J₃ (Ψ x),
        ν₀ ∈ (LinearMap.range (mfderiv 𝓘(ℝ, ℝ²) J₃ Ψ x).toLinearMap)ᗮ ∧ ‖ν₀‖ = 1 ∧
        normalizedMeanCurvature 𝓘(ℝ, ℝ²) J₃ Ψ x ν₀ =
          inner ℝ ν₀ (constantHorizField v (Ψ x)) := by
    rintro y rfl w hw1 hw2 hw3; exact ⟨w, hw1, hw2, hw3⟩
  exact hcast (u p) hu_at ν_u hνu_mem hνu_norm hνu_eq

end ParametricParabolicTranslator

/-! ### 3. Graphical Elliptic Matrix, Vertical & Lateral Graph PDEs -/

section GraphPDEs

/-- Inverse graphical metric matrix `g^{ij}(q) = δ_{ij} - q_i q_j / (1 + ‖q‖²)`. -/
def graphEllipticMatrix (q : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 - (1 + ‖q‖ ^ 2)⁻¹ • Matrix.of fun i j ↦ q i * q j

theorem graphEllipticMatrix_def (q : ℝ²) :
    graphEllipticMatrix q = 1 - (1 + ‖q‖ ^ 2)⁻¹ • Matrix.of fun i j ↦ q i * q j := rfl

@[simp, grind =]
theorem graphEllipticMatrix_apply (q : ℝ²) (i j : Fin 2) :
    graphEllipticMatrix q i j =
      (if i = j then 1 else 0) - (1 + ‖q‖ ^ 2)⁻¹ * (q i * q j) := by
  simp [graphEllipticMatrix_def, Matrix.one_apply]

/-- `graphEllipticMatrix` is symmetric. -/
theorem graphEllipticMatrix_isSymm (q : ℝ²) : (graphEllipticMatrix q).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, graphEllipticMatrix_apply]
  split_ifs with h1 h2 h2
  · ring
  · exfalso; exact h2 h1.symm
  · exfalso; exact h1 h2.symm
  · ring

/-- `graphEllipticMatrix` entries are `C^∞` functions of `q : ℝ²`. -/
theorem contDiff_graphEllipticMatrix_entry (i j : Fin 2) :
    ContDiff ℝ ∞ fun q : ℝ² ↦ graphEllipticMatrix q i j := by
  have hnorm_sq : ContDiff ℝ ∞ fun q : ℝ² ↦ ‖q‖ ^ 2 := by
    have heq : (fun q : ℝ² ↦ ‖q‖ ^ 2) = fun q ↦ inner ℝ q q :=
      funext fun q ↦ (real_inner_self_eq_norm_sq q).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  have hden : ContDiff ℝ ∞ fun q : ℝ² ↦ (1 + ‖q‖ ^ 2)⁻¹ :=
    (contDiff_const.add hnorm_sq).inv fun q ↦ by positivity
  have hpi : ContDiff ℝ ∞ fun q : ℝ² ↦ q i * q j :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff.mul
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) j).contDiff
  simpa only [graphEllipticMatrix_apply] using contDiff_const.sub (hden.mul hpi)

/-- Quadratic form evaluation of `graphEllipticMatrix q`:
`ξᵀ g⁻¹(q) ξ = ‖ξ‖² - ⟪q, ξ⟫² / (1 + ‖q‖²)`. -/
theorem graphEllipticMatrix_toQuadraticForm' (q ξ : ℝ²) :
    (graphEllipticMatrix q).toQuadraticForm' ξ = ‖ξ‖ ^ 2 - (inner ℝ q ξ) ^ 2 / (1 + ‖q‖ ^ 2) := by
  rw [Matrix.toQuadraticForm'_apply, dotProduct]
  simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Fin.sum_univ_two,
    graphEllipticMatrix_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
    EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Uniform ellipticity lower bound for `graphEllipticMatrix q`:
`(1 + ‖q‖²)⁻¹ * ‖ξ‖² ≤ (graphEllipticMatrix q).toQuadraticForm' ξ`. -/
theorem graphEllipticMatrix_uniformlyElliptic (q ξ : ℝ²) :
    (1 + ‖q‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ (graphEllipticMatrix q).toQuadraticForm' ξ := by
  rw [graphEllipticMatrix_toQuadraticForm']
  have hcs : (inner ℝ q ξ) ^ 2 ≤ ‖q‖ ^ 2 * ‖ξ‖ ^ 2 := by
    have h := abs_real_inner_le_norm q ξ
    calc (inner ℝ q ξ) ^ 2 = |inner ℝ q ξ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖q‖ * ‖ξ‖) ^ 2 := sq_le_sq'
          (by linarith [abs_nonneg (inner ℝ q ξ), norm_nonneg q, norm_nonneg ξ]) h
      _ = ‖q‖ ^ 2 * ‖ξ‖ ^ 2 := by ring
  have hpos : (0 : ℝ) < 1 + ‖q‖ ^ 2 := by positivity
  have hle : (inner ℝ q ξ) ^ 2 / (1 + ‖q‖ ^ 2) ≤ ‖q‖ ^ 2 * ‖ξ‖ ^ 2 / (1 + ‖q‖ ^ 2) :=
    div_le_div_of_nonneg_right hcs hpos.le
  calc (1 + ‖q‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2
      = ‖ξ‖ ^ 2 - ‖q‖ ^ 2 * ‖ξ‖ ^ 2 / (1 + ‖q‖ ^ 2) := by field_simp [hpos.ne']; ring
    _ ≤ ‖ξ‖ ^ 2 - (inner ℝ q ξ) ^ 2 / (1 + ‖q‖ ^ 2) := sub_le_sub_left hle _

/-- Trace bound for `graphEllipticMatrix q`: `(graphEllipticMatrix q).trace ≤ 2`. -/
theorem graphEllipticMatrix_trace_le (q : ℝ²) : (graphEllipticMatrix q).trace ≤ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, graphEllipticMatrix_apply,
    ↓reduceIte]
  have h1 : 0 ≤ (1 + ‖q‖ ^ 2)⁻¹ * (q 0 * q 0) :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (mul_self_nonneg _)
  have h2 : 0 ≤ (1 + ‖q‖ ^ 2)⁻¹ * (q 1 * q 1) :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (mul_self_nonneg _)
  linarith

/-- Vertical graph parametrization `q ↦ (q 0, q 1, u q)` in `ℝ³`. -/
def verticalGraphParam (u : ℝ² → ℝ) (q : ℝ²) : ℝ³ :=
  toLp 2 ![q 0, q 1, u q]

theorem verticalGraphParam_def (u : ℝ² → ℝ) (q : ℝ²) :
    verticalGraphParam u q = toLp 2 ![q 0, q 1, u q] := rfl

/-- Vertical graph parametrization `q ↦ mk (q, u q) _` in `H³`. -/
def verticalGraphHyp (u : ℝ² → ℝ) {Ω : Set ℝ²} (hu : ∀ q ∈ Ω, 0 < u q)
    (q : ℝ²) : H³ := by
  classical
  exact if hq : q ∈ Ω then mk (toLp 2 (q, u q)) (by simpa using hu q hq)
  else mk (toLp 2 (q, 1)) (by simp)

theorem verticalGraphHyp_apply (u : ℝ² → ℝ) {Ω : Set ℝ²} (hu : ∀ q ∈ Ω, 0 < u q)
    {q : ℝ²} (hq : q ∈ Ω) :
    verticalGraphHyp u hu q = mk (toLp 2 (q, u q)) (by simpa using hu q hq) := by
  simp [verticalGraphHyp, hq]

/-- Lateral graph parametrization `q = (y, z) ↦ (u q, q 0, q 1)` in `ℝ³`. -/
def lateralGraphParam (u : ℝ² → ℝ) (q : ℝ²) : ℝ³ :=
  toLp 2 ![u q, q 0, q 1]

theorem lateralGraphParam_def (u : ℝ² → ℝ) (q : ℝ²) :
    lateralGraphParam u q = toLp 2 ![u q, q 0, q 1] := rfl

/-- Lateral graph parametrization `q = (y, z) ↦ mk ((u q, y), z) _` in `H³`. -/
def lateralGraphHyp (u : ℝ² → ℝ) {Ω : Set ℝ²} (hΩ : ∀ q ∈ Ω, 0 < q 1)
    (q : ℝ²) : H³ := by
  classical
  exact if hq : q ∈ Ω then mk (toLp 2 (toLp 2 ![u q, q 0], q 1)) (by simpa using hΩ q hq)
  else mk (toLp 2 (toLp 2 ![u q, q 0], 1)) (by simp)

theorem lateralGraphHyp_apply (u : ℝ² → ℝ) {Ω : Set ℝ²} (hΩ : ∀ q ∈ Ω, 0 < q 1)
    {q : ℝ²} (hq : q ∈ Ω) :
    lateralGraphHyp u hΩ q = mk (toLp 2 (toLp 2 ![u q, q 0], q 1)) (by simpa using hΩ q hq) := by
  simp [lateralGraphHyp, hq]

private def cyclicPerm3 : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun w := toLp 2 ![w 2, w 0, w 1]
  invFun w := toLp 2 ![w 1, w 2, w 0]
  left_inv w := by ext k; fin_cases k <;> simp
  right_inv w := by ext k; fin_cases k <;> simp
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' c v := by ext k; fin_cases k <;> simp
  norm_map' v := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (v 2) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2
    ring

private lemma cyclicPerm3_preserves_cross (u v : ℝ³) :
    toLp 2 (ofLp (cyclicPerm3 u) ⨯₃ ofLp (cyclicPerm3 v)) =
      cyclicPerm3 (toLp 2 (ofLp u ⨯₃ ofLp v)) := by
  ext k; fin_cases k <;> simp [cyclicPerm3, cross_apply]

private lemma lateralGraphParam_eq_cyclicPerm3 (u : ℝ² → ℝ) :
    lateralGraphParam u = cyclicPerm3 ∘ verticalGraphParam u := by
  funext q; ext k; fin_cases k <;> rfl

private lemma partial_eq_gradient_coord {u : ℝ² → ℝ} {q : ℝ²} (i : Fin 2) :
    fderiv ℝ u q (EuclideanSpace.single i 1) = (∇ u q) i := by
  rw [← inner_gradient_left (𝕜 := ℝ) (F := ℝ²) (f := u) (x := q)
    (y := EuclideanSpace.single i 1), EuclideanSpace.inner_single_right]
  simp

private lemma verticalGraphParam_tangent {u : ℝ² → ℝ} {q : ℝ²} (hu : DifferentiableAt ℝ u q)
    (i : Fin 2) :
    ParametricSurface.paramTangent (verticalGraphParam u) q i =
      if i = 0 then toLp 2 ![1, 0, (∇ u q) 0] else toLp 2 ![0, 1, (∇ u q) 1] := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : verticalGraphParam u = fun y ↦ P0 y • e0 + P1 y • e1 + u y • e2 := by
    funext y; ext k; fin_cases k <;> simp [verticalGraphParam, P0, P1, e0, e1, e2]
  have hfd : HasFDerivAt (verticalGraphParam u)
      ((P0.smulRight e0 + P1.smulRight e1) + (fderiv ℝ u q).smulRight e2) q := by
    rw [hfun]
    exact (((P0.hasFDerivAt (x := q)).smul_const e0).add
      ((P1.hasFDerivAt (x := q)).smul_const e1)).add (hu.hasFDerivAt.smul_const e2)
  rw [ParametricSurface.paramTangent_def, hfd.fderiv]
  have hp0 := partial_eq_gradient_coord (u := u) (q := q) 0
  have hp1 := partial_eq_gradient_coord (u := u) (q := q) 1
  fin_cases i <;> ext k <;> fin_cases k <;> simp [P0, P1, e0, e1, e2, hp0, hp1]

private lemma normalCross_verticalGraphParam {u : ℝ² → ℝ} {q : ℝ²}
    (hu : DifferentiableAt ℝ u q) :
    ParametricSurface.normalCross (verticalGraphParam u) q =
      toLp 2 ![-(∇ u q) 0, -(∇ u q) 1, 1] := by
  rw [ParametricSurface.normalCross_def, verticalGraphParam_tangent hu 0,
    verticalGraphParam_tangent hu 1]
  ext k; fin_cases k <;> simp [cross_apply]

private lemma norm_normalCross_verticalGraphParam {u : ℝ² → ℝ} {q : ℝ²}
    (hu : DifferentiableAt ℝ u q) :
    ‖ParametricSurface.normalCross (verticalGraphParam u) q‖ = Real.sqrt (1 + ‖∇ u q‖ ^ 2) := by
  rw [normalCross_verticalGraphParam hu]
  have hnonneg : 0 ≤ 1 + ‖∇ u q‖ ^ 2 := add_nonneg zero_le_one (sq_nonneg _)
  refine ((Real.sqrt_eq_iff_eq_sq hnonneg (norm_nonneg (toLp 2 ![-(∇ u q) 0, -(∇ u q) 1, 1]))).mpr
    ?_).symm
  rw [EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (n := Fin 3) (x := toLp 2 ![-(∇ u q) 0, -(∇ u q) 1, 1]),
    EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (n := Fin 2) (x := ∇ u q),
    Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  change 1 + ((∇ u q 0) ^ 2 + (∇ u q 1) ^ 2) =
    (-(∇ u q 0)) ^ 2 + (-(∇ u q 1)) ^ 2 + 1 ^ 2
  ring

private lemma normalCross_verticalGraphParam_ne_zero {u : ℝ² → ℝ} {q : ℝ²}
    (hu : DifferentiableAt ℝ u q) :
    ParametricSurface.normalCross (verticalGraphParam u) q ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_normalCross_verticalGraphParam hu]
  have h1 : (0 : ℝ) < 1 + ‖∇ u q‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  exact (Real.sqrt_pos.mpr h1).ne'

private lemma unitNormal_verticalGraphParam {u : ℝ² → ℝ} {q : ℝ²}
    (hu : DifferentiableAt ℝ u q) :
    ParametricSurface.unitNormal (verticalGraphParam u) q =
      (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ • toLp 2 ![-(∇ u q) 0, -(∇ u q) 1, 1] := by
  rw [ParametricSurface.unitNormal_def, norm_normalCross_verticalGraphParam hu,
    normalCross_verticalGraphParam hu]

private lemma paramSecondDeriv_verticalGraphParam {u : ℝ² → ℝ} {q : ℝ²}
    (hu : ContDiffAt ℝ 2 u q) (i j : Fin 2) :
    ParametricSurface.paramSecondDeriv (verticalGraphParam u) q i j =
      EuclideanSpace.single (2 : Fin 3)
        (fderiv ℝ (fderiv ℝ u) q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  have hu_ev : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  let e2 : ℝ³ := EuclideanSpace.single (2 : Fin 3) 1
  have hev : (fun y ↦ ParametricSurface.paramTangent (verticalGraphParam u) y j) =ᶠ[𝓝 q]
      fun y ↦ (if j = 0 then EuclideanSpace.single (0 : Fin 3) 1 else
          EuclideanSpace.single (1 : Fin 3) 1) +
        (fderiv ℝ u y (EuclideanSpace.single j 1)) • e2 := by
    filter_upwards [hu_ev] with y hy
    rw [verticalGraphParam_tangent hy j]
    fin_cases j
    · ext k; fin_cases k <;> simp [e2, partial_eq_gradient_coord (u := u) (q := y) 0]
    · ext k; fin_cases k <;> simp [e2, partial_eq_gradient_coord (u := u) (q := y) 1]
  have hfderiv_j : HasFDerivAt (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1))
      ((fderiv ℝ (fderiv ℝ u) q).flip (EuclideanSpace.single j 1)) q :=
    hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  have hfd : HasFDerivAt
      (fun y ↦ (if j = 0 then EuclideanSpace.single (0 : Fin 3) 1 else
          EuclideanSpace.single (1 : Fin 3) 1) +
        (fderiv ℝ u y (EuclideanSpace.single j 1)) • e2)
      (0 + ((fderiv ℝ (fderiv ℝ u) q).flip (EuclideanSpace.single j 1)).smulRight e2) q :=
    (hasFDerivAt_const _ q).fun_add (hfderiv_j.smul_const e2)
  rw [ParametricSurface.paramSecondDeriv_def, (hfd.congr_of_eventuallyEq hev).fderiv]
  ext k; fin_cases k <;> simp [e2]

private lemma firstFundForm_verticalGraphParam {u : ℝ² → ℝ} {q : ℝ²}
    (hu : DifferentiableAt ℝ u q) :
    let I := ParametricSurface.firstFundForm (verticalGraphParam u) q
    I 0 0 = 1 + (∇ u q 0) ^ 2 ∧
    I 0 1 = ∇ u q 0 * ∇ u q 1 ∧
    I 1 1 = 1 + (∇ u q 1) ^ 2 ∧
    I 0 0 * I 1 1 - I 0 1 ^ 2 = 1 + ‖∇ u q‖ ^ 2 := by
  have hdot : ∀ a b : ℝ³, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have h00 : ParametricSurface.firstFundForm (verticalGraphParam u) q 0 0 = 1 + (∇ u q 0) ^ 2 := by
    rw [ParametricSurface.firstFundForm_apply, verticalGraphParam_tangent hu 0, hdot]
    simp [sq]
  have h01 : ParametricSurface.firstFundForm (verticalGraphParam u) q 0 1 =
      ∇ u q 0 * ∇ u q 1 := by
    rw [ParametricSurface.firstFundForm_apply, verticalGraphParam_tangent hu 0,
      verticalGraphParam_tangent hu 1, hdot]
    simp
  have h11 : ParametricSurface.firstFundForm (verticalGraphParam u) q 1 1 = 1 + (∇ u q 1) ^ 2 := by
    rw [ParametricSurface.firstFundForm_apply, verticalGraphParam_tangent hu 1, hdot]
    simp [sq]
  have hdet : ParametricSurface.firstFundForm (verticalGraphParam u) q 0 0 *
        ParametricSurface.firstFundForm (verticalGraphParam u) q 1 1 -
      ParametricSurface.firstFundForm (verticalGraphParam u) q 0 1 ^ 2 =
      1 + ‖∇ u q‖ ^ 2 := by
    rw [h00, h01, h11, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ring
  exact ⟨h00, h01, h11, hdet⟩

private lemma secondFundFormMat_verticalGraphParam {u : ℝ² → ℝ} {q : ℝ²}
    (hu : ContDiffAt ℝ 2 u q) (i j : Fin 2) :
    ParametricSurface.secondFundFormMat (verticalGraphParam u) q i j =
      (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ *
        fderiv ℝ (fderiv ℝ u) q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hud : DifferentiableAt ℝ u q := hu.differentiableAt (by norm_num)
  rw [ParametricSurface.secondFundFormMat_apply, paramSecondDeriv_verticalGraphParam hu i j,
    unitNormal_verticalGraphParam hud, real_inner_smul_right, EuclideanSpace.inner_single_left]
  simp [mul_comm]

private lemma meanCurvature_verticalGraphParam_aux {u : ℝ² → ℝ} {q : ℝ²}
    (hu : ContDiffAt ℝ 2 u q) :
    ParametricSurface.meanCurvature (verticalGraphParam u) q =
      (2 * Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ *
        TauCeti.PDE.quasilinearEllipticOp (fun p ↦ graphEllipticMatrix p.2.2) (fun _ ↦ 0) u q := by
  have hud : DifferentiableAt ℝ u q := hu.differentiableAt (by norm_num)
  have hnc := normalCross_verticalGraphParam_ne_zero hud
  rw [ParametricSurface.meanCurvature_eq_div hnc]
  obtain ⟨hI00, hI01, hI11, hdet⟩ := firstFundForm_verticalGraphParam hud
  have hII00 := secondFundFormMat_verticalGraphParam hu 0 0
  have hII01 := secondFundFormMat_verticalGraphParam hu 0 1
  have hII10 := secondFundFormMat_verticalGraphParam hu 1 0
  have hII11 := secondFundFormMat_verticalGraphParam hu 1 1
  set D00 := fderiv ℝ (fderiv ℝ u) q (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  set D01 := fderiv ℝ (fderiv ℝ u) q (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  set D10 := fderiv ℝ (fderiv ℝ u) q (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
  set D11 := fderiv ℝ (fderiv ℝ u) q (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
  have hden_pos : 0 < 1 + ‖∇ u q‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hsqrt_pos : 0 < Real.sqrt (1 + ‖∇ u q‖ ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hnorm : ‖∇ u q‖ ^ 2 = (∇ u q 0) ^ 2 + (∇ u q 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hdet_eq : (1 + (∇ u q 0) ^ 2) * (1 + (∇ u q 1) ^ 2) - (∇ u q 0 * ∇ u q 1) ^ 2 =
      1 + ‖∇ u q‖ ^ 2 := by
    rw [← hI00, ← hI01, ← hI11, hdet]
  have hquas : TauCeti.PDE.quasilinearEllipticOp (fun p ↦ graphEllipticMatrix p.2.2)
        (fun _ ↦ 0) u q =
      (1 + ‖∇ u q‖ ^ 2)⁻¹ *
        ((1 + (∇ u q 1) ^ 2) * D00 - ∇ u q 0 * ∇ u q 1 * (D01 + D10) +
          (1 + (∇ u q 0) ^ 2) * D11) := by
    simp only [TauCeti.PDE.quasilinearEllipticOp_apply, Fin.sum_univ_two, graphEllipticMatrix_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, add_zero]
    field_simp [hden_pos.ne']
    rw [hnorm]
    ring
  rw [hII00, hII01, hII10, hII11, hI00, hI01, hI11, hdet_eq, hquas]
  field_simp [hden_pos.ne', hsqrt_pos.ne']

/-- Mean curvature of the vertical Euclidean graph `q ↦ (q 0, q 1, u q)`. -/
theorem meanCurvature_verticalGraphParam {u : ℝ² → ℝ} {q : ℝ²} (hu : ContDiffAt ℝ 2 u q) :
    ParametricSurface.meanCurvature (verticalGraphParam u) q =
      (2 * Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ *
        TauCeti.PDE.quasilinearEllipticOp (fun p ↦ graphEllipticMatrix p.2.2) (fun _ ↦ 0) u q :=
  meanCurvature_verticalGraphParam_aux hu

/-- Mean curvature of the lateral Euclidean graph `q ↦ (u q, q 0, q 1)`. -/
theorem meanCurvature_lateralGraphParam {u : ℝ² → ℝ} {q : ℝ²} (hu : ContDiffAt ℝ 2 u q) :
    ParametricSurface.meanCurvature (lateralGraphParam u) q =
      (2 * Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ *
        TauCeti.PDE.quasilinearEllipticOp (fun p ↦ graphEllipticMatrix p.2.2) (fun _ ↦ 0) u q := by
  rw [lateralGraphParam_eq_cyclicPerm3,
    ParametricSurface.meanCurvature_comp_isometry cyclicPerm3 cyclicPerm3_preserves_cross,
    meanCurvature_verticalGraphParam hu]

private lemma euclideanParam_eventuallyEq_congr {σ₁ σ₂ : ℝ² → ℝ³} {p : ℝ²}
    (h : σ₁ =ᶠ[𝓝 p] σ₂) :
    ParametricSurface.normalCross σ₁ p = ParametricSurface.normalCross σ₂ p ∧
      ParametricSurface.unitNormal σ₁ p = ParametricSurface.unitNormal σ₂ p ∧
      ParametricSurface.meanCurvature σ₁ p = ParametricSurface.meanCurvature σ₂ p := by
  have hfd : fderiv ℝ σ₁ =ᶠ[𝓝 p] fderiv ℝ σ₂ := Filter.EventuallyEq.fderiv h
  have hnc : ParametricSurface.normalCross σ₁ p = ParametricSurface.normalCross σ₂ p := by
    simp [ParametricSurface.normalCross_def, ParametricSurface.paramTangent_def, hfd.eq_of_nhds]
  have hun : ParametricSurface.unitNormal σ₁ p = ParametricSurface.unitNormal σ₂ p := by
    simp [ParametricSurface.unitNormal_def, hnc]
  have hff1 : ParametricSurface.firstFundForm σ₁ p = ParametricSurface.firstFundForm σ₂ p := by
    ext i j
    simp [ParametricSurface.firstFundForm_apply, ParametricSurface.paramTangent_def, hfd.eq_of_nhds]
  have hsd : ∀ i j, ParametricSurface.paramSecondDeriv σ₁ p i j =
      ParametricSurface.paramSecondDeriv σ₂ p i j := fun i j ↦ by
    have htan : (fun q ↦ ParametricSurface.paramTangent σ₁ q j) =ᶠ[𝓝 p]
        fun q ↦ ParametricSurface.paramTangent σ₂ q j := by
      filter_upwards [hfd] with q hq
      simp [ParametricSurface.paramTangent_def, hq]
    simp [ParametricSurface.paramSecondDeriv_def, htan.fderiv_eq]
  have hff2 : ParametricSurface.secondFundFormMat σ₁ p =
      ParametricSurface.secondFundFormMat σ₂ p := by
    ext i j; simp [ParametricSurface.secondFundFormMat_apply, hsd i j, hun]
  have hmc : ParametricSurface.meanCurvature σ₁ p = ParametricSurface.meanCurvature σ₂ p := by
    simp [ParametricSurface.meanCurvature_def, ParametricSurface.weingartenMatrix_def, hff1, hff2]
  exact ⟨hnc, hun, hmc⟩

private lemma euclideanParam_verticalGraphHyp_eventuallyEq {u : ℝ² → ℝ} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hu_pos : ∀ q ∈ Ω, 0 < u q) {q : ℝ²} (hq : q ∈ Ω) :
    euclideanParam (verticalGraphHyp u hu_pos) =ᶠ[𝓝 q] verticalGraphParam u := by
  filter_upwards [hΩ.mem_nhds hq] with y hy
  ext k
  fin_cases k <;> simp [euclideanParam_def, verticalGraphHyp, hy, verticalGraphParam]

private lemma euclideanParam_lateralGraphHyp_eventuallyEq {u : ℝ² → ℝ} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hpos : ∀ q ∈ Ω, 0 < q 1) {q : ℝ²} (hq : q ∈ Ω) :
    euclideanParam (lateralGraphHyp u hpos) =ᶠ[𝓝 q] lateralGraphParam u := by
  filter_upwards [hΩ.mem_nhds hq] with y hy
  ext k
  fin_cases k <;> simp [euclideanParam_def, lateralGraphHyp, hy, lateralGraphParam]

/-- **Vertical graph parabolic `ξ`-translator PDE equivalence:** on an open set `Ω ⊆ ℝ²`,
a `C²` positive function `u` produces a parabolic `v`-translator `verticalGraphHyp u hu_pos`
if and only if
`∑ i j, g^{ij}(∇ u) ∂ᵢ∂ⱼ u + (2 / u²) (u + v₀ u_x + v₁ u_y) = 0` on `Ω`. -/
theorem verticalGraph_isParamParabolicTranslatorOn_iff {u : ℝ² → ℝ} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hu_pos : ∀ q ∈ Ω, 0 < u q) (hu_cd : ∀ q ∈ Ω, ContDiffAt ℝ 2 u q)
    (v : ℝ²) :
    IsParamParabolicTranslatorOn (verticalGraphHyp u hu_pos) v Ω ↔
      ∀ q ∈ Ω, TauCeti.PDE.quasilinearEllipticOp (fun p ↦ graphEllipticMatrix p.2.2)
        (fun p ↦ (2 / p.2.1 ^ 2) * (p.2.1 + v 0 * p.2.2 0 + v 1 * p.2.2 1)) u q = 0 := by
  rw [isParamParabolicTranslatorOn_iff]
  have hu0 (q : ℝ²) (hud : DifferentiableAt ℝ u q) :
      ParametricSurface.unitNormal (verticalGraphParam u) q 0 =
        (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * -(∇ u q 0) := by
    rw [unitNormal_verticalGraphParam hud]; rfl
  have hu1 (q : ℝ²) (hud : DifferentiableAt ℝ u q) :
      ParametricSurface.unitNormal (verticalGraphParam u) q 1 =
        (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * -(∇ u q 1) := by
    rw [unitNormal_verticalGraphParam hud]; rfl
  have hu2 (q : ℝ²) (hud : DifferentiableAt ℝ u q) :
      ParametricSurface.unitNormal (verticalGraphParam u) q 2 =
        (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ := by
    rw [unitNormal_verticalGraphParam hud]
    change (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * (1 : ℝ) = _
    rw [mul_one]
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · obtain ⟨_, hH⟩ := h q hq
    obtain ⟨_, hun, hmc⟩ := euclideanParam_eventuallyEq_congr
      (euclideanParam_verticalGraphHyp_eventuallyEq hΩ hu_pos hq)
    have hud : DifferentiableAt ℝ u q := (hu_cd q hq).differentiableAt (by norm_num)
    have hval : height (verticalGraphHyp u hu_pos q) = u q := by simp [verticalGraphHyp, hq]
    rw [hypParamMeanCurvature_def, hmc, hun, hval, meanCurvature_verticalGraphParam (hu_cd q hq),
      hu0 q hud, hu1 q hud, hu2 q hud] at hH
    have hsqrt_pos : 0 < Real.sqrt (1 + ‖∇ u q‖ ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
    have hu_pos_q : u q ≠ 0 := (hu_pos q hq).ne'
    have hmul := congrArg (fun x : ℝ ↦ (2 * Real.sqrt (1 + ‖∇ u q‖ ^ 2) / u q ^ 2) * x) hH
    simp only [TauCeti.PDE.quasilinearEllipticOp_apply, add_zero] at hmul ⊢
    set S : ℝ := ∑ i, ∑ j, graphEllipticMatrix (∇ u q) i j *
      fderiv ℝ (fderiv ℝ u) q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hlhs :
        2 * Real.sqrt (1 + ‖∇ u q‖ ^ 2) / u q ^ 2 *
            (u q * ((2 * Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * S) + (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹) =
          (u q)⁻¹ * S + 2 / u q ^ 2 := by
      field_simp [hsqrt_pos.ne', hu_pos_q]
    have hrhs :
        2 * Real.sqrt (1 + ‖∇ u q‖ ^ 2) / u q ^ 2 *
            (((Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * -(∇ u q 0) * v 0 +
                (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * -(∇ u q 1) * v 1) / u q) =
          (-2 / u q ^ 3) * (v 0 * ∇ u q 0 + v 1 * ∇ u q 1) := by
      field_simp [hsqrt_pos.ne', hu_pos_q]; ring
    have hfin : (u q)⁻¹ * (S + 2 / u q ^ 2 * (u q + v 0 * ∇ u q 0 + v 1 * ∇ u q 1)) = 0 := by
      have hid : (u q)⁻¹ * (S + 2 / u q ^ 2 * (u q + v 0 * ∇ u q 0 + v 1 * ∇ u q 1)) =
          ((u q)⁻¹ * S + 2 / u q ^ 2) - (-2 / u q ^ 3) * (v 0 * ∇ u q 0 + v 1 * ∇ u q 1) := by
        field_simp [hu_pos_q]; ring
      rw [hid, ← hlhs, ← hrhs, hmul, sub_self]
    exact (mul_eq_zero.mp hfin).resolve_left (inv_ne_zero hu_pos_q)
  · have hq0 := h q hq
    obtain ⟨hnc, hun, hmc⟩ := euclideanParam_eventuallyEq_congr
      (euclideanParam_verticalGraphHyp_eventuallyEq hΩ hu_pos hq)
    have hud : DifferentiableAt ℝ u q := (hu_cd q hq).differentiableAt (by norm_num)
    refine ⟨by rw [hnc]; exact normalCross_verticalGraphParam_ne_zero hud, ?_⟩
    have hval : height (verticalGraphHyp u hu_pos q) = u q := by simp [verticalGraphHyp, hq]
    rw [hypParamMeanCurvature_def, hmc, hun, hval, meanCurvature_verticalGraphParam (hu_cd q hq),
      hu0 q hud, hu1 q hud, hu2 q hud]
    simp only [TauCeti.PDE.quasilinearEllipticOp_apply, add_zero] at hq0 ⊢
    set S : ℝ := ∑ i, ∑ j, graphEllipticMatrix (∇ u q) i j *
      fderiv ℝ (fderiv ℝ u) q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hS : S = -(2 / u q ^ 2) * (u q + v 0 * ∇ u q 0 + v 1 * ∇ u q 1) := by linarith
    rw [hS]
    have hsqrt_pos : 0 < Real.sqrt (1 + ‖∇ u q‖ ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
    field_simp [hsqrt_pos.ne', (hu_pos q hq).ne']
    ring

/-- **Lateral graph parabolic `ξ`-translator PDE equivalence:** on an open set
`Ω ⊆ {(y, z) | 0 < z}`, a `C²` function `u(y, z)` produces a parabolic `v`-translator
`lateralGraphHyp u hpos` if and only if
`∑ i j, g^{ij}(∇ u) ∂ᵢ∂ⱼ u + (2 / z) ((v₁ u_y - v₀) / z - u_z) = 0` on `Ω`. -/
theorem lateralGraph_isParamParabolicTranslatorOn_iff {u : ℝ² → ℝ} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hpos : ∀ q ∈ Ω, 0 < q 1) (hu_cd : ∀ q ∈ Ω, ContDiffAt ℝ 2 u q)
    (v : ℝ²) :
    IsParamParabolicTranslatorOn (lateralGraphHyp u hpos) v Ω ↔
      ∀ q ∈ Ω, TauCeti.PDE.quasilinearEllipticOp (fun p ↦ graphEllipticMatrix p.2.2)
        (fun p ↦ (2 / p.1 1) * ((v 1 * p.2.2 0 - v 0) / p.1 1 - p.2.2 1)) u q = 0 := by
  rw [isParamParabolicTranslatorOn_iff]
  have hunit (q : ℝ²) (hud : DifferentiableAt ℝ u q) :
      ParametricSurface.unitNormal (lateralGraphParam u) q =
        (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ • toLp 2 ![1, -(∇ u q) 0, -(∇ u q) 1] := by
    rw [lateralGraphParam_eq_cyclicPerm3,
      ParametricSurface.unitNormal_comp_isometry cyclicPerm3 cyclicPerm3_preserves_cross,
      unitNormal_verticalGraphParam hud, map_smul]
    ext k; fin_cases k <;> simp [cyclicPerm3]
  have hu0 (q : ℝ²) (hud : DifferentiableAt ℝ u q) :
      ParametricSurface.unitNormal (lateralGraphParam u) q 0 =
        (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ := by
    rw [hunit q hud]
    change (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * (1 : ℝ) = _
    rw [mul_one]
  have hu1 (q : ℝ²) (hud : DifferentiableAt ℝ u q) :
      ParametricSurface.unitNormal (lateralGraphParam u) q 1 =
        (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * -(∇ u q 0) := by
    rw [hunit q hud]; rfl
  have hu2 (q : ℝ²) (hud : DifferentiableAt ℝ u q) :
      ParametricSurface.unitNormal (lateralGraphParam u) q 2 =
        (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * -(∇ u q 1) := by
    rw [hunit q hud]; rfl
  have hnc_ne (q : ℝ²) (hud : DifferentiableAt ℝ u q) :
      ParametricSurface.normalCross (lateralGraphParam u) q ≠ 0 := by
    rw [lateralGraphParam_eq_cyclicPerm3,
      ParametricSurface.normalCross_comp_isometry cyclicPerm3 cyclicPerm3_preserves_cross]
    exact (map_ne_zero_iff cyclicPerm3 cyclicPerm3.injective).mpr
      (normalCross_verticalGraphParam_ne_zero hud)
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · obtain ⟨_, hH⟩ := h q hq
    obtain ⟨_, hun, hmc⟩ := euclideanParam_eventuallyEq_congr
      (euclideanParam_lateralGraphHyp_eventuallyEq hΩ hpos hq)
    have hud : DifferentiableAt ℝ u q := (hu_cd q hq).differentiableAt (by norm_num)
    have hval : height (lateralGraphHyp u hpos q) = q 1 := by simp [lateralGraphHyp, hq]
    rw [hypParamMeanCurvature_def, hmc, hun, hval, meanCurvature_lateralGraphParam (hu_cd q hq),
      hu0 q hud, hu1 q hud, hu2 q hud] at hH
    have hsqrt_pos : 0 < Real.sqrt (1 + ‖∇ u q‖ ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
    have hq1_ne : q 1 ≠ 0 := (hpos q hq).ne'
    have hmul := congrArg (fun x : ℝ ↦ (2 * Real.sqrt (1 + ‖∇ u q‖ ^ 2) / q 1) * x) hH
    simp only [TauCeti.PDE.quasilinearEllipticOp_apply, add_zero] at hmul ⊢
    set S : ℝ := ∑ i, ∑ j, graphEllipticMatrix (∇ u q) i j *
      fderiv ℝ (fderiv ℝ u) q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hlhs :
        2 * Real.sqrt (1 + ‖∇ u q‖ ^ 2) / q 1 *
            (q 1 * ((2 * Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * S) +
              (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * -(∇ u q 1)) =
          S - 2 / q 1 * ∇ u q 1 := by
      field_simp [hsqrt_pos.ne', hq1_ne]; ring
    have hrhs :
        2 * Real.sqrt (1 + ‖∇ u q‖ ^ 2) / q 1 *
            (((Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * v 0 +
                (Real.sqrt (1 + ‖∇ u q‖ ^ 2))⁻¹ * -(∇ u q 0) * v 1) / q 1) =
          -(2 / q 1) * ((v 1 * ∇ u q 0 - v 0) / q 1) := by
      field_simp [hsqrt_pos.ne', hq1_ne]; ring
    have hlin : S - 2 / q 1 * ∇ u q 1 = -(2 / q 1) * ((v 1 * ∇ u q 0 - v 0) / q 1) :=
      hlhs.symm.trans (hmul.trans hrhs)
    linarith
  · have hq0 := h q hq
    obtain ⟨hnc, hun, hmc⟩ := euclideanParam_eventuallyEq_congr
      (euclideanParam_lateralGraphHyp_eventuallyEq hΩ hpos hq)
    have hud : DifferentiableAt ℝ u q := (hu_cd q hq).differentiableAt (by norm_num)
    refine ⟨by rw [hnc]; exact hnc_ne q hud, ?_⟩
    have hval : height (lateralGraphHyp u hpos q) = q 1 := by simp [lateralGraphHyp, hq]
    rw [hypParamMeanCurvature_def, hmc, hun, hval, meanCurvature_lateralGraphParam (hu_cd q hq),
      hu0 q hud, hu1 q hud, hu2 q hud]
    simp only [TauCeti.PDE.quasilinearEllipticOp_apply, add_zero] at hq0 ⊢
    set S : ℝ := ∑ i, ∑ j, graphEllipticMatrix (∇ u q) i j *
      fderiv ℝ (fderiv ℝ u) q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hS : S = -(2 / q 1) * ((v 1 * ∇ u q 0 - v 0) / q 1 - ∇ u q 1) := by linarith
    rw [hS]
    have hsqrt_pos : 0 < Real.sqrt (1 + ‖∇ u q‖ ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
    field_simp [hsqrt_pos.ne', (hpos q hq).ne']
    ring

end GraphPDEs

end TauCeti.UpperHalfSpace
