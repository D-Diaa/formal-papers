/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Symplectic.ParaKahler
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import PaperLib.Geometry.Symplectic.BiLagrangian
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.Foliation.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Duality
import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.StandardCompatible
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic

/-!
# Para-Kähler Metric and Neutral Split-Signature `(n, n)` Bridge

Under standard Lean axioms, this module develops the bidirectional equivalence between
bi-Lagrangian foliations, para-Kähler symplectic structures, and para-Kähler pseudo-Riemannian
metrics of neutral split signature `(dim E / 2, dim E / 2)`:

1. **`paraKahlerFormOfMetric` and `IsParaKahlerMetric`**: constructs the fundamental smooth `2`-form
   `ω_x(u, v) = (g_x(u, K_x v) - g_x(v, K_x u)) / 2`, proves nondegeneracy under skew-adjointness,
   and derives total isotropy, Lagrangian eigendistributions, and neutral split signature
   `g.signature x = (dim E / 2, dim E / 2)`.
2. **`paraKahlerMetricOfIsParaKahler` and `paraKahlerMetricOfBiLagrangian`**: builds the smooth
   nondegenerate neutral metric `g_x(u, v) = σ_x(u, K_x v)` from either a
   `SymplecticGeometry.IsParaKahler` structure or a `SymplecticGeometry.IsBiLagrangian` foliation
   pair, proving round-trip recovery `paraKahlerFormOfMetric g K = σ` and
   `biLagrangian_paraKahler_signatureSplit`.
3. **Concrete non-vacuity witness**: `prodSplitComplex_paraKahlerMetric_witness` instantiates
   `IsParaKahlerMetric` on `(ℝ × ℝ, stdSymplecticForm)` with split-complex structure
   `SymplecticGeometry.prodSplitComplex` and neutral signature `(1, 1)`.

Corresponds 1-to-1
under labels `\label{pksb:*}`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function Module Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Geometry.FloerKodairaKahlerInterop

/-! ### Bi-Lagrangian ↔ Para-Kähler ↔ Neutral Split-Signature `(n, n)` Equivalence -/

section ParaKahlerBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def paraKahlerAltAt (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : SymplecticGeometry.SmoothSplitComplexStructure I M) (x : M) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  let ψ : E →L[ℝ] TangentSpace I x := (tangentSpaceCastModel I x).symm.toContinuousLinearMap
  let B : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun a := LinearMap.toContinuousLinearMap
        { toFun b := g x (ψ a) (K x (ψ b))
          map_add' b₁ b₂ := by dsimp only; rw [ψ.map_add, map_add, map_add]
          map_smul' c b := by
            dsimp only; rw [ψ.map_smul, map_smul, map_smul]; rfl }
      map_add' a₁ a₂ := ContinuousLinearMap.ext fun b ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, ψ.map_add, map_add]
      map_smul' c a := ContinuousLinearMap.ext fun b ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, smul_eq_mul, RingHom.id_apply, ψ.map_smul, map_smul] }
  ((2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ B).compContinuousLinearMap
    (tangentSpaceCastModel I x).toContinuousLinearMap

private theorem paraKahlerAltAt_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : SymplecticGeometry.SmoothSplitComplexStructure I M) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    paraKahlerAltAt g K x v =
      (2⁻¹ : ℝ) * (g x (v 0) (K x (v 1)) - g x (v 1) (K x (v 0))) := by
  simp only [paraKahlerAltAt, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.alternatizeBilinCLM_apply,
    smul_eq_mul, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearEquiv.symm_apply_apply]

private theorem isSmoothForm_paraKahlerRoughForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : SymplecticGeometry.SmoothSplitComplexStructure I M) :
    IsSmoothForm I ∞ (paraKahlerAltAt g K) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  let e := trivializationAt E (TangentSpace I) x₀
  have hext (w : E) :
      CMDiffAt ∞ (T% (fun y ↦ e.symm y w : Π y : M, TangentSpace I y)) x₀ := by
    have h := FiberBundle.contMDiffAt_extend (I := I) (k := ∞) (V := TangentSpace I) (x := x₀) E w
    rwa [TauCeti.Manifold.extend_eq_trivializationAt_symm (I := I) (x := x₀) w] at h
  have hterm (a b : Fin 2) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ g y (e.symm y (v a)) (K y (e.symm y (v b)))) x₀ :=
    (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x₀).clm_bundle_apply₂ (hext (v a))
      ((K.toEndomorphism.contMDiff x₀).clm_bundle_apply (hext (v b))))).2
  refine ((ContinuousLinearMap.lsmul ℝ ℝ (2⁻¹ : ℝ)).contMDiff.contMDiffAt.comp x₀
    ((hterm 0 1).sub (hterm 1 0))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)] with y hy
  rw [paraKahlerAltAt_apply]
  simp only [Function.comp_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  change (2⁻¹ : ℝ) * (g y (e.symmL ℝ y (v 0)) (K y (e.symmL ℝ y (v 1))) -
      g y (e.symmL ℝ y (v 1)) (K y (e.symmL ℝ y (v 0)))) = _
  simp only [e.symmL_apply (R := ℝ) hy]

/-- The fundamental smooth `2`-form `ω_x(u, v) = (g_x(u, K_x v) - g_x(v, K_x u)) / 2`
associated with a smooth nondegenerate metric `g` and a smooth split-complex structure `K`. -/
def paraKahlerFormOfMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : SymplecticGeometry.SmoothSplitComplexStructure I M) : SmoothTwoForm I M :=
  ⟨paraKahlerAltAt g K, (isSmoothForm_paraKahlerRoughForm g K).mem_smoothBundleForms⟩

/-- Definitional evaluation formula for `paraKahlerFormOfMetric g K`. -/
@[simp, grind =]
theorem paraKahlerFormOfMetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : SymplecticGeometry.SmoothSplitComplexStructure I M)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    (paraKahlerFormOfMetric g K).1 x v =
      (2⁻¹ : ℝ) * (g x (v 0) (K x (v 1)) - g x (v 1) (K x (v 0))) := by
  exact paraKahlerAltAt_apply g K x v

/-- Ordered-pair evaluation of `paraKahlerFormOfMetric g K`. -/
@[grind =]
theorem paraKahlerFormOfMetric_eval₂ (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : SymplecticGeometry.SmoothSplitComplexStructure I M)
    (x : M) (u v : TangentSpace I x) :
    SmoothBundleForm.eval₂ (paraKahlerFormOfMetric g K) x u v =
      (2⁻¹ : ℝ) * (g x u (K x v) - g x v (K x u)) := by
  rw [SmoothBundleForm.eval₂_apply, paraKahlerFormOfMetric_def]; rfl

/-- When `K` is `g`-skew-adjoint, `paraKahlerFormOfMetric g K` evaluates to `g_x(u, K_x v)`. -/
theorem paraKahlerFormOfMetric_eval₂_of_skew
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (hskew : ∀ (x : M) (u v : TangentSpace I x), g x (K x u) v = -g x u (K x v))
    (x : M) (u v : TangentSpace I x) :
    SmoothBundleForm.eval₂ (paraKahlerFormOfMetric g K) x u v = g x u (K x v) := by
  rw [paraKahlerFormOfMetric_eval₂, g.apply_comm x v (K x u), hskew x u v]; ring

/-- When `K` is `g`-skew-adjoint, `paraKahlerFormOfMetric g K` is fiberwise nondegenerate. -/
theorem paraKahlerFormOfMetric_isNondegenerate_of_skew
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (hskew : ∀ (x : M) (u v : TangentSpace I x), g x (K x u) v = -g x u (K x v)) :
    (paraKahlerFormOfMetric g K).IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro x u hu
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (g.symm x).isRefl).mp
    (g.nondegenerate x) u fun w ↦ ?_
  have hw := hu (K x w)
  rwa [paraKahlerFormOfMetric_eval₂_of_skew hskew, K.apply_apply] at hw

/-- A smooth nondegenerate metric `g` and a smooth split-complex structure `K` form a
**para-Kähler metric** when `K` is integrable, `g`-skew-adjoint, and `paraKahlerFormOfMetric g K`
is closed. -/
def IsParaKahlerMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : SymplecticGeometry.SmoothSplitComplexStructure I M) : Prop :=
  K.splitNijenhuis = 0 ∧
    (∀ (x : M) (u v : TangentSpace I x), g x (K x u) v = -g x u (K x v)) ∧
    (paraKahlerFormOfMetric g K).IsClosed

/-- Definitional unfolding of `IsParaKahlerMetric`. -/
theorem isParaKahlerMetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : SymplecticGeometry.SmoothSplitComplexStructure I M) :
    IsParaKahlerMetric g K =
      (K.splitNijenhuis = 0 ∧
        (∀ (x : M) (u v : TangentSpace I x), g x (K x u) v = -g x u (K x v)) ∧
        (paraKahlerFormOfMetric g K).IsClosed) := by rfl

/-- Characterization of `IsParaKahlerMetric`. -/
@[simp, grind =]
theorem isParaKahlerMetric_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : SymplecticGeometry.SmoothSplitComplexStructure I M) :
    IsParaKahlerMetric g K ↔
      K.splitNijenhuis = 0 ∧
        (∀ (x : M) (u v : TangentSpace I x), g x (K x u) v = -g x u (K x v)) ∧
        (paraKahlerFormOfMetric g K).IsClosed := by exact Iff.rfl

/-- Evaluation of `paraKahlerFormOfMetric g K` under `IsParaKahlerMetric g K`. -/
@[grind =]
theorem IsParaKahlerMetric.eval₂_paraKahlerFormOfMetric
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (h : IsParaKahlerMetric g K) (x : M) (u v : TangentSpace I x) :
    SmoothBundleForm.eval₂ (paraKahlerFormOfMetric g K) x u v = g x u (K x v) :=
  paraKahlerFormOfMetric_eval₂_of_skew h.2.1 x u v

/-- The fundamental form `paraKahlerFormOfMetric g K` of a para-Kähler metric is symplectic. -/
theorem IsParaKahlerMetric.isSymplectic_paraKahlerFormOfMetric
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (h : IsParaKahlerMetric g K) :
    (paraKahlerFormOfMetric g K).IsSymplectic :=
  ⟨h.2.2, paraKahlerFormOfMetric_isNondegenerate_of_skew h.2.1⟩

/-- Every para-Kähler metric `(g, K)` induces `SymplecticGeometry.IsParaKahler`. -/
theorem IsParaKahlerMetric.isParaKahler
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (h : IsParaKahlerMetric g K) :
    SymplecticGeometry.IsParaKahler (paraKahlerFormOfMetric g K) K where
  isSymplectic := h.isSymplectic_paraKahlerFormOfMetric
  isParaHermitian := (SymplecticGeometry.isParaHermitianForm_iff _ _).2 fun x u v ↦ by
    rw [h.eval₂_paraKahlerFormOfMetric, h.eval₂_paraKahlerFormOfMetric, K.apply_apply, h.2.1]
  nijenhuis_eq_zero := h.1

/-- Under `IsParaKahlerMetric g K`, `K.plusDistribution x` is `g x`-totally isotropic. -/
theorem IsParaKahlerMetric.isTotallyIsotropic_plusDistribution
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (h : IsParaKahlerMetric g K) (x : M) :
    (g x).toBilinForm.toQuadraticMap.IsTotallyIsotropic (K.plusDistribution x) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]
  intro u hu
  have hKu : K x u = u := (SymplecticGeometry.SmoothSplitComplexStructure.mem_plusDistribution_iff
    K).1 hu
  have h1 : g x (K x u) u = -g x u (K x u) := h.2.1 x u u
  rw [hKu] at h1
  rw [LinearMap.BilinMap.toQuadraticMap_apply]
  change ((g.toContMDiffSection x) u) u = 0
  linarith

/-- Under `IsParaKahlerMetric g K`, `K.minusDistribution x` is `g x`-totally isotropic. -/
theorem IsParaKahlerMetric.isTotallyIsotropic_minusDistribution
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (h : IsParaKahlerMetric g K) (x : M) :
    (g x).toBilinForm.toQuadraticMap.IsTotallyIsotropic (K.minusDistribution x) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]
  intro u hu
  have hKu : K x u = -u := (SymplecticGeometry.SmoothSplitComplexStructure.mem_minusDistribution_iff
    K).1 hu
  have h1 : g x (K x u) u = -g x u (K x u) := h.2.1 x u u
  rw [hKu, map_neg, map_neg, _root_.neg_apply, _root_.neg_neg] at h1
  rw [LinearMap.BilinMap.toQuadraticMap_apply]
  change ((g.toContMDiffSection x) u) u = 0
  linarith

/-- Under `IsParaKahlerMetric g K`, `K.plusDistribution x` is Lagrangian. -/
theorem IsParaKahlerMetric.isLagrangian_plusDistribution
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (h : IsParaKahlerMetric g K) (x : M) :
    (h.isSymplectic_paraKahlerFormOfMetric.isNondegenerate.symplecticFormAt x).IsLagrangian
      (K.plusDistribution x) := by
  rw [SymplecticGeometry.SmoothSplitComplexStructure.plusDistribution_def]
  exact ((SymplecticGeometry.isParaHermitianForm_iff_forall_isParaHermitian
    h.isSymplectic_paraKahlerFormOfMetric.isNondegenerate K).1
      h.isParaKahler.isParaHermitian x).isLagrangian_plusEigenspace

/-- Under `IsParaKahlerMetric g K`, `K.minusDistribution x` is Lagrangian. -/
theorem IsParaKahlerMetric.isLagrangian_minusDistribution
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (h : IsParaKahlerMetric g K) (x : M) :
    (h.isSymplectic_paraKahlerFormOfMetric.isNondegenerate.symplecticFormAt x).IsLagrangian
      (K.minusDistribution x) := by
  rw [SymplecticGeometry.SmoothSplitComplexStructure.minusDistribution_def]
  exact ((SymplecticGeometry.isParaHermitianForm_iff_forall_isParaHermitian
    h.isSymplectic_paraKahlerFormOfMetric.isNondegenerate K).1
      h.isParaKahler.isParaHermitian x).isLagrangian_minusEigenspace

/-- Every para-Kähler metric has neutral split signature `(dim E / 2, dim E / 2)` everywhere. -/
theorem IsParaKahlerMetric.signature_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (h : IsParaKahlerMetric g K) (x : M) :
    g.signature x = (Module.finrank ℝ E / 2, Module.finrank ℝ E / 2) := by
  have hQ : (g x).toBilinForm.toQuadraticMap.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hc := K.isCompl_plusDistribution_minusDistribution x
  have hpos := QuadraticForm.sigPos_eq_finrank_of_isCompl _ hQ hc
    (h.isTotallyIsotropic_plusDistribution x) (h.isTotallyIsotropic_minusDistribution x)
  have hneg := QuadraticForm.sigNeg_eq_finrank_of_isCompl _ hQ hc
    (h.isTotallyIsotropic_plusDistribution x) (h.isTotallyIsotropic_minusDistribution x)
  have h2 := (h.isLagrangian_plusDistribution x).two_mul_finrank
  rw [TauCeti.finrank_tangentSpace] at h2
  have hfin : Module.finrank ℝ (K.plusDistribution x) = Module.finrank ℝ E / 2 := by omega
  ext
  · rw [ContMDiffNondegenerateMetric.signature_fst, hpos, hfin]
  · rw [ContMDiffNondegenerateMetric.signature_snd, hneg, hfin]

private def paraKahlerMetricFiber {σ : SmoothTwoForm I M}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  have : T2Space (TangentSpace I x) := FiberBundle.t2Space E (TangentSpace I) x
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap
        { toFun v := SmoothBundleForm.eval₂ σ x u (K x v)
          map_add' v₁ v₂ := by
            dsimp only; rw [map_add, SmoothBundleForm.eval₂_add_right]
          map_smul' c v := by
            dsimp only; rw [map_smul, SmoothBundleForm.eval₂_smul_right]; rfl }
      map_add' u₁ u₂ := ContinuousLinearMap.ext fun v ↦ SmoothBundleForm.eval₂_add_left σ x u₁ u₂ _
      map_smul' c u := ContinuousLinearMap.ext fun v ↦ by
        simpa [smul_eq_mul] using SmoothBundleForm.eval₂_smul_left σ x c u (K x v) }

private theorem paraKahlerMetricFiber_apply {σ : SmoothTwoForm I M}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M} (x : M) (u v : TangentSpace I x) :
    paraKahlerMetricFiber (σ := σ) (K := K) x u v = SmoothBundleForm.eval₂ σ x u (K x v) := rfl

private theorem contMDiff_paraKahlerMetricFiber {σ : SmoothTwoForm I M}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M} :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (paraKahlerMetricFiber (σ := σ) (K := K) x)) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hext (u : E) : CMDiffAt ∞
      (T% (fun y ↦ e.symm y u : Π y : M, TangentSpace I y)) x₀ := by
    have h := FiberBundle.contMDiffAt_extend (I := I) (k := ∞) (V := TangentSpace I) (x := x₀) E u
    rwa [TauCeti.Manifold.extend_eq_trivializationAt_symm (I := I) (x := x₀) u] at h
  let b := Module.finBasis ℝ E
  let d := Module.finrank ℝ E
  let coordEval : ((Fin d × Fin d) → ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun m := LinearMap.toContinuousLinearMap
          { toFun u := LinearMap.toContinuousLinearMap
              { toFun v := ∑ i : Fin d, ∑ j : Fin d, b.repr u i * b.repr v j * m (i, j)
                map_add' v₁ v₂ := by
                  simp only [map_add, Finsupp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
                map_smul' c v := by
                  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
                    Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
            map_add' u₁ u₂ := ContinuousLinearMap.ext fun v ↦ by
              simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
                add_apply, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' c u := ContinuousLinearMap.ext fun v ↦ by
              simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
                smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
        map_add' m₁ m₂ := ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' c m := ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
  let mFn : M → (Fin d × Fin d) → ℝ := fun y p ↦
    SmoothBundleForm.eval₂ σ y (e.symm y (b p.1)) (K y (e.symm y (b p.2)))
  have hm_smooth : ContMDiffAt I 𝓘(ℝ, (Fin d × Fin d) → ℝ) ∞ mFn x₀ := by
    refine contMDiffAt_pi_module_iff.mpr fun p ↦ ?_
    have hK := (K.toEndomorphism.contMDiff x₀).clm_bundle_apply (hext (b p.2))
    have hσ := (σ.contMDiff x₀).continuousAlternatingMap_bundle_apply
      (v := fun i y ↦ ![e.symm y (b p.1), K y (e.symm y (b p.2))] i)
      (fun i ↦ by
        fin_cases i <;> [exact hext (b p.1); exact hK])
    exact (contMDiffAt_totalSpace_iff.mp hσ).2.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        dsimp only [mFn]
        rw [SmoothBundleForm.eval₂_apply]
        change (σ.1 y ![e.symm y (b p.1), K y (e.symm y (b p.2))]) = _
        rfl)
  refine (coordEval.contMDiff.contMDiffAt.comp x₀ hm_smooth).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀e] with y hy
  ext u v
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
    (x₀ := x₀) (x := y) hy hy (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, paraKahlerMetricFiber_apply]
  change SmoothBundleForm.eval₂ σ y (e.symm y u) (K y (e.symm y v)) =
    ∑ i : Fin d, ∑ j : Fin d, b.repr u i * b.repr v j *
      SmoothBundleForm.eval₂ σ y (e.symm y (b i)) (K y (e.symm y (b j)))
  have hrep (z : E) : e.symm y z = ∑ i : Fin d, b.repr z i • e.symm y (b i) := by
    conv_lhs => rw [← b.sum_repr z]
    simp only [← e.symmL_apply (R := ℝ) hy, map_sum, map_smul]; rfl
  dsimp only
  rw [hrep u]
  simp only [← SmoothForm.bilinFormAt_apply, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hrep v, _root_.map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The smooth symmetric nondegenerate neutral metric `g_x(u, v) = σ_x(u, K_x v)` associated with
a `SymplecticGeometry.IsParaKahler` structure `(σ, K)`. -/
def paraKahlerMetricOfIsParaKahler {σ : SmoothTwoForm I M}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (h : SymplecticGeometry.IsParaKahler σ K) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection := ⟨paraKahlerMetricFiber (σ := σ) (K := K), contMDiff_paraKahlerMetricFiber⟩
  symm x := ⟨fun u v ↦ by
    change SmoothBundleForm.eval₂ σ x u (K x v) = SmoothBundleForm.eval₂ σ x v (K x u)
    have h1 :=
      (SymplecticGeometry.isParaHermitianForm_iff_add_eq_zero σ K).1 h.isParaHermitian x u v
    rw [SmoothBundleForm.eval₂_swap σ x v (K x u)]; linarith⟩
  nondegenerate x := by
    have hsym : (paraKahlerMetricFiber (σ := σ) (K := K) x).toBilinForm.IsSymm := ⟨fun u v ↦ by
      change SmoothBundleForm.eval₂ σ x u (K x v) = SmoothBundleForm.eval₂ σ x v (K x u)
      have h1 := (SymplecticGeometry.isParaHermitianForm_iff_add_eq_zero σ K).1
        h.isParaHermitian x u v
      rw [SmoothBundleForm.eval₂_swap σ x v (K x u)]; linarith⟩
    refine (LinearMap.BilinForm.isSymm_iff.mp hsym).isRefl.nondegenerate_iff_separatingLeft.mpr
      fun u hu ↦ ?_
    refine (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp h.isSymplectic.isNondegenerate)
      x u fun w ↦ ?_
    have hw := hu (K x w)
    change paraKahlerMetricFiber (σ := σ) (K := K) x u (K x w) = 0 at hw
    rwa [paraKahlerMetricFiber_apply, K.apply_apply] at hw

/-- Evaluating `paraKahlerMetricOfIsParaKahler h` gives `σ.eval₂ x u (K x v)`. -/
@[simp, grind =]
theorem paraKahlerMetricOfIsParaKahler_apply {σ : SmoothTwoForm I M}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (h : SymplecticGeometry.IsParaKahler σ K) (x : M) (u v : TangentSpace I x) :
    paraKahlerMetricOfIsParaKahler h x u v = SmoothBundleForm.eval₂ σ x u (K x v) := by rfl

/-- `paraKahlerFormOfMetric` applied to `paraKahlerMetricOfIsParaKahler h` recovers `σ`. -/
@[simp, grind =]
theorem paraKahlerFormOfMetric_paraKahlerMetricOfIsParaKahler {σ : SmoothTwoForm I M}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (h : SymplecticGeometry.IsParaKahler σ K) :
    paraKahlerFormOfMetric (paraKahlerMetricOfIsParaKahler h) K = σ := by
  refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
  rw [paraKahlerFormOfMetric_eval₂, paraKahlerMetricOfIsParaKahler_apply,
    paraKahlerMetricOfIsParaKahler_apply, K.apply_apply, K.apply_apply,
    SmoothBundleForm.eval₂_swap σ x v u]
  ring

/-- The metric `paraKahlerMetricOfIsParaKahler h` satisfies `IsParaKahlerMetric` with respect to
`K`. -/
theorem isParaKahlerMetric_paraKahlerMetricOfIsParaKahler {σ : SmoothTwoForm I M}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (h : SymplecticGeometry.IsParaKahler σ K) :
    IsParaKahlerMetric (paraKahlerMetricOfIsParaKahler h) K := by
  refine ⟨h.nijenhuis_eq_zero, fun x u v ↦ ?_, ?_⟩
  · rw [paraKahlerMetricOfIsParaKahler_apply, paraKahlerMetricOfIsParaKahler_apply, K.apply_apply]
    exact (SymplecticGeometry.isParaHermitianForm_iff _ _).1 h.isParaHermitian x u v
  · rw [paraKahlerFormOfMetric_paraKahlerMetricOfIsParaKahler]
    exact h.isSymplectic.isClosed

/-- For any matching triple `(σ, g, K)` satisfying `σ_x(u, v) = g_x(u, K_x v)`,
`IsParaKahlerMetric g K ↔ SymplecticGeometry.IsParaKahler σ K`. -/
theorem isParaKahlerMetric_iff_isParaKahler
    {σ : SmoothTwoForm I M}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : SymplecticGeometry.SmoothSplitComplexStructure I M}
    (hmatch : ∀ (x : M) (u v : TangentSpace I x),
      SmoothBundleForm.eval₂ σ x u v = g x u (K x v)) :
    IsParaKahlerMetric g K ↔ SymplecticGeometry.IsParaKahler σ K := by
  have hσ_eq : ∀ x u v, g x (K x u) v = -g x u (K x v) := fun x u v ↦ by
    have h1 : g x (K x u) v = SmoothBundleForm.eval₂ σ x (K x u) (K x v) := by
      rw [hmatch, K.apply_apply]
    have h2 : SmoothBundleForm.eval₂ σ x (K x u) (K x v) =
        -SmoothBundleForm.eval₂ σ x (K x v) (K x u) := SmoothBundleForm.eval₂_swap σ x _ _
    have h3 : SmoothBundleForm.eval₂ σ x (K x v) (K x u) = g x (K x v) u := by
      rw [hmatch, K.apply_apply]
    rw [h1, h2, h3, g.apply_comm x (K x v) u]
  have hform : paraKahlerFormOfMetric g K = σ := by
    refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
    rw [paraKahlerFormOfMetric_eval₂_of_skew hσ_eq, hmatch]
  refine ⟨fun h ↦ hform ▸ h.isParaKahler, fun h ↦ ⟨h.nijenhuis_eq_zero, hσ_eq, ?_⟩⟩
  rw [hform]; exact h.isSymplectic.isClosed

/-- Construct a `ContMDiffNondegenerateMetric` from a bi-Lagrangian foliation pair `(F₁, F₂)`. -/
def paraKahlerMetricOfBiLagrangian [IsManifold I (∞ + 1) M] {k₁ k₂ : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {F₁ : Foliation I ∞ M k₁} {F₂ : Foliation I ∞ M k₂}
    (h : SymplecticGeometry.IsBiLagrangian hσ F₁ F₂) (hclosed : σ.IsClosed) :
    ContMDiffNondegenerateMetric (I := I) (M := M) :=
  paraKahlerMetricOfIsParaKahler (h.isParaKahler_toSmoothSplitComplexStructure hclosed)

/-- Evaluation formula for `paraKahlerMetricOfBiLagrangian h hclosed`. -/
@[simp, grind =]
theorem paraKahlerMetricOfBiLagrangian_apply [IsManifold I (∞ + 1) M] {k₁ k₂ : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {F₁ : Foliation I ∞ M k₁} {F₂ : Foliation I ∞ M k₂}
    (h : SymplecticGeometry.IsBiLagrangian hσ F₁ F₂) (hclosed : σ.IsClosed)
    (x : M) (u v : TangentSpace I x) :
    paraKahlerMetricOfBiLagrangian h hclosed x u v =
      SmoothBundleForm.eval₂ σ x u (h.toSmoothSplitComplexStructure x v) := by rfl

/-- `paraKahlerFormOfMetric` applied to `paraKahlerMetricOfBiLagrangian` recovers `σ`. -/
@[simp, grind =]
theorem paraKahlerFormOfMetric_paraKahlerMetricOfBiLagrangian [IsManifold I (∞ + 1) M]
    {k₁ k₂ : ℕ} {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {F₁ : Foliation I ∞ M k₁} {F₂ : Foliation I ∞ M k₂}
    (h : SymplecticGeometry.IsBiLagrangian hσ F₁ F₂) (hclosed : σ.IsClosed) :
    paraKahlerFormOfMetric (paraKahlerMetricOfBiLagrangian h hclosed)
      h.toSmoothSplitComplexStructure = σ :=
  paraKahlerFormOfMetric_paraKahlerMetricOfIsParaKahler _

/-- `paraKahlerMetricOfBiLagrangian h hclosed` satisfies `IsParaKahlerMetric`. -/
theorem isParaKahlerMetric_paraKahlerMetricOfBiLagrangian [IsManifold I (∞ + 1) M] {k₁ k₂ : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {F₁ : Foliation I ∞ M k₁} {F₂ : Foliation I ∞ M k₂}
    (h : SymplecticGeometry.IsBiLagrangian hσ F₁ F₂) (hclosed : σ.IsClosed) :
    IsParaKahlerMetric (paraKahlerMetricOfBiLagrangian h hclosed)
      h.toSmoothSplitComplexStructure :=
  isParaKahlerMetric_paraKahlerMetricOfIsParaKahler _

/-- **Headline Theorem 4 (Bi-Lagrangian ↔ Para-Kähler ↔ Neutral Split-Signature `(n, n)`
Equivalence).** -/
theorem biLagrangian_paraKahler_signatureSplit [IsManifold I (∞ + 1) M] :
    (∀ (g : ContMDiffNondegenerateMetric (I := I) (M := M))
        (K : SymplecticGeometry.SmoothSplitComplexStructure I M)
        (h : IsParaKahlerMetric g K),
      let σ := paraKahlerFormOfMetric g K
      let hPK := h.isParaKahler
      SymplecticGeometry.IsParaKahler σ K ∧
        SymplecticGeometry.IsBiLagrangian hPK.isSymplectic.isNondegenerate
          hPK.plusFoliation hPK.minusFoliation ∧
        σ.IsSymplectic ∧
        (∀ x : M, g.signature x = (Module.finrank ℝ E / 2, Module.finrank ℝ E / 2) ∧
          (g x).toBilinForm.toQuadraticMap.IsTotallyIsotropic (K.plusDistribution x) ∧
          (g x).toBilinForm.toQuadraticMap.IsTotallyIsotropic (K.minusDistribution x) ∧
          (hPK.isSymplectic.isNondegenerate.symplecticFormAt x).IsLagrangian
            (K.plusDistribution x) ∧
          (hPK.isSymplectic.isNondegenerate.symplecticFormAt x).IsLagrangian
            (K.minusDistribution x))) ∧
    (∀ (σ : SmoothTwoForm I M)
        (g : ContMDiffNondegenerateMetric (I := I) (M := M))
        (K : SymplecticGeometry.SmoothSplitComplexStructure I M),
      (∀ x u v, SmoothBundleForm.eval₂ σ x u v = g x u (K x v)) →
        (IsParaKahlerMetric g K ↔ SymplecticGeometry.IsParaKahler σ K)) ∧
    (∀ (σ : SmoothTwoForm I M) (K : SymplecticGeometry.SmoothSplitComplexStructure I M)
        (h : SymplecticGeometry.IsParaKahler σ K),
      let g := paraKahlerMetricOfIsParaKahler h
      paraKahlerFormOfMetric g K = σ ∧
        IsParaKahlerMetric g K ∧
        SymplecticGeometry.IsBiLagrangian h.isSymplectic.isNondegenerate
          h.plusFoliation h.minusFoliation ∧
        (∀ x : M, g.signature x = (Module.finrank ℝ E / 2, Module.finrank ℝ E / 2) ∧
          2 * (Module.finrank ℝ E / 2) = Module.finrank ℝ E ∧
          (g x).toBilinForm.toQuadraticMap.IsTotallyIsotropic (K.plusDistribution x) ∧
          (g x).toBilinForm.toQuadraticMap.IsTotallyIsotropic (K.minusDistribution x) ∧
          (h.isSymplectic.isNondegenerate.symplecticFormAt x).IsLagrangian
            (K.plusDistribution x) ∧
          (h.isSymplectic.isNondegenerate.symplecticFormAt x).IsLagrangian
            (K.minusDistribution x))) ∧
    (∀ [Nonempty M] {k₁ k₂ : ℕ} (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate)
        (hclosed : σ.IsClosed) (F₁ : Foliation I ∞ M k₁) (F₂ : Foliation I ∞ M k₂)
        (h : SymplecticGeometry.IsBiLagrangian hσ F₁ F₂),
      let K := h.toSmoothSplitComplexStructure
      let g := paraKahlerMetricOfBiLagrangian h hclosed
      paraKahlerFormOfMetric g K = σ ∧
        IsParaKahlerMetric g K ∧
        SymplecticGeometry.IsParaKahler σ K ∧
        K.plusDistribution = F₁.distribution ∧
        K.minusDistribution = F₂.distribution ∧
        k₁ = Module.finrank ℝ E / 2 ∧ k₂ = Module.finrank ℝ E / 2 ∧
        (∀ x : M, g.signature x = (k₁, k₂))) := by
  refine ⟨fun g K h ↦ ⟨h.isParaKahler, h.isParaKahler.isBiLagrangian_foliations,
      h.isSymplectic_paraKahlerFormOfMetric, fun x ↦
      ⟨h.signature_eq x, h.isTotallyIsotropic_plusDistribution x,
        h.isTotallyIsotropic_minusDistribution x, h.isLagrangian_plusDistribution x,
        h.isLagrangian_minusDistribution x⟩⟩,
    fun σ g K hm ↦ isParaKahlerMetric_iff_isParaKahler hm,
    fun σ K h ↦ ?_, fun [Nonempty M] {k₁ k₂} σ hσ hclosed F₁ F₂ h ↦ ?_⟩
  · have hg := isParaKahlerMetric_paraKahlerMetricOfIsParaKahler h
    refine ⟨paraKahlerFormOfMetric_paraKahlerMetricOfIsParaKahler h, hg,
      h.isBiLagrangian_foliations, fun x ↦ ?_⟩
    have hpt := (SymplecticGeometry.isParaHermitianForm_iff_forall_isParaHermitian
      h.isSymplectic.isNondegenerate K).1 h.isParaHermitian x
    have hlag : (h.isSymplectic.isNondegenerate.symplecticFormAt x).IsLagrangian
        (K.plusDistribution x) := by
      rw [SymplecticGeometry.SmoothSplitComplexStructure.plusDistribution_def]
      exact hpt.isLagrangian_plusEigenspace
    have hm_lag : (h.isSymplectic.isNondegenerate.symplecticFormAt x).IsLagrangian
        (K.minusDistribution x) := by
      rw [SymplecticGeometry.SmoothSplitComplexStructure.minusDistribution_def]
      exact hpt.isLagrangian_minusEigenspace
    have h2 := hlag.two_mul_finrank
    rw [TauCeti.finrank_tangentSpace] at h2
    refine ⟨hg.signature_eq x, by omega, hg.isTotallyIsotropic_plusDistribution x,
      hg.isTotallyIsotropic_minusDistribution x, hlag, hm_lag⟩
  · have hpk := h.isParaKahler_toSmoothSplitComplexStructure hclosed
    have hfin := h.finrank_eq
    have hg := isParaKahlerMetric_paraKahlerMetricOfBiLagrangian h hclosed
    have hkr : k₁ = Module.finrank ℝ E / 2 := by omega
    have hk2 : k₂ = Module.finrank ℝ E / 2 := by omega
    refine ⟨paraKahlerFormOfMetric_paraKahlerMetricOfBiLagrangian h hclosed, hg, hpk,
      h.toSmoothSplitComplexStructure_plusDistribution,
      h.toSmoothSplitComplexStructure_minusDistribution, hkr, hk2, fun x ↦ ?_⟩
    rw [hg.signature_eq x, hkr, hk2]

/-- Concrete 2D non-vacuity witness for `IsParaKahlerMetric` on `(ℝ × ℝ, stdSymplecticForm)`
equipped with `SymplecticGeometry.prodSplitComplex`, realizing neutral signature `(1, 1)`. -/
theorem prodSplitComplex_paraKahlerMetric_witness :
    let g := paraKahlerMetricOfIsParaKahler
      SymplecticGeometry.isParaKahler_stdSymplecticForm_prodSplitComplex
    IsParaKahlerMetric g SymplecticGeometry.prodSplitComplex ∧
      paraKahlerFormOfMetric g SymplecticGeometry.prodSplitComplex =
        (stdSymplecticForm (V := ℝ)).constSmooth ∧
      ∀ x : ℝ × ℝ, g.signature x = (1, 1) := by
  intro g
  have hg := isParaKahlerMetric_paraKahlerMetricOfIsParaKahler
    SymplecticGeometry.isParaKahler_stdSymplecticForm_prodSplitComplex
  refine ⟨hg, paraKahlerFormOfMetric_paraKahlerMetricOfIsParaKahler _, fun x ↦ ?_⟩
  rw [hg.signature_eq x]
  simp

end ParaKahlerBridge

end Geometry.FloerKodairaKahlerInterop
