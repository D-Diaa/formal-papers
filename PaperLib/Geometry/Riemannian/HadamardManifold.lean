/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.GeodesicLog
public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Geometry.Metric.Hadamard
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Topology.Covering.Homeomorph

/-!
# Hadamard Manifolds, the Cartan–Hadamard Theorem, and $\mathrm{CAT}(0)$ Comparison

This module develops Hadamard manifolds—complete, simply connected, boundaryless smooth Riemannian
manifolds of nonpositive sectional curvature—together with the Cartan–Hadamard diffeomorphism
theorem, the $\mathrm{CAT}(0)$ comparison structure, geodesic rays, scaled Busemann functions,
Stewart's inequality in $\mathrm{CAT}(0)$ spaces, and the three-point Busemann comparison bound:

1. **Hadamard manifolds and model spaces**: `RiemannianGeometry.IsHadamardManifold`, its
   definitional equivalences (`RiemannianGeometry.isHadamardManifold_def`,
   `RiemannianGeometry.isHadamardManifold_iff`), and the Euclidean space instantiation
   `RiemannianGeometry.isHadamardManifold_model_space`.
2. **Cartan–Hadamard theorem and $\mathrm{CAT}(0)$ comparison**: global exponential completeness
   (`RiemannianGeometry.IsHadamardManifold.expDomain_eq_univ`), local diffeomorphism property
   (`RiemannianGeometry.IsHadamardManifold.isLocalDiffeomorph_riemannianExp`), topological covering
   property (`RiemannianGeometry.IsHadamardManifold.isCoveringMap_riemannianExp`), global
   bijectivity (`RiemannianGeometry.IsHadamardManifold.bijective_riemannianExp`), global normal
   domain (`RiemannianGeometry.IsHadamardManifold.isNormalDomain_univ`), uniqueness of minimizing
   geodesics (`RiemannianGeometry.IsHadamardManifold.hasUniqueMinGeodesic`), global inverse
   identities (`RiemannianGeometry.IsHadamardManifold.riemannianExp_minGeodesicLog`,
   `RiemannianGeometry.IsHadamardManifold.minGeodesicLog_riemannianExp`), non-expansiveness of the
   Riemannian logarithm (`RiemannianGeometry.IsHadamardManifold.norm_minGeodesicLog_sub_le_dist`),
   the induced $\mathrm{CAT}(0)$ structure
   (`RiemannianGeometry.IsHadamardManifold.toIsCATZeroSpace`), cosine comparison
   (`RiemannianGeometry.IsHadamardManifold.dist_sq_ge_add_sub_two_inner_minGeodesicLog`), and
   geodesic convexity of squared distance
   (`RiemannianGeometry.IsHadamardManifold.geodesicallyConvex_dist_sq`).
3. **Geodesic rays, scaled Busemann functions, Stewart's inequality, and three-point bound**:
   `RiemannianGeometry.geodesicRay`, `RiemannianGeometry.geodesicRay_def`,
   `RiemannianGeometry.isIsometricRay_geodesicRay`, `RiemannianGeometry.scaledBusemann`,
   `RiemannianGeometry.scaledBusemann_def`, `RiemannianGeometry.scaledBusemann_zero`,
   `RiemannianGeometry.scaledBusemann_smul_of_nonneg`,
   `RiemannianGeometry.scaledBusemann_riemannianExp_unit`,
   `RiemannianGeometry.busemannRay_geodesicRay_le_dist_sub`,
   `TauCeti.IsCATZeroSpace.stewart_ineq`, and
   `RiemannianGeometry.IsHadamardManifold.dist_sq_le_add_two_scaledBusemann`.

## Main declarations

- `RiemannianGeometry.IsHadamardManifold`, `RiemannianGeometry.isHadamardManifold_def`,
  `RiemannianGeometry.isHadamardManifold_iff`,
  `RiemannianGeometry.isHadamardManifold_model_space`.
- `RiemannianGeometry.IsHadamardManifold.expDomain_eq_univ`,
  `RiemannianGeometry.IsHadamardManifold.isLocalDiffeomorph_riemannianExp`,
  `RiemannianGeometry.IsHadamardManifold.isCoveringMap_riemannianExp`,
  `RiemannianGeometry.IsHadamardManifold.bijective_riemannianExp`,
  `RiemannianGeometry.IsHadamardManifold.isNormalDomain_univ`,
  `RiemannianGeometry.IsHadamardManifold.hasUniqueMinGeodesic`,
  `RiemannianGeometry.IsHadamardManifold.riemannianExp_minGeodesicLog`,
  `RiemannianGeometry.IsHadamardManifold.minGeodesicLog_riemannianExp`,
  `RiemannianGeometry.IsHadamardManifold.norm_minGeodesicLog_sub_le_dist`,
  `RiemannianGeometry.IsHadamardManifold.toIsCATZeroSpace`,
  `RiemannianGeometry.IsHadamardManifold.dist_sq_ge_add_sub_two_inner_minGeodesicLog`,
  `RiemannianGeometry.IsHadamardManifold.geodesicallyConvex_dist_sq`.
- `RiemannianGeometry.geodesicRay`, `RiemannianGeometry.geodesicRay_def`,
  `RiemannianGeometry.isIsometricRay_geodesicRay`,
  `RiemannianGeometry.scaledBusemann`, `RiemannianGeometry.scaledBusemann_def`,
  `RiemannianGeometry.scaledBusemann_zero`,
  `RiemannianGeometry.scaledBusemann_smul_of_nonneg`,
  `RiemannianGeometry.scaledBusemann_riemannianExp_unit`,
  `RiemannianGeometry.busemannRay_geodesicRay_le_dist_sub`,
  `TauCeti.IsCATZeroSpace.stewart_ineq`,
  `RiemannianGeometry.IsHadamardManifold.dist_sq_le_add_two_scaledBusemann`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set Topology
open PaperLib.Manifold TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace RiemannianGeometry

/-! ### 1. Definition of Hadamard manifolds and model space -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A **Hadamard manifold** is a complete, simply connected, boundaryless smooth Riemannian
manifold with nonpositive sectional curvature on every tangent $2$-plane. -/
structure IsHadamardManifold : Prop where
  /-- Metric completeness of the Riemannian manifold. -/
  complete : CompleteSpace M
  /-- Simple connectedness of the underlying topological manifold. -/
  simplyConnected : SimplyConnectedSpace M
  /-- Nonpositivity of sectional curvature on all linearly independent tangent pairs. -/
  sectionalCurvature_nonpos :
    ∀ (x : M) (u v : TangentSpace I x),
      LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Definitional unfolding equivalence for `IsHadamardManifold`. -/
theorem isHadamardManifold_def :
    IsHadamardManifold I M ↔
      CompleteSpace M ∧ SimplyConnectedSpace M ∧
      ∀ (x : M) (u v : TangentSpace I x),
        LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0 :=
  ⟨fun h ↦ ⟨h.complete, h.simplyConnected, h.sectionalCurvature_nonpos⟩,
   fun ⟨hc, hsc, hk⟩ ↦ ⟨hc, hsc, hk⟩⟩

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Logical characterization of `IsHadamardManifold`. -/
theorem isHadamardManifold_iff :
    IsHadamardManifold I M ↔
      CompleteSpace M ∧ SimplyConnectedSpace M ∧
      ∀ (x : M) (u v : TangentSpace I x),
        LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0 :=
  isHadamardManifold_def I M

end Defs

/-- Every finite-dimensional real inner product space is a Hadamard manifold. -/
theorem isHadamardManifold_model_space
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    IsHadamardManifold 𝓘(ℝ, F) F where
  complete := inferInstance
  simplyConnected := SimplyConnectedSpace.ofContractible F
  sectionalCurvature_nonpos x u v huv := by
    have h0 :=
      (CovariantDerivative.hasConstantSectionalCurvature_iff
        (leviCivitaConnection 𝓘(ℝ, F) F)
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) 0).mp
        (CovariantDerivative.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero
          (leviCivitaConnection 𝓘(ℝ, F) F)
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F))
          curvatureTensor_leviCivitaConnection_model_space)
    exact ((CovariantDerivative.hasSectionalCurvatureAt_iff
      (leviCivitaConnection 𝓘(ℝ, F) F)
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) x 0).mp (h0 x) u v huv).le

/-! ### 2. Cartan–Hadamard theorem and CAT(0) comparison -/

section CartanHadamard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a Hadamard manifold, the exponential map at every point `p : M` is defined on all of
`TangentSpace I p`. -/
theorem IsHadamardManifold.expDomain_eq_univ (hM : IsHadamardManifold I M) (p : M) :
    expDomain I M p = Set.univ :=
  ((tfae_expDomain_eq_univ p).out 1 3).mpr hM.complete

/-- On a Hadamard manifold, `riemannianExp I M p` is a smooth local diffeomorphism at every
tangent vector. -/
theorem IsHadamardManifold.isLocalDiffeomorph_riemannianExp
    (hM : IsHadamardManifold I M) (p : M) :
    IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
  have hexp : expDomain I M p = Set.univ := hM.expDomain_eq_univ p
  have hsmooth : ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) Set.univ := by
    rw [← hexp]
    exact contMDiffOn_riemannianExp p
  have hdim : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace p
  intro v
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hsmooth isOpen_univ (mem_univ v)
    BoundarylessManifold.isInteriorPoint (by simp) ?_ hdim
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hnorm := norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos
    (hexp ▸ mem_univ v)
    (fun _ _ u z huz ↦ hM.sectionalCurvature_nonpos _ u z huz) w
  rw [hw, norm_zero] at hnorm
  exact norm_le_zero_iff.mp hnorm

/-- Differential velocity bound for a local inverse lift of a smooth curve along
`riemannianExp I M p` under nonpositive sectional curvature. -/
private theorem norm_deriv_localInverse_comp_le (hM : IsHadamardManifold I M) (p : M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (v : TangentSpace I p) {t : ℝ}
    (ht : γ t ∈ (hM.isLocalDiffeomorph_riemannianExp p v).localInverse.source) :
    ‖deriv ((hM.isLocalDiffeomorph_riemannianExp p v).localInverse ∘ γ) t‖ ≤
      ‖curveVelocity I γ t‖ := by
  let f := riemannianExp I M p
  let hf := hM.isLocalDiffeomorph_riemannianExp p v
  let φ := hf.localInverse
  have hφγ_md : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ (φ ∘ γ) t :=
    (hf.contMDiffOn_localInverse.contMDiffAt (hf.localInverse_open_source.mem_nhds ht)).comp t
      (hγ t)
  have hφγ_diff : DifferentiableAt ℝ (φ ∘ γ) t :=
    (contMDiffAt_iff_contDiffAt.mp hφγ_md).differentiableAt (by simp)
  have hf_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (φ (γ t)) :=
    (hM.isLocalDiffeomorph_riemannianExp p (φ (γ t))).mdifferentiableAt (by simp)
  have hev : (riemannianExp I M p) ∘ (φ ∘ γ) =ᶠ[𝓝 t] γ := by
    filter_upwards [(hγ.continuous.continuousAt).preimage_mem_nhds
      (hf.localInverse_open_source.mem_nhds ht)] with s hs
    exact hf.localInverse_right_inv hs
  have hchain : curveVelocity I γ t =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (φ (γ t)) (deriv (φ ∘ γ) t) :=
    hev.curveVelocity_eq.symm.trans (hf_md.curveVelocity_comp_mfderiv hφγ_diff.hasDerivAt)
  calc ‖deriv (φ ∘ γ) t‖
      ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (φ (γ t)) (deriv (φ ∘ γ) t)‖ :=
        norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos
          (v := φ (γ t)) (hM.expDomain_eq_univ p ▸ mem_univ _)
          (fun _ _ u z huz ↦ hM.sectionalCurvature_nonpos _ u z huz) _
    _ = ‖curveVelocity I γ t‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          (by rw [← hchain, hf.localInverse_right_inv ht])

/-- Any continuous lift `c` on `Icc 0 T` of a smooth curve `γ` with speed `≤ C` along
`riemannianExp I M p` is `C`-Lipschitz on `Icc 0 T`. -/
private theorem lipschitzOn_lift_Icc (hM : IsHadamardManifold I M) (p : M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {C : ℝ}
    (hvel : ∀ t : ℝ, ‖curveVelocity I γ t‖ ≤ C) {T : ℝ} (hT : 0 ≤ T)
    {c : ℝ → TangentSpace I p} (hc : ContinuousOn c (Icc 0 T))
    (hfc : ∀ t ∈ Icc (0 : ℝ) T, riemannianExp I M p (c t) = γ t) :
    ∀ s₁ ∈ Icc (0 : ℝ) T, ∀ s₂ ∈ Icc (0 : ℝ) T, ‖c s₂ - c s₁‖ ≤ C * |s₂ - s₁| := by
  rcases hT.eq_or_lt with rfl | _
  · intro s₁ hs₁ s₂ hs₂
    have h1 : s₁ = 0 := le_antisymm hs₁.2 hs₁.1
    have h2 : s₂ = 0 := le_antisymm hs₂.2 hs₂.1
    simp [h1, h2]
  let f := riemannianExp I M p
  have hf_lh : IsLocalHomeomorph f := (hM.isLocalDiffeomorph_riemannianExp p).isLocalHomeomorph
  have hderiv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt c (deriv ((hM.isLocalDiffeomorph_riemannianExp p (c t)).localInverse ∘ γ) t)
        (Icc 0 T) t ∧
      ‖deriv ((hM.isLocalDiffeomorph_riemannianExp p (c t)).localInverse ∘ γ) t‖ ≤ C := by
    intro t ht
    let hf := hM.isLocalDiffeomorph_riemannianExp p (c t)
    let φ := hf.localInverse
    have hγt : γ t ∈ φ.source := by
      rw [← hfc t ht]; exact hf.localInverse_mem_source
    have hφγ_md : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ (φ ∘ γ) t :=
      (hf.contMDiffOn_localInverse.contMDiffAt (hf.localInverse_open_source.mem_nhds hγt)).comp t
        (hγ t)
    have hφγ_diff : DifferentiableAt ℝ (φ ∘ γ) t :=
      (contMDiffAt_iff_contDiffAt.mp hφγ_md).differentiableAt (by simp)
    have hct_eq : c t = φ (γ t) := by
      rw [← hfc t ht]
      exact (hf.localInverse_left_inv hf.localInverse_mem_target).symm
    have hnhds_γ : γ ⁻¹' φ.source ∈ 𝓝 t :=
      hγ.continuous.continuousAt.preimage_mem_nhds (hf.localInverse_open_source.mem_nhds hγt)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds_γ
    let J := Icc (0 : ℝ) T ∩ Metric.ball t δ
    have hJ_conn : IsPreconnected J :=
      (convex_Icc (0 : ℝ) T |>.inter (convex_ball t δ)).isPreconnected
    have hJ_cont : ContinuousOn (φ ∘ γ) J :=
      hf.contMDiffOn_localInverse.continuousOn.comp hγ.continuous.continuousOn
        fun s hs ↦ hδ hs.2
    have hJ_eq : EqOn c (φ ∘ γ) J := by
      refine (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf_lh.isLocallyInjective hJ_conn
        (hc.mono inter_subset_left) hJ_cont ?_
        ⟨ht, Metric.mem_ball_self hδpos⟩ hct_eq
      intro s hs
      exact (hfc s hs.1).trans (hf.localInverse_right_inv (hδ hs.2)).symm
    have hJ_nhds : J ∈ 𝓝[Icc (0 : ℝ) T] t :=
      inter_mem_nhdsWithin (Icc 0 T) (Metric.ball_mem_nhds t hδpos)
    refine ⟨?_, (norm_deriv_localInverse_comp_le hM p hγ (c t) hγt).trans (hvel t)⟩
    exact hφγ_diff.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hJ_nhds hJ_eq) hct_eq
  let w : ℝ → TangentSpace I p := fun t ↦
    deriv ((hM.isLocalDiffeomorph_riemannianExp p (c t)).localInverse ∘ γ) t
  intro s₁ hs₁ s₂ hs₂
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hderiv t ht).1) (fun t ht ↦ (hderiv t ht).2) hs₁ hs₂

/-- Global path lifting on `[0, 1]` along `riemannianExp I M p` for any smooth curve in `M` with
uniformly bounded speed. -/
private theorem exists_lift_of_norm_curveVelocity_le (hM : IsHadamardManifold I M) (p : M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {C : ℝ} (hC : 0 ≤ C)
    (hvel : ∀ t : ℝ, ‖curveVelocity I γ t‖ ≤ C) (v₀ : TangentSpace I p)
    (hv₀ : riemannianExp I M p v₀ = γ 0) :
    ∃ c : ℝ → TangentSpace I p,
      ContinuousOn c (Icc 0 1) ∧ c 0 = v₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, riemannianExp I M p (c t) = γ t := by
  let f := riemannianExp I M p
  have hf_lh : IsLocalHomeomorph f := (hM.isLocalDiffeomorph_riemannianExp p).isLocalHomeomorph
  let S : Set (Icc (0 : ℝ) 1) :=
    {T | ∃ c : ℝ → TangentSpace I p, ContinuousOn c (Icc 0 T.1) ∧ c 0 = v₀ ∧
      ∀ t ∈ Icc (0 : ℝ) T.1, f (c t) = γ t}
  have hS0 : ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∈ S := by
    refine ⟨fun _ ↦ v₀, continuousOn_const, rfl, fun t ht ↦ ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact hv₀
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro T ⟨c, hc_cont, hc0, hfc⟩
    let hf := hM.isLocalDiffeomorph_riemannianExp p (c T.1)
    let φ := hf.localInverse
    have hγT : γ T.1 ∈ φ.source := by
      rw [← hfc T.1 ⟨T.2.1, le_rfl⟩]
      exact hf.localInverse_mem_source
    have hnhds : γ ⁻¹' φ.source ∈ 𝓝 T.1 :=
      hγ.continuous.continuousAt.preimage_mem_nhds (hf.localInverse_open_source.mem_nhds hγT)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδpos, fun T' hT' ↦ ?_⟩
    by_cases hle : T'.1 ≤ T.1
    · exact ⟨c, hc_cont.mono (Icc_subset_Icc_right hle), hc0,
        fun t ht ↦ hfc t ⟨ht.1, ht.2.trans hle⟩⟩
    push Not at hle
    let c' : ℝ → TangentSpace I p := fun t ↦ if t ≤ T.1 then c t else φ (γ t)
    have hcT_eq : c T.1 = φ (γ T.1) := by
      rw [← hfc T.1 ⟨T.2.1, le_rfl⟩]
      exact (hf.localInverse_left_inv hf.localInverse_mem_target).symm
    have hφγ_cont : ContinuousOn (φ ∘ γ) (Icc T.1 T'.1) := by
      refine hf.contMDiffOn_localInverse.continuousOn.comp hγ.continuous.continuousOn fun t ht ↦ ?_
      refine hδ (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hdist : |T'.1 - T.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hT'
      rw [abs_of_pos (sub_pos.mpr hle)] at hdist
      linarith [ht.2]
    have hc'_left : EqOn c' c (Icc 0 T.1) := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
    have hc'_right : EqOn c' (φ ∘ γ) (Icc T.1 T'.1) := by
      intro t ht
      rcases ht.1.eq_or_lt with hteq | hlt
      · subst hteq; simpa [c'] using hcT_eq
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
    have hunion : Icc (0 : ℝ) T'.1 = Icc 0 T.1 ∪ Icc T.1 T'.1 :=
      (Icc_union_Icc_eq_Icc T.2.1 hle.le).symm
    have hc'_cont : ContinuousOn c' (Icc 0 T'.1) := by
      rw [hunion]
      exact (hc_cont.congr hc'_left).union_of_isClosed (hφγ_cont.congr hc'_right)
        isClosed_Icc isClosed_Icc
    refine ⟨c', hc'_cont, by simpa [c', T.2.1] using hc0, fun t ht ↦ ?_⟩
    by_cases htT : t ≤ T.1
    · have hval : c' t = c t := ite_eq_left_iff.mpr fun h ↦ absurd htT h
      rw [hval]
      exact hfc t ⟨ht.1, htT⟩
    · have hval : c' t = φ (γ t) := ite_eq_right_iff.mpr fun h ↦ absurd h htT
      rw [hval]
      refine hf.localInverse_right_inv (hδ (Metric.mem_ball.mpr ?_))
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (not_le.mp htT))]
      have hdist : |T'.1 - T.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hT'
      rw [abs_of_pos (sub_pos.mpr hle)] at hdist
      linarith [ht.2]
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro u T hu hlim
    by_cases hex : ∃ n, T.1 ≤ (u n).1
    · obtain ⟨n, hn⟩ := hex
      obtain ⟨c, hc_cont, hc0, hfc⟩ := hu n
      exact ⟨c, hc_cont.mono (Icc_subset_Icc_right hn), hc0,
        fun t ht ↦ hfc t ⟨ht.1, ht.2.trans hn⟩⟩
    push Not at hex
    have hTpos : 0 < T.1 := (u 0).2.1.trans_lt (hex 0)
    choose c hc_cont hc0 hfc using hu
    have hlimR : Tendsto (fun n ↦ (u n).1) atTop (𝓝 T.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hlim
    have hagree : ∀ m n : ℕ, ∀ t ∈ Icc (0 : ℝ) (min (u m).1 (u n).1), c m t = c n t := by
      intro m n
      refine (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf_lh.isLocallyInjective
        isPreconnected_Icc
        ((hc_cont m).mono (Icc_subset_Icc_right (min_le_left _ _)))
        ((hc_cont n).mono (Icc_subset_Icc_right (min_le_right _ _)))
        (fun t ht ↦ (hfc m t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).trans
          (hfc n t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).symm)
        ⟨le_rfl, le_min (u m).2.1 (u n).2.1⟩ ((hc0 m).trans (hc0 n).symm)
    have hex_idx : ∀ t ∈ Ico (0 : ℝ) T.1, ∃ n : ℕ, t < (u n).1 := fun t ht ↦
      ((tendsto_order.mp hlimR).1 t ht.2).exists
    let idx (t : Ico (0 : ℝ) T.1) : ℕ := (hex_idx t.1 t.2).choose
    have hidx_lt (t : Ico (0 : ℝ) T.1) : t.1 < (u (idx t)).1 := (hex_idx t.1 t.2).choose_spec
    let c_open (t : Ico (0 : ℝ) T.1) : TangentSpace I p := c (idx t) t.1
    have hopen_lip : ∀ s₁ s₂ : Ico (0 : ℝ) T.1,
        ‖c_open s₂ - c_open s₁‖ ≤ C * |s₂.1 - s₁.1| := by
      intro s₁ s₂
      obtain ⟨m, hm⟩ := ((tendsto_order.mp hlimR).1 (max (u (idx s₁)).1 (u (idx s₂)).1)
        (max_lt (hex _) (hex _))).exists
      have hm1 : (u (idx s₁)).1 ≤ (u m).1 := (le_max_left _ _).trans hm.le
      have hm2 : (u (idx s₂)).1 ≤ (u m).1 := (le_max_right _ _).trans hm.le
      have e1 : c_open s₁ = c m s₁.1 :=
        hagree (idx s₁) m s₁.1 ⟨s₁.2.1, le_min (hidx_lt s₁).le ((hidx_lt s₁).le.trans hm1)⟩
      have e2 : c_open s₂ = c m s₂.1 :=
        hagree (idx s₂) m s₂.1 ⟨s₂.2.1, le_min (hidx_lt s₂).le ((hidx_lt s₂).le.trans hm2)⟩
      rw [e1, e2]
      exact lipschitzOn_lift_Icc hM p hγ hvel (u m).2.1 (hc_cont m) (hfc m)
        s₁.1 ⟨s₁.2.1, (hidx_lt s₁).le.trans hm1⟩ s₂.1 ⟨s₂.2.1, (hidx_lt s₂).le.trans hm2⟩
    let seq : ℕ → Ico (0 : ℝ) T.1 := fun k ↦
      ⟨T.1 - T.1 / ((k : ℝ) + 2), by
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hdiv : T.1 / ((k : ℝ) + 2) ≤ T.1 := div_le_self hTpos.le (by linarith)
        exact sub_nonneg.mpr hdiv,
        sub_lt_self T.1 (div_pos hTpos (by positivity))⟩
    have hseq_lim : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 T.1) := by
      have h0 : Tendsto (fun k : ℕ ↦ T.1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hcauchy : CauchySeq (fun k ↦ c_open (seq k)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq_lim.cauchySeq
        (ε / (C + 1)) (div_pos hε (by linarith))
      refine ⟨N, fun j hj k hk ↦ ?_⟩
      rw [dist_eq_norm]
      have hjk := hN j hj k hk
      rw [Real.dist_eq] at hjk
      calc ‖c_open (seq j) - c_open (seq k)‖
          ≤ C * |(seq j).1 - (seq k).1| := hopen_lip (seq k) (seq j)
        _ ≤ (C + 1) * |(seq j).1 - (seq k).1| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (C + 1) * (ε / (C + 1)) :=
            mul_lt_mul_of_pos_left hjk (by linarith)
        _ = ε := mul_div_cancel₀ _ (by linarith)
    obtain ⟨v_T, hv_T⟩ := cauchySeq_tendsto_of_complete hcauchy
    let c' : ℝ → TangentSpace I p := fun t ↦
      if ht : t < T.1 then (if h0 : 0 ≤ t then c_open ⟨t, h0, ht⟩ else v₀) else v_T
    have hc'_lip : ∀ s ∈ Icc (0 : ℝ) T.1, ∀ t ∈ Icc (0 : ℝ) T.1,
        ‖c' t - c' s‖ ≤ C * |t - s| := by
      have h_to_T : ∀ s : Ico (0 : ℝ) T.1, ‖v_T - c_open s‖ ≤ C * (T.1 - s.1) := by
        intro s
        have hlim1 : Tendsto (fun k ↦ ‖c_open (seq k) - c_open s‖) atTop
            (𝓝 ‖v_T - c_open s‖) :=
          (hv_T.sub tendsto_const_nhds).norm
        have hlim2 : Tendsto (fun k ↦ C * |(seq k).1 - s.1|) atTop (𝓝 (C * |T.1 - s.1|)) :=
          tendsto_const_nhds.mul (hseq_lim.sub tendsto_const_nhds).abs
        rw [abs_of_pos (sub_pos.mpr s.2.2)] at hlim2
        exact le_of_tendsto_of_tendsto hlim1 hlim2
          (Eventually.of_forall fun k ↦ hopen_lip s (seq k))
      intro s hs t ht
      rcases hs.2.eq_or_lt with hseq | hslt <;> rcases ht.2.eq_or_lt with hteq | htlt
      · subst hseq hteq; simp
      · subst hseq
        have hs_eq : c' T.1 = v_T := dite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)
        have ht_eq : c' t = c_open ⟨t, ht.1, htlt⟩ := by
          simp only [c', htlt, ht.1, ↓reduceDIte]
        rw [hs_eq, ht_eq, norm_sub_rev, abs_of_neg (sub_neg.mpr htlt), neg_sub]
        exact h_to_T ⟨t, ht.1, htlt⟩
      · subst hteq
        have hs_eq : c' s = c_open ⟨s, hs.1, hslt⟩ := by
          simp only [c', hslt, hs.1, ↓reduceDIte]
        have ht_eq : c' T.1 = v_T := dite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)
        rw [hs_eq, ht_eq, abs_of_pos (sub_pos.mpr hslt)]
        exact h_to_T ⟨s, hs.1, hslt⟩
      · have hs_eq : c' s = c_open ⟨s, hs.1, hslt⟩ := by
          simp only [c', hslt, hs.1, ↓reduceDIte]
        have ht_eq : c' t = c_open ⟨t, ht.1, htlt⟩ := by
          simp only [c', htlt, ht.1, ↓reduceDIte]
        rw [hs_eq, ht_eq]
        exact hopen_lip ⟨s, hs.1, hslt⟩ ⟨t, ht.1, htlt⟩
    have hc'_cont : ContinuousOn c' (Icc 0 T.1) := by
      rw [Metric.continuousOn_iff]
      intro s hs ε hε
      refine ⟨ε / (C + 1), div_pos hε (by linarith), fun t ht hts ↦ ?_⟩
      rw [dist_eq_norm]
      rw [Real.dist_eq] at hts
      calc ‖c' t - c' s‖ ≤ C * |t - s| := hc'_lip s hs t ht
        _ ≤ (C + 1) * |t - s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hts (by linarith)
        _ = ε := mul_div_cancel₀ _ (by linarith)
    refine ⟨c', hc'_cont, ?_, fun t ht ↦ ?_⟩
    · simp only [c', hTpos, le_rfl, ↓reduceDIte]
      exact (hagree (idx ⟨0, le_rfl, hTpos⟩) 0 0
        ⟨le_rfl, le_min (u _).2.1 (u 0).2.1⟩).trans (hc0 0)
    · rcases ht.2.eq_or_lt with hteq | htlt
      · subst hteq
        have hval : c' T.1 = v_T := dite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)
        rw [hval]
        have hflim : Tendsto (fun k ↦ f (c_open (seq k))) atTop (𝓝 (f v_T)) :=
          (hf_lh.continuous.continuousAt).tendsto.comp hv_T
        have hglim : Tendsto (fun k ↦ γ (seq k).1) atTop (𝓝 (γ T.1)) :=
          hγ.continuous.continuousAt.tendsto.comp hseq_lim
        have heq_seq : (fun k ↦ f (c_open (seq k))) = (fun k ↦ γ (seq k).1) := funext fun k ↦
          hfc (idx (seq k)) (seq k).1 ⟨(seq k).2.1, (hidx_lt (seq k)).le⟩
        rw [heq_seq] at hflim
        exact tendsto_nhds_unique hflim hglim
      · simp only [c', htlt, ht.1, ↓reduceDIte]
        exact hfc (idx ⟨t, ht.1, htlt⟩) t ⟨ht.1, (hidx_lt ⟨t, ht.1, htlt⟩).le⟩
  have hsub : Set.univ ⊆ S :=
    isPreconnected_univ.subset_isClopen ⟨hS_closed, hS_open⟩
      ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _, hS0⟩
  exact hsub (mem_univ (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1))

/-- Radial geodesic lifting along `riemannianExp I M p` starting at any tangent vector `v₀`. -/
private theorem exists_lift_radialGeodesic (hM : IsHadamardManifold I M) (p q : M)
    (u : TangentSpace I q) (v₀ : TangentSpace I p) (hv₀ : riemannianExp I M p v₀ = q) :
    ∃ c : ℝ → TangentSpace I p,
      ContinuousOn c (Icc 0 1) ∧ c 0 = v₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, riemannianExp I M p (c t) = riemannianExp I M q (t • u) := by
  have := hM.complete
  let γ : ℝ → M := maximalGeodesic I M q u
  have hγ_from : IsGeodesicCurveOnFrom I γ univ q u :=
    isGeodesicCurveOnFrom_maximalGeodesic_univ q u
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurveOn_univ.mp hγ_from.isGeodesicCurveOn
  have hγ0 : γ 0 = q := maximalGeodesic_zero q u
  have hvel0 : ‖curveVelocity I γ 0‖ = ‖u‖ := by
    have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (p := q) (v := u)
      zero_mem_geodesicInterval
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [real_inner_self_eq_norm_sq] using hsq)
  have hvel : ∀ t : ℝ, ‖curveVelocity I γ t‖ ≤ ‖u‖ := fun t ↦ by
    rw [hγ_geo.norm_curveVelocity_eq t 0, hvel0]
  obtain ⟨c, hc_cont, hc0, hfc⟩ := exists_lift_of_norm_curveVelocity_le hM p hγ_geo.contMDiff_infty
    (norm_nonneg u) hvel v₀ (hv₀.trans hγ0.symm)
  exact ⟨c, hc_cont, hc0, fun t ht ↦ (hfc t ht).trans (riemannianExp_smul q u t).symm⟩

/-- Reversed radial geodesic lifting along `riemannianExp I M p` from `riemannianExp I M q u` back
to `q`. -/
private theorem exists_lift_radialGeodesic_rev (hM : IsHadamardManifold I M) (p q : M)
    (u : TangentSpace I q) (v₁ : TangentSpace I p)
    (hv₁ : riemannianExp I M p v₁ = riemannianExp I M q u) :
    ∃ c : ℝ → TangentSpace I p,
      ContinuousOn c (Icc 0 1) ∧ c 0 = v₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, riemannianExp I M p (c t) = riemannianExp I M q ((1 - t) • u) := by
  have := hM.complete
  let γ₀ : ℝ → M := maximalGeodesic I M q u
  have hγ₀_geo : IsGeodesicCurve I γ₀ :=
    isGeodesicCurveOn_univ.mp (isGeodesicCurveOnFrom_maximalGeodesic_univ q u).isGeodesicCurveOn
  let φ : ℝ → ℝ := fun t ↦ (-1 : ℝ) * t + 1
  let γ : ℝ → M := γ₀ ∘ φ
  have hγ_geo : IsGeodesicCurve I γ := hγ₀_geo.comp_affine (-1) 1
  have hγ_eq : ∀ t : ℝ, γ t = riemannianExp I M q ((1 - t) • u) := fun t ↦ by
    dsimp only [γ, φ, γ₀, Function.comp_apply]
    rw [← riemannianExp_smul]
    congr 2; ring
  have hvel0 : ‖curveVelocity I γ 0‖ = ‖u‖ := by
    have hφ0 : HasDerivAt φ (-1) 0 := by
      simpa only [φ, add_zero] using
        (hasDerivAt_const_mul (-1 : ℝ) (x := (0 : ℝ))).add_const (1 : ℝ)
    have hdiff1 : MDifferentiableAt 𝓘(ℝ, ℝ) I γ₀ (φ 0) :=
      hγ₀_geo.contMDiff_infty.contMDiffAt.mdifferentiableAt (by simp)
    have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (p := q) (v := u)
      zero_mem_geodesicInterval
    have hvel₀0 : ‖curveVelocity I γ₀ 0‖ = ‖u‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simpa only [real_inner_self_eq_norm_sq] using hsq)
    change ‖curveVelocity I (γ₀ ∘ φ) 0‖ = ‖u‖
    rw [curveVelocity_comp hφ0 hdiff1, neg_one_smul, norm_neg,
      hγ₀_geo.norm_curveVelocity_eq (φ 0) 0, hvel₀0]
  have hvel : ∀ t : ℝ, ‖curveVelocity I γ t‖ ≤ ‖u‖ := fun t ↦ by
    rw [hγ_geo.norm_curveVelocity_eq t 0, hvel0]
  obtain ⟨c, hc_cont, hc0, hfc⟩ := exists_lift_of_norm_curveVelocity_le hM p hγ_geo.contMDiff_infty
    (norm_nonneg u) hvel v₁ (by rw [hv₁, hγ_eq 0, sub_zero, one_smul])
  exact ⟨c, hc_cont, hc0, fun t ht ↦ (hfc t ht).trans (hγ_eq t)⟩

/-- On a Hadamard manifold, `riemannianExp I M p : TangentSpace I p → M` is a topological
covering map. -/
theorem IsHadamardManifold.isCoveringMap_riemannianExp (hM : IsHadamardManifold I M) (p : M) :
    IsCoveringMap (riemannianExp I M p) := by
  intro q
  let f := riemannianExp I M p
  have hf_loc := hM.isLocalDiffeomorph_riemannianExp p
  have hf_lh : IsLocalHomeomorph f := hf_loc.isLocalHomeomorph
  obtain ⟨r, _, hball⟩ := exists_isNormalDomain_ball (I := I) q
  let U : Set M := riemannianExp I M q '' Metric.ball 0 r
  have hU_open : IsOpen U := hball.isOpen_image
  have hqU : q ∈ U := hball.self_mem_image
  let logU (y : U) : TangentSpace I q := riemannianLog I M q (Metric.ball 0 r) y.1
  have hlogU_cont : Continuous logU :=
    hball.continuousOn_riemannianLog.comp_continuous continuous_subtype_val fun y ↦ y.2
  let H (y : U) (t : ℝ) : M := riemannianExp I M q (t • logU y)
  have hH_cont : Continuous (fun z : U × ℝ ↦ H z.1 z.2) := by
    have hexp_cont : Continuous (riemannianExp I M q) :=
      (hM.isLocalDiffeomorph_riemannianExp q).isLocalHomeomorph.continuous
    exact hexp_cont.comp (continuous_snd.smul (hlogU_cont.comp continuous_fst))
  choose liftAt hlift_cont hlift_zero hlift_proj using
    fun (v₀ : f ⁻¹' {q}) (y : U) ↦ exists_lift_radialGeodesic hM p q (logU y) v₀.1 v₀.2
  let sec (v₀ : f ⁻¹' {q}) (y : U) : TangentSpace I p := liftAt v₀ y 1
  have hsec_f (v₀ : f ⁻¹' {q}) (y : U) : f (sec v₀ y) = y.1 :=
    (hlift_proj v₀ y 1 ⟨zero_le_one, le_rfl⟩).trans <| by
      simpa only [H, one_smul] using riemannianExp_riemannianLog y.2
  have hex_fiber (v : TangentSpace I p) (hv : f v ∈ U) :
      ∃ v₀ : f ⁻¹' {q}, sec v₀ ⟨f v, hv⟩ = v := by
    let y : U := ⟨f v, hv⟩
    obtain ⟨c_rev, hcrev_cont, hcrev0, hcrev_proj⟩ :=
      exists_lift_radialGeodesic_rev hM p q (logU y) v (riemannianExp_riemannianLog hv).symm
    have hv₀_mem : c_rev 1 ∈ f ⁻¹' {q} :=
      (hcrev_proj 1 ⟨zero_le_one, le_rfl⟩).trans (by simp)
    let v₀ : f ⁻¹' {q} := ⟨c_rev 1, hv₀_mem⟩
    refine ⟨v₀, ?_⟩
    let c_fwd : ℝ → TangentSpace I p := fun t ↦ c_rev (1 - t)
    have hcfwd_cont : ContinuousOn c_fwd (Icc 0 1) :=
      hcrev_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have heq_on : EqOn (liftAt v₀ y) c_fwd (Icc 0 1) := by
      refine (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf_lh.isLocallyInjective
        isPreconnected_Icc (hlift_cont v₀ y) hcfwd_cont (fun t ht ↦ ?_)
        ⟨le_rfl, zero_le_one⟩ ((hlift_zero v₀ y).trans (by simp [c_fwd, v₀]))
      have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
      exact (hlift_proj v₀ y t ht).trans <| by
        simpa [H, c_fwd, sub_sub_cancel] using (hcrev_proj (1 - t) ht').symm
    exact (heq_on ⟨zero_le_one, le_rfl⟩).trans (by simp [c_fwd, hcrev0])
  by_cases hF : (f ⁻¹' {q}).Nonempty
  · have : Nonempty (f ⁻¹' {q}) := hF.to_subtype
    have : DiscreteTopology (f ⁻¹' {q}) :=
      (hf_lh.isLocallyInjective.isDiscrete_preimage_singleton q).to_subtype
    have hsec_local (v₀ : f ⁻¹' {q}) (y₁ : U) : ∀ᶠ y in 𝓝 y₁,
        sec v₀ y = (hf_loc (sec v₀ y₁)).localInverse y.1 := by
      let T (w : TangentSpace I p) : Set (TangentSpace I p) :=
        (hf_loc w).localInverse.target ∩ f ⁻¹' (hf_loc w).localInverse.source
      have hT_open (w : TangentSpace I p) : IsOpen (T w) :=
        (hf_loc w).localInverse.open_target.inter
          (hf_lh.continuous.isOpen_preimage _ (hf_loc w).localInverse_open_source)
      have hT_mem (w : TangentSpace I p) : w ∈ T w :=
        ⟨(hf_loc w).localInverse_mem_target, (hf_loc w).localInverse_mem_source⟩
      let K : Set (Icc (0 : ℝ) 1) :=
        {t | ∀ᶠ y in 𝓝 y₁,
          liftAt v₀ y t.1 = (hf_loc (liftAt v₀ y₁ t.1)).localInverse (H y t.1)}
      have hstep : ∀ (t₀ t_star t₁ : Icc (0 : ℝ) 1), t₀ ∈ K →
          (∀ s ∈ uIcc t₀.1 t₁.1, liftAt v₀ y₁ s ∈ T (liftAt v₀ y₁ t_star.1)) →
          t₁ ∈ K := by
        intro t₀ t_star t₁ ht₀ hsub_tgt
        let φ₀ := (hf_loc (liftAt v₀ y₁ t₀.1)).localInverse
        let φs := (hf_loc (liftAt v₀ y₁ t_star.1)).localInverse
        let φ₁ := (hf_loc (liftAt v₀ y₁ t₁.1)).localInverse
        have h_eq_y₁ : ∀ s ∈ uIcc t₀.1 t₁.1, φs (H y₁ s) = liftAt v₀ y₁ s := by
          intro s hs
          have hs01 : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc t₀.2 t₁.2 hs
          dsimp only [H]
          rw [← hlift_proj v₀ y₁ s hs01]
          exact (hf_loc (liftAt v₀ y₁ t_star.1)).localInverse_left_inv (hsub_tgt s hs).1
        have h_in_src : ∀ s ∈ uIcc t₀.1 t₁.1, H y₁ s ∈ φs.source := by
          intro s hs
          have hs01 : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc t₀.2 t₁.2 hs
          dsimp only [H]
          rw [← hlift_proj v₀ y₁ s hs01]
          exact (hsub_tgt s hs).2
        obtain ⟨W, V, hW_open, _, hy₁W, huV, hWV⟩ := generalized_tube_lemma isCompact_singleton
          isCompact_uIcc
          ((hf_loc (liftAt v₀ y₁ t_star.1)).localInverse_open_source.preimage hH_cont)
          (by rintro ⟨y, s⟩ ⟨hy, hs⟩; obtain rfl : y = y₁ := hy; exact h_in_src s hs)
        have huV' : uIcc t₀.1 t₁.1 ⊆ V := huV
        obtain ⟨O₀, hO₀_open, hv₀_O₀, hO₀_inj⟩ := hf_lh.isLocallyInjective (liftAt v₀ y₁ t₀.1)
        obtain ⟨O₁, hO₁_open, hv₁_O₁, hO₁_inj⟩ := hf_lh.isLocallyInjective (liftAt v₀ y₁ t₁.1)
        have hHt₀ : ContinuousAt (fun y : U ↦ H y t₀.1) y₁ :=
          (hH_cont.comp (Continuous.prodMk_left t₀.1)).continuousAt
        have hHt₁ : ContinuousAt (fun y : U ↦ H y t₁.1) y₁ :=
          (hH_cont.comp (Continuous.prodMk_left t₁.1)).continuousAt
        have hφ₀_src : H y₁ t₀.1 ∈ φ₀.source := by
          dsimp only [H]
          rw [← hlift_proj v₀ y₁ t₀.1 t₀.2]
          exact (hf_loc (liftAt v₀ y₁ t₀.1)).localInverse_mem_source
        have hφ₁_src : H y₁ t₁.1 ∈ φ₁.source := by
          dsimp only [H]
          rw [← hlift_proj v₀ y₁ t₁.1 t₁.2]
          exact (hf_loc (liftAt v₀ y₁ t₁.1)).localInverse_mem_source
        have hφ₀_cont : ContinuousAt (fun y : U ↦ φ₀ (H y t₀.1)) y₁ :=
          ContinuousAt.comp
            ((hf_loc (liftAt v₀ y₁ t₀.1)).contMDiffOn_localInverse.continuousOn.continuousAt
              ((hf_loc (liftAt v₀ y₁ t₀.1)).localInverse_open_source.mem_nhds hφ₀_src)) hHt₀
        have hφs₀_cont : ContinuousAt (fun y : U ↦ φs (H y t₀.1)) y₁ :=
          ContinuousAt.comp
            ((hf_loc (liftAt v₀ y₁ t_star.1)).contMDiffOn_localInverse.continuousOn.continuousAt
              ((hf_loc (liftAt v₀ y₁ t_star.1)).localInverse_open_source.mem_nhds
                (h_in_src t₀.1 left_mem_uIcc))) hHt₀
        have hφs₁_cont : ContinuousAt (fun y : U ↦ φs (H y t₁.1)) y₁ :=
          ContinuousAt.comp
            ((hf_loc (liftAt v₀ y₁ t_star.1)).contMDiffOn_localInverse.continuousOn.continuousAt
              ((hf_loc (liftAt v₀ y₁ t_star.1)).localInverse_open_source.mem_nhds
                (h_in_src t₁.1 right_mem_uIcc))) hHt₁
        have hφ₁_cont : ContinuousAt (fun y : U ↦ φ₁ (H y t₁.1)) y₁ :=
          ContinuousAt.comp
            ((hf_loc (liftAt v₀ y₁ t₁.1)).contMDiffOn_localInverse.continuousOn.continuousAt
              ((hf_loc (liftAt v₀ y₁ t₁.1)).localInverse_open_source.mem_nhds hφ₁_src)) hHt₁
        have hφ₀_val : φ₀ (H y₁ t₀.1) = liftAt v₀ y₁ t₀.1 := by
          dsimp only [H]
          rw [← hlift_proj v₀ y₁ t₀.1 t₀.2]
          exact (hf_loc (liftAt v₀ y₁ t₀.1)).localInverse_left_inv
            (hf_loc (liftAt v₀ y₁ t₀.1)).localInverse_mem_target
        have hφ₁_val : φ₁ (H y₁ t₁.1) = liftAt v₀ y₁ t₁.1 := by
          dsimp only [H]
          rw [← hlift_proj v₀ y₁ t₁.1 t₁.2]
          exact (hf_loc (liftAt v₀ y₁ t₁.1)).localInverse_left_inv
            (hf_loc (liftAt v₀ y₁ t₁.1)).localInverse_mem_target
        filter_upwards [ht₀, hW_open.mem_nhds (hy₁W rfl),
          hHt₀.preimage_mem_nhds
            ((hf_loc (liftAt v₀ y₁ t₀.1)).localInverse_open_source.mem_nhds hφ₀_src),
          hHt₁.preimage_mem_nhds
            ((hf_loc (liftAt v₀ y₁ t₁.1)).localInverse_open_source.mem_nhds hφ₁_src),
          hφ₀_cont.preimage_mem_nhds (hO₀_open.mem_nhds (by simpa [hφ₀_val] using hv₀_O₀)),
          hφs₀_cont.preimage_mem_nhds
            (hO₀_open.mem_nhds (by simpa [h_eq_y₁ t₀.1 left_mem_uIcc] using hv₀_O₀)),
          hφs₁_cont.preimage_mem_nhds
            (hO₁_open.mem_nhds (by simpa [h_eq_y₁ t₁.1 right_mem_uIcc] using hv₁_O₁)),
          hφ₁_cont.preimage_mem_nhds (hO₁_open.mem_nhds (by simpa [hφ₁_val] using hv₁_O₁))]
          with y hy_t₀ hyW hy_src0 hy_src1 hyO₀a hyO₀b hyO₁a hyO₁b
        have hWV' : ∀ y ∈ W, ∀ s ∈ uIcc t₀.1 t₁.1, H y s ∈ φs.source := by
          intro y hy s hs
          exact hWV (Set.mk_mem_prod hy (huV' hs))
        have h_start : liftAt v₀ y t₀.1 = φs (H y t₀.1) := by
          refine hy_t₀.trans (hO₀_inj hyO₀a hyO₀b ?_)
          dsimp only [f]
          exact ((hf_loc (liftAt v₀ y₁ t₀.1)).localInverse_right_inv hy_src0).trans
            ((hf_loc (liftAt v₀ y₁ t_star.1)).localInverse_right_inv
              (hWV' y hyW t₀.1 left_mem_uIcc)).symm
        have h_seg : EqOn (liftAt v₀ y) (fun s ↦ φs (H y s)) (uIcc t₀.1 t₁.1) := by
          refine (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf_lh.isLocallyInjective
            isPreconnected_uIcc
            ((hlift_cont v₀ y).mono (uIcc_subset_Icc t₀.2 t₁.2))
            ((hf_loc (liftAt v₀ y₁ t_star.1)).contMDiffOn_localInverse.continuousOn.comp
              (hH_cont.comp (Continuous.prodMk_right y)).continuousOn
              fun s hs ↦ hWV' y hyW s hs)
            (fun s hs ↦ ?_)
            left_mem_uIcc h_start
          dsimp only [f, Function.comp_apply, H]
          exact (hlift_proj v₀ y s (uIcc_subset_Icc t₀.2 t₁.2 hs)).trans
            ((hf_loc (liftAt v₀ y₁ t_star.1)).localInverse_right_inv
              (hWV' y hyW s hs)).symm
        refine (h_seg right_mem_uIcc).trans (hO₁_inj hyO₁a hyO₁b ?_)
        dsimp only [f]
        exact ((hf_loc (liftAt v₀ y₁ t_star.1)).localInverse_right_inv
          (hWV' y hyW t₁.1 right_mem_uIcc)).trans
          ((hf_loc (liftAt v₀ y₁ t₁.1)).localInverse_right_inv hy_src1).symm
      have hK0 : ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∈ K := by
        filter_upwards with y
        have h0 : liftAt v₀ y 0 = v₀.1 := hlift_zero v₀ y
        have hy0 : liftAt v₀ y₁ 0 = v₀.1 := hlift_zero v₀ y₁
        have hH0 : H y 0 = f v₀.1 := by
          dsimp only [H]
          rw [zero_smul, riemannianExp_zero]
          exact v₀.2.symm
        rw [h0, hy0, hH0]
        exact ((hf_loc v₀.1).localInverse_left_inv (hf_loc v₀.1).localInverse_mem_target).symm
      have hK_open : IsOpen K := by
        rw [isOpen_iff_mem_nhds]
        intro t₀ ht₀
        have hcont_t₀ : ContinuousWithinAt (liftAt v₀ y₁) (Icc 0 1) t₀.1 :=
          hlift_cont v₀ y₁ t₀.1 t₀.2
        obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
          (hcont_t₀ ((hT_open (liftAt v₀ y₁ t₀.1)).mem_nhds (hT_mem (liftAt v₀ y₁ t₀.1))))
        refine Metric.mem_nhds_iff.mpr ⟨δ, hδpos, fun t₁ ht₁ ↦ hstep t₀ t₀ t₁ ht₀ fun s hs ↦ ?_⟩
        refine hδ ⟨Metric.mem_ball.mpr ?_, uIcc_subset_Icc t₀.2 t₁.2 hs⟩
        have hd : |t₁.1 - t₀.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using ht₁
        obtain ⟨hd1, hd2⟩ := abs_lt.mp hd
        rw [Real.dist_eq]
        rcases le_total t₀.1 t₁.1 with hle | hle
        · rw [uIcc_of_le hle] at hs
          exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · rw [uIcc_of_ge hle] at hs
          exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hK_closed : IsClosed K := by
        rw [isClosed_iff_clusterPt]
        intro t₁ ht₁
        have hcont_t₁ : ContinuousWithinAt (liftAt v₀ y₁) (Icc 0 1) t₁.1 :=
          hlift_cont v₀ y₁ t₁.1 t₁.2
        obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
          (hcont_t₁ ((hT_open (liftAt v₀ y₁ t₁.1)).mem_nhds (hT_mem (liftAt v₀ y₁ t₁.1))))
        obtain ⟨t₀, ht₀_ball, ht₀K⟩ := ht₁.neBot.nonempty_of_mem
          (Filter.inter_mem_inf (Metric.ball_mem_nhds t₁ hδpos) (Filter.mem_principal_self K))
        refine hstep t₀ t₁ t₁ ht₀K fun s hs ↦ ?_
        refine hδ ⟨Metric.mem_ball.mpr ?_, uIcc_subset_Icc t₀.2 t₁.2 hs⟩
        have hd : |t₀.1 - t₁.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using ht₀_ball
        obtain ⟨hd1, hd2⟩ := abs_lt.mp hd
        rw [Real.dist_eq]
        rcases le_total t₀.1 t₁.1 with hle | hle
        · rw [uIcc_of_le hle] at hs
          exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · rw [uIcc_of_ge hle] at hs
          exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsubK : Set.univ ⊆ K :=
        isPreconnected_univ.subset_isClopen ⟨hK_closed, hK_open⟩
          ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _, hK0⟩
      have h1K : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ K :=
        hsubK (mem_univ _)
      filter_upwards [h1K] with y hy
      have hy1 := hy
      dsimp only [sec, H] at hy1
      rw [one_smul, riemannianExp_riemannianLog y.2] at hy1
      exact hy1
    have hsec_cont (v₀ : f ⁻¹' {q}) : Continuous (sec v₀) := by
      rw [continuous_iff_continuousAt]
      intro y₁
      let φ₁ := (hf_loc (sec v₀ y₁)).localInverse
      have hy₁_src : y₁.1 ∈ φ₁.source := by
        rw [← hsec_f v₀ y₁]
        exact (hf_loc (sec v₀ y₁)).localInverse_mem_source
      have hcont_rhs : ContinuousAt (fun y : U ↦ φ₁ y.1) y₁ :=
        ((hf_loc (sec v₀ y₁)).contMDiffOn_localInverse.continuousOn.continuousAt
          ((hf_loc (sec v₀ y₁)).localInverse_open_source.mem_nhds hy₁_src)).comp
          continuous_subtype_val.continuousAt
      exact hcont_rhs.congr (EventuallyEq.symm (hsec_local v₀ y₁))
    have hsec_open_range (v₀ : f ⁻¹' {q}) : IsOpen (range (sec v₀)) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨y₁, rfl⟩
      let φ₁ := (hf_loc (sec v₀ y₁)).localInverse.toOpenPartialHomeomorph
      obtain ⟨W, hW_nhds, hW_eq⟩ := (hsec_local v₀ y₁).exists_mem
      obtain ⟨W', hW'W, hW'_open, hy₁W'⟩ := _root_.mem_nhds_iff.mp hW_nhds
      have hy₁_src : y₁.1 ∈ φ₁.source := by
        rw [← hsec_f v₀ y₁]
        exact (hf_loc (sec v₀ y₁)).localInverse_mem_source
      refine mem_of_superset ((φ₁.isOpen_image_of_subset_source
        ((hU_open.isOpenMap_subtype_val W' hW'_open).inter φ₁.open_source)
        inter_subset_right).mem_nhds
        ⟨y₁.1, ⟨⟨y₁, hy₁W', rfl⟩, hy₁_src⟩, (hW_eq y₁ (hW'W hy₁W')).symm⟩) ?_
      rintro _ ⟨_, ⟨⟨y, hyW', rfl⟩, _⟩, rfl⟩
      exact ⟨y, hW_eq y (hW'W hyW')⟩
    have : Nonempty (M → TangentSpace I p) := ⟨fun _ ↦ hF.some⟩
    refine (IsEvenlyCovered.of_trivialization
      (t := hU_open.trivializationDiscrete (fun v₀ : f ⁻¹' {q} ↦ range (sec v₀)) U
        (fun v₀ W hWU ↦
          ⟨fun hW ↦ (hf_lh.continuous.isOpen_preimage W hW).inter (hsec_open_range v₀),
           fun hW ↦ ?_⟩)
        (fun v₀ ↦ ?_)
        (fun v₀ y hy ↦ ⟨sec v₀ ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hsec_f v₀ ⟨y, hy⟩⟩)
        (fun v₁ v₂ hne ↦ disjoint_left.mpr ?_)
        (fun v hv ↦ by
          obtain ⟨v₀, hv₀⟩ := hex_fiber v hv
          exact mem_iUnion.mpr ⟨v₀, ⟨f v, hv⟩, hv₀⟩))
      hqU).to_isEvenlyCovered_preimage
    · convert hU_open.isOpenMap_subtype_val _ (hW.preimage (hsec_cont v₀))
      ext y
      exact ⟨fun hyW ↦ ⟨⟨y, hWU hyW⟩, ⟨by simpa [hsec_f v₀] using hyW, ⟨_, rfl⟩⟩, rfl⟩,
        by rintro ⟨z, ⟨hzW, _⟩, rfl⟩; rwa [mem_preimage, hsec_f v₀ z] at hzW⟩
    · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hfeq
      rw [Subtype.ext ((hsec_f v₀ y₁).symm.trans (hfeq.trans (hsec_f v₀ y₂)))]
    · rintro _ ⟨y₁, rfl⟩ ⟨y₂, h_eq⟩
      obtain rfl : y₁ = y₂ := Subtype.ext ((hsec_f v₁ y₁).symm.trans (h_eq ▸ hsec_f v₂ y₂))
      have hrev : EqOn (fun t ↦ liftAt v₁ y₁ (1 - t)) (fun t ↦ liftAt v₂ y₁ (1 - t)) (Icc 0 1) := by
        refine (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf_lh.isLocallyInjective
          isPreconnected_Icc
          ((hlift_cont v₁ y₁).comp (continuous_const.sub continuous_id).continuousOn
            fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)
          ((hlift_cont v₂ y₁).comp (continuous_const.sub continuous_id).continuousOn
            fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)
          (fun t ht ↦ by
            have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
            exact (hlift_proj v₁ y₁ (1 - t) ht').trans (hlift_proj v₂ y₁ (1 - t) ht').symm)
          ⟨le_rfl, zero_le_one⟩ (by simpa [sec] using h_eq.symm)
      have h0 := hrev ⟨zero_le_one, le_rfl⟩
      simp only [sub_self, hlift_zero] at h0
      exact hne (Subtype.ext h0)
  · have : IsEmpty (f ⁻¹' {q}) := isEmpty_coe_sort.mpr (not_nonempty_iff_eq_empty.mp hF)
    exact IsEvenlyCovered.of_preimage_eq_empty _ (hU_open.mem_nhds hqU)
      (eq_empty_of_forall_notMem fun v hv ↦ let ⟨v₀, _⟩ := hex_fiber v hv; hF ⟨v₀.1, v₀.2⟩)

/-- **Cartan–Hadamard bijectivity theorem**: on a Hadamard manifold `M`, the Riemannian exponential
map `riemannianExp I M p : TangentSpace I p → M` at every basepoint `p` is bijective. -/
theorem IsHadamardManifold.bijective_riemannianExp (hM : IsHadamardManifold I M) (p : M) :
    Function.Bijective (riemannianExp I M p) := by
  have := hM.simplyConnected
  have : LocallyPathConnectedSpace H := I.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  have : SimplyConnectedSpace (TangentSpace I p) := SimplyConnectedSpace.ofContractible _
  obtain ⟨e, -, he⟩ :=
    (hM.isCoveringMap_riemannianExp p).exists_homeomorph_comp_eq_of_simplyConnectedSpace
      IsCoveringMap.id (riemannianExp_zero p) (rfl : id p = p)
  have hfun : riemannianExp I M p = e := funext fun v ↦ (congrFun he v).symm
  rw [hfun]
  exact e.bijective

/-- On a Hadamard manifold, all of `TangentSpace I p` is a normal domain at every basepoint `p`. -/
theorem IsHadamardManifold.isNormalDomain_univ (hM : IsHadamardManifold I M) (p : M) :
    IsNormalDomain I M p Set.univ where
  isOpen := isOpen_univ
  zero_mem := mem_univ 0
  starConvex := starConvex_univ 0
  subset_expDomain := fun v _ ↦ by
    rw [hM.expDomain_eq_univ p]
    exact mem_univ v
  injOn := (hM.bijective_riemannianExp p).injective.injOn
  isLocalDiffeomorphOn := fun ⟨v, _⟩ ↦ hM.isLocalDiffeomorph_riemannianExp p v

/-- Every pair of points `x, y : M` in a Hadamard manifold is joined by a unique minimizing
geodesic. -/
theorem IsHadamardManifold.hasUniqueMinGeodesic (hM : IsHadamardManifold I M) (x y : M) :
    HasUniqueMinGeodesic I x y := by
  rw [hasUniqueMinGeodesic_def]
  obtain ⟨v, hv_exp, hv_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (hM.expDomain_eq_univ x) y
  exact ⟨v, ⟨hv_exp, hv_norm⟩, fun w ⟨hw_exp, _⟩ ↦
    (hM.bijective_riemannianExp x).injective (hw_exp.trans hv_exp.symm)⟩

/-- On a Hadamard manifold, `riemannianExp I M x (minGeodesicLog I x y) = y` for all `x, y`. -/
@[simp]
theorem IsHadamardManifold.riemannianExp_minGeodesicLog (hM : IsHadamardManifold I M) (x y : M) :
    riemannianExp I M x (minGeodesicLog I x y) = y :=
  PaperLib.Manifold.riemannianExp_minGeodesicLog (hM.hasUniqueMinGeodesic x y)

/-- On a Hadamard manifold, `minGeodesicLog I x (riemannianExp I M x v) = v` for all `x, v`. -/
@[simp]
theorem IsHadamardManifold.minGeodesicLog_riemannianExp
    (hM : IsHadamardManifold I M) (x : M) (v : TangentSpace I x) :
    minGeodesicLog I x (riemannianExp I M x v) = v :=
  (hM.bijective_riemannianExp x).injective (hM.riemannianExp_minGeodesicLog x _)

/-- **Non-expansiveness of the Riemannian logarithm on a Hadamard manifold**:
`‖minGeodesicLog I p x - minGeodesicLog I p y‖ ≤ dist x y`. -/
theorem IsHadamardManifold.norm_minGeodesicLog_sub_le_dist
    (hM : IsHadamardManifold I M) (p x y : M) :
    ‖minGeodesicLog I p x - minGeodesicLog I p y‖ ≤ dist x y := by
  have := hM.complete
  let Φ : Diffeomorph 𝓘(ℝ, TangentSpace I p) I (TangentSpace I p) M ∞ :=
    (hM.isLocalDiffeomorph_riemannianExp p).diffeomorphOfBijective
      (hM.bijective_riemannianExp p)
  have hΦ_coe : (Φ : TangentSpace I p → M) = riemannianExp I M p :=
    IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _
  have hΦ_symm (z : M) : Φ.symm z = minGeodesicLog I p z := by
    apply (hM.bijective_riemannianExp p).injective
    have h1 : (Φ : TangentSpace I p → M) (Φ.symm z) = z := Φ.apply_symm_apply z
    rw [hΦ_coe] at h1
    exact h1.trans (hM.riemannianExp_minGeodesicLog p z).symm
  let w := minGeodesicLog I x y
  let γ : ℝ → M := maximalGeodesic I M x w
  have hγ_geo : IsGeodesicCurve I γ :=
    isGeodesicCurveOn_univ.mp (isGeodesicCurveOnFrom_maximalGeodesic_univ x w).isGeodesicCurveOn
  have hγ0 : γ 0 = x := maximalGeodesic_zero x w
  have hγ1 : γ 1 = y := by
    dsimp only [γ, w]
    rw [← riemannianExp_def, hM.riemannianExp_minGeodesicLog x y]
  have hvel0 : ‖curveVelocity I γ 0‖ = dist x y := by
    have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (p := x) (v := w)
      zero_mem_geodesicInterval
    have hnw : ‖curveVelocity I γ 0‖ = ‖w‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simpa only [real_inner_self_eq_norm_sq] using hsq)
    exact hnw.trans (norm_minGeodesicLog (hM.hasUniqueMinGeodesic x y))
  let c : ℝ → TangentSpace I p := Φ.symm ∘ γ
  have hc_md : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ c :=
    Φ.symm.contMDiff.comp hγ_geo.contMDiff_infty
  have hc_diff : Differentiable ℝ c :=
    (contMDiff_iff_contDiff.mp hc_md).differentiable (by simp)
  have hbound : ∀ t : ℝ, ‖deriv c t‖ ≤ dist x y := by
    intro t
    have hf_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c t) :=
      (hM.isLocalDiffeomorph_riemannianExp p (c t)).mdifferentiableAt (by simp)
    have hcomp : riemannianExp I M p ∘ c = γ := by
      ext s
      have h1 : (Φ : TangentSpace I p → M) (Φ.symm (γ s)) = γ s := Φ.apply_symm_apply (γ s)
      rwa [hΦ_coe] at h1
    have hchain : curveVelocity I γ t =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c t) (deriv c t) := by
      have h1 := hf_md.curveVelocity_comp_mfderiv (hc_diff t).hasDerivAt
      rwa [hcomp] at h1
    calc ‖deriv c t‖
        ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c t) (deriv c t)‖ :=
          norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos
            (v := c t) (hM.expDomain_eq_univ p ▸ mem_univ _)
            (fun _ _ u z huz ↦ hM.sectionalCurvature_nonpos _ u z huz) _
      _ = ‖curveVelocity I γ t‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
            (by
              have hpt : riemannianExp I M p (c t) = γ t := congrFun hcomp t
              rw [← hchain, hpt])
      _ = dist x y := (hγ_geo.norm_curveVelocity_eq t 0).trans hvel0
  have hmvi := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hc_diff t).hasDerivAt.hasDerivWithinAt) (fun t _ ↦ hbound t) (mem_univ 0)
    (mem_univ 1)
  simp only [c, Function.comp_apply, hγ0, hγ1, hΦ_symm, Real.norm_eq_abs, sub_zero, abs_one,
    mul_one] at hmvi
  rwa [norm_sub_rev] at hmvi

/-- Every Hadamard manifold is a $\mathrm{CAT}(0)$ metric space. -/
theorem IsHadamardManifold.toIsCATZeroSpace (hM : IsHadamardManifold I M) :
    TauCeti.IsCATZeroSpace M := by
  have := hM.complete
  have hgeo : TauCeti.IsGeodesicSpace M := by
    refine ⟨fun x y ↦ ⟨minGeodesic I x y, ?_, ?_, ?_⟩⟩
    · exact minGeodesic_zero x y
    · exact minGeodesic_one (hM.hasUniqueMinGeodesic x y)
    · intro s hs t ht
      have hmin : dist x (riemannianExp I M x (minGeodesicLog I x y)) = ‖minGeodesicLog I x y‖ := by
        rw [hM.riemannianExp_minGeodesicLog x y, norm_minGeodesicLog (hM.hasUniqueMinGeodesic x y)]
      simp only [minGeodesic_def, ← riemannianExp_smul]
      rw [dist_riemannianExp_smul_riemannianExp_smul hmin.ge hs ht,
        norm_minGeodesicLog (hM.hasUniqueMinGeodesic x y)]
  refine (TauCeti.isCATZeroSpace_iff_dist_sq_le).mpr ?_
  intro γ x y hγ z t ht
  set p := γ t
  set u := minGeodesicLog I p z
  set v := minGeodesicLog I p x
  set w := minGeodesicLog I p y
  have hu : ‖u‖ = dist p z := norm_minGeodesicLog (hM.hasUniqueMinGeodesic p z)
  have hv : ‖v‖ = dist p x := norm_minGeodesicLog (hM.hasUniqueMinGeodesic p x)
  have hw : ‖w‖ = dist p y := norm_minGeodesicLog (hM.hasUniqueMinGeodesic p y)
  have hpx : dist p x = t * dist x y := by
    simpa only [p, dist_comm] using hγ.dist_source_apply ht
  have hpy : dist p y = (1 - t) * dist x y := by
    simpa only [p] using hγ.dist_apply_target ht
  have huv : ‖u - v‖ ≤ dist z x := hM.norm_minGeodesicLog_sub_le_dist p z x
  have huw : ‖u - w‖ ≤ dist z y := hM.norm_minGeodesicLog_sub_le_dist p z y
  rcases ht.1.eq_or_lt with rfl | ht0
  · have hp_eq : p = x := hγ.source
    simp [hp_eq]
  rcases ht.2.eq_or_lt with rfl | ht1
  · have hp_eq : p = y := hγ.target
    simp [hp_eq]
  rcases eq_or_ne x y with hxy | hxy
  · subst hxy
    have hγt : γ t = x := Eq.symm (by simpa [dist_self] using hγ.dist_source_apply ht)
    simp only [p, hγt, dist_self]
    ring
    exact le_rfl
  let ξ := minGeodesicLog I x y
  let a := minGeodesicLog I x p
  have hξ : ‖ξ‖ = dist x y := norm_minGeodesicLog (hM.hasUniqueMinGeodesic x y)
  have ha : ‖a‖ = t * dist x y :=
    (norm_minGeodesicLog (hM.hasUniqueMinGeodesic x p)).trans (by rw [dist_comm, hpx])
  have haξ_sub : ‖a - ξ‖ ≤ (1 - t) * dist x y :=
    (hM.norm_minGeodesicLog_sub_le_dist x p y).trans (by rw [hpy])
  have haξ_sq : ‖a - ξ‖ ^ 2 ≤ ((1 - t) * dist x y) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_norm, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg)]
      exact haξ_sub)
  have haξ_cs : inner ℝ a ξ ≤ t * dist x y ^ 2 := by
    have h1 := real_inner_le_norm a ξ
    rw [ha, hξ] at h1
    linarith [show (t * dist x y) * dist x y = t * dist x y ^ 2 by ring]
  have haξ_exp : ‖a - ξ‖ ^ 2 = (t ^ 2 + 1) * dist x y ^ 2 - 2 * inner ℝ a ξ := by
    rw [norm_sub_sq_real, ha, hξ]
    ring
  have haξ_in : inner ℝ a ξ = t * dist x y ^ 2 := by
    have h1 : (t ^ 2 + 1) * dist x y ^ 2 - 2 * inner ℝ a ξ ≤ ((1 - t) * dist x y) ^ 2 :=
      haξ_exp ▸ haξ_sq
    have hsub := sub_le_iff_le_add'.mp h1
    have hid2 : 2 * (t * dist x y ^ 2) =
        (t ^ 2 + 1) * dist x y ^ 2 - ((1 - t) * dist x y) ^ 2 := by ring
    linarith
  have ha_tξ_sq : ‖a - t • ξ‖ ^ 2 = 0 := by
    simp only [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1]
    change ‖a‖ ^ 2 - 2 * (t * inner ℝ a ξ) + (t * ‖ξ‖) ^ 2 = 0
    rw [ha, hξ, haξ_in]; ring
  have ha_eq : a = t • ξ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ha_tξ_sq))
  have hp_exp : p = riemannianExp I M x (t • ξ) :=
    ha_eq ▸ (hM.riemannianExp_minGeodesicLog x p).symm
  let η : ℝ → M := maximalGeodesic I M x ξ
  have hη_from : IsGeodesicCurveOnFrom I η univ x ξ :=
    isGeodesicCurveOnFrom_maximalGeodesic_univ x ξ
  have hη_geo : IsGeodesicCurve I η := isGeodesicCurveOn_univ.mp hη_from.isGeodesicCurveOn
  have hη_eq : ∀ r : ℝ, η r = riemannianExp I M x (r • ξ) := fun r ↦
    (riemannianExp_smul x ξ r).symm
  have hη_vel0 : ‖curveVelocity I η 0‖ = dist x y := by
    have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (p := x) (v := ξ)
      zero_mem_geodesicInterval
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [real_inner_self_eq_norm_sq] using hsq)).trans hξ
  have hex_w₀ : ∃ w₀ : TangentSpace I p, ‖w₀‖ = dist x y ∧
      ∀ r : ℝ, riemannianExp I M p (r • w₀) = riemannianExp I M x ((r + t) • ξ) := by
    let φ : ℝ → ℝ := fun r ↦ 1 * r + t
    let δ : ℝ → M := η ∘ φ
    have hδ_geo : IsGeodesicCurve I δ := hη_geo.comp_affine 1 t
    have hδ0 : δ 0 = p := by simp [δ, φ, hη_eq, hp_exp]
    have hw₀_norm : ‖curveVelocity I δ 0‖ = dist x y := by
      have h1 : HasDerivAt φ 1 0 := by
        convert (hasDerivAt_id (0 : ℝ)).add_const t using 1; ext r; simp [φ]
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) I η (φ 0) :=
        hη_geo.contMDiff_infty.contMDiffAt.mdifferentiableAt (by simp)
      change ‖curveVelocity I (η ∘ φ) 0‖ = dist x y
      rw [curveVelocity_comp h1 h2, one_smul, hη_geo.norm_curveVelocity_eq (φ 0) 0, hη_vel0]
    have hδ_from : IsGeodesicCurveOnFrom I δ univ (δ 0) (curveVelocity I δ 0) :=
      ⟨isGeodesicCurveOn_univ.mpr hδ_geo, mem_univ 0, by rw [curveVelocityWithin_univ]⟩
    have hexp_δ (r : ℝ) : riemannianExp I M (δ 0) (r • curveVelocity I δ 0) =
        riemannianExp I M x ((r + t) • ξ) := by
      rw [riemannianExp_smul, hδ_from.eq_maximalGeodesic_of_univ r]; simp [δ, φ, hη_eq]
    rw [← hδ0]; exact ⟨curveVelocity I δ 0, hw₀_norm, hexp_δ⟩
  obtain ⟨w₀, hw₀_norm, hexp_w₀⟩ := hex_w₀
  have hv_eq : v = (-t) • w₀ := by
    refine minGeodesicLog_eq_of_exp_and_norm (hM.hasUniqueMinGeodesic p x) ?_ ?_
    · rw [hexp_w₀ (-t), neg_add_cancel, zero_smul, riemannianExp_zero]
    · rw [norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr ht.1), neg_neg, hw₀_norm, hpx]
  have hw_eq : w = (1 - t) • w₀ := by
    refine minGeodesicLog_eq_of_exp_and_norm (hM.hasUniqueMinGeodesic p y) ?_ ?_
    · rw [hexp_w₀ (1 - t), sub_add_cancel, one_smul]; exact hM.riemannianExp_minGeodesicLog x y
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), hw₀_norm, hpy]
  have hcomb : (1 - t) • v + t • w = 0 := by
    rw [hv_eq, hw_eq, smul_smul, smul_smul, ← add_smul]; convert zero_smul ℝ w₀; ring
  have hvw_eq : ‖v - w‖ ^ 2 = dist x y ^ 2 := by
    rw [hv_eq, hw_eq, ← sub_smul, norm_smul, Real.norm_of_nonpos (by linarith), hw₀_norm]; ring
  have hid :
      (1 - t) * ‖u - v‖ ^ 2 + t * ‖u - w‖ ^ 2 - t * (1 - t) * ‖v - w‖ ^ 2 =
        ‖u - ((1 - t) • v + t • w)‖ ^ 2 := by
    simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_right,
      inner_smul_right, inner_smul_left, real_inner_comm v u, real_inner_comm w u,
      real_inner_comm w v, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1, RCLike.conj_to_real]
    ring
  have hsq_uv : ‖u - v‖ ^ 2 ≤ dist z x ^ 2 :=
    sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg dist_nonneg]; exact huv)
  have hsq_uw : ‖u - w‖ ^ 2 ≤ dist z y ^ 2 :=
    sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg dist_nonneg]; exact huw)
  have hlin :
      (1 - t) * ‖u - v‖ ^ 2 + t * ‖u - w‖ ^ 2 - t * (1 - t) * ‖v - w‖ ^ 2 ≤
        (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
    rw [hvw_eq]
    have h1 := mul_le_mul_of_nonneg_left hsq_uv (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left hsq_uw ht.1
    linarith
  rw [hcomb, sub_zero, hu, dist_comm p z] at hid; linarith

/-- **Hadamard cosine comparison inequality**:
`dist p x ^ 2 + dist p y ^ 2 - 2 * inner ℝ (minGeodesicLog I p x) (minGeodesicLog I p y)` is at
most `dist x y ^ 2`. -/
theorem IsHadamardManifold.dist_sq_ge_add_sub_two_inner_minGeodesicLog
    (hM : IsHadamardManifold I M) (p x y : M) :
    dist p x ^ 2 + dist p y ^ 2 -
      2 * inner ℝ (minGeodesicLog I p x) (minGeodesicLog I p y) ≤ dist x y ^ 2 := by
  have h : ‖minGeodesicLog I p x - minGeodesicLog I p y‖ ^ 2 ≤ dist x y ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_norm, abs_of_nonneg dist_nonneg]
      exact hM.norm_minGeodesicLog_sub_le_dist p x y)
  rw [norm_sub_sq_real, norm_minGeodesicLog (hM.hasUniqueMinGeodesic p x),
    norm_minGeodesicLog (hM.hasUniqueMinGeodesic p y)] at h
  change dist p x ^ 2 + dist p y ^ 2 -
    2 * ⟪minGeodesicLog I p x, minGeodesicLog I p y⟫_ℝ ≤ dist x y ^ 2
  linarith

/-- On a Hadamard manifold, the squared distance function `z ↦ dist z p ^ 2` is convex along
every constant-speed minimizing geodesic segment. -/
theorem IsHadamardManifold.geodesicallyConvex_dist_sq
    (hM : IsHadamardManifold I M) (p : M) {γ : ℝ → M} {x y : M}
    (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (γ t) p ^ 2 ≤ (1 - t) * dist x p ^ 2 + t * dist y p ^ 2 := by
  let _ := hM.toIsCATZeroSpace
  have h := hγ.dist_sq_le p ht
  rw [dist_comm p (γ t), dist_comm p x, dist_comm p y] at h
  have hsub : 0 ≤ t * (1 - t) * dist x y ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
  linarith

end CartanHadamard

/-! ### 3. Geodesic rays, scaled Busemann functions, and three-point bound -/

section BusemannDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The unit-speed geodesic ray `t ↦ riemannianExp I M p (t • (‖v‖⁻¹ • v))` emitted from `p` in
the direction of `v`. -/
@[expose] def geodesicRay (p : M) (v : TangentSpace I p) (t : ℝ) : M :=
  riemannianExp I M p (t • (‖v‖⁻¹ • v))

/-- Definitional unfolding identity for `geodesicRay`. -/
theorem geodesicRay_def (p : M) (v : TangentSpace I p) (t : ℝ) :
    geodesicRay I p v t = riemannianExp I M p (t • (‖v‖⁻¹ • v)) :=
  rfl

/-- The **scaled Busemann function** `scaledBusemann I y v x = ‖v‖ * b_{γ_{-v}}(x)` anchored at
`y` with tangent covector direction `v` (vanishing when `v = 0`). -/
@[expose] def scaledBusemann (y : M) (v : TangentSpace I y) (x : M) : ℝ := by
  classical
  exact if v = 0 then 0 else ‖v‖ * Metric.busemannRay (geodesicRay I y (-v)) x

/-- Definitional unfolding identity for `scaledBusemann`. -/
theorem scaledBusemann_def (y : M) (v : TangentSpace I y) (x : M) :
    scaledBusemann I y v x =
      @ite ℝ (v = 0) (Classical.propDecidable _) 0
        (‖v‖ * Metric.busemannRay (geodesicRay I y (-v)) x) :=
  rfl

/-- At `v = 0`, the scaled Busemann function vanishes identically. -/
@[simp]
theorem scaledBusemann_zero (y : M) (x : M) :
    scaledBusemann I y 0 x = 0 := by
  classical
  rw [scaledBusemann_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Positive homogeneity of `scaledBusemann` in the tangent vector `v` for `0 ≤ c`. -/
theorem scaledBusemann_smul_of_nonneg (y : M) (v : TangentSpace I y)
    {c : ℝ} (hc : 0 ≤ c) (x : M) :
    scaledBusemann I y (c • v) x = c * scaledBusemann I y v x := by
  classical
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  by_cases hv : v = 0
  · simp [hv]
  have hcv : c • v ≠ 0 := smul_ne_zero hcpos.ne' hv
  have hray : geodesicRay I y (-(c • v)) = geodesicRay I y (-v) := by
    ext t
    simp only [geodesicRay_def, norm_neg, norm_smul, Real.norm_of_nonneg hcpos.le, mul_inv,
      smul_neg]
    congr 2
    have hsc : t * (c⁻¹ * ‖v‖⁻¹) * c = t * ‖v‖⁻¹ := by field_simp [hcpos.ne']
    rw [smul_smul, smul_smul, hsc, mul_smul]
  rw [scaledBusemann_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcv),
    scaledBusemann_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hv), hray,
    norm_smul, Real.norm_of_nonneg hcpos.le, mul_assoc]

end BusemannDefs

section BusemannHadamard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a Hadamard manifold, `geodesicRay I p v` is an isometric ray whenever `v ≠ 0`. -/
theorem isIsometricRay_geodesicRay (hM : IsHadamardManifold I M)
    {p : M} {v : TangentSpace I p} (hv : v ≠ 0) :
    Metric.IsIsometricRay (geodesicRay I p v) := by
  rw [Metric.isIsometricRay_iff]
  intro s hs t ht
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let R := max s t + 1
  have hR : 0 < R := by positivity
  have hmin : dist p (riemannianExp I M p (R • u)) = ‖R • u‖ := by
    rw [← norm_minGeodesicLog (hM.hasUniqueMinGeodesic p _), hM.minGeodesicLog_riemannianExp]
  have hsI : s ∈ Icc 0 R := ⟨hs, (le_max_left s t).trans (by linarith)⟩
  have htI : t ∈ Icc 0 R := ⟨ht, (le_max_right s t).trans (by linarith)⟩
  simp only [geodesicRay_def]
  rw [dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin hsI htI, hu, mul_one]

/-- Calibration of `scaledBusemann I y v` along the positive ray `s ↦ riemannianExp I M y
(s • (‖v‖⁻¹ • v))` for `0 ≤ s` and `v ≠ 0`. -/
theorem scaledBusemann_riemannianExp_unit (hM : IsHadamardManifold I M) (y : M)
    {v : TangentSpace I y} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    scaledBusemann I y v (riemannianExp I M y (s • (‖v‖⁻¹ • v))) = s * ‖v‖ := by
  classical
  have := hM.complete
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let x := riemannianExp I M y (s • u)
  let η : ℝ → M := maximalGeodesic I M y u
  have hη_from : IsGeodesicCurveOnFrom I η univ y u :=
    isGeodesicCurveOnFrom_maximalGeodesic_univ y u
  have hη_geo : IsGeodesicCurve I η := isGeodesicCurveOn_univ.mp hη_from.isGeodesicCurveOn
  have hη_eq : ∀ r : ℝ, η r = riemannianExp I M y (r • u) := fun r ↦
    (riemannianExp_smul y u r).symm
  have hη_vel0 : ‖curveVelocity I η 0‖ = 1 := by
    have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (p := y) (v := u)
      zero_mem_geodesicInterval
    have hnu : ‖curveVelocity I η 0‖ = ‖u‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simpa only [real_inner_self_eq_norm_sq] using hsq)
    exact hnu.trans hu
  have hray_neg : ∀ t : ℝ, geodesicRay I y (-v) t = η (-t) := fun t ↦ by
    rw [geodesicRay_def, hη_eq]
    congr 1
    simp only [u, norm_neg, smul_neg, neg_smul]
  have hdist_ray : ∀ t : ℝ, 0 ≤ t → dist x (geodesicRay I y (-v) t) - t = s := by
    intro t ht
    rw [hray_neg, dist_comm]
    let φ : ℝ → ℝ := fun r ↦ 1 * r + -t
    let δ : ℝ → M := η ∘ φ
    have hδ_geo : IsGeodesicCurve I δ := hη_geo.comp_affine 1 (-t)
    let w_t := curveVelocity I δ 0
    have hw_t_norm : ‖w_t‖ = 1 := by
      have h1 : HasDerivAt φ 1 0 := by
        convert (hasDerivAt_id (0 : ℝ)).add_const (-t) using 1
        ext r
        simp [φ]
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) I η (φ 0) :=
        hη_geo.contMDiff_infty.contMDiffAt.mdifferentiableAt (by simp)
      change ‖curveVelocity I (η ∘ φ) 0‖ = 1
      rw [curveVelocity_comp h1 h2, one_smul,
        hη_geo.norm_curveVelocity_eq (φ 0) 0, hη_vel0]
    have hφ0 : φ 0 = -t := by simp [φ]
    have hδ0 : δ 0 = η (-t) := by simp [δ, hφ0]
    have hδ_from : IsGeodesicCurveOnFrom I δ univ (δ 0) w_t :=
      ⟨isGeodesicCurveOn_univ.mpr hδ_geo, mem_univ 0, by rw [curveVelocityWithin_univ]⟩
    have hexp_st : riemannianExp I M (δ 0) ((s + t) • w_t) = x := by
      rw [riemannianExp_smul, hδ_from.eq_maximalGeodesic_of_univ (s + t)]
      simp only [δ, φ, Function.comp_apply, one_mul, add_neg_cancel_right, x, hη_eq]
    have hlog_st : minGeodesicLog I (δ 0) x = (s + t) • w_t := by
      rw [← hexp_st, hM.minGeodesicLog_riemannianExp]
    have hdist_st : dist (δ 0) x = s + t := by
      rw [← norm_minGeodesicLog (hM.hasUniqueMinGeodesic (δ 0) x), hlog_st, norm_smul,
        Real.norm_of_nonneg (by linarith), hw_t_norm, mul_one]
    rw [hδ0] at hdist_st
    linarith
  have hbus : Metric.busemannRay (geodesicRay I y (-v)) x = s := by
    refine tendsto_nhds_unique
      (Metric.tendsto_dist_sub_busemannRay (isIsometricRay_geodesicRay hM (neg_ne_zero.mpr hv)) x)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hdist_ray t ht).symm
  rw [scaledBusemann_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
  change ‖v‖ * Metric.busemannRay (geodesicRay I y (-v)) x = s * ‖v‖
  rw [hbus, mul_comm]

/-- Upper bound on the Busemann function along the reversed ray `geodesicRay I y (-v)` at any
nonnegative time `s ≥ 0`. -/
theorem busemannRay_geodesicRay_le_dist_sub (hM : IsHadamardManifold I M) (y : M)
    {v : TangentSpace I y} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) (x : M) :
    Metric.busemannRay (geodesicRay I y (-v)) x ≤ dist x (geodesicRay I y (-v) s) - s :=
  Metric.busemannRay_le_dist_sub (isIsometricRay_geodesicRay hM (neg_ne_zero.mpr hv)) x hs

end BusemannHadamard

end RiemannianGeometry

/-! ### 4. Stewart's inequality in CAT(0) spaces -/

namespace TauCeti.IsCATZeroSpace

/-- **Stewart's inequality in a $\mathrm{CAT}(0)$ pseudometric space**: along any constant-speed
minimizing geodesic segment $\gamma$ from $b$ to $c$ passing through $p = \gamma(t)$
($t \in [0, 1]$),
$(d(p, a)^2 + d(p, b)\, d(p, c))\, d(b, c) \le d(a, b)^2\, d(p, c) + d(a, c)^2\, d(p, b)$. -/
theorem stewart_ineq {X : Type*} [PseudoMetricSpace X] [IsCATZeroSpace X]
    {a b c p : X} {γ : ℝ → X} (hγ : IsGeodesicSegment γ b c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hp : γ t = p) :
    (dist p a ^ 2 + dist p b * dist p c) * dist b c ≤
      dist a b ^ 2 * dist p c + dist a c ^ 2 * dist p b := by
  have hcat := hγ.dist_sq_le a ht
  rw [hp, dist_comm a p] at hcat
  have hpb : dist p b = t * dist b c := by
    rw [← hp, dist_comm]; exact hγ.dist_source_apply ht
  have hpc : dist p c = (1 - t) * dist b c := by
    rw [← hp]; exact hγ.dist_apply_target ht
  have hmul := mul_le_mul_of_nonneg_right hcat (dist_nonneg (x := b) (y := c))
  calc (dist p a ^ 2 + dist p b * dist p c) * dist b c
      = dist p a ^ 2 * dist b c + (t * dist b c) * ((1 - t) * dist b c) * dist b c := by
        rw [hpb, hpc]; ring
    _ ≤ ((1 - t) * dist a b ^ 2 + t * dist a c ^ 2 - t * (1 - t) * dist b c ^ 2) * dist b c +
          (t * dist b c) * ((1 - t) * dist b c) * dist b c :=
        add_le_add_left hmul _
    _ = dist a b ^ 2 * ((1 - t) * dist b c) + dist a c ^ 2 * (t * dist b c) := by ring
    _ = dist a b ^ 2 * dist p c + dist a c ^ 2 * dist p b := by rw [hpb, hpc]

end TauCeti.IsCATZeroSpace

namespace RiemannianGeometry

section ThreePoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Three-point Busemann comparison inequality on a Hadamard manifold**:
`dist p x ^ 2 ≤ dist p y ^ 2 + dist x y ^ 2 + 2 * scaledBusemann I y (-minGeodesicLog I y p) x`. -/
theorem IsHadamardManifold.dist_sq_le_add_two_scaledBusemann
    (hM : IsHadamardManifold I M) (x y p : M) :
    dist p x ^ 2 ≤
      dist p y ^ 2 + dist x y ^ 2 + 2 * scaledBusemann I y (-minGeodesicLog I y p) x := by
  classical
  rcases eq_or_ne p y with hpy | hpy
  · subst hpy
    simp [dist_self, dist_comm]
  let v := -minGeodesicLog I y p
  let L : ℝ := dist p y
  have hL_pos : 0 < L := dist_pos.mpr hpy
  have hv_norm : ‖v‖ = L := by
    rw [norm_neg, norm_minGeodesicLog (hM.hasUniqueMinGeodesic y p), dist_comm]
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm.symm ▸ hL_pos).ne'
  have hlog_ne : minGeodesicLog I y p ≠ 0 := by
    intro h0
    apply hv
    simp [v, h0]
  have hray_L : geodesicRay I y (-v) L = p := by
    rw [← hv_norm]
    simp only [geodesicRay_def, neg_neg, v, norm_neg]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hlog_ne),
      one_smul, hM.riemannianExp_minGeodesicLog y p]
  have hray_0 : geodesicRay I y (-v) 0 = y := by
    simp only [geodesicRay_def, zero_smul, riemannianExp_zero]
  let b : ℝ := Metric.busemannRay (geodesicRay I y (-v)) x
  let g : ℝ → ℝ := fun t ↦ dist x (geodesicRay I y (-v) t) - t
  have hiso := isIsometricRay_geodesicRay hM (neg_ne_zero.mpr hv)
  have hg_lim : Tendsto g atTop (𝓝 b) := Metric.tendsto_dist_sub_busemannRay hiso x
  have hinv_lim : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hrhs_lim :
      Tendsto (fun t : ℝ ↦ dist x y ^ 2 * (1 - L * t⁻¹) + L * (g t * (2 + g t * t⁻¹) + L))
        atTop (𝓝 (dist x y ^ 2 * (1 - L * 0) + L * (b * (2 + b * 0) + L))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_lim))).add
      (tendsto_const_nhds.mul
        ((hg_lim.mul (tendsto_const_nhds.add (hg_lim.mul hinv_lim))).add tendsto_const_nhds))
  have hev : ∀ᶠ t : ℝ in atTop,
      dist p x ^ 2 ≤ dist x y ^ 2 * (1 - L * t⁻¹) + L * (g t * (2 + g t * t⁻¹) + L) := by
    filter_upwards [eventually_gt_atTop L] with t ht
    have ht_pos : 0 < t := hL_pos.trans ht
    have hdy_t : dist y (geodesicRay I y (-v) t) = t :=
      calc dist y (geodesicRay I y (-v) t)
          = dist (geodesicRay I y (-v) 0) (geodesicRay I y (-v) t) := by rw [hray_0]
        _ = t := (Metric.isIsometricRay_iff.mp hiso le_rfl ht_pos.le).trans
            (by rw [zero_sub, abs_neg, abs_of_pos ht_pos])
    let σ : ℝ → M := fun s ↦ geodesicRay I y (-v) (s * t)
    have hσ : TauCeti.IsGeodesicSegment σ y (geodesicRay I y (-v) t) := by
      refine TauCeti.isGeodesicSegment_of_dist_le (by simp [σ, hray_0]) (by simp [σ]) ?_
      intro s₁ hs₁ s₂ hs₂ hs12
      dsimp only [σ]
      rw [Metric.isIsometricRay_iff.mp hiso (mul_nonneg hs₁.1 ht_pos.le)
        (mul_nonneg hs₂.1 ht_pos.le), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hs12 ht_pos.le)), hdy_t]
      ring_nf
      exact le_rfl
    have hs₀ : L / t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hL_pos.le ht_pos.le, (div_le_one ht_pos).mpr ht.le⟩
    have hσ_s₀ : σ (L / t) = p := by
      dsimp only [σ]
      rw [div_mul_cancel₀ _ ht_pos.ne', hray_L]
    have hstew :
        (dist p x ^ 2 + dist p y * dist p (geodesicRay I y (-v) t)) *
          dist y (geodesicRay I y (-v) t) ≤
        dist x y ^ 2 * dist p (geodesicRay I y (-v) t) +
          dist x (geodesicRay I y (-v) t) ^ 2 * dist p y := by
      let _ := hM.toIsCATZeroSpace
      exact TauCeti.IsCATZeroSpace.stewart_ineq hσ hs₀ hσ_s₀
    have hdp_t : dist p (geodesicRay I y (-v) t) = t - L := by
      rw [← hray_L]
      exact (Metric.isIsometricRay_iff.mp hiso hL_pos.le ht_pos.le).trans
        (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.le)])
    have hdpy : dist p y = L := rfl
    rw [hdy_t, hdp_t, hdpy] at hstew
    have hdiv := div_le_div_of_nonneg_right hstew ht_pos.le
    rw [mul_div_cancel_right₀ _ ht_pos.ne'] at hdiv
    have hdx_t : dist x (geodesicRay I y (-v) t) = g t + t := sub_add_cancel _ t |>.symm
    have halg :
        (dist x y ^ 2 * (t - L) + dist x (geodesicRay I y (-v) t) ^ 2 * L) / t - L * (t - L) =
        dist x y ^ 2 * (1 - L * t⁻¹) + L * (g t * (2 + g t * t⁻¹) + L) := by
      rw [hdx_t]
      field_simp [ht_pos.ne']
      ring
    linarith
  have hlim_le := ge_of_tendsto hrhs_lim hev
  have hscaled : scaledBusemann I y v x = L * b := by
    rw [scaledBusemann_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hv), hv_norm]
  change dist p x ^ 2 ≤ L ^ 2 + dist x y ^ 2 + 2 * scaledBusemann I y v x
  rw [hscaled]
  linarith [show dist x y ^ 2 * (1 - L * 0) + L * (b * (2 + b * 0) + L) =
    L ^ 2 + dist x y ^ 2 + 2 * (L * b) by ring]

end ThreePoint

end RiemannianGeometry
